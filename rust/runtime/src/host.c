/* The runtime of native programs for `tautic run`. The interpreter in Rust runs the program itself. Here are the
 * requests to the system, and ways to make and read the values that they take. */
#include "value.c"
#include "integer.c"
#include "text.c"
#include "system.c"
#include "io.c"
#include "tls.c"
#include "net.c"
#include "collections.c"
#include "bytes.c"
#include "hash.c"
#include "float.c"
#include "tags.h"

/* Calls of C functions that are only known now. */
#define TAUT_DYNAMIC
typedef union { int64_t i; int32_t w; double d; void *p; } taut_slot;
typedef struct { void *address; char abi[2 * 32 + 1]; uint32_t n; } taut_dynamic;
typedef const taut_dynamic *taut_callee;
typedef struct { const char *p; size_t n; } taut_part_of;
static taut_callee taut_foreign_find(taut_part_of library, taut_part_of name, const char *abi, size_t n);
static void taut_invoke(taut_callee f, taut_slot *s);
#include "foreign.c"
#include "process.c"
#ifndef _WIN32
#include <dlfcn.h>
#endif

typedef struct taut_library { struct taut_library *next; void *handle; char name[]; } taut_library;
typedef struct taut_function { struct taut_function *next; taut_dynamic f; char name[]; } taut_function;
static taut_library *taut_libraries;
static taut_function *taut_functions;
static taut_lock taut_dynamic_lock = TAUT_LOCK_INIT;

static void *taut_library_open(const char *name) {
  char file[300];
  void *handle = NULL;
  if (strlen(name) > 200) return NULL;
#ifdef _WIN32
  if (!strcmp(name, "c") || !strcmp(name, "m")) return LoadLibraryA("ucrtbase.dll");
  static const char *const forms[] = { "%s.dll", "lib%s.dll" };
  for (int i = 0; i < 2 && !handle; i++) {
    snprintf(file, sizeof file, forms[i], name);
    handle = LoadLibraryA(file);
  }
#else
  if (!strcmp(name, "c")) return dlopen(NULL, RTLD_NOW);
#ifdef __APPLE__
  snprintf(file, sizeof file, "lib%s.dylib", name);
  handle = dlopen(file, RTLD_NOW);
#else
  snprintf(file, sizeof file, "lib%s.so", name);
  handle = dlopen(file, RTLD_NOW);
  for (int i = 0; i < 10 && !handle; i++) {
    snprintf(file, sizeof file, "lib%s.so.%d", name, i);
    handle = dlopen(file, RTLD_NOW);
  }
#endif
#endif
  return handle;
}
static void *taut_symbol(void *library, const char *name) {
#ifdef _WIN32
  return (void *)(uintptr_t)GetProcAddress(library, name);
#else
  return dlsym(library, name);
#endif
}

/* Without a library, any that is open counts. */
static taut_callee taut_foreign_find(taut_part_of library, taut_part_of name, const char *abi, size_t n) {
  if (n >= sizeof ((taut_dynamic *)0)->abi) return NULL;
  taut_function *f = calloc(1, sizeof *f + name.n + 1);
  if (!f) abort();
  memcpy(f->name, name.p, name.n);
  memcpy(f->f.abi, abi, n);
  f->f.n = (uint32_t)n;
  LOCK(&taut_dynamic_lock);
  if (library.n) {
    taut_library *l = taut_libraries;
    while (l && !(strlen(l->name) == library.n && !memcmp(l->name, library.p, library.n))) l = l->next;
    if (!l) {
      if (!(l = calloc(1, sizeof *l + library.n + 1))) abort();
      memcpy(l->name, library.p, library.n);
      l->handle = taut_library_open(l->name);
      l->next = taut_libraries;
      taut_libraries = l;
    }
    if (l->handle) f->f.address = taut_symbol(l->handle, f->name);
  } else for (taut_library *l = taut_libraries; l && !f->f.address; l = l->next)
    if (l->handle) f->f.address = taut_symbol(l->handle, f->name);
  taut_function *known = f->f.address ? taut_functions : NULL;
  while (known && !(known->f.address == f->f.address && !strcmp(known->f.abi, f->f.abi))) known = known->next;
  if (known || !f->f.address) { free(f); f = known; }
  else { f->next = taut_functions; taut_functions = f; }
  UNLOCK(&taut_dynamic_lock);
  return f ? &f->f : NULL;
}

/* All supported systems pass the first arguments in registers and the rest on the stack, and a function does not see
 * registers and stack places that it has no parameter for. So one call with everything filled fits all functions. */
enum { STACK_WORDS = 64 };
#define W4(a, i) a[i], a[i + 1], a[i + 2], a[i + 3]
#define W16(a, i) W4(a, i), W4(a, i + 4), W4(a, i + 8), W4(a, i + 12)
#define W64(a) W16(a, 0), W16(a, 16), W16(a, 32), W16(a, 48)
#define T4(t) t, t, t, t
#define T16(t) T4(t), T4(t), T4(t), T4(t)
#define T64(t) T16(t), T16(t), T16(t), T16(t)
static void taut_invoke(taut_callee f, taut_slot *s) {
  int64_t stack[STACK_WORDS] = { 0 };
#if defined(_WIN32) && defined(__x86_64__)
  /* The first four places are registers of either kind. A function with `...` gets a number in both. */
  double first[4] = { 0 };
  for (uint32_t i = 1; i < f->n; i++) {
    int64_t word = f->abi[i] == 'w' ? s[i].w : s[i].i;
    if (i <= 4) memcpy(&first[i - 1], &word, 8);
    else stack[i - 5] = word;
  }
#define CALL(result) ((result (*)(double, ...))f->address)(first[0], first[1], first[2], first[3], W64(stack))
#elif defined(__x86_64__) || defined(__aarch64__)
#ifdef __x86_64__
  enum { WHOLE = 6 };
#define WHOLES(a) a[0], a[1], a[2], a[3], a[4], a[5]
#define WHOLE_TYPES int64_t, int64_t, int64_t, int64_t, int64_t, int64_t
#else
  enum { WHOLE = 8 };
#define WHOLES(a) W4(a, 0), W4(a, 4)
#define WHOLE_TYPES T4(int64_t), T4(int64_t)
#endif
  int64_t whole[WHOLE] = { 0 };
  double real[8] = { 0 };
  uint32_t wholes = 0, reals = 0;
  size_t used = 0;
  for (uint32_t i = 1; i < f->n; i++) {
    int small = f->abi[i] == 'w';
    int64_t word = small ? s[i].w : s[i].i;
    if (f->abi[i] == 'd' && reals < 8) real[reals++] = s[i].d;
    else if (f->abi[i] != 'd' && wholes < WHOLE) whole[wholes++] = word;
    else {
#ifdef __APPLE__
      size_t size = small ? 4 : 8;
#else
      size_t size = 8;
#endif
      used = (used + size - 1) / size * size;
      memcpy((char *)stack + used, &word, size);
      used += size;
    }
  }
#define CALL(result) ((result (*)(WHOLE_TYPES, T4(double), T4(double), T64(int64_t)))f->address)(WHOLES(whole), W4(real, 0), W4(real, 4), W64(stack))
#else
#error "Calls of C functions are not ported to this processor"
#endif
  switch (f->abi[0]) {
    case 'd': s[0].d = CALL(double); break;
    case 'w': { int64_t r = CALL(int64_t); s[0].i = 0; s[0].w = (int32_t)r; break; }
    default: s[0].i = CALL(int64_t);
  }
}

/* What the runtime expects of a compiled program. */
const int32_t taut_main_kind = -1;
V taut_program(void) { taut_panic("There is no compiled program"); }

V tautic_text(const char *p, size_t n) { return taut_text_of(p, n); }
V tautic_number(const char *p, size_t n) {
  V t = taut_text_of(p, n), v = taut_str_to_z(t);
  taut_drop(t);
  return v;
}
V tautic_make(int32_t tag, uint32_t n, const V *fields) { return n ? taut_make(tag, n, fields) : WORD(tag); }
void tautic_drop(V v) { taut_drop(v); }
int32_t tautic_tag(V v) { return IS_WORD(v) ? (int32_t)(v >> 1) : PTR(taut_head, v)->tag; }
V tautic_field(V v, uint32_t i) { return PTR(taut_ctor, v)->fields[i]; }
const char *tautic_bytes(V v, size_t *n) {
  *n = taut_str_of(v).n;
  return taut_str_of(v).p;
}
V tautic_digits(V number) { return taut_str_from_z(number); }

/* Answers a request, which is a constructor of `HostOp`. */
V tautic_request(V op) { return taut_request(op); }

/* The functions of Hash.taut that native programs compute in C. */
V tautic_hash(int which, V a, V b, V rounds) {
  switch (which) {
    case 0: return taut_hash_sha256(a);
    case 1: return taut_hash_hmac(a, b);
    case 2: return taut_hash_pbkdf2(a, b, rounds);
    default: return taut_hash_pbkdf2_more(a, b, rounds);
  }
}

void tautic_start(void) {
#ifdef _WIN32
  _setmode(_fileno(stdin), _O_BINARY);
  _setmode(_fileno(stdout), _O_BINARY);
#endif
}
/* Closes what C functions opened. Returns the exit code. */
int tautic_end(void) {
  taut_close_foreign();
  return fflush(stdout) ? 1 : taut_exit_code;
}
/* This thread belongs to a group that stops once `stop` is not 0. */
void tautic_join_group(taut_stop *stop) { taut_cancel = stop; }
void tautic_leave_group(void) {
  taut_cancel = NULL;
  taut_thread_done();
}

void tautic_print(V text, int line) {
  LOCK(&taut_stdout);
  taut_print(stdout, text);
  if (line) taut_newline();
  fflush(stdout);
  UNLOCK(&taut_stdout);
}
/* TAUT_NONE at the end of the input. */
V tautic_read_line(void) { return taut_read_line(); }
/* TAUT_NONE if that fails. */
V tautic_read_file(V path, int allow_nul) {
  FILES_READ();
  V text = taut_slurp(path, allow_nul, NULL);
  FILES_READ_END();
  return text;
}
int tautic_write_file(V path, V text) {
  FILES_WRITE();
  int ok = taut_write(path, text, 0);
  FILES_WRITE_END();
  return ok;
}
int tautic_replace_file(V path, V text) { return taut_replace(path, text, 0); }
int tautic_compare_replace(V path, V expected, V text) {
  FILES_WRITE();
  int r = taut_compare_replace(path, expected, text);
  FILES_WRITE_END();
  return r;
}
/* Passes each line to `emit`, which returns 0 to stop. */
int tautic_scan(V path, int regular, size_t limit, int (*emit)(void *, V), void *to) {
  FILES_READ();
  int r = taut_scan(path, regular, limit, NULL, emit, to);
  FILES_READ_END();
  return r;
}
