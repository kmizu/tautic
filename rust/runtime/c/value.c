/* Runtime for programs compiled through LLVM.
 *
 * A value is one 64-bit word. If the lowest bit is set, the rest is a small integer, a
 * natural number or the index of a constructor without fields. Otherwise the word points to
 * a block that has exactly one owner. A place whose value was moved out holds TAUT_NONE. */
#include <errno.h>
#include <math.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#define taut_yield() SwitchToThread()
#else
#include <sched.h>
#define taut_yield() sched_yield()
#endif

typedef uint64_t V;
typedef struct { uint8_t kind, flags; uint16_t tag; uint32_t n; } taut_head;
typedef struct { taut_head head; V fields[]; } taut_ctor;
typedef struct { taut_head head; V value; } taut_rc;
/* `tag` is F_ASCII if every byte is below 128, and `n` counts the owners besides the first. */
typedef struct { taut_head head; uint64_t len; char bytes[]; } taut_text;
/* A part of another text, which it keeps alive. */
typedef struct { taut_head head; uint64_t len; V owner; const char *bytes; } taut_view;
typedef struct { taut_head head; uint32_t limbs[]; } taut_big;
typedef struct { taut_head head; double value; } taut_float;
/* The first `borrowed` captures of a closure on the stack belong to someone else. Bit i of
 * `lent` says that the function only reads its argument i. */
typedef struct { taut_head head; void *code; uint32_t lent; uint16_t arity, borrowed; V env[]; } taut_clo;

/* If `tag` is 1, the elements belong to a type like Bool and take one byte each: the word without its lowest bit.
 * `len` is then 0, so that an access to other arrays needs no test, and `items[0]` is the length. */
typedef struct { taut_head head; uint64_t len, cap; V items[]; } taut_array;
#define COUNT_OF(a) ((a)->head.tag ? (a)->items[0] : (a)->len)
#define BYTES(a) ((uint8_t *)((a)->items + 1))
typedef struct { V key, value; uint64_t hash; } taut_entry;
typedef struct { taut_head head; size_t live, used, cap, mask; taut_entry *entries; uint32_t *index; } taut_dict;

enum { K_CTOR = 1, K_TEXT = 2, K_BIG = 3, K_CLO = 4, K_RC = 5, K_VIEW = 6, K_ARRAY = 7, K_DICT = 8, K_FLOAT = 9 };
/* The other bits of `flags` are the size class of the block. */
enum { F_STATIC = 1, F_STACK = 2, F_CLASS = 2 };
enum { F_ASCII = 1 };
#define TAUT_NONE ((V)1)
/* The key of an entry that was removed from a dictionary. No value is 0. */
#define TAUT_GONE ((V)0)
#define IS_WORD(v) ((v) & 1)
#define PTR(type, v) ((type *)(uintptr_t)(v))
#define VAL(p) ((V)(uintptr_t)(p))
#define WORD(n) (((V)(n) << 1) | 1)

/* Rarely called functions save the registers themselves, which makes their callers faster. */
#if (defined(__x86_64__) || defined(__aarch64__)) && !defined(_WIN32)
#define SLOW __attribute__((preserve_most, noinline))
#else
#define SLOW __attribute__((noinline))
#endif

_Noreturn void taut_panic(const char *msg) {
  fflush(stdout);
  fprintf(stderr, "Tautic runtime panic: %s\n", msg);
  exit(1);
}

/* With TAUT_CHECK every block is counted, and the program fails if one is left at the end. */
#ifdef TAUT_CHECK
static _Atomic int64_t taut_blocks;
#define COUNT(n) (taut_blocks += (n))
#else
#define COUNT(n) ((void)0)
#endif

static void *taut_system(size_t bytes) {
  void *p = malloc(bytes);
  if (!p) { fputs("Tautic: out of memory\n", stderr); abort(); }
  return p;
}

/* Blocks up to 504 bytes come from lists of free blocks, one for each multiple of 8. Every
 * thread has its own lists. Long lists give half of their blocks to the other threads, so
 * that a thread that only frees supplies one that only allocates. */
#if defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(thread_sanitizer)
#define TAUT_SYSTEM
#endif
#endif
#ifdef TAUT_CHECK
#define TAUT_SYSTEM
#endif
#define SIZE_CLASS(bytes) ((bytes) <= 504 ? ((bytes) + 7) / 8 : 0)
#define INLINE __attribute__((always_inline))
enum { BATCH = 512, CLASSES = 64 };
typedef struct taut_spare { struct taut_spare *next, *batch; } taut_spare;
typedef struct { taut_spare *free; uint32_t count; } taut_bin;
static _Thread_local taut_bin taut_bins[CLASSES];
static taut_spare *taut_shared[CLASSES];
static _Atomic int taut_shared_lock;
static void taut_shared_enter(void) { while (atomic_exchange_explicit(&taut_shared_lock, 1, memory_order_acquire)) taut_yield(); }
static void taut_shared_leave(void) { atomic_store_explicit(&taut_shared_lock, 0, memory_order_release); }

static __attribute__((noinline)) void *taut_refill(uint32_t c) {
  taut_bin *bin = &taut_bins[c];
  taut_shared_enter();
  taut_spare *p = taut_shared[c];
  if (p) taut_shared[c] = p->batch;
  taut_shared_leave();
  /* Starts small, so that a program with little data stays small. */
  uint32_t n = BATCH;
  if (!p) {
    n = 64;
    char *slab = taut_system((size_t)n * 8 * c);
    p = (taut_spare *)slab;
    for (uint32_t i = 0; i < n; i++)
      ((taut_spare *)(slab + (size_t)i * 8 * c))->next = i + 1 < n ? (taut_spare *)(slab + (size_t)(i + 1) * 8 * c) : NULL;
  }
  bin->free = p->next;
  bin->count = n - 1;
  return p;
}
/* Gives `n` blocks of the list to the other threads. */
static __attribute__((noinline)) void taut_share(uint32_t c, uint32_t n) {
  taut_bin *bin = &taut_bins[c];
  taut_spare *first = bin->free, *last = first;
  for (uint32_t i = 1; i < n; i++) last = last->next;
  bin->free = last->next;
  bin->count -= n;
  last->next = NULL;
  taut_shared_enter();
  first->batch = taut_shared[c];
  taut_shared[c] = first;
  taut_shared_leave();
}
/* Before a thread ends. Shorter lists than a batch are lost to the other threads. */
static void taut_thread_done(void) {
  for (uint32_t c = 0; c < CLASSES; c++) while (taut_bins[c].count >= BATCH) taut_share(c, BATCH);
}
INLINE void *taut_alloc(size_t bytes) {
  COUNT(1);
#ifndef TAUT_SYSTEM
  uint32_t c = SIZE_CLASS(bytes);
  if (c) {
    taut_bin *bin = &taut_bins[c];
    taut_spare *p = bin->free;
    if (__builtin_expect(!p, 0)) return taut_refill(c);
    bin->free = p->next;
    --bin->count;
    return p;
  }
#endif
  return taut_system(bytes);
}
INLINE void taut_give(void *p, uint32_t c) {
  COUNT(-1);
#ifndef TAUT_SYSTEM
  if (c) {
    taut_bin *bin = &taut_bins[c];
    ((taut_spare *)p)->next = bin->free;
    bin->free = p;
    if (__builtin_expect(++bin->count >= 2 * BATCH, 0)) taut_share(c, BATCH);
    return;
  }
#endif
  (void)c;
  free(p);
}
static inline void taut_release(void *p) { taut_give(p, ((taut_head *)p)->flags >> F_CLASS); }
static inline taut_head taut_header(int kind, size_t bytes, uint32_t tag, uint32_t n) {
  return (taut_head){ (uint8_t)kind, (uint8_t)(SIZE_CLASS(bytes) << F_CLASS), (uint16_t)tag, n };
}
/* Texts and Rc blocks count their owners besides the first, so a block with one owner needs
 * no atomic write. */
#define OTHERS(h) ((_Atomic uint32_t *)&(h)->n)
static inline void taut_retain(taut_head *h) {
  if (atomic_fetch_add_explicit(OTHERS(h), 1, memory_order_relaxed) == UINT32_MAX) taut_panic("Too many copies");
}
static inline int taut_last_owner(taut_head *h) {
  return !atomic_load_explicit(OTHERS(h), memory_order_acquire) ||
    !atomic_fetch_sub_explicit(OTHERS(h), 1, memory_order_acq_rel);
}

static inline void taut_drop(V v);
/* Threads remember places in long texts by address. This counts the long texts that were freed,
 * because another text can get the address of a freed one. */
enum { LONG_TEXT = 4096 };
static _Atomic uint64_t taut_long_freed;
/* The last child is handled by the loop, so that a long list needs no stack. */
void taut_free(V v) {
  while (!IS_WORD(v)) {
    taut_head *h = PTR(taut_head, v);
    if (h->flags & F_STATIC) return;
    V *children = NULL, last = TAUT_NONE;
    size_t n = 0;
    switch (h->kind) {
      case K_CTOR: children = PTR(taut_ctor, v)->fields; n = h->n; break;
      case K_RC:
        if (!taut_last_owner(h)) return;
        children = &PTR(taut_rc, v)->value; n = 1; break;
      case K_CLO: {
        taut_clo *c = PTR(taut_clo, v);
        children = c->env + c->borrowed; n = h->n - c->borrowed; break;
      }
      case K_TEXT:
        if (!taut_last_owner(h)) return;
        if (PTR(taut_text, v)->len >= LONG_TEXT) atomic_fetch_add_explicit(&taut_long_freed, 1, memory_order_relaxed);
        break;
      case K_VIEW:
        if (!taut_last_owner(h)) return;
        children = &PTR(taut_view, v)->owner; n = 1; break;
      case K_ARRAY: children = PTR(taut_array, v)->items; n = PTR(taut_array, v)->len; break;
      case K_DICT: {
        taut_dict *d = PTR(taut_dict, v);
        for (size_t i = 0; i < d->used; i++) {
          if (d->entries[i].key == TAUT_GONE) continue;
          taut_drop(d->entries[i].key);
          taut_drop(d->entries[i].value);
        }
        free(d->entries);
        free(d->index);
        break;
      }
      default: break;
    }
    for (size_t i = 0; i < n; i++) {
      V child = children[i];
      if (IS_WORD(child)) continue;
      if (!IS_WORD(last)) taut_free(last);
      last = child;
    }
    if (!(h->flags & F_STACK)) taut_release(h);
    v = last;
  }
}
static inline void taut_drop(V v) { if (!IS_WORD(v)) taut_free(v); }

V taut_clone(V v) {
  V result, *out = &result;
  for (;;) {
    *out = v;
    if (IS_WORD(v)) return result;
    taut_head *h = PTR(taut_head, v);
    if (h->flags & F_STATIC) return result;
    size_t size, first, n = h->n;
    switch (h->kind) {
      case K_RC: case K_TEXT: case K_VIEW: taut_retain(h); return result;
      case K_BIG: size = sizeof(taut_big) + 4 * (size_t)h->n; first = 0; break;
      case K_FLOAT: size = sizeof(taut_float); first = 0; break;
      case K_CLO: first = offsetof(taut_clo, env); size = first + 8 * (size_t)h->n; break;
      case K_ARRAY:
        n = COUNT_OF(PTR(taut_array, v));
        first = offsetof(taut_array, items);
        size = first + (h->tag ? 8 + n : 8 * n);
        break;
      case K_DICT: {
        taut_dict *from = PTR(taut_dict, v), *to = taut_alloc(sizeof(*to));
        *to = *from;
        *out = VAL(to);
        if (!from->cap) return result;
        to->entries = taut_system(from->cap * sizeof(taut_entry));
        for (size_t i = 0; i < from->used; i++)
          to->entries[i] = from->entries[i].key == TAUT_GONE ? from->entries[i] :
            (taut_entry){ taut_clone(from->entries[i].key), taut_clone(from->entries[i].value), from->entries[i].hash };
        if (from->index) {
          to->index = taut_system((from->mask + 1) * 4);
          memcpy(to->index, from->index, (from->mask + 1) * 4);
        }
        return result;
      }
      default: first = offsetof(taut_ctor, fields); size = first + 8 * (size_t)h->n; break;
    }
    char *copy = taut_alloc(size);
    memcpy(copy, h, size);
    ((taut_head *)copy)->flags = (uint8_t)(SIZE_CLASS(size) << F_CLASS);
    *out = VAL(copy);
    if (h->kind == K_CLO) {
      ((taut_clo *)copy)->borrowed = 0;
    }
    if (h->kind == K_ARRAY) ((taut_array *)copy)->cap = n;
    if (!first || (h->kind == K_ARRAY && h->tag)) return result;
    V *from = (V *)((char *)h + first), *to = (V *)(copy + first), *last = NULL;
    for (size_t i = 0; i < n; i++) {
      if (IS_WORD(from[i])) continue;
      if (last) *last = taut_clone(*last);
      last = &to[i];
    }
    if (!last) return result;
    v = *last;
    out = last;
  }
}

static V taut_make(int tag, uint32_t n, const V *fields) {
  if (tag < 0) taut_panic("A constructor required by the runtime is missing");
  if (!n) return WORD(tag);
  size_t bytes = sizeof(taut_ctor) + 8 * (size_t)n;
  taut_ctor *c = taut_alloc(bytes);
  c->head = taut_header(K_CTOR, bytes, (uint32_t)tag, n);
  memcpy(c->fields, fields, 8 * (size_t)n);
  return VAL(c);
}

/* Functions. `owned` says which arguments the caller gives away. */
#define A(i) a[i]
static V taut_enter_code(taut_clo *c, const V *a) {
  void *f = c->code;
  switch (c->arity) {
    case 1: return ((V (*)(void *, V))f)(c, A(0));
    case 2: return ((V (*)(void *, V, V))f)(c, A(0), A(1));
    case 3: return ((V (*)(void *, V, V, V))f)(c, A(0), A(1), A(2));
    case 4: return ((V (*)(void *, V, V, V, V))f)(c, A(0), A(1), A(2), A(3));
    case 5: return ((V (*)(void *, V, V, V, V, V))f)(c, A(0), A(1), A(2), A(3), A(4));
    case 6: return ((V (*)(void *, V, V, V, V, V, V))f)(c, A(0), A(1), A(2), A(3), A(4), A(5));
    case 7: return ((V (*)(void *, V, V, V, V, V, V, V))f)(c, A(0), A(1), A(2), A(3), A(4), A(5), A(6));
    case 8: return ((V (*)(void *, V, V, V, V, V, V, V, V))f)(c, A(0), A(1), A(2), A(3), A(4), A(5), A(6), A(7));
    default: taut_panic("Unsupported number of arguments");
  }
}
#undef A

/* Some arguments of a function are still missing. env[0] is the function. */
static V taut_resume(taut_clo *self, const V *rest) {
  taut_clo *f = PTR(taut_clo, self->env[0]);
  uint32_t have = self->head.n - 1;
  V all[8];
  for (uint32_t i = 0; i < f->arity; i++)
    all[i] = i >= have ? rest[i - have] : f->lent >> i & 1 ? self->env[i + 1] : taut_clone(self->env[i + 1]);
  return taut_enter_code(f, all);
}
static V taut_resume1(void *c, V a) { return taut_resume(c, (V[]){ a }); }
static V taut_resume2(void *c, V a, V b) { return taut_resume(c, (V[]){ a, b }); }
static V taut_resume3(void *c, V a, V b, V d) { return taut_resume(c, (V[]){ a, b, d }); }
static V taut_resume4(void *c, V a, V b, V d, V e) { return taut_resume(c, (V[]){ a, b, d, e }); }
static V taut_resume5(void *c, V a, V b, V d, V e, V f) { return taut_resume(c, (V[]){ a, b, d, e, f }); }
static V taut_resume6(void *c, V a, V b, V d, V e, V f, V g) { return taut_resume(c, (V[]){ a, b, d, e, f, g }); }
static V taut_resume7(void *c, V a, V b, V d, V e, V f, V g, V h) { return taut_resume(c, (V[]){ a, b, d, e, f, g, h }); }

V taut_apply(V function, uint32_t n, const V *args, uint32_t owned) {
  taut_clo *f = PTR(taut_clo, function);
  if (IS_WORD(function) || f->head.kind != K_CLO) taut_panic("A function was called after it was given away");
  if (n >= f->arity) {
    uint32_t used = f->arity, lent = f->lent;
#ifdef TAUT_CHECK
    if (~lent & ~owned & ((1u << used) - 1))
      for (uint32_t i = 0; i < used; i++)
        if (!(lent >> i & 1) && !(owned >> i & 1) && !IS_WORD(args[i])) taut_panic("A lent argument would be kept");
#endif
    V r = taut_enter_code(f, args);
    for (uint32_t i = 0; i < used; i++) if (lent & owned & (1u << i)) taut_drop(args[i]);
    if (n == used) return r;
    V s = taut_apply(r, n - used, args + used, owned >> used);
    taut_drop(r);
    return s;
  }
  static void *const code[] = { 0, (void *)taut_resume1, (void *)taut_resume2, (void *)taut_resume3,
    (void *)taut_resume4, (void *)taut_resume5, (void *)taut_resume6, (void *)taut_resume7 };
  size_t bytes = sizeof(taut_clo) + 8 * (size_t)(n + 1);
  taut_clo *c = taut_alloc(bytes);
  c->head = taut_header(K_CLO, bytes, 0, n + 1);
  c->arity = (uint16_t)(f->arity - n);
  c->code = code[c->arity];
  c->lent = f->lent >> n;
  c->borrowed = 0;
  c->env[0] = taut_clone(function);
  for (uint32_t i = 0; i < n; i++) c->env[i + 1] = owned >> i & 1 ? args[i] : taut_clone(args[i]);
  return VAL(c);
}
