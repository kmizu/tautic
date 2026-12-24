/* Runtime for programs compiled through LLVM.
 *
 * A value is one 64-bit word. If the lowest bit is set, the rest is a small integer, a
 * natural number or the index of a constructor without fields. Otherwise the word points to
 * a block that has exactly one owner. A place whose value was moved out holds TAUT_NONE. */
#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t V;
typedef struct { uint8_t kind, flags; uint16_t tag; uint32_t n; } taut_head;
typedef struct { taut_head head; V fields[]; } taut_ctor;
typedef struct { taut_head head; _Atomic uint64_t count; V value; } taut_rc;
typedef struct { taut_head head; uint64_t len; char bytes[]; } taut_text;
typedef struct { taut_head head; uint32_t limbs[]; } taut_big;
/* The first `borrowed` captures of a closure on the stack belong to someone else. Bit i of
 * `lent` says that the function only reads its argument i. */
typedef struct { taut_head head; void *code; uint32_t lent; uint16_t arity, borrowed; V env[]; } taut_clo;

enum { K_CTOR = 1, K_TEXT = 2, K_BIG = 3, K_CLO = 4, K_RC = 5 };
enum { F_STATIC = 1, F_STACK = 2 };
#define TAUT_NONE ((V)1)
#define IS_WORD(v) ((v) & 1)
#define PTR(type, v) ((type *)(uintptr_t)(v))
#define VAL(p) ((V)(uintptr_t)(p))
#define WORD(n) (((V)(n) << 1) | 1)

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

void *taut_alloc(size_t bytes) {
  void *p = malloc(bytes);
  if (!p) { fputs("Tautic: out of memory\n", stderr); abort(); }
  COUNT(1);
  return p;
}
static void taut_release(void *p) { COUNT(-1); free(p); }

/* The last child is handled by the loop, so that a long list needs no stack. */
void taut_free(V v) {
  while (!IS_WORD(v)) {
    taut_head *h = PTR(taut_head, v);
    if (h->flags & F_STATIC) return;
    V *children = NULL, last = TAUT_NONE;
    uint32_t n = 0;
    switch (h->kind) {
      case K_CTOR: children = PTR(taut_ctor, v)->fields; n = h->n; break;
      case K_RC:
        if (--PTR(taut_rc, v)->count) return;
        children = &PTR(taut_rc, v)->value; n = 1; break;
      case K_CLO: {
        taut_clo *c = PTR(taut_clo, v);
        children = c->env + c->borrowed; n = h->n - c->borrowed; break;
      }
      default: break;
    }
    for (uint32_t i = 0; i < n; i++) {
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
    size_t size, first;
    switch (h->kind) {
      case K_RC: PTR(taut_rc, v)->count++; return result;
      case K_TEXT: size = sizeof(taut_text) + PTR(taut_text, v)->len; first = 0; break;
      case K_BIG: size = sizeof(taut_big) + 4 * (size_t)h->n; first = 0; break;
      case K_CLO: first = offsetof(taut_clo, env); size = first + 8 * (size_t)h->n; break;
      default: first = offsetof(taut_ctor, fields); size = first + 8 * (size_t)h->n; break;
    }
    char *copy = taut_alloc(size);
    memcpy(copy, h, size);
    *out = VAL(copy);
    if (h->kind == K_CLO) {
      ((taut_head *)copy)->flags = 0;
      ((taut_clo *)copy)->borrowed = 0;
    }
    if (!first) return result;
    V *from = (V *)((char *)h + first), *to = (V *)(copy + first), *last = NULL;
    for (uint32_t i = 0; i < h->n; i++) {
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
  taut_ctor *c = taut_alloc(sizeof(*c) + 8 * (size_t)n);
  c->head = (taut_head){ K_CTOR, 0, (uint16_t)tag, n };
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
  taut_clo *c = taut_alloc(sizeof(*c) + 8 * (size_t)(n + 1));
  c->head = (taut_head){ K_CLO, 0, 0, n + 1 };
  c->arity = (uint16_t)(f->arity - n);
  c->code = code[c->arity];
  c->lent = f->lent >> n;
  c->borrowed = 0;
  c->env[0] = taut_clone(function);
  for (uint32_t i = 0; i < n; i++) c->env[i + 1] = owned >> i & 1 ? args[i] : taut_clone(args[i]);
  return VAL(c);
}
