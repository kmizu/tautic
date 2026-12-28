/* Integers outside 63 bits: a sign in `tag` and 32-bit limbs, least significant first.
 * A result that fits in a word is always stored in a word. */
typedef struct { const uint32_t *d; size_t n; int neg; uint32_t small[2]; } taut_num;

static void taut_num_of(taut_num *r, V v) {
  if (IS_WORD(v)) {
    int64_t x = (int64_t)v >> 1;
    uint64_t m = x < 0 ? -(uint64_t)x : (uint64_t)x;
    r->small[0] = (uint32_t)m;
    r->small[1] = (uint32_t)(m >> 32);
    r->d = r->small;
    r->n = r->small[1] ? 2 : r->small[0] ? 1 : 0;
    r->neg = x < 0;
  } else {
    taut_big *b = PTR(taut_big, v);
    r->d = b->limbs;
    r->n = b->head.n;
    r->neg = b->head.tag;
  }
}
static taut_big *taut_big_new(size_t n) {
  if (n > UINT32_MAX) taut_panic("Integer too large");
  size_t bytes = sizeof(taut_big) + 4 * n + 4;
  taut_big *b = taut_alloc(bytes);
  b->head = taut_header(K_BIG, bytes, 0, (uint32_t)n);
  return b;
}
static V taut_big_done(taut_big *b, int neg) {
  size_t n = b->head.n;
  while (n && !b->limbs[n - 1]) --n;
  if (n <= 2) {
    uint64_t m = (n > 1 ? (uint64_t)b->limbs[1] << 32 : 0) | (n ? b->limbs[0] : 0);
    if (m < ((uint64_t)1 << 62) + (neg != 0)) {
      taut_release(b);
      return WORD(neg ? -m : m);
    }
  }
  b->head.n = (uint32_t)n;
  b->head.tag = neg != 0;
  return VAL(b);
}
/* A plain 64-bit number as a value. */
V taut_z_of(int64_t n) {
  if (n >= -((int64_t)1 << 62) && n < (int64_t)1 << 62) return WORD(n);
  uint64_t m = n < 0 ? -(uint64_t)n : (uint64_t)n;
  taut_big *b = taut_big_new(2);
  b->limbs[0] = (uint32_t)m;
  b->limbs[1] = (uint32_t)(m >> 32);
  return taut_big_done(b, n < 0);
}
SLOW void taut_z_free(V v) { taut_free(v); }
SLOW V taut_z_clone(V v) { return taut_clone(v); }
static int taut_mag_cmp(const taut_num *a, const taut_num *b) {
  if (a->n != b->n) return a->n < b->n ? -1 : 1;
  for (size_t i = a->n; i-- > 0;) if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1;
  return 0;
}
SLOW int taut_z_cmp(V x, V y) {
  if (IS_WORD(x) && IS_WORD(y)) return ((int64_t)x > (int64_t)y) - ((int64_t)x < (int64_t)y);
  taut_num a, b;
  taut_num_of(&a, x);
  taut_num_of(&b, y);
  if (a.neg != b.neg) return a.neg ? -1 : 1;
  int c = taut_mag_cmp(&a, &b);
  return a.neg ? -c : c;
}
static V taut_z_sum(V x, V y, int subtract) {
  taut_num a, b;
  taut_num_of(&a, x);
  taut_num_of(&b, y);
  b.neg ^= subtract;
  taut_num *p = &a, *q = &b;
  if (taut_mag_cmp(p, q) < 0) { p = &b; q = &a; }
  taut_big *r = taut_big_new(p->n + 1);
  if (a.neg == b.neg) {
    uint64_t carry = 0;
    for (size_t i = 0; i < p->n; i++) {
      carry += (uint64_t)p->d[i] + (i < q->n ? q->d[i] : 0);
      r->limbs[i] = (uint32_t)carry;
      carry >>= 32;
    }
    r->limbs[p->n] = (uint32_t)carry;
  } else {
    int64_t borrow = 0;
    for (size_t i = 0; i < p->n; i++) {
      borrow += (int64_t)p->d[i] - (i < q->n ? q->d[i] : 0);
      r->limbs[i] = (uint32_t)borrow;
      borrow >>= 32;
    }
    r->limbs[p->n] = 0;
  }
  return taut_big_done(r, p->neg);
}
SLOW V taut_z_add(V a, V b) { return taut_z_sum(a, b, 0); }
SLOW V taut_z_sub(V a, V b) { return taut_z_sum(a, b, 1); }
/* Two limbs that were read or are written as one 64-bit number. */
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
#define TAUT_LIMBS(d) ((d) << 32 | (d) >> 32)
#else
#define TAUT_LIMBS(d) (d)
#endif
/* Two limbs at once. A missing high limb is 0. */
static inline uint64_t taut_pair(const uint32_t *d, size_t n, size_t i) {
  return d[i] | (i + 1 < n ? (uint64_t)d[i + 1] << 32 : 0);
}
static inline void taut_set_pair(uint32_t *d, size_t i, uint64_t v) {
  d[i] = (uint32_t)v;
  d[i + 1] = (uint32_t)(v >> 32);
}
SLOW V taut_z_mul(V x, V y) {
  taut_num a, b;
  taut_num_of(&a, x);
  taut_num_of(&b, y);
  if (a.n > b.n) { taut_num t = a; a = b; b = t; if (a.d == b.small) a.d = a.small; if (b.d == a.small) b.d = b.small; }
  size_t n = (a.n + 1) / 2 * 2, m = (b.n + 1) / 2 * 2;
  taut_big *r = taut_big_new(n + m);
  if (n == 2) {
    /* A long number times a short one, as in a factorial. */
    uint64_t f = taut_pair(a.d, a.n, 0), carry = 0;
    size_t j = 0;
    for (; j + 1 < b.n; j += 2) {
      uint64_t d;
      memcpy(&d, b.d + j, 8);
      unsigned __int128 t = (unsigned __int128)f * TAUT_LIMBS(d) + carry;
      d = TAUT_LIMBS((uint64_t)t);
      memcpy(r->limbs + j, &d, 8);
      carry = (uint64_t)(t >> 64);
    }
    if (j < b.n) {
      unsigned __int128 t = (unsigned __int128)f * b.d[j] + carry;
      taut_set_pair(r->limbs, j, (uint64_t)t);
      carry = (uint64_t)(t >> 64);
    }
    taut_set_pair(r->limbs, m, carry);
    return taut_big_done(r, a.neg != b.neg);
  }
  memset(r->limbs, 0, 4 * (n + m));
  for (size_t i = 0; i < n; i += 2) {
    uint64_t f = taut_pair(a.d, a.n, i), carry = 0;
    uint32_t *to = r->limbs + i;
    size_t j = 0;
    for (; j + 1 < b.n; j += 2) {
      unsigned __int128 t = (unsigned __int128)f * (b.d[j] | (uint64_t)b.d[j + 1] << 32) +
        (to[j] | (uint64_t)to[j + 1] << 32) + carry;
      taut_set_pair(to, j, (uint64_t)t);
      carry = (uint64_t)(t >> 64);
    }
    if (j < b.n) {
      unsigned __int128 t = (unsigned __int128)f * b.d[j] + (to[j] | (uint64_t)to[j + 1] << 32) + carry;
      taut_set_pair(to, j, (uint64_t)t);
      carry = (uint64_t)(t >> 64);
    }
    taut_set_pair(r->limbs, i + m, carry);
  }
  return taut_big_done(r, a.neg != b.neg);
}

/* Quotient and remainder of magnitudes, Knuth's algorithm D. r has n + 1 limbs. */
static void taut_mag_div(const taut_num *a, const taut_num *b, uint32_t *q, uint32_t *r) {
  size_t n = b->n;
  memset(q, 0, 4 * a->n);
  if (n == 1) {
    uint64_t rem = 0;
    for (size_t i = a->n; i-- > 0;) {
      rem = rem << 32 | a->d[i];
      q[i] = (uint32_t)(rem / b->d[0]);
      rem %= b->d[0];
    }
    r[0] = (uint32_t)rem;
    r[1] = 0;
    return;
  }
  int s = __builtin_clz(b->d[n - 1]);
  uint32_t *u = malloc(4 * (a->n + 1)), *v = malloc(4 * n);
  if (!u || !v) abort();
  for (size_t i = n; i-- > 0;) v[i] = b->d[i] << s | (s && i ? b->d[i - 1] >> (32 - s) : 0);
  u[a->n] = s ? a->d[a->n - 1] >> (32 - s) : 0;
  for (size_t i = a->n; i-- > 0;) u[i] = a->d[i] << s | (s && i ? a->d[i - 1] >> (32 - s) : 0);
  for (size_t j = a->n - n + 1; j-- > 0;) {
    uint64_t top = (uint64_t)u[j + n] << 32 | u[j + n - 1];
    uint64_t guess = top / v[n - 1], rest = top % v[n - 1];
    while (guess >> 32 || guess * v[n - 2] > (rest << 32 | u[j + n - 2])) {
      --guess;
      rest += v[n - 1];
      if (rest >> 32) break;
    }
    int64_t borrow = 0;
    uint64_t carry = 0;
    for (size_t i = 0; i < n; i++) {
      carry += guess * v[i];
      borrow += (int64_t)u[i + j] - (uint32_t)carry;
      u[i + j] = (uint32_t)borrow;
      borrow >>= 32;
      carry >>= 32;
    }
    borrow += (int64_t)u[j + n] - (int64_t)carry;
    u[j + n] = (uint32_t)borrow;
    if (borrow < 0) {
      --guess;
      carry = 0;
      for (size_t i = 0; i < n; i++) {
        carry += (uint64_t)u[i + j] + v[i];
        u[i + j] = (uint32_t)carry;
        carry >>= 32;
      }
      u[j + n] += (uint32_t)carry;
    }
    q[j] = (uint32_t)guess;
  }
  for (size_t i = 0; i < n; i++) r[i] = u[i] >> s | (s ? (uint32_t)((uint64_t)u[i + 1] << (32 - s)) : 0);
  r[n] = 0;
  free(u);
  free(v);
}

/* Division by zero gives 0, as in the kernel. `mod` is never negative. */
static V taut_z_division(V x, V y, char op) {
  taut_num a, b;
  taut_num_of(&a, x);
  taut_num_of(&b, y);
  if (!b.n || !a.n) return WORD(0);
  if (taut_mag_cmp(&a, &b) < 0) {
    if (op == '/') return WORD(0);
    if (op == 'm' && a.neg) return b.neg ? taut_z_sub(x, y) : taut_z_add(x, y);
    return taut_clone(x);
  }
  taut_big *q = taut_big_new(a.n), *r = taut_big_new(b.n + 1);
  taut_mag_div(&a, &b, q->limbs, r->limbs);
  if (op == '/') {
    taut_release(r);
    return taut_big_done(q, a.neg != b.neg);
  }
  taut_release(q);
  V rem = taut_big_done(r, a.neg);
  if (op == 'm' && a.neg && rem != WORD(0)) {
    V m = b.neg ? taut_z_sub(rem, y) : taut_z_add(rem, y);
    taut_drop(rem);
    return m;
  }
  return rem;
}
SLOW V taut_z_div(V a, V b) { return taut_z_division(a, b, '/'); }
SLOW V taut_z_rem(V a, V b) { return taut_z_division(a, b, '%'); }
SLOW V taut_z_mod(V a, V b) { return taut_z_division(a, b, 'm'); }
