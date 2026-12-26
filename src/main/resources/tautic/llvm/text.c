/* Strings are UTF-8 with a length, so they can contain NUL. An unpaired surrogate is stored
 * as three bytes and joined when its other half is appended. Indices count code points. */
typedef struct { const char *p; size_t n; int ascii; } taut_str;
static inline taut_str taut_str_of(V v) {
  taut_text *t = PTR(taut_text, v);
  return (taut_str){ t->head.kind == K_VIEW ? PTR(taut_view, v)->bytes : t->bytes, t->len, t->head.tag & F_ASCII };
}
static int taut_ascii(const char *p, size_t n) {
  uint64_t bits = 0;
  for (; n >= 8; p += 8, n -= 8) { uint64_t w; memcpy(&w, p, 8); bits |= w; }
  for (; n; n--) bits |= (uint64_t)(unsigned char)*p++;
  return !(bits & 0x8080808080808080u);
}
/* Sizes above the size classes have three significant bits, which are kept in `tag` with the
 * exponent, so that a text knows how far it can grow. */
static size_t taut_text_bytes(size_t want, uint32_t *code) {
  *code = 0;
  if (want <= 504) return (want + 7) / 8 * 8;
  if (want > SIZE_MAX / 4) taut_panic("String too long");
  uint32_t e = 61 - (uint32_t)__builtin_clzll((unsigned long long)want);
  size_t m = (want + ((size_t)1 << e) - 1) >> e;
  if (m == 8) { m = 4; e++; }
  *code = (e << 2 | (uint32_t)(m - 4)) << 1;
  return m << e;
}
static size_t taut_text_room(taut_text *t) {
  uint32_t c = t->head.flags >> F_CLASS, code = t->head.tag >> 1;
  return (c ? 8 * (size_t)c : (size_t)(4 + (code & 3)) << (code >> 2)) - sizeof(*t);
}
/* The caller sets F_ASCII. */
static taut_text *taut_text_new(size_t len, size_t room) {
  uint32_t code;
  size_t bytes = taut_text_bytes(sizeof(taut_text) + (room > len ? room : len), &code);
  taut_text *t = taut_alloc(bytes);
  t->head = taut_header(K_TEXT, bytes, code, 0);
  t->len = len;
  return t;
}
static V taut_text_copy(const char *p, size_t len, int ascii) {
  taut_text *t = taut_text_new(len, 0);
  memcpy(t->bytes, p, len);
  t->head.tag |= (uint16_t)(ascii != 0);
  return VAL(t);
}
static V taut_text_of(const char *p, size_t len) { return taut_text_copy(p, len, taut_ascii(p, len)); }
/* A long part shares the bytes of `v`, unless it would keep much more memory alive. Taking
 * one line after the other off a text therefore costs time in proportion to its length. */
static V taut_part(V v, taut_str s, const char *p, size_t n) {
  int ascii = s.ascii || taut_ascii(p, n);
  if (n < 64) return taut_text_copy(p, n, ascii);
  V owner = PTR(taut_head, v)->kind == K_VIEW ? PTR(taut_view, v)->owner : v;
  if (n < PTR(taut_text, owner)->len / 2) return taut_text_copy(p, n, ascii);
  taut_view *w = taut_alloc(sizeof(*w));
  w->head = taut_header(K_VIEW, sizeof(*w), (uint32_t)ascii, 0);
  w->len = n;
  w->owner = taut_clone(owner);
  w->bytes = p;
  return VAL(w);
}
static int taut_half(const char *p, int high) {
  const unsigned char *b = (const unsigned char *)p;
  return b[0] == 0xed && (b[1] & 0xf0) == (high ? 0xa0 : 0xb0);
}
/* Joins the halves of a surrogate pair where two texts meet. */
static V taut_join_halves(taut_str x, taut_str y) {
  const unsigned char *h = (const unsigned char *)x.p + x.n - 3, *l = (const unsigned char *)y.p;
  uint32_t cp = 0x10000 + ((uint32_t)((h[1] & 15) << 6 | (h[2] & 63)) << 10) + ((l[1] & 15) << 6 | (l[2] & 63));
  taut_text *t = taut_text_new(x.n + y.n - 2, 0);
  memcpy(t->bytes, x.p, x.n - 3);
  char *p = t->bytes + x.n - 3;
  p[0] = (char)(0xf0 | cp >> 18);
  p[1] = (char)(0x80 | (cp >> 12 & 63));
  p[2] = (char)(0x80 | (cp >> 6 & 63));
  p[3] = (char)(0x80 | (cp & 63));
  memcpy(p + 4, y.p + 3, y.n - 3);
  return VAL(t);
}
static inline int taut_halves(taut_str x, taut_str y) {
  return !x.ascii && !y.ascii && x.n >= 3 && y.n >= 3 && taut_half(x.p + x.n - 3, 1) && taut_half(y.p, 0);
}
static V taut_concat_room(taut_str x, taut_str y, size_t room) {
  taut_text *t = taut_text_new(x.n + y.n, room);
  memcpy(t->bytes, x.p, x.n);
  memcpy(t->bytes + x.n, y.p, y.n);
  t->head.tag |= (uint16_t)(x.ascii && y.ascii);
  return VAL(t);
}
V taut_str_concat(V a, V b) {
  taut_str x = taut_str_of(a), y = taut_str_of(b);
  return taut_halves(x, y) ? taut_join_halves(x, y) : taut_concat_room(x, y, 0);
}
/* Adds `y` to `a`, whose content is `x`. It takes `a` and extends it in place if nothing else
 * refers to it. */
static V taut_extend(V a, taut_str x, taut_str y) {
  taut_text *t = PTR(taut_text, a);
  size_t n = x.n + y.n, room = 0;
  if (t->head.kind == K_TEXT && !(t->head.flags & F_STATIC) && !atomic_load_explicit(OTHERS(&t->head), memory_order_acquire)) {
    if (y.n <= taut_text_room(t) - x.n) {
      memcpy(t->bytes + x.n, y.p, y.n);
      t->len = n;
      if (!y.ascii) t->head.tag &= (uint16_t)~F_ASCII;
      return a;
    }
    room = n + n / 2;
  }
  V r = taut_concat_room(x, y, room);
  taut_free(a);
  return r;
}
/* Like taut_str_concat, but takes `a`. */
V taut_str_append(V a, V b) {
  taut_str x = taut_str_of(a), y = taut_str_of(b);
  if (!taut_halves(x, y)) return taut_extend(a, x, y);
  V r = taut_join_halves(x, y);
  taut_free(a);
  return r;
}
static int64_t taut_points(const char *p, size_t n) {
  int64_t count = 0;
  for (size_t i = 0; i < n; i++) count += ((unsigned char)p[i] & 0xc0) != 0x80;
  return count;
}
static const char *taut_find(const char *p, size_t n, const char *q, size_t m) {
  if (!m) return p;
  while (n >= m) {
    const char *hit = memchr(p, q[0], n - m + 1);
    if (!hit) return NULL;
    if (!memcmp(hit, q, m)) return hit;
    n -= (size_t)(hit + 1 - p);
    p = hit + 1;
  }
  return NULL;
}
static inline const char *taut_find_in(taut_str a, taut_str b) { return taut_find(a.p, a.n, b.p, b.n); }
/* The last place that this thread used in a long text that is not ASCII, and the length of the
 * text. The next place is often near it, so programs can walk through a text by index. Text is
 * only added at the end, so a place stays right while the block lives. */
typedef struct { const char *p; uint64_t freed; size_t at, points_n; int64_t index, points; } taut_place;
static _Thread_local taut_place taut_last_place;
static taut_place *taut_place_in(taut_str s) {
  taut_place *l = &taut_last_place;
  uint64_t freed = atomic_load_explicit(&taut_long_freed, memory_order_relaxed);
  if (l->p != s.p || l->freed != freed || l->at > s.n) *l = (taut_place){ .p = s.p, .freed = freed };
  return l;
}
static inline int taut_inside(taut_str s, size_t i) { return ((unsigned char)s.p[i] & 0xc0) == 0x80; }
/* The byte offset of the character `index`, which is not negative, or the size of the text. */
static size_t taut_seek(taut_str s, int64_t index) {
  size_t i = 0;
  int64_t left = index;
  taut_place *l = s.n >= LONG_TEXT ? taut_place_in(s) : NULL;
  if (l && index > l->index / 2) { i = l->at; left = index - l->index; }
  for (; left < 0; left++) do --i; while (i && taut_inside(s, i));
  for (; left > 0 && i < s.n; left--) do ++i; while (i < s.n && taut_inside(s, i));
  if (l) { l->at = i; l->index = index - left; }
  return i;
}
/* The number of characters before a byte offset where a character starts. */
static int64_t taut_index_at(taut_str s, size_t i) {
  if (s.n < LONG_TEXT) return taut_points(s.p, i);
  taut_place *l = taut_place_in(s);
  l->index = i >= l->at ? l->index + taut_points(s.p + l->at, i - l->at)
    : i > l->at / 2 ? l->index - taut_points(s.p + i, l->at - i) : taut_points(s.p, i);
  l->at = i;
  return l->index;
}
static int64_t taut_count(taut_str s) {
  if (s.n < LONG_TEXT) return taut_points(s.p, s.n);
  taut_place *l = taut_place_in(s);
  if (l->points_n != s.n) { l->points = taut_points(s.p, s.n); l->points_n = s.n; }
  return l->points;
}
V taut_str_len(V a) {
  taut_str s = taut_str_of(a);
  return WORD(s.ascii ? (int64_t)s.n : taut_count(s));
}
int taut_str_eq(V a, V b) {
  taut_str x = taut_str_of(a), y = taut_str_of(b);
  return x.n == y.n && !memcmp(x.p, y.p, x.n);
}
int taut_str_contains(V a, V b) { return taut_find_in(taut_str_of(a), taut_str_of(b)) != NULL; }
int taut_str_starts_with(V a, V b) {
  taut_str x = taut_str_of(a), y = taut_str_of(b);
  return y.n <= x.n && !memcmp(x.p, y.p, y.n);
}
V taut_str_index_of(V a, V b) {
  taut_str s = taut_str_of(a);
  const char *hit = taut_find_in(s, taut_str_of(b));
  return WORD(!hit ? -1 : s.ascii ? hit - s.p : taut_index_at(s, (size_t)(hit - s.p)));
}
static size_t taut_offset(taut_str s, V index) {
  if (!IS_WORD(index)) return PTR(taut_head, index)->tag ? 0 : s.n;
  int64_t left = (int64_t)index >> 1;
  if (left <= 0) return 0;
  if (s.ascii) return (uint64_t)left < s.n ? (size_t)left : s.n;
  return taut_seek(s, left);
}
V taut_str_slice(V a, V from, V to) {
  taut_str s = taut_str_of(a);
  size_t lo = taut_offset(s, from), hi = taut_offset(s, to);
  return taut_part(a, s, s.p + lo, hi > lo ? hi - lo : 0);
}
V taut_str_code_at(V a, V index) {
  taut_str s = taut_str_of(a);
  if (IS_WORD(index) ? (int64_t)index < 0 : PTR(taut_head, index)->tag) return WORD(-1);
  size_t i = taut_offset(s, index);
  if (i >= s.n) return WORD(-1);
  const unsigned char *p = (const unsigned char *)s.p + i;
  if (*p < 0x80) return WORD(*p);
  int more = *p < 0xe0 ? 1 : *p < 0xf0 ? 2 : 3;
  int64_t c = *p & (0x3f >> more);
  while (more--) c = c << 6 | (*++p & 0x3f);
  return WORD(c);
}
/* Anything but a Unicode scalar value gives an empty text. */
V taut_str_from_code(V code) {
  int64_t c = IS_WORD(code) ? (int64_t)code >> 1 : -1;
  if (c < 0 || c > 0x10ffff || (c >= 0xd800 && c <= 0xdfff)) return taut_text_copy("", 0, 1);
  int n = c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4;
  char bytes[4];
  for (int i = n - 1; i > 0; --i, c >>= 6) bytes[i] = (char)(0x80 | (c & 0x3f));
  bytes[0] = (char)(n == 1 ? c : (0xf00 >> n & 0xff) | c);
  return taut_text_copy(bytes, (size_t)n, n == 1);
}
V taut_str_trim(V a) {
  taut_str s = taut_str_of(a);
  const char *p = s.p, *q = p + s.n;
  while (p < q && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) ++p;
  while (p < q && (q[-1] == ' ' || q[-1] == '\t' || q[-1] == '\r' || q[-1] == '\n')) --q;
  return taut_part(a, s, p, (size_t)(q - p));
}
V taut_str_replace(V a, V b, V c) {
  taut_str text = taut_str_of(a), old = taut_str_of(b), with = taut_str_of(c);
  if (!old.n) return taut_clone(a);
  const char *end = text.p + text.n, *p = text.p, *hit;
  size_t count = 0;
  for (; (hit = taut_find(p, (size_t)(end - p), old.p, old.n)); p = hit + old.n) ++count;
  if (!count) return taut_clone(a);
  taut_text *t = taut_text_new(text.n - count * old.n + count * with.n, 0);
  char *out = t->bytes;
  for (p = text.p; (hit = taut_find(p, (size_t)(end - p), old.p, old.n)); p = hit + old.n) {
    memcpy(out, p, (size_t)(hit - p));
    out += hit - p;
    memcpy(out, with.p, with.n);
    out += with.n;
  }
  memcpy(out, p, (size_t)(end - p));
  t->head.tag |= (uint16_t)(taut_ascii(t->bytes, t->len));
  return VAL(t);
}
V taut_str_from_z(V v) {
  if (IS_WORD(v)) {
    char small[24], *p = small + sizeof small;
    int64_t x = (int64_t)v >> 1;
    uint64_t m = x < 0 ? -(uint64_t)x : (uint64_t)x;
    do *--p = (char)('0' + m % 10); while (m /= 10);
    if (x < 0) *--p = '-';
    return taut_text_copy(p, (size_t)(small + sizeof small - p), 1);
  }
  taut_num a;
  taut_num_of(&a, v);
  /* Divides by 10^19 again and again, two limbs at a time. The divisor has its highest bit
   * set, so that a multiplication by its reciprocal replaces the division. */
  const uint64_t ten19 = 10000000000000000000u, inverse = 15581492618384294730u;
  size_t n = (a.n + 1) / 2, cap = a.n * 10 + 40, at = cap;
  uint64_t *d = malloc(8 * n);
  char *out = malloc(cap);
  if (!d || !out) abort();
  for (size_t i = 0; i < n; i++) d[i] = taut_pair(a.d, a.n, 2 * i);
  while (n) {
    uint64_t rem = 0;
    for (size_t i = n; i-- > 0;) {
      unsigned __int128 q = (unsigned __int128)inverse * rem + ((unsigned __int128)rem << 64 | d[i]);
      uint64_t guess = (uint64_t)(q >> 64) + 1, r = d[i] - guess * ten19;
      if (r > (uint64_t)q) { --guess; r += ten19; }
      if (r >= ten19) { ++guess; r -= ten19; }
      d[i] = guess;
      rem = r;
    }
    while (n && !d[n - 1]) --n;
    for (int k = 0; k < 19 && (n || rem); k++, rem /= 10) out[--at] = (char)('0' + rem % 10);
  }
  if (a.neg) out[--at] = '-';
  V r = taut_text_copy(out + at, cap - at, 1);
  free(d);
  free(out);
  return r;
}
/* Spaces around the number, a sign and at least one digit. */
static int taut_parse(taut_str s, V *result) {
  const unsigned char *p = (const unsigned char *)s.p, *q = p + s.n;
  while (p < q && *p <= 32) ++p;
  while (p < q && q[-1] <= 32) --q;
  int neg = p < q && *p == '-';
  if (neg || (p < q && *p == '+')) ++p;
  if (p == q) return 0;
  for (const unsigned char *c = p; c < q; c++) if (*c < '0' || *c > '9') return 0;
  if (!result) return 1;
  size_t digits = (size_t)(q - p), used = 0;
  if (digits <= 18) {
    int64_t x = 0;
    while (p < q) x = x * 10 + (*p++ - '0');
    *result = WORD(neg ? -x : x);
    return 1;
  }
  taut_big *b = taut_big_new(digits / 9 + 2);
  while (p < q) {
    size_t step = (size_t)(q - p) % 9 ? (size_t)(q - p) % 9 : 9;
    uint64_t scale = 1, chunk = 0;
    for (size_t i = 0; i < step; i++) { scale *= 10; chunk = chunk * 10 + (*p++ - '0'); }
    for (size_t i = 0; i < used; i++) {
      chunk += b->limbs[i] * scale;
      b->limbs[i] = (uint32_t)chunk;
      chunk >>= 32;
    }
    if (chunk) b->limbs[used++] = (uint32_t)chunk;
  }
  b->head.n = (uint32_t)used;
  *result = taut_big_done(b, neg);
  return 1;
}
int taut_str_is_z(V a) { return taut_parse(taut_str_of(a), NULL); }
V taut_str_to_z(V a) { V r; return taut_parse(taut_str_of(a), &r) ? r : WORD(0); }
