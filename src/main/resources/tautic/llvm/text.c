/* Strings are UTF-8 with a length, so they can contain NUL. An unpaired surrogate is stored
 * as three bytes and joined when its other half is appended. Indices count code points. */
#define TEXT(v) PTR(taut_text, v)
static taut_text *taut_text_new(size_t len) {
  taut_text *t = taut_alloc(sizeof(*t) + len);
  t->head = (taut_head){ K_TEXT, 0, 0, 0 };
  t->len = len;
  return t;
}
static V taut_text_of(const char *p, size_t len) {
  taut_text *t = taut_text_new(len);
  memcpy(t->bytes, p, len);
  return VAL(t);
}
static int taut_half(const char *p, int high) {
  const unsigned char *b = (const unsigned char *)p;
  return b[0] == 0xed && (b[1] & 0xf0) == (high ? 0xa0 : 0xb0);
}
V taut_str_concat(V a, V b) {
  taut_text *x = TEXT(a), *y = TEXT(b);
  size_t n = x->len, m = y->len;
  if (n >= 3 && m >= 3 && taut_half(x->bytes + n - 3, 1) && taut_half(y->bytes, 0)) {
    const unsigned char *h = (const unsigned char *)x->bytes + n - 3, *l = (const unsigned char *)y->bytes;
    uint32_t cp = 0x10000 + ((uint32_t)((h[1] & 15) << 6 | (h[2] & 63)) << 10) + ((l[1] & 15) << 6 | (l[2] & 63));
    taut_text *t = taut_text_new(n + m - 2);
    memcpy(t->bytes, x->bytes, n - 3);
    char *p = t->bytes + n - 3;
    p[0] = (char)(0xf0 | cp >> 18);
    p[1] = (char)(0x80 | (cp >> 12 & 63));
    p[2] = (char)(0x80 | (cp >> 6 & 63));
    p[3] = (char)(0x80 | (cp & 63));
    memcpy(p + 4, y->bytes + 3, m - 3);
    return VAL(t);
  }
  taut_text *t = taut_text_new(n + m);
  memcpy(t->bytes, x->bytes, n);
  memcpy(t->bytes + n, y->bytes, m);
  return VAL(t);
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
V taut_str_len(V a) { return WORD(taut_points(TEXT(a)->bytes, TEXT(a)->len)); }
int taut_str_eq(V a, V b) { return TEXT(a)->len == TEXT(b)->len && !memcmp(TEXT(a)->bytes, TEXT(b)->bytes, TEXT(a)->len); }
int taut_str_contains(V a, V b) { return taut_find(TEXT(a)->bytes, TEXT(a)->len, TEXT(b)->bytes, TEXT(b)->len) != NULL; }
int taut_str_starts_with(V a, V b) { return TEXT(b)->len <= TEXT(a)->len && !memcmp(TEXT(a)->bytes, TEXT(b)->bytes, TEXT(b)->len); }
V taut_str_index_of(V a, V b) {
  const char *hit = taut_find(TEXT(a)->bytes, TEXT(a)->len, TEXT(b)->bytes, TEXT(b)->len);
  return WORD(hit ? taut_points(TEXT(a)->bytes, (size_t)(hit - TEXT(a)->bytes)) : -1);
}
static size_t taut_offset(taut_text *t, V index) {
  if (!IS_WORD(index)) return PTR(taut_head, index)->tag ? 0 : t->len;
  int64_t left = (int64_t)index >> 1;
  size_t i = 0;
  for (; left > 0 && i < t->len; left--) do ++i; while (i < t->len && ((unsigned char)t->bytes[i] & 0xc0) == 0x80);
  return i;
}
V taut_str_slice(V a, V from, V to) {
  size_t lo = taut_offset(TEXT(a), from), hi = taut_offset(TEXT(a), to);
  return taut_text_of(TEXT(a)->bytes + lo, hi > lo ? hi - lo : 0);
}
V taut_str_trim(V a) {
  const char *p = TEXT(a)->bytes, *q = p + TEXT(a)->len;
  while (p < q && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) ++p;
  while (p < q && (q[-1] == ' ' || q[-1] == '\t' || q[-1] == '\r' || q[-1] == '\n')) --q;
  return taut_text_of(p, (size_t)(q - p));
}
V taut_str_replace(V a, V b, V c) {
  taut_text *text = TEXT(a), *old = TEXT(b), *with = TEXT(c);
  if (!old->len) return taut_clone(a);
  const char *end = text->bytes + text->len, *p = text->bytes, *hit;
  size_t count = 0;
  for (; (hit = taut_find(p, (size_t)(end - p), old->bytes, old->len)); p = hit + old->len) ++count;
  taut_text *t = taut_text_new(text->len - count * old->len + count * with->len);
  char *out = t->bytes;
  for (p = text->bytes; (hit = taut_find(p, (size_t)(end - p), old->bytes, old->len)); p = hit + old->len) {
    memcpy(out, p, (size_t)(hit - p));
    out += hit - p;
    memcpy(out, with->bytes, with->len);
    out += with->len;
  }
  memcpy(out, p, (size_t)(end - p));
  return VAL(t);
}
V taut_str_from_z(V v) {
  char small[24];
  if (IS_WORD(v)) return taut_text_of(small, (size_t)snprintf(small, sizeof small, "%lld", (long long)((int64_t)v >> 1)));
  taut_num a;
  taut_num_of(&a, v);
  size_t n = a.n, cap = n * 10 + 12, at = cap;
  uint32_t *d = malloc(4 * n);
  char *out = malloc(cap);
  if (!d || !out) abort();
  memcpy(d, a.d, 4 * n);
  while (n) {
    uint64_t rem = 0;
    for (size_t i = n; i-- > 0;) {
      rem = rem << 32 | d[i];
      d[i] = (uint32_t)(rem / 1000000000);
      rem %= 1000000000;
    }
    while (n && !d[n - 1]) --n;
    for (int k = 0; k < 9 && (n || rem); k++, rem /= 10) out[--at] = (char)('0' + rem % 10);
  }
  if (a.neg) out[--at] = '-';
  V r = taut_text_of(out + at, cap - at);
  free(d);
  free(out);
  return r;
}
/* Spaces around the number, a sign and at least one digit. */
static int taut_parse(taut_text *t, V *result) {
  const unsigned char *p = (const unsigned char *)t->bytes, *q = p + t->len;
  while (p < q && *p <= 32) ++p;
  while (p < q && q[-1] <= 32) --q;
  int neg = p < q && *p == '-';
  if (neg || (p < q && *p == '+')) ++p;
  if (p == q) return 0;
  for (const unsigned char *c = p; c < q; c++) if (*c < '0' || *c > '9') return 0;
  if (!result) return 1;
  size_t digits = (size_t)(q - p), used = 0;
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
int taut_str_is_z(V a) { return taut_parse(TEXT(a), NULL); }
V taut_str_to_z(V a) { V r; return taut_parse(TEXT(a), &r) ? r : WORD(0); }
