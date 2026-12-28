/* Floating point numbers. Each function does what the definition with the same name in
 * stdlib/Float.taut does. The simple operations are instructions in the generated code.
 *
 * Most numbers need no block. The two highest bits of the exponent differ from 2^-511 to
 * 2^512, so one of them says it all, and its place marks the value as a word. The rest of the
 * bits is rotated to put this mark in the lowest place. */
static double taut_double(V v) {
  if (!IS_WORD(v)) return PTR(taut_float, v)->value;
  uint64_t w = v ^ (v >> 1 & 1);
  w = w >> 3 | w << 61;
  double d;
  memcpy(&d, &w, 8);
  return d;
}
static taut_float taut_zero = { { K_FLOAT, F_STATIC, 0, 0 }, 0.0 };
/* A number outside this range. */
V taut_float_block(double d) {
  if (d == 0 && !signbit(d)) return VAL(&taut_zero);
  taut_float *f = taut_alloc(sizeof *f);
  f->head = taut_header(K_FLOAT, sizeof *f, 0, 0);
  f->value = d;
  return VAL(f);
}
static V taut_of_double(double d) {
  uint64_t w;
  memcpy(&w, &d, 8);
  w = w << 3 | w >> 61;
  return (w + 1) & 2 ? w | 1 : taut_float_block(d);
}

/* The simple operations, for functions that are passed as values. */
V taut_float_add(V a, V b) { return taut_of_double(taut_double(a) + taut_double(b)); }
V taut_float_sub(V a, V b) { return taut_of_double(taut_double(a) - taut_double(b)); }
V taut_float_mul(V a, V b) { return taut_of_double(taut_double(a) * taut_double(b)); }
V taut_float_div(V a, V b) { return taut_of_double(taut_double(a) / taut_double(b)); }
V taut_float_equals(V a, V b) { return taut_bool(taut_double(a) == taut_double(b)); }
V taut_float_less(V a, V b) { return taut_bool(taut_double(a) < taut_double(b)); }
V taut_float_at_most(V a, V b) { return taut_bool(taut_double(a) <= taut_double(b)); }
V taut_float_is_nan(V a) { double d = taut_double(a); return taut_bool(d != d); }
V taut_float_negate(V a) { return taut_of_double(-taut_double(a)); }
V taut_float_abs(V a) { double d = taut_double(a); return taut_of_double(signbit(d) ? -d : d); }

V taut_float_bits(V x) {
  double d = taut_double(x);
  uint64_t bits = (uint64_t)0x7FF8 << 48;
  if (d == d) memcpy(&bits, &d, 8);
  return taut_unsigned(bits);
}
V taut_float_from_bits(V bits) {
  uint64_t m = taut_low64(bits);
  double d;
  memcpy(&d, &m, 8);
  return taut_of_double(d);
}

double taut_float_of_large(V v) {
  if (IS_WORD(v)) return (double)((int64_t)v >> 1);
  taut_big *b = PTR(taut_big, v);
  size_t n = b->head.n;
  if (n > 40) return b->head.tag ? -HUGE_VAL : HUGE_VAL;
  /* The first 64 digits in base 2. The last one also says whether something follows. */
  uint64_t m = (uint64_t)b->limbs[n - 1] << 32 | b->limbs[n - 2];
  int shift = __builtin_clzll(m), rest = 0;
  size_t i = n - 2;
  if (shift && i) {
    uint32_t low = b->limbs[--i];
    m = m << shift | low >> (32 - shift);
    rest = (low & (((uint32_t)1 << (32 - shift)) - 1)) != 0;
  } else m <<= shift;
  while (i) rest |= b->limbs[--i] != 0;
  double d = ldexp((double)(m | (uint64_t)rest), (int)(32 * (n - 2)) - shift);
  return b->head.tag ? -d : d;
}
V taut_float_of(V n) { return taut_of_double(taut_float_of_large(n)); }

V taut_float_decimal(V digits, V power) {
  static const double tens[] = { 1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14,
    1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22 };
  int64_t n = (int64_t)digits >> 1, p = (int64_t)power >> 1;
  /* Both numbers are exact, so that the result is rounded once. */
  if (IS_WORD(digits) && IS_WORD(power) && n >= -((int64_t)1 << 53) && n <= (int64_t)1 << 53 && p >= -22 && p <= 22)
    return taut_of_double(p < 0 ? (double)n / tens[-p] : (double)n * tens[p]);
  if (!IS_WORD(power)) p = PTR(taut_big, power)->head.tag ? -((int64_t)1 << 62) : (int64_t)1 << 62;
  V text = taut_str_from_z(digits);
  taut_str s = taut_str_of(text);
  double d;
  /* The limits keep the exponent in the range of every C library. */
  if (digits == WORD(0)) d = 0;
  else if (p > 400 || p < -400 - 4 * (int64_t)s.n) d = s.p[0] == '-' ? (p > 0 ? -HUGE_VAL : -0.0) : p > 0 ? HUGE_VAL : 0.0;
  else {
    char *buffer = taut_system(s.n + 32);
    memcpy(buffer, s.p, s.n);
    snprintf(buffer + s.n, 32, "e%lld", (long long)p);
    d = strtod(buffer, NULL);
    free(buffer);
  }
  taut_drop(text);
  return taut_of_double(d);
}

/* A number without a fraction. */
static V taut_integer_of(double d) {
  if (d >= -0x1p62 && d < 0x1p62) return WORD((int64_t)d);
  int e;
  uint64_t m = (uint64_t)(frexp(d < 0 ? -d : d, &e) * 0x1p53);
  e -= 53;
  taut_big *b = taut_big_new((size_t)e / 32 + 3);
  memset(b->limbs, 0, 4 * (size_t)b->head.n);
  uint32_t *at = b->limbs + e / 32;
  uint64_t low = (m & UINT32_MAX) << e % 32, high = (m >> 32) << e % 32;
  at[0] = (uint32_t)low;
  high += low >> 32;
  at[1] = (uint32_t)high;
  at[2] = (uint32_t)(high >> 32);
  return taut_big_done(b, d < 0);
}
static V taut_whole(double d, int down) {
  if (d - d != 0) return WORD(taut_tag_none);
  if (d > -0x1p62 && d < 0x1p62) {
    int64_t n = (int64_t)d;
    if (down && (double)n > d) n--;
    return taut_make(taut_tag_some, 1, (V[]){ WORD(n) });
  }
  return taut_make(taut_tag_some, 1, (V[]){ taut_integer_of(d) });
}
V taut_float_truncate(V x) { return taut_whole(taut_double(x), 0); }
V taut_float_floor(V x) { return taut_whole(taut_double(x), 1); }

static V taut_float_name(double d) {
  const char *s = d != d ? "NaN" : d > 0 ? "Infinity" : "-Infinity";
  return taut_text_copy(s, strlen(s), 1);
}
V taut_float_text(V x) {
  double d = taut_double(x), a = d < 0 ? -d : d;
  if (d - d != 0) return taut_float_name(d);
  char s[40], out[48], digits[20], *o = out;
  if (signbit(d)) *o++ = '-';
  if (a == 0) { memcpy(o, "0.0", 3); return taut_text_copy(out, (size_t)(o + 3 - out), 1); }
  /* If any 15 digits read back as this number, then these do, and a shorter number is the same
   * without its zeros. The digits of the smallest numbers do not have this property. */
  int n = a < 0x1p-1021 ? 0 : 14;
  for (; n <= 16; n++) {
    snprintf(s, sizeof s, "%.*e", n, a);
    if (n == 16 || strtod(s, NULL) == a) break;
  }
  int size = 0;
  char *e = s;
  for (; *e != 'e'; e++) if (*e >= '0' && *e <= '9') digits[size++] = *e;
  while (size > 1 && digits[size - 1] == '0') size--;
  int point = atoi(e + 1) + 1;
  if (point > 21 || point < -5) {
    *o++ = digits[0];
    if (size > 1) { *o++ = '.'; memcpy(o, digits + 1, (size_t)size - 1); o += size - 1; }
    o += snprintf(o, 8, "e%d", point - 1);
  } else if (point <= 0) {
    *o++ = '0'; *o++ = '.';
    for (int i = point; i < 0; i++) *o++ = '0';
    memcpy(o, digits, (size_t)size); o += size;
  } else {
    for (int i = 0; i < point; i++) *o++ = i < size ? digits[i] : '0';
    *o++ = '.';
    if (size <= point) *o++ = '0';
    else { memcpy(o, digits + point, (size_t)(size - point)); o += size - point; }
  }
  return taut_text_copy(out, (size_t)(o - out), 1);
}
V taut_float_fixed(V x, V places) {
  double d = taut_double(x);
  if (d - d != 0) return taut_float_name(d);
  int64_t n = (int64_t)places < 0 && IS_WORD(places) ? 0 : (int64_t)places >> 1;
  if (!IS_WORD(places)) n = PTR(taut_big, places)->head.tag ? 0 : INT64_MAX;
  if (n > 1 << 30) taut_panic("Too many digits");
  /* Windows does not round a number halfway between two others to the even one. It has exactly
   * one binary digit more than the places asked for, so its last decimal digit is a 5. */
  double odd = n < 1074 ? ldexp(d, (int)n + 1) : 0;
  int tie = odd > -0x1p53 && odd < 0x1p53 && (double)(int64_t)odd == odd && ((int64_t)odd & 1);
  int digits = (int)n + tie;
  int size = snprintf(NULL, 0, "%.*f", digits, d);
  if (size < 0) taut_panic("Too many digits");
  /* One place in front, for a carry. */
  char *s = taut_system((size_t)size + 2), *from = s + 1;
  snprintf(from, (size_t)size + 1, "%.*f", digits, d);
  if (tie) {
    /* Without the 5, and without the point if nothing follows it. */
    size -= n ? 1 : 2;
    char *at = from + size - 1, *first = from + (*from == '-');
    if ((*at - '0') & 1) {
      for (; at >= first && (*at == '9' || *at == '.'); at--) if (*at == '9') *at = '0';
      if (at >= first) ++*at;
      else {
        if (first > from) { s[0] = '-'; s[1] = '1'; } else s[0] = '1';
        from = s;
        size++;
      }
    }
  }
  V r = taut_text_copy(from, (size_t)size, 1);
  free(s);
  return r;
}
