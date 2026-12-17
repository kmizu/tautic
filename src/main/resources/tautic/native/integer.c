/* Canonical signed decimal for large values. Small Zs stay inline.
 * Temporary digits are unsigned, least significant first. */
static taut_val_t taut_decimal(const char *p, size_t n, int neg) {
  while (n && *p == '0') { ++p; --n; }
  if (!n) return taut_int(0);
  if (n < 19 || (n == 19 && memcmp(p, neg ? "9223372036854775808" : "9223372036854775807", n) <= 0)) {
    int64_t x = 0;
    /* Accumulate negatively so INT64_MIN fits. */
    for (size_t i = 0; i < n; ++i) x = x * 10 - (p[i] - '0');
    return taut_int(neg ? x : -x);
  }
  taut_val_t v = taut_int(0);
  char *s = taut_alloc(n + neg + 1);
  if (neg) *s = '-';
  memcpy(s + neg, p, n);
  v.s = s;
  v.owned = 1;
  return v;
}
static int taut_parse_decimal(const char *p, taut_val_t *out) {
  while (*p && (unsigned char)*p <= 32) ++p;
  int neg = *p == '-';
  if (neg || *p == '+') ++p;
  const char *digits = p;
  while (*p >= '0' && *p <= '9') ++p;
  size_t n = (size_t)(p - digits);
  while (*p && (unsigned char)*p <= 32) ++p;
  if (*p || !n) return 0;
  if (out) *out = taut_decimal(digits, n, neg);
  return 1;
}
static taut_val_t taut_str_to_z(taut_val_t a) {
  taut_val_t r;
  return taut_parse_decimal(a.s, &r) ? r : taut_int(0);
}
static taut_val_t taut_str_is_z(taut_val_t a) { return taut_bool(taut_parse_decimal(a.s, NULL)); }
static taut_val_t taut_str_from_z(taut_val_t a) {
  if (a.s) { a.kind = TAUT_K_STR; return a; }
  char *s = taut_alloc(32);
  snprintf(s, 32, "%lld", (long long)a.i);
  return taut_owned(s);
}
static int taut_z_negative(taut_val_t a) { return a.s ? a.s[0] == '-' : a.i < 0; }
static const char *taut_magnitude(taut_val_t a, char buf[32]) {
  if (a.s) return a.s + taut_z_negative(a);
  snprintf(buf, 32, "%lld", (long long)a.i);
  return buf + (a.i < 0);
}
static int taut_z_cmp(taut_val_t a, taut_val_t b) {
  if (!a.s && !b.s) return (a.i > b.i) - (a.i < b.i);
  int neg = taut_z_negative(a);
  if (neg != taut_z_negative(b)) return neg ? -1 : 1;
  char ab[32], bb[32];
  const char *x = taut_magnitude(a, ab), *y = taut_magnitude(b, bb);
  size_t n = strlen(x), m = strlen(y);
  int c = n == m ? strcmp(x,y) : (n > m ? 1 : -1);
  return neg ? -c : c;
}
typedef unsigned char taut_digit;
static int taut_digit_cmp(const taut_digit *x, const taut_digit *y, size_t n) {
  while (n) { --n; if (x[n] != y[n]) return x[n] > y[n] ? 1 : -1; }
  return 0;
}
static void taut_digit_sub(taut_digit *z, const taut_digit *x, const taut_digit *y, size_t n) {
  int borrow = 0;
  for (size_t i = 0; i < n; ++i) {
    int d = x[i] - y[i] - borrow;
    borrow = d < 0;
    z[i] = (taut_digit)(d + borrow * 10);
  }
}
static taut_val_t taut_z_wide(taut_val_t a, taut_val_t b, char op) {
  char ab[32], bb[32];
  const char *lhs = taut_magnitude(a, ab), *rhs = taut_magnitude(b, bb);
  size_t n = strlen(lhs), m = strlen(rhs);
  if (n > SIZE_MAX / 4 - m - 2) return taut_panic("integer too large for address space");
  size_t cap = n + m + 2;
  taut_digit *x = taut_alloc(4 * cap), *y = x + cap, *z = y + cap, *r = z + cap;
  for (size_t i = 0; i < n; ++i) x[i] = lhs[n-i-1] - '0';
  for (size_t i = 0; i < m; ++i) y[i] = rhs[m-i-1] - '0';
  int neg = taut_z_negative(a), other = taut_z_negative(b);
  if (op == '+' || op == '-') {
    if (neg == (other ^ (op == '-'))) {
      int carry = 0;
      for (size_t i = 0; i < cap; ++i) {
        int sum = x[i] + y[i] + carry;
        z[i] = sum % 10;
        carry = sum / 10;
      }
    } else if (taut_digit_cmp(x, y, cap) >= 0) taut_digit_sub(z, x, y, cap);
    else { taut_digit_sub(z, y, x, cap); neg = !neg; }
  } else if (op == '*') {
    neg ^= other;
    for (size_t i = 0; i < n; ++i) {
      int carry = 0;
      for (size_t j = 0; j < m; ++j) {
        int product = z[i+j] + x[i] * y[j] + carry;
        z[i+j] = product % 10;
        carry = product / 10;
      }
      z[i+m] = carry;
    }
  } else {
    if (!b.s && !b.i) return taut_int(0);
    /* Long division. Each quotient digit requires at most nine subtractions. */
    for (size_t i = n; i-- > 0;) {
      memmove(r+1, r, m);
      r[0] = x[i];
      while (taut_digit_cmp(r, y, m+1) >= 0) {
        taut_digit_sub(r, r, y, m+1);
        ++z[i];
      }
    }
    if (op == '/') neg ^= other;
    else if (op == 'm' && neg) {
      size_t k = m;
      while (k && r[k-1] == 0) --k;
      if (!k) return taut_int(0);
      taut_digit_sub(z, y, r, cap);
      neg = 0;
    } else z = r;
  }
  size_t digits = cap;
  while (digits && !z[digits-1]) --digits;
  for (size_t i = 0; i < digits; ++i) x[i] = '0' + z[digits-1-i];
  return taut_decimal((const char *)x, digits, neg);
}
static taut_val_t taut_z_add(taut_val_t a, taut_val_t b) {
  if (a.s || b.s || (b.i > 0 && a.i > INT64_MAX-b.i) || (b.i < 0 && a.i < INT64_MIN-b.i))
    return taut_z_wide(a,b,'+');
  return taut_int(a.i + b.i);
}
static taut_val_t taut_z_sub(taut_val_t a, taut_val_t b) {
  if (a.s || b.s || (b.i > 0 && a.i < INT64_MIN+b.i) || (b.i < 0 && a.i > INT64_MAX+b.i))
    return taut_z_wide(a,b,'-');
  return taut_int(a.i - b.i);
}
static taut_val_t taut_z_mul(taut_val_t a, taut_val_t b) {
  if (a.s || b.s) return taut_z_wide(a,b,'*');
#if defined(__clang__) || defined(__GNUC__)
  int64_t product;
  if (__builtin_mul_overflow(a.i,b.i,&product)) return taut_z_wide(a,b,'*');
  return taut_int(product);
#else
  if (a.i > 0 && (b.i > INT64_MAX/a.i || b.i < INT64_MIN/a.i)) return taut_z_wide(a,b,'*');
  if (a.i < 0 && ((b.i > 0 && a.i < INT64_MIN/b.i) || (b.i < 0 && a.i < INT64_MAX/b.i))) return taut_z_wide(a,b,'*');
  return taut_int(a.i*b.i);
#endif
}
static taut_val_t taut_z_div(taut_val_t a, taut_val_t b) {
  if (a.s || b.s || (a.i == INT64_MIN && b.i == -1)) return taut_z_wide(a,b,'/');
  return taut_int(b.i == 0 ? 0 : a.i / b.i);
}
static taut_val_t taut_z_rem(taut_val_t a, taut_val_t b) {
  if (a.s || b.s) return taut_z_wide(a,b,'%');
  return taut_int(b.i == 0 || b.i == -1 ? 0 : a.i % b.i);
}
static taut_val_t taut_z_mod(taut_val_t a, taut_val_t b) {
  if (a.s || b.s) return taut_z_wide(a,b,'m');
  int64_t r = taut_z_rem(a,b).i;
  if (r >= 0) return taut_int(r);
  return taut_int(b.i < 0 ? r - b.i : r + b.i);
}
