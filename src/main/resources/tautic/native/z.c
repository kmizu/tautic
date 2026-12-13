/* Z values are immutable canonical decimal strings. Only individual digits and
 * carries use machine arithmetic, even when the final result fits in int64_t. */
static taut_val_t taut_z(const char *canonical) {
  taut_val_t value = taut_unit();
  value.kind = TAUT_K_INT;
  value.z = canonical;
  return value;
}

static const char *taut_z_digits(taut_val_t value) {
  return value.z[0] == '-' ? value.z + 1 : value.z;
}

/* Reserve space for the sign and terminator in addition to the digits. */
static char *taut_z_buffer(size_t digits, size_t extra_digits) {
  if (digits > SIZE_MAX - 2 || extra_digits > SIZE_MAX - 2 - digits) {
    taut_panic("Z result is too large");
  }
  return taut_alloc(digits + extra_digits + 2, sizeof(char));
}

static taut_val_t taut_z_finish(char *digits, int negative) {
  while (digits[0] == '0' && digits[1] != '\0') digits++;
  if (negative && digits[0] != '0') {
    memmove(digits + 1, digits, strlen(digits) + 1);
    digits[0] = '-';
  }
  return taut_z(digits);
}

static int taut_z_cmp_magnitude(const char *a, const char *b) {
  size_t na = strlen(a), nb = strlen(b);
  if (na != nb) return na < nb ? -1 : 1;
  return strcmp(a, b);
}

static int taut_z_compare(taut_val_t a, taut_val_t b) {
  int negative_a = a.z[0] == '-', negative_b = b.z[0] == '-';
  if (negative_a != negative_b) return negative_a ? -1 : 1;
  if (negative_a) return taut_z_cmp_magnitude(b.z + 1, a.z + 1);
  return taut_z_cmp_magnitude(a.z, b.z);
}

static taut_val_t taut_z_eq(taut_val_t a, taut_val_t b) {
  return taut_bool(strcmp(a.z, b.z) == 0);
}

static taut_val_t taut_z_lt(taut_val_t a, taut_val_t b) {
  return taut_bool(taut_z_compare(a, b) < 0);
}

static taut_val_t taut_z_le(taut_val_t a, taut_val_t b) {
  return taut_bool(taut_z_compare(a, b) <= 0);
}

static taut_val_t taut_z_neg(taut_val_t value) {
  if (value.z[0] == '0') return value;
  if (value.z[0] == '-') return taut_z(value.z + 1);
  size_t n = strlen(value.z);
  char *result = taut_z_buffer(n, 0);
  result[0] = '-';
  memcpy(result + 1, value.z, n + 1);
  return taut_z(result);
}

/* In-place subtraction for a >= b. The next division step needs a canonical
 * magnitude to compare by length, including a single digit for zero. */
static void taut_z_sub_magnitude(char *a, const char *b) {
  size_t i = strlen(a), j = strlen(b);
  int borrow = 0;
  while (j || borrow) {
    int digit = a[--i] - '0' - borrow;
    if (j) digit -= b[--j] - '0';
    borrow = digit < 0;
    a[i] = (char)('0' + digit + 10 * borrow);
  }
  size_t skip = 0;
  while (a[skip] == '0' && a[skip + 1] != '\0') skip++;
  if (skip) memmove(a, a + skip, strlen(a + skip) + 1);
}

static taut_val_t taut_z_sum(taut_val_t a, taut_val_t b, int subtract) {
  int negative_a = a.z[0] == '-';
  int negative_b = (b.z[0] == '-') != subtract;
  const char *left = taut_z_digits(a), *right = taut_z_digits(b);
  if (negative_a != negative_b) {
    int order = taut_z_cmp_magnitude(left, right);
    if (order == 0) return taut_z("0");
    const char *larger = order > 0 ? left : right;
    const char *smaller = order > 0 ? right : left;
    size_t length = strlen(larger);
    char *result = taut_z_buffer(length, 0);
    memcpy(result, larger, length + 1);
    taut_z_sub_magnitude(result, smaller);
    return taut_z_finish(result, order > 0 ? negative_a : negative_b);
  }

  size_t i = strlen(left), j = strlen(right);
  size_t width = i > j ? i : j;
  char *result = taut_z_buffer(width, 1);
  int carry = 0;
  for (size_t k = width; k > 0; --k) {
    int sum = carry;
    if (i) sum += left[--i] - '0';
    if (j) sum += right[--j] - '0';
    result[k] = (char)('0' + sum % 10);
    carry = sum / 10;
  }
  result[0] = (char)('0' + carry);
  return taut_z_finish(result, negative_a);
}

static taut_val_t taut_z_add(taut_val_t a, taut_val_t b) {
  return taut_z_sum(a, b, 0);
}

static taut_val_t taut_z_sub(taut_val_t a, taut_val_t b) {
  return taut_z_sum(a, b, 1);
}

static taut_val_t taut_z_mul(taut_val_t a, taut_val_t b) {
  if (a.z[0] == '0' || b.z[0] == '0') return taut_z("0");
  const char *left = taut_z_digits(a), *right = taut_z_digits(b);
  size_t na = strlen(left), nb = strlen(right);
  char *product = taut_z_buffer(na, nb);
  memset(product, '0', na + nb);
  for (size_t i = na; i > 0; --i) {
    int carry = 0;
    for (size_t j = nb; j > 0; --j) {
      size_t k = i + j - 1;
      int digit = (left[i - 1] - '0') * (right[j - 1] - '0') + (product[k] - '0') + carry;
      product[k] = (char)('0' + digit % 10);
      carry = digit / 10;
    }
    product[i - 1] = (char)('0' + carry);
  }
  return taut_z_finish(product, (a.z[0] == '-') != (b.z[0] == '-'));
}

enum taut_z_division { TAUT_DIV, TAUT_REM, TAUT_MOD };

static taut_val_t taut_z_division(taut_val_t a, taut_val_t b, enum taut_z_division operation) {
  if (b.z[0] == '0' || a.z[0] == '0') return taut_z("0");
  const char *dividend = taut_z_digits(a), *divisor = taut_z_digits(b);
  size_t na = strlen(dividend), nb = strlen(divisor);
  char *quotient = operation == TAUT_DIV ? taut_z_buffer(na, 0) : NULL;
  char *remainder = taut_z_buffer(nb, 1);
  remainder[0] = '0';
  for (size_t i = 0; i < na; ++i) {
    /* The previous remainder was smaller than the divisor, so appending
     * one digit requires at most nine subtractions. */
    size_t end = remainder[0] == '0' ? 0 : strlen(remainder);
    remainder[end] = dividend[i];
    remainder[end + 1] = '\0';
    int digit = 0;
    while (taut_z_cmp_magnitude(remainder, divisor) >= 0) {
      taut_z_sub_magnitude(remainder, divisor);
      digit++;
    }
    if (quotient) quotient[i] = (char)('0' + digit);
  }

  if (quotient) {
    free(remainder);
    return taut_z_finish(quotient, (a.z[0] == '-') != (b.z[0] == '-'));
  }
  if (operation == TAUT_MOD && a.z[0] == '-' && remainder[0] != '0') {
    char *positive = taut_z_buffer(nb, 0);
    memcpy(positive, divisor, nb + 1);
    taut_z_sub_magnitude(positive, remainder);
    free(remainder);
    return taut_z(positive);
  }
  return taut_z_finish(remainder, a.z[0] == '-');
}

static taut_val_t taut_z_div(taut_val_t a, taut_val_t b) {
  return taut_z_division(a, b, TAUT_DIV);
}

static taut_val_t taut_z_rem(taut_val_t a, taut_val_t b) {
  return taut_z_division(a, b, TAUT_REM);
}

static taut_val_t taut_z_mod(taut_val_t a, taut_val_t b) {
  return taut_z_division(a, b, TAUT_MOD);
}
