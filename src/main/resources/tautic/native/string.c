/* Tautic indexes UTF-16 code units, including isolated surrogate halves.
 * Literal arrays have static storage and slices share their immutable backing. */
static taut_val_t taut_str(const uint16_t *units, size_t len) {
  taut_val_t result = taut_unit();
  result.kind = TAUT_K_STR;
  result.s = units;
  result.len = len;
  return result;
}

static uint16_t *taut_string_buffer(size_t length) {
  if (length > INT32_MAX) taut_panic("String exceeds the UTF-16 length limit");
  return taut_alloc(length, sizeof(uint16_t));
}

static taut_val_t taut_str_concat(taut_val_t a, taut_val_t b) {
  uint16_t *units = taut_string_buffer(a.len + b.len);
  memcpy(units, a.s, a.len * sizeof(*units));
  memcpy(units + a.len, b.s, b.len * sizeof(*units));
  return taut_str(units, a.len + b.len);
}

static int taut_matches(taut_val_t text, size_t offset, taut_val_t part) {
  return part.len <= text.len - offset &&
    memcmp(text.s + offset, part.s, part.len * sizeof(uint16_t)) == 0;
}

static size_t taut_find(taut_val_t text, taut_val_t part, size_t start) {
  if (part.len <= text.len) {
    for (size_t i = start; i <= text.len - part.len; ++i) {
      if (taut_matches(text, i, part)) return i;
    }
  }
  return SIZE_MAX;
}

static taut_val_t taut_str_eq(taut_val_t a, taut_val_t b) {
  return taut_bool(a.len == b.len && taut_matches(a, 0, b));
}

static taut_val_t taut_str_starts_with(taut_val_t text, taut_val_t prefix) {
  return taut_bool(taut_matches(text, 0, prefix));
}

static taut_val_t taut_str_contains(taut_val_t text, taut_val_t part) {
  return taut_bool(taut_find(text, part, 0) != SIZE_MAX);
}

static taut_val_t taut_size_z(size_t n) {
  size_t capacity = sizeof(size_t) * CHAR_BIT + 1;
  char *digits = taut_alloc(capacity, 1);
  snprintf(digits, capacity, "%zu", n);
  return taut_z(digits);
}

// Public indices count Unicode code points. Storage offsets count UTF-16 units.
static size_t taut_next_point(taut_val_t text, size_t i) {
  return i + 1 < text.len && text.s[i] >= 0xd800 && text.s[i] <= 0xdbff &&
    text.s[i + 1] >= 0xdc00 && text.s[i + 1] <= 0xdfff ? i + 2 : i + 1;
}

static size_t taut_points(taut_val_t text, size_t limit) {
  size_t count = 0;
  for (size_t i = 0; i < limit; i = taut_next_point(text, i)) ++count;
  return count;
}

static size_t taut_units(taut_val_t text, size_t points) {
  size_t i = 0;
  for (size_t n = 0; n < points && i < text.len; ++n) i = taut_next_point(text, i);
  return i;
}

static taut_val_t taut_str_len(taut_val_t text) {
  return taut_size_z(taut_points(text, text.len));
}

static taut_val_t taut_str_index_of(taut_val_t text, taut_val_t part) {
  size_t offset = taut_find(text, part, 0);
  return offset == SIZE_MAX ? taut_z("-1") : taut_size_z(taut_points(text, offset));
}

static size_t taut_clamp_index(taut_val_t index, size_t limit) {
  if (index.z[0] == '-') return 0;
  size_t value = 0;
  for (const char *p = index.z; *p; ++p) {
    size_t digit = (size_t)(*p - '0');
    if (digit > limit || value > (limit - digit) / 10) return limit;
    value = value * 10 + digit;
  }
  return value;
}

static taut_val_t taut_str_slice(taut_val_t text, taut_val_t start, taut_val_t end) {
  size_t lo = taut_units(text, taut_clamp_index(start, text.len));
  size_t hi = taut_units(text, taut_clamp_index(end, text.len));
  return taut_str(text.s + lo, hi > lo ? hi - lo : 0);
}

static taut_val_t taut_str_code_at(taut_val_t text, taut_val_t index) {
  size_t i = index.z[0] == '-' ? text.len : taut_units(text, taut_clamp_index(index, text.len));
  if (i >= text.len) return taut_z("-1");
  if (taut_next_point(text, i) == i + 1) return taut_size_z(text.s[i]);
  return taut_size_z(0x10000 + ((size_t)(text.s[i] - 0xd800) << 10) + (text.s[i + 1] - 0xdc00));
}

static taut_val_t taut_str_from_code(taut_val_t code) {
  size_t c = code.z[0] == '-' ? 0x110000 : taut_clamp_index(code, 0x110000);
  uint16_t *units = taut_string_buffer(2);
  if (c > 0x10ffff || (c >= 0xd800 && c <= 0xdfff)) return taut_str(units, 0);
  if (c <= 0xffff) {
    units[0] = (uint16_t)c;
    return taut_str(units, 1);
  }
  units[0] = (uint16_t)(0xd800 + ((c - 0x10000) >> 10));
  units[1] = (uint16_t)(0xdc00 + ((c - 0x10000) & 0x3ff));
  return taut_str(units, 2);
}

static int taut_is_trim_space(uint16_t ch) {
  return ch == ' ' || ch == '\n' || ch == '\r' || ch == '\t';
}

static taut_val_t taut_str_trim(taut_val_t text) {
  size_t lo = 0, hi = text.len;
  while (lo < hi && taut_is_trim_space(text.s[lo])) ++lo;
  while (lo < hi && taut_is_trim_space(text.s[hi - 1])) --hi;
  return taut_str(text.s + lo, hi - lo);
}

static taut_val_t taut_str_replace(taut_val_t text, taut_val_t old, taut_val_t replacement) {
  if (old.len == 0) return text;
  size_t count = 0;
  size_t pos = 0, hit;
  while ((hit = taut_find(text, old, pos)) != SIZE_MAX) {
    ++count;
    pos = hit + old.len;
  }
  if (!count) return text;
  size_t kept = text.len - count * old.len;
  if (replacement.len > (INT32_MAX - kept) / count) taut_panic("String replacement too large");
  size_t size = kept + count * replacement.len;
  uint16_t *out = taut_string_buffer(size);
  size_t written = 0;
  pos = 0;
  while ((hit = taut_find(text, old, pos)) != SIZE_MAX) {
    memcpy(out + written, text.s + pos, (hit - pos) * sizeof(*out));
    written += hit - pos;
    memcpy(out + written, replacement.s, replacement.len * sizeof(*out));
    written += replacement.len;
    pos = hit + old.len;
  }
  memcpy(out + written, text.s + pos, (text.len - pos) * sizeof(*out));
  return taut_str(out, size);
}

static taut_val_t taut_str_from_z(taut_val_t value) {
  size_t len = strlen(value.z);
  uint16_t *units = taut_string_buffer(len);
  for (size_t i = 0; i < len; ++i) units[i] = (uint16_t)value.z[i];
  return taut_str(units, len);
}

/* The reference integer parser trims all code units <= U+0020, then
 * accepts an optional sign followed by one or more decimal digits. */
static int taut_parse_z(taut_val_t text, taut_val_t *result) {
  size_t lo = 0, hi = text.len;
  while (lo < hi && text.s[lo] <= 32) ++lo;
  while (lo < hi && text.s[hi - 1] <= 32) --hi;
  int negative = lo < hi && text.s[lo] == '-';
  if (negative || (lo < hi && text.s[lo] == '+')) ++lo;
  if (lo == hi) return 0;
  char *digits = result ? taut_z_buffer(hi - lo, 0) : NULL;
  for (size_t i = lo; i < hi; ++i) {
    int digit = (int)text.s[i] - '0';
    if (digit < 0 || digit > 9) {
      free(digits);
      return 0;
    }
    if (digits) digits[i - lo] = (char)('0' + digit);
  }
  if (result) *result = taut_z_finish(digits, negative);
  return 1;
}

static taut_val_t taut_str_is_z(taut_val_t text) {
  return taut_bool(taut_parse_z(text, NULL));
}

static taut_val_t taut_str_to_z(taut_val_t text) {
  taut_val_t result;
  return taut_parse_z(text, &result) ? result : taut_z("0");
}
