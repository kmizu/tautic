/* File input is strict UTF-8. Console input substitutes U+FFFD for a
 * malformed sequence, like InputStreamReader with the UTF-8 decoder. */
static int taut_decode_utf8(const unsigned char *bytes, size_t len, int strict, taut_val_t *result) {
  uint16_t *units = taut_string_buffer(len);
  size_t used = 0;
  for (size_t i = 0; i < len;) {
    unsigned lead = bytes[i++];
    if (lead < 0x80) {
      units[used++] = (uint16_t)lead;
      continue;
    }
    int valid = lead >= 0xc2 && lead <= 0xf4;
    unsigned extra = lead < 0xe0 ? 1 : lead < 0xf0 ? 2 : 3;
    unsigned cp = lead & (0x3f >> extra);
    for (unsigned j = 0; valid && j < extra; ++j) {
      if (i == len || (bytes[i] & 0xc0) != 0x80 ||
          (j == 0 && ((lead == 0xe0 && bytes[i] < 0xa0) ||
                      (lead == 0xf0 && bytes[i] < 0x90) ||
                      (lead == 0xf4 && bytes[i] >= 0x90)))) {
        valid = 0;
      } else {
        cp = (cp << 6) | (bytes[i++] & 0x3f);
      }
    }
    if (!valid || (cp >= 0xd800 && cp <= 0xdfff)) {
      if (strict) {
        free(units);
        return 0;
      }
      cp = 0xfffd;
    }
    if (cp <= 0xffff) {
      units[used++] = (uint16_t)cp;
    } else {
      cp -= 0x10000;
      units[used++] = (uint16_t)(0xd800 + (cp >> 10));
      units[used++] = (uint16_t)(0xdc00 + (cp & 0x3ff));
    }
  }
  *result = taut_str(units, used);
  return 1;
}

/* The extra terminator is only for OS path APIs. Data may contain NUL. */
static char *taut_encode_utf8(taut_val_t text, int strict, size_t *length) {
  if (text.len > (SIZE_MAX - 1) / 3) taut_panic("UTF-8 output too large");
  unsigned char *bytes = taut_alloc(3 * text.len + 1, 1);
  size_t n = 0;
  for (size_t i = 0; i < text.len; ++i) {
    unsigned cp = text.s[i];
    if (cp >= 0xd800 && cp <= 0xdfff) {
      if (cp < 0xdc00 && i + 1 < text.len && text.s[i + 1] >= 0xdc00 && text.s[i + 1] <= 0xdfff) {
        cp = 0x10000 + ((cp - 0xd800) << 10) + (text.s[++i] - 0xdc00);
      } else if (strict) {
        free(bytes);
        return NULL;
      } else {
        cp = '?';
      }
    }
    if (cp < 0x80) {
      bytes[n++] = (unsigned char)cp;
    } else {
      if (cp < 0x800) {
        bytes[n++] = (unsigned char)(0xc0 | (cp >> 6));
      } else {
        if (cp < 0x10000) {
          bytes[n++] = (unsigned char)(0xe0 | (cp >> 12));
        } else {
          bytes[n++] = (unsigned char)(0xf0 | (cp >> 18));
          bytes[n++] = (unsigned char)(0x80 | ((cp >> 12) & 0x3f));
        }
        bytes[n++] = (unsigned char)(0x80 | ((cp >> 6) & 0x3f));
      }
      bytes[n++] = (unsigned char)(0x80 | (cp & 0x3f));
    }
  }
  *length = n;
  return (char *)bytes;
}
