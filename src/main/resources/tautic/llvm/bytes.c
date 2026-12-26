/* Bytes.taut. Bytes are stored as a text is: they can share its block, a long part keeps the
 * whole alive, and appending to bytes with one owner extends them in place. F_ASCII is right
 * for them too, but nothing else about UTF-8 is, so only the functions here may read them. */
V taut_bytes_empty(void) { return taut_text_copy("", 0, 1); }
V taut_bytes_of(V list) {
  size_t n = 0;
  V f[2];
  for (V p = list; !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1]) ++n;
  taut_text *t = taut_text_new(n, 0);
  for (size_t i = 0; i < n; i++) {
    taut_open_up(list, 2, f);
    t->bytes[i] = (char)taut_low64(f[0]);
    taut_drop(f[0]);
    list = f[1];
  }
  t->head.tag |= (uint16_t)taut_ascii(t->bytes, n);
  return VAL(t);
}
V taut_bytes_to_list(V b) {
  taut_str s = taut_str_of(b);
  V list = WORD(taut_tag_nil);
  for (size_t i = s.n; i-- > 0;) list = taut_cons(WORD((unsigned char)s.p[i]), list);
  taut_drop(b);
  return list;
}
V taut_bytes_size(V b) { return WORD(taut_str_of(b).n); }
/* The functions that end in `_at` take plain numbers. */
INLINE V taut_bytes_get_at(V b, int64_t index) {
  taut_str s = taut_str_of(b);
  return (uint64_t)index < s.n ? WORD((unsigned char)s.p[index]) : WORD(-1);
}
V taut_bytes_get(V b, V index) { return IS_WORD(index) ? taut_bytes_get_at(b, (int64_t)index >> 1) : WORD(-1); }
/* An integer as a place in `n` bytes. */
static size_t taut_within(V index, size_t n) {
  if (!IS_WORD(index)) return PTR(taut_head, index)->tag ? 0 : n;
  int64_t i = (int64_t)index >> 1;
  return i < 0 ? 0 : (uint64_t)i < n ? (size_t)i : n;
}
V taut_bytes_slice(V b, V from, V to) {
  taut_str s = taut_str_of(b);
  size_t lo = taut_within(from, s.n), hi = taut_within(to, s.n);
  return taut_part(b, s, s.p + lo, hi > lo ? hi - lo : 0);
}
V taut_bytes_concat(V a, V b) { return taut_extend(a, taut_str_of(a), taut_str_of(b)); }
V taut_bytes_index_of(V b, V part, V from) {
  taut_str s = taut_str_of(b), q = taut_str_of(part);
  if (IS_WORD(from) ? (int64_t)from >> 1 > (int64_t)s.n : !PTR(taut_head, from)->tag) return WORD(-1);
  size_t lo = taut_within(from, s.n);
  const char *hit = taut_find(s.p + lo, s.n - lo, q.p, q.n);
  return WORD(hit ? hit - s.p : -1);
}
V taut_text_bytes_of(V s) { return taut_clone(s); }
V taut_bytes_text(V b) {
  if (!taut_valid_str(taut_str_of(b))) return WORD(taut_tag_none);
  V text = taut_clone(b);
  return taut_make(taut_tag_some, 1, &text);
}
