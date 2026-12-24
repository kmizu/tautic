/* Natural numbers, arrays and dictionaries. Each function does what the definition with the same name in
 * stdlib/Nat.taut, stdlib/Array.taut or stdlib/Dict.taut does. It takes over the arguments that the ownership
 * check calls `own` and only reads the others. */
static V taut_nat(uint64_t n, int over) {
  if (over || n >> 62) taut_panic("Nat too large");
  return WORD(n);
}
V taut_nat_add(V a, V b) { return taut_nat((a >> 1) + (b >> 1), 0); }
V taut_nat_mul(V a, V b) {
  unsigned long long n;
  int over = __builtin_umulll_overflow(a >> 1, b >> 1, &n);
  return taut_nat(n, over);
}
V taut_nat_sub(V a, V b) { return a > b ? a - b + 1 : WORD(0); }
V taut_nat_eq(V a, V b) { return taut_bool(a == b); }
V taut_nat_le(V a, V b) { return taut_bool(a <= b); }
V taut_nat_lt(V a, V b) { return taut_bool(a < b); }
V taut_nat_to_z(V n) { return n; }
V taut_nat_of_z(V n) {
  if (IS_WORD(n)) return (int64_t)n < 0 ? WORD(0) : n;
  if (PTR(taut_head, n)->tag) return WORD(0);
  taut_panic("Nat too large");
}

static size_t taut_array_bytes(size_t cap) {
  if (cap > SIZE_MAX / 16) taut_panic("Array too large");
  return sizeof(taut_array) + 8 * cap;
}
static taut_array *taut_array_new(size_t cap) {
  size_t bytes = taut_array_bytes(cap);
  taut_array *a = taut_alloc(bytes);
  a->head = taut_header(K_ARRAY, bytes, 0, 0);
  a->len = 0;
  a->cap = cap;
  return a;
}
/* The element at `index`, or NULL. */
INLINE V *taut_array_find(V a, V index) {
  taut_array *x = PTR(taut_array, a);
  int64_t i = IS_WORD(index) ? (int64_t)index >> 1 : -1;
  return i >= 0 && (uint64_t)i < x->len ? &x->items[i] : NULL;
}
V taut_array_push(V v, V value) {
  taut_array *a = PTR(taut_array, v);
  if (a->len == a->cap) {
    size_t cap = a->cap < 4 ? 4 : a->cap * 2;
    if (a->head.flags >> F_CLASS) {
      taut_array *more = taut_array_new(cap);
      memcpy(more->items, a->items, 8 * a->len);
      more->len = a->len;
      taut_release(a);
      a = more;
    } else {
      a = realloc(a, taut_array_bytes(cap));
      if (!a) { fputs("Tautic: out of memory\n", stderr); abort(); }
      a->cap = cap;
    }
  }
  a->items[a->len++] = value;
  return VAL(a);
}
V taut_array_of(V list) {
  size_t n = 0;
  V f[2];
  for (V p = list; !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1]) ++n;
  taut_array *a = taut_array_new(n);
  while (!IS_WORD(list)) {
    taut_open_up(list, 2, f);
    a->items[a->len++] = f[0];
    list = f[1];
  }
  return VAL(a);
}
V taut_array_to_list(V v) {
  taut_array *a = PTR(taut_array, v);
  V list = WORD(taut_tag_nil);
  for (size_t i = a->len; i-- > 0;) list = taut_cons(a->items[i], list);
  taut_release(a);
  return list;
}
V taut_array_empty(void) { return VAL(taut_array_new(0)); }
V taut_array_fill(V count, V value) {
  size_t n = count >> 1;
  taut_array *a = taut_array_new(n);
  for (size_t i = 0; i < n; i++) a->items[i] = IS_WORD(value) ? value : taut_clone(value);
  a->len = n;
  return VAL(a);
}
V taut_array_size(V a) { return WORD(PTR(taut_array, a)->len); }
V taut_array_get(V a, V index) {
  V *at = taut_array_find(a, index);
  if (!at) return WORD(taut_tag_none);
  V copy = IS_WORD(*at) ? *at : taut_clone(*at);
  return taut_make(taut_tag_some, 1, &copy);
}
V taut_array_set(V a, V index, V value) {
  V *at = taut_array_find(a, index);
  if (at) { V old = *at; *at = value; value = old; }
  taut_drop(value);
  return a;
}
static void taut_change(V *at, V change) {
  V old = *at;
  *at = TAUT_NONE;
  *at = taut_apply(change, 1, &old, 1);
}
V taut_array_update(V a, V index, V change) {
  V *at = taut_array_find(a, index);
  if (at) taut_change(at, change);
  return a;
}

/* Entries are in the order of insertion. A removed entry has no key. Above 8 entries,
 * `index` finds them: a table of positions plus one, in which a free place is 0. */
static uint64_t taut_mix(uint64_t a, uint64_t b) {
  unsigned __int128 m = (unsigned __int128)a * b;
  return (uint64_t)m ^ (uint64_t)(m >> 64);
}
static uint64_t taut_hash(V key) {
  /* Differs between runs, so that nobody can prepare keys that collide. */
  static _Atomic uint64_t seed;
  uint64_t h = atomic_load_explicit(&seed, memory_order_relaxed);
  if (!h) {
    uint64_t none = 0;
    h = taut_random() | 1;
    if (!atomic_compare_exchange_strong(&seed, &none, h)) h = none;
  }
  taut_str s = taut_str_of(key);
  const char *p = s.p;
  size_t n = s.n;
  uint64_t a, b;
  h ^= n * 0x9e3779b97f4a7c15u;
  for (; n > 16; p += 16, n -= 16) {
    memcpy(&a, p, 8);
    memcpy(&b, p + 8, 8);
    h = taut_mix(a ^ 0xa0761d6478bd642fu, b ^ h);
  }
  char rest[16] = {0};
  memcpy(rest, p, n);
  memcpy(&a, rest, 8);
  memcpy(&b, rest + 8, 8);
  return taut_mix(taut_mix(a ^ 0xe7037ed1a0b428dbu, b ^ h), 0x8ebc6af09c88c6e3u);
}
V taut_dict_empty(void) {
  taut_dict *d = taut_alloc(sizeof(*d));
  *d = (taut_dict){ .head = taut_header(K_DICT, sizeof(*d), 0, 0) };
  return VAL(d);
}
/* Drops removed entries, makes room for one more and builds the index. */
static void taut_dict_grow(taut_dict *d) {
  size_t cap = d->live < 4 ? 8 : d->live * 2, n = 0;
  if (cap > UINT32_MAX / 4) taut_panic("Dictionary too large");
  taut_entry *entries = taut_system(cap * sizeof(*entries));
  for (size_t i = 0; i < d->used; i++) if (d->entries[i].key != TAUT_NONE) entries[n++] = d->entries[i];
  free(d->entries);
  free(d->index);
  d->entries = entries;
  d->index = NULL;
  d->used = n;
  d->cap = cap;
  d->mask = 0;
  if (cap <= 8) return;
  size_t size = 16;
  while (size < 2 * cap) size *= 2;
  d->index = calloc(size, 4);
  if (!d->index) { fputs("Tautic: out of memory\n", stderr); abort(); }
  d->mask = size - 1;
  for (size_t i = 0; i < n; i++) {
    size_t at = entries[i].hash & d->mask;
    while (d->index[at]) at = (at + 1) & d->mask;
    d->index[at] = (uint32_t)i + 1;
  }
}
static taut_entry *taut_find_entry(taut_dict *d, V key, uint64_t hash) {
  if (!d->index) {
    for (size_t i = 0; i < d->used; i++) {
      taut_entry *e = &d->entries[i];
      if (e->hash == hash && e->key != TAUT_NONE && taut_str_eq(e->key, key)) return e;
    }
    return NULL;
  }
  for (size_t at = hash & d->mask; d->index[at]; at = (at + 1) & d->mask) {
    taut_entry *e = &d->entries[d->index[at] - 1];
    if (e->hash == hash && e->key != TAUT_NONE && taut_str_eq(e->key, key)) return e;
  }
  return NULL;
}
static void taut_add_entry(taut_dict *d, V key, uint64_t hash, V value) {
  if (d->used == d->cap) taut_dict_grow(d);
  if (d->index) {
    size_t at = hash & d->mask;
    while (d->index[at]) at = (at + 1) & d->mask;
    d->index[at] = (uint32_t)d->used + 1;
  }
  d->entries[d->used++] = (taut_entry){ key, value, hash };
  ++d->live;
}
V *taut_dict_find(V d, V key) {
  taut_entry *e = taut_find_entry(PTR(taut_dict, d), key, taut_hash(key));
  return e ? &e->value : NULL;
}
V taut_dict_get(V d, V key) {
  V *at = taut_dict_find(d, key);
  if (!at) return WORD(taut_tag_none);
  V copy = taut_clone(*at);
  return taut_make(taut_tag_some, 1, &copy);
}
V taut_dict_has(V d, V key) { return taut_bool(taut_find_entry(PTR(taut_dict, d), key, taut_hash(key)) != NULL); }
V taut_dict_put(V d, V key, V value) {
  uint64_t hash = taut_hash(key);
  taut_entry *e = taut_find_entry(PTR(taut_dict, d), key, hash);
  if (e) {
    V old = e->value;
    e->value = value;
    taut_drop(old);
    taut_drop(key);
  } else taut_add_entry(PTR(taut_dict, d), key, hash, value);
  return d;
}
V taut_dict_update(V d, V key, V first, V change) {
  uint64_t hash = taut_hash(key);
  taut_entry *e = taut_find_entry(PTR(taut_dict, d), key, hash);
  if (e) {
    taut_change(&e->value, change);
    taut_drop(first);
    taut_drop(key);
  } else taut_add_entry(PTR(taut_dict, d), key, hash, first);
  return d;
}
V taut_dict_remove(V d, V key) {
  taut_entry *e = taut_find_entry(PTR(taut_dict, d), key, taut_hash(key));
  if (e) {
    taut_drop(e->key);
    taut_drop(e->value);
    e->key = e->value = TAUT_NONE;
    --PTR(taut_dict, d)->live;
  }
  return d;
}
V taut_dict_size(V d) { return WORD(PTR(taut_dict, d)->live); }
V taut_dict_to_list(V v) {
  taut_dict *d = PTR(taut_dict, v);
  V list = WORD(taut_tag_nil);
  for (size_t i = d->used; i-- > 0;) {
    taut_entry *e = &d->entries[i];
    if (e->key == TAUT_NONE) continue;
    list = taut_cons(taut_make(taut_tag_pair, 2, (V[]){ e->key, e->value }), list);
  }
  d->used = 0;
  taut_free(v);
  return list;
}
