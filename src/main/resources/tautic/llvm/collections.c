/* Natural numbers, bits, arrays and dictionaries. Each function does what the definition with the same name in
 * stdlib/Nat.taut, stdlib/Bits.taut, stdlib/Array.taut or stdlib/Dict.taut does. It takes over the arguments that the ownership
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

/* Bits.taut: words of 64 bits. */
static uint64_t taut_low64(V v) {
  if (IS_WORD(v)) return (uint64_t)((int64_t)v >> 1);
  taut_big *b = PTR(taut_big, v);
  uint64_t m = (b->head.n > 1 ? (uint64_t)b->limbs[1] << 32 : 0) | b->limbs[0];
  return b->head.tag ? -m : m;
}
static V taut_unsigned(uint64_t m) {
  if (!(m >> 62)) return WORD(m);
  taut_big *b = taut_big_new(2);
  b->limbs[0] = (uint32_t)m;
  b->limbs[1] = (uint32_t)(m >> 32);
  return VAL(b);
}
V taut_bits_and(V a, V b) { return taut_unsigned(taut_low64(a) & taut_low64(b)); }
V taut_bits_or(V a, V b) { return taut_unsigned(taut_low64(a) | taut_low64(b)); }
V taut_bits_xor(V a, V b) { return taut_unsigned(taut_low64(a) ^ taut_low64(b)); }
V taut_bits_shl(V a, V n) { return IS_WORD(n) && n >> 1 < 64 ? taut_unsigned(taut_low64(a) << (n >> 1)) : WORD(0); }
V taut_bits_shr(V a, V n) { return IS_WORD(n) && n >> 1 < 64 ? taut_unsigned(taut_low64(a) >> (n >> 1)) : WORD(0); }

/* `n` as a natural number, or 0 if it is negative. */
INLINE V taut_nat_of_int(int64_t n) { return n < 0 ? WORD(0) : taut_nat((uint64_t)n, 0); }

static size_t taut_array_bytes(size_t cap, int narrow) {
  if (cap > SIZE_MAX / 16) taut_panic("Array too large");
  return sizeof(taut_array) + (narrow ? 8 + cap : 8 * cap);
}
static taut_array *taut_array_new(size_t cap, int narrow) {
  size_t bytes = taut_array_bytes(cap, narrow);
  taut_array *a = taut_alloc(bytes);
  a->head = taut_header(K_ARRAY, bytes, (uint32_t)narrow, 0);
  a->len = 0;
  if (narrow) a->items[0] = 0;
  a->cap = cap;
  return a;
}
#define TWO(n) WORD(n), WORD((n) + 1)
#define EIGHT(n) TWO(n), TWO((n) + 2), TWO((n) + 4), TWO((n) + 6)
#define SIXTY_FOUR(n) EIGHT(n), EIGHT((n) + 8), EIGHT((n) + 16), EIGHT((n) + 24), EIGHT((n) + 32), EIGHT((n) + 40), EIGHT((n) + 48), EIGHT((n) + 56)
static const V taut_byte_words[256] = { SIXTY_FOUR(0), SIXTY_FOUR(64), SIXTY_FOUR(128), SIXTY_FOUR(192) };
/* The same array with elements of eight bytes. */
static __attribute__((noinline)) taut_array *taut_array_widen(taut_array *a) {
  taut_array *wide = taut_array_new(a->cap, 0);
  wide->len = a->items[0];
  for (size_t i = 0; i < wide->len; i++) wide->items[i] = WORD(BYTES(a)[i]);
  taut_release(a);
  return wide;
}
static inline taut_array *taut_array_wide(V v) {
  taut_array *a = PTR(taut_array, v);
  return a->head.tag ? taut_array_widen(a) : a;
}
/* The element at `index` for reading, or NULL. The functions that end in `_at` take a plain number. */
INLINE const V *taut_array_at(V a, int64_t index) {
  taut_array *x = PTR(taut_array, a);
  if (__builtin_expect((uint64_t)index < x->len, 1)) return &x->items[index];
  return x->head.tag && (uint64_t)index < x->items[0] ? &taut_byte_words[BYTES(x)[index]] : NULL;
}
INLINE int64_t taut_index(V index) { return IS_WORD(index) ? (int64_t)index >> 1 : -1; }
INLINE const V *taut_array_find(V a, V index) { return taut_array_at(a, taut_index(index)); }
V taut_array_push(V v, V value) {
  taut_array *a = PTR(taut_array, v);
  int narrow = a->head.tag;
  size_t n = COUNT_OF(a);
  if (n == a->cap) {
    size_t cap = n < 4 ? 4 : n * 2;
    if (a->head.flags >> F_CLASS) {
      taut_array *more = taut_array_new(cap, narrow);
      memcpy(more->items, a->items, narrow ? 8 + n : 8 * n);
      taut_release(a);
      a = more;
    } else {
      a = realloc(a, taut_array_bytes(cap, narrow));
      if (!a) { fputs("Tautic: out of memory\n", stderr); abort(); }
      a->cap = cap;
    }
  }
  if (narrow) {
    BYTES(a)[n] = (uint8_t)(value >> 1);
    a->items[0] = n + 1;
  } else {
    a->items[n] = value;
    a->len = n + 1;
  }
  return VAL(a);
}
V taut_array_of(V list) {
  size_t n = 0;
  V f[2];
  for (V p = list; !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1]) ++n;
  taut_array *a = taut_array_new(n, 0);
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
  for (size_t i = COUNT_OF(a); i-- > 0;) list = taut_cons(a->head.tag ? WORD(BYTES(a)[i]) : a->items[i], list);
  taut_release(a);
  return list;
}
V taut_array_empty(void) { return VAL(taut_array_new(0, 0)); }
V taut_array_fill(V count, V value) {
  size_t n = count >> 1;
  taut_array *a = taut_array_new(n, 0);
  for (size_t i = 0; i < n; i++) a->items[i] = IS_WORD(value) ? value : taut_clone(value);
  a->len = n;
  return VAL(a);
}
/* For a type with at most 256 constructors, none of which has fields. */
V taut_array_fill_bytes(V count, V value) {
  size_t n = count >> 1;
  taut_array *a = taut_array_new(n, 1);
  memset(BYTES(a), (int)(value >> 1), n);
  a->items[0] = n;
  return VAL(a);
}
V taut_array_size(V a) { return WORD(COUNT_OF(PTR(taut_array, a))); }
static inline V taut_array_copy(const V *at) {
  if (!at) return WORD(taut_tag_none);
  V copy = IS_WORD(*at) ? *at : taut_clone(*at);
  return taut_make(taut_tag_some, 1, &copy);
}
V taut_array_get(V a, V index) { return taut_array_copy(taut_array_find(a, index)); }
V taut_array_get_at(V a, int64_t index) { return taut_array_copy(taut_array_at(a, index)); }
V taut_array_set_at(V v, int64_t index, V value) {
  taut_array *a = PTR(taut_array, v);
  if ((uint64_t)index < a->len) {
    V old = a->items[index];
    a->items[index] = value;
    value = old;
  } else if (a->head.tag && (uint64_t)index < a->items[0]) {
    BYTES(a)[index] = (uint8_t)(value >> 1);
    return v;
  }
  taut_drop(value);
  return v;
}
V taut_array_set(V a, V index, V value) { return taut_array_set_at(a, taut_index(index), value); }
static void taut_change(V *at, V change) {
  V old = *at;
  *at = TAUT_NONE;
  *at = taut_apply(change, 1, &old, 1);
}
V taut_array_update_at(V v, int64_t index, V change) {
  taut_array *a = PTR(taut_array, v);
  if ((uint64_t)index < a->len) {
    taut_change(&a->items[index], change);
  } else if (a->head.tag && (uint64_t)index < a->items[0]) {
    V old = WORD(BYTES(a)[index]);
    BYTES(a)[index] = (uint8_t)(taut_apply(change, 1, &old, 1) >> 1);
  }
  return v;
}
V taut_array_update(V a, V index, V change) { return taut_array_update_at(a, taut_index(index), change); }

V taut_array_pop(V v) {
  taut_array *a = PTR(taut_array, v);
  if (a->len) taut_drop(a->items[--a->len]);
  else if (a->head.tag && a->items[0]) --a->items[0];
  return v;
}
/* Calls a function that reads argument `i` if bit i of `lent` is set, and owns the others. */
static inline V taut_call2(V function, V a, V b, uint32_t lent) {
  taut_clo *f = PTR(taut_clo, function);
  if (!IS_WORD(function) && f->head.kind == K_CLO && f->arity == 2 && !(lent & ~f->lent) && !(~lent & f->lent & 3))
    return ((V (*)(void *, V, V))f->code)(f, a, b);
  V args[2] = { lent & ~f->lent & 1 ? taut_clone(a) : a, lent & ~f->lent & 2 ? taut_clone(b) : b };
  return taut_apply(function, 2, args, (~lent | ~f->lent) & 3);
}
/* The arguments after the first that a function of `n` arguments only reads. A fold copies the others. */
static uint32_t taut_step_reads(V step, uint32_t n) {
  taut_clo *f = PTR(taut_clo, step);
  return f->arity == n ? f->lent & ~1u : 0;
}
V taut_array_fold(V v, V state, V step) {
  taut_array *a = PTR(taut_array, v);
  uint32_t lent = taut_step_reads(step, 2);
  for (size_t i = 0, n = COUNT_OF(a); i < n; i++)
    state = taut_call2(step, state, a->head.tag ? WORD(BYTES(a)[i]) : lent ? a->items[i] : taut_clone(a->items[i]), lent);
  return state;
}
/* Merges as mergeItems does. `from` holds the first half, which is moved out of the way. */
static void taut_merge_sort(V *items, V *from, size_t n, V before) {
  if (n < 2) return;
  size_t half = n / 2, i = 0, j = half, k = 0;
  taut_merge_sort(items, from, half, before);
  taut_merge_sort(items + half, from, n - half, before);
  memcpy(from, items, 8 * half);
  while (i < half && j < n)
    items[k++] = taut_call2(before, items[j], from[i], 3) == WORD(taut_tag_true) ? items[j++] : from[i++];
  memcpy(items + k, from + i, 8 * (half - i));
}
V taut_array_sort(V v, V before) {
  taut_array *a = taut_array_wide(v);
  v = VAL(a);
  if (a->len < 2) return v;
  V *from = taut_system(8 * (a->len / 2));
  taut_merge_sort(a->items, from, a->len, before);
  free(from);
  return v;
}
static int taut_compare_integers(const void *a, const void *b) { return taut_z_cmp(*(const V *)a, *(const V *)b); }
V taut_array_sort_integers(V v) {
  taut_array *a = taut_array_wide(v);
  v = VAL(a);
  size_t n = a->len;
  V all = 1, any = 0, order = 0;
  for (size_t i = 0; i < n; i++) {
    all &= a->items[i];
    any |= a->items[i] ^ a->items[0];
    order |= i && (int64_t)a->items[i - 1] > (int64_t)a->items[i];
  }
  if (!(all & 1)) { qsort(a->items, n, 8, taut_compare_integers); return v; }
  if (!order) return v;
  if (n < 64) {
    for (size_t i = 1; i < n; i++) {
      V x = a->items[i];
      size_t j = i;
      for (; j && (int64_t)a->items[j - 1] > (int64_t)x; j--) a->items[j] = a->items[j - 1];
      a->items[j] = x;
    }
    return v;
  }
  /* A radix sort over the bytes that differ. The sign bit is flipped, so that the order is unsigned. */
  V *from = a->items, *to = taut_system(8 * n), *spare = to;
  for (int shift = 0; shift < 64; shift += 8) {
    if (!(any >> shift & 255)) continue;
    size_t start[256] = {0}, sum = 0;
    V flip = shift == 56 ? 128 : 0;
    for (size_t i = 0; i < n; i++) ++start[(from[i] >> shift & 255) ^ flip];
    for (int b = 0; b < 256; b++) { size_t c = start[b]; start[b] = sum; sum += c; }
    for (size_t i = 0; i < n; i++) to[start[(from[i] >> shift & 255) ^ flip]++] = from[i];
    V *t = from; from = to; to = t;
  }
  if (from != a->items) memcpy(a->items, from, 8 * n);
  free(spare);
  return v;
}

/* Entries are in the order of insertion. A removed entry has the key TAUT_GONE. Above 8 entries,
 * `index` finds them: a table of positions plus one, in which a free place is 0. */
static uint64_t taut_mix(uint64_t a, uint64_t b) {
  unsigned __int128 m = (unsigned __int128)a * b;
  return (uint64_t)m ^ (uint64_t)(m >> 64);
}
/* Differs between runs, so that nobody can prepare keys that collide. */
static inline uint64_t taut_seed(void) {
  static _Atomic uint64_t seed;
  uint64_t h = atomic_load_explicit(&seed, memory_order_relaxed);
  if (!h) {
    uint64_t none = 0;
    h = taut_random() | 1;
    if (!atomic_compare_exchange_strong(&seed, &none, h)) h = none;
  }
  return h;
}
static uint64_t taut_hash(V key) {
  uint64_t h = taut_seed();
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
  for (size_t i = 0; i < d->used; i++) if (d->entries[i].key != TAUT_GONE) entries[n++] = d->entries[i];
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
/* `number` says that the keys are integers. A word is equal to nothing but itself. */
static inline __attribute__((always_inline)) int taut_same_key(V a, V b, int number) {
  return a == b || (number ? !IS_WORD(a) && !IS_WORD(b) && !taut_z_cmp(a, b) : taut_str_eq(a, b));
}
static inline __attribute__((always_inline)) taut_entry *taut_find_key(taut_dict *d, V key, uint64_t hash, int number) {
  if (!d->index) {
    for (size_t i = 0; i < d->used; i++) {
      taut_entry *e = &d->entries[i];
      if (e->hash == hash && e->key != TAUT_GONE && taut_same_key(e->key, key, number)) return e;
    }
    return NULL;
  }
  for (size_t at = hash & d->mask; d->index[at]; at = (at + 1) & d->mask) {
    taut_entry *e = &d->entries[d->index[at] - 1];
    if (e->hash == hash && e->key != TAUT_GONE && taut_same_key(e->key, key, number)) return e;
  }
  return NULL;
}
static taut_entry *taut_find_entry(taut_dict *d, V key, uint64_t hash) { return taut_find_key(d, key, hash, 0); }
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
static inline V taut_put_entry(V d, taut_entry *e, V key, uint64_t hash, V value) {
  if (e) {
    V old = e->value;
    e->value = value;
    taut_drop(old);
    taut_drop(key);
  } else taut_add_entry(PTR(taut_dict, d), key, hash, value);
  return d;
}
static inline V taut_change_entry(V d, taut_entry *e, V key, uint64_t hash, V first, V change) {
  if (e) {
    taut_change(&e->value, change);
    taut_drop(first);
    taut_drop(key);
  } else taut_add_entry(PTR(taut_dict, d), key, hash, first);
  return d;
}
V taut_dict_put(V d, V key, V value) {
  uint64_t hash = taut_hash(key);
  return taut_put_entry(d, taut_find_entry(PTR(taut_dict, d), key, hash), key, hash, value);
}
V taut_dict_update(V d, V key, V first, V change) {
  uint64_t hash = taut_hash(key);
  return taut_change_entry(d, taut_find_entry(PTR(taut_dict, d), key, hash), key, hash, first, change);
}
static V taut_remove_entry(V d, taut_entry *e) {
  if (e) {
    taut_drop(e->key);
    taut_drop(e->value);
    e->key = TAUT_GONE;
    e->value = TAUT_NONE;
    --PTR(taut_dict, d)->live;
  }
  return d;
}
/* Moves the value into `change`, which returns a pair of the new value, if any, and a result. */
static V taut_alter_entry(V d, taut_entry *e, V key, uint64_t hash, V change) {
  V old = WORD(taut_tag_none), f[2], value;
  if (e) {
    old = taut_make(taut_tag_some, 1, &e->value);
    e->value = TAUT_NONE;
  }
  taut_open_up(taut_apply(change, 1, &old, 1), 2, f);
  if (IS_WORD(f[0])) {
    taut_remove_entry(d, e);
    taut_drop(key);
  } else {
    taut_open_up(f[0], 1, &value);
    if (e) {
      e->value = value;
      taut_drop(key);
    } else taut_add_entry(PTR(taut_dict, d), key, hash, value);
  }
  return taut_make(taut_tag_pair, 2, (V[]){ d, f[1] });
}
V taut_dict_alter(V d, V key, V change) {
  uint64_t hash = taut_hash(key);
  return taut_alter_entry(d, taut_find_entry(PTR(taut_dict, d), key, hash), key, hash, change);
}
V taut_dict_remove(V d, V key) { return taut_remove_entry(d, taut_find_entry(PTR(taut_dict, d), key, taut_hash(key))); }
V taut_dict_size(V d) { return WORD(PTR(taut_dict, d)->live); }
V taut_dict_to_list(V v) {
  taut_dict *d = PTR(taut_dict, v);
  V list = WORD(taut_tag_nil);
  for (size_t i = d->used; i-- > 0;) {
    taut_entry *e = &d->entries[i];
    if (e->key == TAUT_GONE) continue;
    list = taut_cons(taut_make(taut_tag_pair, 2, (V[]){ e->key, e->value }), list);
  }
  d->used = 0;
  taut_free(v);
  return list;
}

V taut_dict_fold(V v, V state, V step) {
  taut_dict *d = PTR(taut_dict, v);
  uint32_t lent = taut_step_reads(step, 3);
  for (size_t i = 0; i < d->used; i++) {
    taut_entry *e = &d->entries[i];
    if (e->key == TAUT_GONE) continue;
    V args[3] = { state, lent & 2 ? e->key : taut_clone(e->key), lent & 4 ? e->value : taut_clone(e->value) };
    state = taut_apply(step, 3, args, 7 & ~lent);
  }
  return state;
}

/* Dictionaries with integers as keys. The functions that end in `_at` take a plain number. */
static inline uint64_t taut_hash_word(V key) { return taut_mix(key ^ taut_seed(), 0x8ebc6af09c88c6e3u); }
static uint64_t taut_hash_number(V key) {
  if (IS_WORD(key)) return taut_hash_word(key);
  taut_big *b = PTR(taut_big, key);
  uint64_t h = taut_seed() ^ b->head.tag;
  for (uint32_t i = 0; i < b->head.n; i++) h = taut_mix(h ^ b->limbs[i], 0xa0761d6478bd642fu);
  return h;
}
static inline taut_entry *taut_find_number(V d, V key, uint64_t hash) { return taut_find_key(PTR(taut_dict, d), key, hash, 1); }
static inline V taut_found(taut_entry *e) {
  if (!e) return WORD(taut_tag_none);
  V copy = taut_clone(e->value);
  return taut_make(taut_tag_some, 1, &copy);
}
V taut_int_dict_empty(void) { return taut_dict_empty(); }
V *taut_int_dict_find(V d, V key) {
  taut_entry *e = taut_find_number(d, key, taut_hash_number(key));
  return e ? &e->value : NULL;
}
V taut_int_dict_get(V d, V key) { return taut_found(taut_find_number(d, key, taut_hash_number(key))); }
V taut_int_dict_has(V d, V key) { return taut_bool(taut_find_number(d, key, taut_hash_number(key)) != NULL); }
/* These two own the key. */
static V taut_put_number(V d, V key, V value) {
  uint64_t hash = taut_hash_number(key);
  return taut_put_entry(d, taut_find_number(d, key, hash), key, hash, value);
}
static V taut_change_number(V d, V key, V first, V change) {
  uint64_t hash = taut_hash_number(key);
  return taut_change_entry(d, taut_find_number(d, key, hash), key, hash, first, change);
}
static V taut_alter_number(V d, V key, V change) {
  uint64_t hash = taut_hash_number(key);
  return taut_alter_entry(d, taut_find_number(d, key, hash), key, hash, change);
}
V taut_int_dict_alter(V d, V key, V change) { return taut_alter_number(d, taut_clone(key), change); }
V taut_int_dict_put(V d, V key, V value) { return taut_put_number(d, taut_clone(key), value); }
V taut_int_dict_update(V d, V key, V first, V change) { return taut_change_number(d, taut_clone(key), first, change); }
V taut_int_dict_remove(V d, V key) { return taut_remove_entry(d, taut_find_number(d, key, taut_hash_number(key))); }
V taut_int_dict_size(V d) { return taut_dict_size(d); }
V taut_int_dict_to_list(V d) { return taut_dict_to_list(d); }
V taut_int_dict_fold(V d, V state, V step) { return taut_dict_fold(d, state, step); }

/* A plain number as a value that is only read. A large one is stored in `room`. */
typedef struct { taut_head head; uint32_t limbs[2]; } taut_room;
static inline V taut_key_at(int64_t n, taut_room *room) {
  if (n >= -((int64_t)1 << 62) && n < (int64_t)1 << 62) return WORD(n);
  uint64_t m = n < 0 ? -(uint64_t)n : (uint64_t)n;
  *room = (taut_room){ { K_BIG, F_STATIC, n < 0, 2 }, { (uint32_t)m, (uint32_t)(m >> 32) } };
  return VAL(room);
}
V *taut_int_dict_find_at(V d, int64_t n) { taut_room room; return taut_int_dict_find(d, taut_key_at(n, &room)); }
V taut_int_dict_get_at(V d, int64_t n) { taut_room room; return taut_int_dict_get(d, taut_key_at(n, &room)); }
V taut_int_dict_has_at(V d, int64_t n) { taut_room room; return taut_int_dict_has(d, taut_key_at(n, &room)); }
V taut_int_dict_remove_at(V d, int64_t n) { taut_room room; return taut_int_dict_remove(d, taut_key_at(n, &room)); }
V taut_int_dict_put_at(V d, int64_t n, V value) { return taut_put_number(d, taut_z_of(n), value); }
V taut_int_dict_alter_at(V d, int64_t n, V change) { return taut_alter_number(d, taut_z_of(n), change); }
V taut_int_dict_update_at(V d, int64_t n, V first, V change) { return taut_change_number(d, taut_z_of(n), first, change); }
