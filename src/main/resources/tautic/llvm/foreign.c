/* Calls of C functions. ForeignCalls.java does the same for `tautic run`, Foreign.scala explains the
 * signatures, and LlvmForeign.scala makes one entry of the table for each function that a program names. */
/* `tautic run` finds and calls functions in another way, see host.c. */
#ifndef TAUT_DYNAMIC
typedef struct { const char *p; size_t n; } taut_part_of;
typedef union { int64_t i; int32_t w; double d; void *p; } taut_slot;
typedef void (*taut_callee)(taut_slot *);
static void taut_invoke(taut_callee f, taut_slot *s) { f(s); }
typedef struct { const char *name; taut_callee call; } taut_c_function;
extern const taut_c_function taut_foreign_table[];
extern const uint32_t taut_foreign_count;
#endif

/* The most parameters of a function. Foreign.scala rejects longer declarations. */
enum { FOREIGN_ARGS = 32 };

/* An open pointer. `group` joins the pointers that were made from each other. Only one thread at a
 * time uses a group, because most C libraries do not expect more. */
typedef struct {
  void *p;
  char *type;
  int64_t id;
  uint32_t group, parents;
  int64_t *parent;
} taut_handle;
static taut_lock taut_foreign = TAUT_LOCK_INIT;
static taut_cond taut_foreign_idle = TAUT_COND_INIT;
static taut_handle *taut_handles; /* by `id`, the oldest first */
static size_t taut_handle_count, taut_handle_cap;
static int64_t taut_last_handle;
static uint32_t taut_last_group;
static uint32_t *taut_busy;
static size_t taut_busy_count, taut_busy_cap;

static taut_part_of taut_next(taut_part_of *rest, char end) {
  const char *hit = memchr(rest->p, end, rest->n);
  taut_part_of part = { rest->p, hit ? (size_t)(hit - rest->p) : rest->n };
  size_t used = part.n + (hit != NULL);
  rest->p += used;
  rest->n -= used;
  return part;
}
static int taut_part_is(taut_part_of a, const char *b) { return a.n == strlen(b) && !memcmp(a.p, b, a.n); }
static int taut_starts(taut_part_of *a, const char *b) {
  size_t n = strlen(b);
  if (a->n < n || memcmp(a->p, b, n)) return 0;
  a->p += n;
  a->n -= n;
  return 1;
}

/* The way a type is passed: `w` 32 bits, `l` 64 bits, `d` a double and `p` an address. */
static char taut_abi(taut_part_of t) {
  if (taut_part_is(t, "i32") || taut_part_is(t, "u32")) return 'w';
  if (taut_part_is(t, "i64") || taut_part_is(t, "u64") || taut_part_is(t, "size")) return 'l';
  if (taut_part_is(t, "long") || taut_part_is(t, "ulong")) return sizeof(long) == 4 ? 'w' : 'l';
  return taut_part_is(t, "f64") ? 'd' : 'p';
}
static int taut_no_sign(taut_part_of t) { return t.p[0] == 'u' || t.p[0] == 's'; }
/* A number as the type `t`. Returns 0 if it does not fit. */
static int taut_whole_slot(taut_part_of t, V v, taut_slot *s) {
  taut_num n;
  taut_num_of(&n, v);
  if (n.n > 2) return 0;
  uint64_t m = (n.n > 1 ? (uint64_t)n.d[1] << 32 : 0) | (n.n ? n.d[0] : 0);
  int bits = taut_abi(t) == 'w' ? 32 : 64;
  if (taut_no_sign(t) ? n.neg || (bits == 32 && m >> 32) : m > ((uint64_t)1 << (bits - 1)) - !n.neg) return 0;
  s->i = (int64_t)(n.neg ? -m : m);
  if (bits == 32) s->w = (int32_t)s->i;
  return 1;
}
static V taut_slot_whole(taut_part_of t, taut_slot s) {
  if (taut_abi(t) == 'w') return taut_no_sign(t) ? WORD((uint32_t)s.w) : WORD(s.w);
  return taut_no_sign(t) ? taut_unsigned((uint64_t)s.i) : taut_z_of(s.i);
}

#ifndef TAUT_DYNAMIC
static taut_callee taut_foreign_find(taut_part_of library, taut_part_of name, const char *abi, size_t n) {
  (void)library;
  for (uint32_t i = 0; i < taut_foreign_count; i++) {
    const char *e = taut_foreign_table[i].name;
    if (strlen(e) == name.n + 1 + n && !memcmp(e, name.p, name.n) && e[name.n] == ':' && !memcmp(e + name.n + 1, abi, n))
      return taut_foreign_table[i].call;
  }
  return NULL;
}
#endif

/* The functions from here to `taut_group_leave` expect the lock. */
static taut_handle *taut_handle_find(int64_t id) {
  size_t lo = 0, hi = taut_handle_count;
  while (lo < hi) {
    size_t mid = (lo + hi) / 2;
    if (taut_handles[mid].id < id) lo = mid + 1; else hi = mid;
  }
  return lo < taut_handle_count && taut_handles[lo].id == id ? &taut_handles[lo] : NULL;
}
static taut_handle taut_handle_take(int64_t id) {
  taut_handle *at = taut_handle_find(id), h = *at;
  memmove(at, at + 1, (size_t)(taut_handles + taut_handle_count - at - 1) * sizeof *at);
  --taut_handle_count;
  return h;
}
static int taut_group_busy(uint32_t g) {
  for (size_t i = 0; i < taut_busy_count; i++) if (taut_busy[i] == g) return 1;
  return 0;
}
static void taut_group_leave(uint32_t g) {
  for (size_t i = 0; i < taut_busy_count; i++) if (taut_busy[i] == g) { taut_busy[i] = taut_busy[--taut_busy_count]; return; }
}

/* Closes a pointer that is no longer in the table. */
static void taut_handle_close(taut_handle h) {
  const char *closer = strrchr(h.type, ':') + 1;
  if (strcmp(closer, "-")) {
    taut_part_of name = { closer, strlen(closer) };
    taut_callee call = taut_foreign_find((taut_part_of){ 0 }, name, "vp", 2);
    taut_slot s[2] = { { 0 }, { .p = h.p } };
    if (call) taut_invoke(call, s);
  }
  free(h.type);
  free(h.parent);
}
/* Closes what was made from a pointer, the newest first. Its group is in use by this thread. */
static void taut_close_made_from(int64_t id) {
  for (;;) {
    int64_t next = 0;
    LOCK(&taut_foreign);
    for (size_t i = taut_handle_count; i-- > 0 && !next;)
      for (uint32_t k = 0; k < taut_handles[i].parents; k++) if (taut_handles[i].parent[k] == id) next = taut_handles[i].id;
    UNLOCK(&taut_foreign);
    if (!next) return;
    taut_close_made_from(next);
    LOCK(&taut_foreign);
    taut_handle h = taut_handle_take(next);
    UNLOCK(&taut_foreign);
    taut_handle_close(h);
  }
}
/* At the end of the program, when no other thread runs. */
static void taut_close_foreign(void) {
  while (taut_handle_count) taut_handle_close(taut_handle_take(taut_handles[taut_handle_count - 1].id));
}

typedef struct {
  taut_part_of library;
  int64_t used[FOREIGN_ARGS], made[FOREIGN_ARGS + 1];
  uint32_t used_count, made_count, group;
} taut_calling;

static V taut_value(int tag, V v) { return taut_make((uint32_t)tag, 1, &v); }
/* The value of a result, or TAUT_NONE for NULL. */
static V taut_foreign_reply(taut_calling *c, taut_part_of t, taut_slot s) {
  char abi = taut_abi(t);
  if (abi == 'd') {
    uint64_t bits = (uint64_t)0x7FF8 << 48;
    if (s.d == s.d) memcpy(&bits, &s.d, 8);
    return taut_value(taut_tag_value_Number, taut_unsigned(bits));
  }
  if (abi != 'p') return taut_value(taut_tag_value_Number, taut_slot_whole(t, s));
  if (!s.p) return TAUT_NONE;
  if (taut_part_is(t, "str")) return taut_value(taut_tag_value_Text, taut_lenient(s.p, strlen(s.p)));
  taut_handle h = { .p = s.p, .type = malloc(t.n + 1), .parents = c->used_count, .parent = malloc(8 * (size_t)c->used_count + 8) };
  if (!h.type || !h.parent) abort();
  memcpy(h.type, t.p, t.n);
  h.type[t.n] = 0;
  memcpy(h.parent, c->used, 8 * (size_t)c->used_count);
  LOCK(&taut_foreign);
  if (!c->group) c->group = ++taut_last_group;
  h.group = c->group;
  h.id = ++taut_last_handle;
  if (taut_handle_count == taut_handle_cap) {
    taut_handle_cap = taut_handle_cap ? 2 * taut_handle_cap : 16;
    taut_handles = realloc(taut_handles, taut_handle_cap * sizeof *taut_handles);
    if (!taut_handles) abort();
  }
  taut_handles[taut_handle_count++] = h;
  UNLOCK(&taut_foreign);
  c->made[c->made_count++] = h.id;
  return taut_value(taut_tag_value_Number, WORD(h.id));
}

/* Performs a call. The values are borrowed. Returns the reason for a failure, or sets `out` to the list of results. */
static const char *taut_foreign_call(V signature, V values, V *out) {
  taut_str sig = taut_str_of(signature);
  taut_part_of rest = { sig.p, sig.n };
  taut_calling c = { .library = taut_next(&rest, ' ') };
  taut_part_of symbol = taut_next(&rest, ' '), result = taut_next(&rest, ' ');
  int optional = taut_starts(&result, "?"), nothing = taut_part_is(result, "void");
  taut_part_of length = { 0 }, sizer = { 0 };
  int sized = 0;
  { taut_part_of r = result; if (taut_starts(&r, "sized:")) {
    sized = taut_next(&r, ':').n == 3 ? 1 : 2; /* `str` or `bytes` */
    length = taut_next(&r, ':');
    sizer = r;
  } }
  /* slot[0] is for the result. A sized argument has two slots. */
  taut_slot slot[2 * FOREIGN_ARGS + 1] = { { 0 } }, store[FOREIGN_ARGS] = { { 0 } };
  char abi[2 * FOREIGN_ARGS + 1];
  taut_part_of outs[FOREIGN_ARGS];
  int out_optional[FOREIGN_ARGS];
  size_t room[FOREIGN_ARGS] = { 0 };
  void *buffer[FOREIGN_ARGS] = { 0 }, *copy[FOREIGN_ARGS];
  uint32_t groups[FOREIGN_ARGS], group_count = 0;
  int64_t taken[FOREIGN_ARGS];
  uint32_t n = 0, out_count = 0, copies = 0, taken_count = 0;
  const char *failure = NULL;
  abi[0] = nothing ? 'v' : sized ? 'p' : taut_abi(result);

#define FAIL(why) do { failure = why; goto done; } while (0)
  while (rest.n) {
    if (n >= 2 * FOREIGN_ARGS - 1 || out_count == FOREIGN_ARGS || copies == FOREIGN_ARGS) FAIL("missing");
    taut_part_of t = taut_next(&rest, ' ');
    taut_slot *s = &slot[++n];
    if (taut_starts(&t, ">")) {
      out_optional[out_count] = taut_starts(&t, "?");
      outs[out_count] = t;
      abi[n] = 'p';
      s->p = &store[out_count++];
      continue;
    }
    if (taut_starts(&t, "=")) {
      taut_part_of of = taut_next(&t, ':');
      abi[n] = taut_abi(of);
      int neg = taut_starts(&t, "-");
      uint64_t m = 0;
      for (size_t i = 0; i < t.n; i++) m = 10 * m + (uint64_t)(t.p[i] - '0');
      s->i = (int64_t)(neg ? -m : m);
      if (abi[n] == 'w') s->w = (int32_t)s->i;
      continue;
    }
    if (IS_WORD(values)) FAIL("missing");
    V value = PTR(taut_ctor, values)->fields[0];
    values = PTR(taut_ctor, values)->fields[1];
    int null = IS_WORD(value);
    V v = null ? WORD(0) : PTR(taut_ctor, value)->fields[0];
    taut_starts(&t, "?");
    int own = taut_starts(&t, "own:");
    if (taut_starts(&t, "room:")) {
      if (!IS_WORD(v) || (int64_t)v < 0 || (int64_t)v >> 1 > INT32_MAX) FAIL("range");
      if (!taut_whole_slot(t, v, &store[out_count])) FAIL("range");
      room[out_count] = (size_t)(v >> 1);
      if (!(buffer[out_count] = calloc(room[out_count] + 1, 1))) FAIL("range");
      s->p = buffer[out_count];
      abi[n] = 'p';
      slot[++n].p = &store[out_count];
      abi[n] = 'p';
      out_optional[out_count] = 0;
      outs[out_count++] = t;
    } else if (taut_starts(&t, "sized:")) {
      (void)taut_next(&t, ':');
      taut_str text = null ? (taut_str){ 0 } : taut_str_of(v);
      s->p = null ? NULL : text.n ? (void *)(uintptr_t)text.p : (void *)(uintptr_t)"";
      abi[n] = 'p';
      if (!taut_whole_slot(t, WORD(text.n), &slot[++n])) FAIL("range");
      abi[n] = taut_abi(t);
    } else if (taut_part_is(t, "str")) {
      abi[n] = 'p';
      if (null) continue;
      taut_str text = taut_str_of(v);
      if (text.n && memchr(text.p, 0, text.n)) FAIL("text");
      char *z = malloc(text.n + 1);
      if (!z) abort();
      memcpy(z, text.p, text.n);
      z[text.n] = 0;
      copy[copies++] = z;
      s->p = z;
    } else if (t.n > 4 && !memcmp(t.p, "ptr:", 4)) {
      abi[n] = 'p';
      if (null) continue;
      int64_t id = IS_WORD(v) ? (int64_t)v >> 1 : 0;
      LOCK(&taut_foreign);
      taut_handle *h = taut_handle_find(id);
      int same = h && strlen(h->type) == t.n && !memcmp(h->type, t.p, t.n);
      if (same) s->p = h->p;
      UNLOCK(&taut_foreign);
      if (!same) FAIL("closed");
      if (own) {
        for (uint32_t i = 0; i < taken_count; i++) if (taken[i] == id) FAIL("closed");
        taken[taken_count++] = id;
      } else if (c.used_count < FOREIGN_ARGS) c.used[c.used_count++] = id;
    } else {
      abi[n] = taut_abi(t);
      if (abi[n] == 'd') { uint64_t m = taut_low64(v); memcpy(&s->d, &m, 8); }
      else if (!taut_whole_slot(t, v, s)) FAIL("range");
    }
  }
  for (uint32_t i = 0; i < taken_count; i++)
    for (uint32_t k = 0; k < c.used_count; k++) if (taken[i] == c.used[k]) FAIL("closed");
  taut_callee call = taut_foreign_find(c.library, symbol, abi, n + 1), size = NULL;
  if (sized) {
    char first = abi[0];
    abi[0] = taut_abi(length);
    size = taut_foreign_find(c.library, sizer, abi, n + 1);
    abi[0] = first;
  }
  if (!call || (sized && !size)) FAIL("missing");

  if (c.used_count + taken_count) {
    /* Wait until no other thread uses one of the groups, and check again that all pointers are open. */
    LOCK(&taut_foreign);
    for (;;) {
      int waits = 0;
      group_count = 0;
      for (uint32_t i = 0; i < c.used_count + taken_count && !failure; i++) {
        taut_handle *h = taut_handle_find(i < c.used_count ? c.used[i] : taken[i - c.used_count]);
        if (!h) { failure = "closed"; break; }
        int known = 0;
        for (uint32_t k = 0; k < group_count; k++) known |= groups[k] == h->group;
        if (!known) { groups[group_count++] = h->group; waits |= taut_group_busy(h->group); }
      }
      if (failure || !waits) break;
      WAIT(&taut_foreign_idle, &taut_foreign);
    }
    if (failure) { group_count = 0; UNLOCK(&taut_foreign); goto done; }
    if (taut_busy_count + group_count > taut_busy_cap) {
      taut_busy_cap = 2 * taut_busy_cap + FOREIGN_ARGS;
      if (!(taut_busy = realloc(taut_busy, taut_busy_cap * sizeof *taut_busy))) abort();
    }
    for (uint32_t i = 0; i < group_count; i++) taut_busy[taut_busy_count++] = groups[i];
    c.group = groups[0];
    /* What this call makes depends on all of its pointers, so their groups become one. */
    if (group_count > 1) for (size_t i = 0; i < taut_handle_count; i++)
      for (uint32_t k = 1; k < group_count; k++) if (taut_handles[i].group == groups[k]) taut_handles[i].group = c.group;
    UNLOCK(&taut_foreign);
    for (uint32_t i = 0; i < taken_count; i++) taut_close_made_from(taken[i]);
    /* What was made from another argument may have been closed with it. */
    LOCK(&taut_foreign);
    for (uint32_t i = 0; i < c.used_count; i++) if (!taut_handle_find(c.used[i])) failure = "closed";
    for (uint32_t i = 0; i < taken_count && !failure; i++) if (!taut_handle_find(taken[i])) failure = "closed";
    for (uint32_t i = 0; i < taken_count && !failure; i++) {
      taut_handle h = taut_handle_take(taken[i]);
      free(h.type);
      free(h.parent);
    }
    UNLOCK(&taut_foreign);
    if (failure) goto done;
  }

  taut_invoke(call, slot);
  V reply[FOREIGN_ARGS + 1];
  uint32_t replies = 0;
  int missing = 0;
  if (sized) {
    const char *p = slot[0].p;
    taut_invoke(size, slot);
    taut_num bytes;
    taut_num_of(&bytes, taut_slot_whole(length, slot[0]));
    size_t count = bytes.neg || !p ? 0 : bytes.n > 1 ? (size_t)bytes.d[1] << 32 | bytes.d[0] : bytes.n ? bytes.d[0] : 0;
    reply[replies] = !p ? TAUT_NONE : sized == 1 ? taut_value(taut_tag_value_Text, taut_lenient(p, count))
      : taut_value(taut_tag_value_Data, taut_text_copy(p, count, taut_ascii(p, count)));
  } else if (!nothing) reply[replies] = taut_foreign_reply(&c, result, slot[0]);
  if (!nothing) missing |= reply[replies++] == TAUT_NONE && !optional;
  for (uint32_t i = 0; i < out_count; i++) {
    if (buffer[i]) {
      uint64_t used = taut_abi(outs[i]) == 'w' ? (uint32_t)store[i].w : (uint64_t)store[i].i;
      if (used > room[i]) used = room[i];
      reply[replies] = taut_value(taut_tag_value_Data, taut_text_copy(buffer[i], used, taut_ascii(buffer[i], used)));
    } else reply[replies] = taut_foreign_reply(&c, outs[i], store[i]);
    missing |= reply[replies++] == TAUT_NONE && !out_optional[i];
  }
  if (missing) {
    failure = "null";
    for (uint32_t i = 0; i < replies; i++) if (reply[i] != TAUT_NONE) taut_drop(reply[i]);
    for (uint32_t i = c.made_count; i-- > 0;) {
      LOCK(&taut_foreign);
      taut_handle h = taut_handle_take(c.made[i]);
      UNLOCK(&taut_foreign);
      taut_handle_close(h);
    }
  } else {
    *out = WORD(taut_tag_nil);
    while (replies-- > 0) *out = taut_cons(reply[replies] == TAUT_NONE ? WORD(taut_tag_value_Null) : reply[replies], *out);
  }
done:
#undef FAIL
  if (group_count) {
    LOCK(&taut_foreign);
    for (uint32_t i = 0; i < group_count; i++) taut_group_leave(groups[i]);
    WAKE(&taut_foreign_idle);
    UNLOCK(&taut_foreign);
  }
  for (uint32_t i = 0; i < copies; i++) free(copy[i]);
  for (uint32_t i = 0; i < FOREIGN_ARGS; i++) free(buffer[i]);
  return failure;
}
