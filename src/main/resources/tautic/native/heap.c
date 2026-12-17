/* Each worker has a private heap. Trace only between effect
 * requests and between fold steps, when no generated stack frame is live. */
typedef struct taut_block {
  struct taut_block *next, *pending;
  size_t bytes, count;
  void *owner;
  int marked;
  max_align_t alignment;
} taut_block;
static _Thread_local taut_block *taut_heap, *taut_pending;
static _Thread_local size_t taut_bytes, taut_threshold = 262144;

static void* taut_alloc(size_t bytes) {
  if (bytes > SIZE_MAX - sizeof(taut_block)) abort();
  taut_block *b = calloc(1, sizeof(*b) + bytes);
  if (!b) { fputs("Tautic: out of memory\n", stderr); abort(); }
  b->owner = &taut_heap;
  b->bytes = sizeof(*b) + bytes;
  b->next = taut_heap;
  taut_heap = b;
  taut_bytes += b->bytes;
  return b + 1;
}
static char* taut_copy(const char *p, size_t n) {
  char *s = taut_alloc(n + 1);
  memcpy(s, p, n);
  return s;
}
static int taut_mark(const void *data, size_t count) {
  if (!data) return 0;
  taut_block *b = (taut_block *)data - 1;
  if (b->owner != &taut_heap || b->marked) return 0;
  b->marked = 1;
  if (count) {
    b->count = count;
    b->pending = taut_pending;
    taut_pending = b;
  }
  return 1;
}
static void taut_trace(taut_val_t v) {
  if (v.owned) taut_mark(v.s, 0);
  if (v.fields) taut_mark(v.fields, v.arity);
  if (v.clo && taut_mark(v.clo, 0)) {
    taut_mark(v.clo->env, v.clo->env_len);
    taut_mark(v.clo->applied, v.clo->applied_len);
  }
}
static void taut_sweep(void) {
  while (taut_pending) {
    taut_block *b = taut_pending;
    taut_pending = b->pending;
    taut_val_t *values = (taut_val_t *)(b + 1);
    for (size_t i = 0; i < b->count; i++) taut_trace(values[i]);
  }
  taut_block **link = &taut_heap;
  while (*link) {
    taut_block *b = *link;
    if (b->marked) { b->marked = 0; link = &b->next; }
    else { *link = b->next; taut_bytes -= b->bytes; free(b); }
  }
  taut_threshold = taut_bytes * 2 + 262144;
}
static void taut_collect(taut_val_t io, taut_val_t args, taut_val_t acc) {
  if (taut_bytes < taut_threshold) return;
  taut_trace(io);
  taut_trace(args);
  taut_trace(acc);
  taut_sweep();
}
