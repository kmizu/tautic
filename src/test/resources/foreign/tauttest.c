/* A small C library for Foreign.taut. It writes down what it opens and closes. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#include <unistd.h>
#define API
#endif

typedef struct { char name[16]; int open, busy; } box;
static char written[4096];
static int loud;
static void note(const char *what, box *b) {
  strcat(strcat(strcat(written, what), b->name), " ");
  if (loud) fprintf(stderr, "%s%s ", what, b->name);
}
static box *make(const char *name) {
  box *b = calloc(1, sizeof *b);
  strncpy(b->name, name, 15);
  b->open = 1;
  note("+", b);
  return b;
}
API const char *tt_written(void) { return written; }
API void tt_forget(void) { written[0] = 0; }
/* From now on the notes also go to the standard error output. */
API void tt_loud(void) { loud = 1; }
API box *tt_new(const char *name) { return *name ? make(name) : NULL; }
API int tt_open(const char *name, box **out) { *out = *name ? make(name) : NULL; return *name ? 0 : 7; }
API int tt_two(box **a, box **b) { *a = make("half"); *b = NULL; return 0; }
API int tt_from(box *a, box *b, const char *name, box **out) { *out = make(name); return a->open + b->open; }
API const char *tt_name(box *b) { return b->open ? b->name : "not open"; }
API void tt_close(box *b) {
  if (!b->open) abort();
  b->open = 0;
  note("-", b);
  free(b);
}
API int tt_is_null(box *b, const char *text, const void *data, int n) { return (b == NULL) + 2 * (text == NULL) + 4 * (data == NULL) + 8 * n; }

API int32_t tt_i32(int32_t n) { return n; }
API uint32_t tt_u32(uint32_t n) { return n; }
API int64_t tt_i64(int64_t n) { return n; }
API uint64_t tt_u64(uint64_t n) { return n; }
API long tt_long(long n) { return n; }
API size_t tt_size(size_t n) { return n; }
API double tt_half(double x) { return x / 2; }
API void tt_outs(int32_t *a, uint32_t *b, int64_t *c, uint64_t *d, double *e, const char **f, const char **g) {
  *a = -1; *b = UINT32_MAX; *c = INT64_MIN; *d = UINT64_MAX; *e = 0.1; *f = "caf\xc3\xa9"; *g = NULL;
}
/* Many arguments of different types, some of them on the stack. */
API double tt_many(int a, double b, int64_t c, double d, uint32_t e, double f, int g, int64_t h, int i, double j) {
  return a + 10 * b + 100 * c + 1000 * d + 10000 * e + 100000 * f + 1e6 * g + 1e7 * h + 1e8 * i + 1e9 * j;
}
API int tt_sum(const unsigned char *data, int n) { int s = 0; while (n-- > 0) s += *data++; return s; }
API int tt_repeat(const char *text, size_t n, unsigned char *to, size_t *size) {
  size_t used = 0;
  while (used + n <= *size && used < 3 * n) { memcpy(to + used, text, n); used += n; }
  *size = used;
  return used == 3 * n;
}
API const void *tt_part(const char *text, int from) { return from < 0 ? NULL : text + from; }
static const char bytes[] = { 'a', 0, (char)255, 'z' };
API const void *tt_bytes(int n) { return n < 0 ? NULL : bytes; }
API int tt_bytes_length(int n) { return n < 0 ? 0 : n; }
/* 1 if another thread was here with the same box. */
API int tt_alone(box *b) {
  int crowded = b->busy;
  b->busy = 1;
#ifndef _WIN32
  usleep(3000);
#endif
  crowded |= b->busy != 1;
  b->busy = 0;
  return crowded;
}
