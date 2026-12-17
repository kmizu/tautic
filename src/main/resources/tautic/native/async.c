/* Only the parent touches the managed heap. Children own their FILE and
 * scratch storage and check for sibling cancellation between reads. */
#ifdef _WIN32
#include <process.h>
typedef volatile LONG taut_stop;
static int taut_stopped(taut_stop *s) { return InterlockedCompareExchange(s, 0, 0); }
static void taut_stop_all(taut_stop *s) { InterlockedExchange(s, 1); }
#else
#include <pthread.h>
#include <stdatomic.h>
typedef atomic_int taut_stop;
static int taut_stopped(taut_stop *s) { return atomic_load(s); }
static void taut_stop_all(taut_stop *s) { atomic_store(s, 1); }
#endif
static _Thread_local taut_stop *taut_cancel;
typedef struct {
  const char *path;
  taut_stop *stop;
  char *data;
  size_t size;
} taut_reader;

#ifdef _WIN32
static unsigned __stdcall taut_read_child(void *ptr) {
#else
static void *taut_read_child(void *ptr) {
#endif
  taut_reader *job = ptr;
  FILE *f = NULL;
  char *buf = NULL;
  size_t n = 0;
  if (taut_stopped(job->stop)) return 0;
#ifndef _WIN32
  struct stat st;
  if (stat(job->path, &st) || !S_ISREG(st.st_mode)) goto fail;
#endif
  f = taut_input(job->path);
  if (!f) goto fail;
  size_t cap = 8192;
  buf = malloc(cap);
  if (!buf) goto fail;
  while (!taut_stopped(job->stop) && !(taut_cancel && taut_stopped(taut_cancel))) {
    if (n == cap) {
      if (cap > SIZE_MAX/2) goto fail;
      char *grown = realloc(buf, cap *= 2);
      if (!grown) goto fail;
      buf = grown;
    }
    size_t got = fread(buf+n, 1, cap-n < 8192 ? cap-n : 8192, f);
    n += got;
    if (ferror(f)) goto fail;
    if (feof(f)) {
      if (!taut_text(buf, n)) goto fail;
      int error = fclose(f);
      f = NULL;
      if (error) goto fail;
      job->data = buf;
      job->size = n;
      return 0;
    }
  }
fail:
  taut_stop_all(job->stop);
  if (f) fclose(f);
  free(buf);
  return 0;
}

static taut_val_t taut_read_both(const char *a, const char *b) {
  taut_stop stop = 0;
  taut_reader jobs[2] = {{a, &stop, NULL, 0}, {b, &stop, NULL, 0}};
#ifdef _WIN32
  HANDLE threads[2];
#else
  pthread_t threads[2];
#endif
  int started = 0;
  if (taut_cancel) {
    taut_read_child(jobs);
    if (!taut_stopped(&stop)) taut_read_child(jobs+1);
  } else for (; started < 2; ++started) {
#ifdef _WIN32
    threads[started] = (HANDLE)_beginthreadex(NULL, 0, taut_read_child, jobs+started, 0, NULL);
    if (!threads[started]) break;
#else
    if (pthread_create(threads+started, NULL, taut_read_child, jobs+started)) break;
#endif
  }
  if (!taut_cancel && started < 2) taut_stop_all(&stop);
  for (int i = 0; i < started; ++i) {
#ifdef _WIN32
    if (WaitForSingleObject(threads[i], INFINITE) != WAIT_OBJECT_0) abort();
    CloseHandle(threads[i]);
#else
    if (pthread_join(threads[i], NULL)) abort();
#endif
  }
  taut_val_t reply = taut_ctor0(TAUT_TAG_OPT_NONE);
  if (!taut_stopped(&stop)) {
    taut_val_t values[2];
    for (int i = 0; i < 2; ++i)
      values[i] = taut_owned(taut_copy(jobs[i].data, jobs[i].size));
    reply = taut_some(taut_ctor(TAUT_TAG_PAIR, 2, values));
  }
  free(jobs[0].data);
  free(jobs[1].data);
  return reply;
}
