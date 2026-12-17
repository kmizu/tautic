/* Single producer and single consumer per mailbox. No worker touches the GC. */
typedef struct {
#ifdef _WIN32
  CRITICAL_SECTION mutex;
  CONDITION_VARIABLE wake;
  HANDLE thread;
#else
  pthread_mutex_t mutex;
  pthread_cond_t wake;
  pthread_t thread;
#endif
  const char *path;
  taut_stop *stop;
  char *slots[4];
  int head, count, done;
  const char *error;
} taut_channel;

#ifdef _WIN32
#define GROUP_LOCK(q) EnterCriticalSection(&(q)->mutex)
#define GROUP_UNLOCK(q) LeaveCriticalSection(&(q)->mutex)
#define GROUP_WAIT(q) SleepConditionVariableCS(&(q)->wake, &(q)->mutex, INFINITE)
#define GROUP_SIGNAL(q) WakeAllConditionVariable(&(q)->wake)
#else
#define GROUP_LOCK(q) pthread_mutex_lock(&(q)->mutex)
#define GROUP_UNLOCK(q) pthread_mutex_unlock(&(q)->mutex)
#define GROUP_WAIT(q) pthread_cond_wait(&(q)->wake, &(q)->mutex)
#define GROUP_SIGNAL(q) pthread_cond_broadcast(&(q)->wake)
#endif

/* Inside a parallel worker there is no producer thread or mailbox.
 * The worker folds the same decoded lines on its own managed heap. */
static const char *taut_scan(taut_channel *q, taut_val_t *io, taut_val_t *args, taut_val_t *acc) {
  const char *error = "read:";
  FILE *f = NULL;
  char *line = malloc(65537);
  size_t n = 0;
#ifndef _WIN32
  struct stat st;
  if (stat(q->path, &st) || !S_ISREG(st.st_mode)) goto finish;
#endif
  if (!line || !(f = taut_input(q->path))) goto finish;
  while (!taut_stopped(q->stop)) {
    int c = fgetc(f);
    if (ferror(f) || !c) break;
    if (c == EOF && !n) { error = NULL; break; }
    if (c != '\n' && c != EOF) {
      if (n == 65536) { error = "line:"; break; }
      line[n++] = (char)c;
      continue;
    }
    if (c == '\n' && n && line[n-1] == '\r') --n;
    if (!taut_text(line,n)) break;
    line[n] = 0;
    if (io) {
      taut_collect(*io, *args, *acc);
      taut_val_t fn = taut_apply(io->fields[3], *acc);
      taut_val_t result = taut_apply(fn, taut_owned(taut_copy(line,n)));
      if (result.tag != TAUT_TAG_OPT_SOME) { error = "stop:"; break; }
      *acc = result.fields[0];
      n = 0;
      if (c == EOF) { error = NULL; break; }
      continue;
    }
    GROUP_LOCK(q);
    while (q->count == 4 && !taut_stopped(q->stop)) GROUP_WAIT(q);
    if (taut_stopped(q->stop)) { GROUP_UNLOCK(q); break; }
    char *copy = malloc(n+1);
    if (!copy) { GROUP_UNLOCK(q); break; }
    memcpy(copy,line,n+1);
    q->slots[(q->head+q->count)%4] = copy;
    q->count++;
    GROUP_SIGNAL(q);
    GROUP_UNLOCK(q);
    n = 0;
    if (c == EOF) { error = NULL; break; }
  }
finish:
  free(line);
  if (f && fclose(f)) error = "read:";
  return error;
}

#ifdef _WIN32
static unsigned __stdcall taut_produce(void *arg) {
#else
static void *taut_produce(void *arg) {
#endif
  taut_channel *q = arg;
  const char *error = taut_scan(q, NULL, NULL, NULL);
  GROUP_LOCK(q);
  q->error = error;
  q->done = 1;
  GROUP_SIGNAL(q);
  GROUP_UNLOCK(q);
  return 0;
}

static taut_val_t taut_group(taut_val_t io, taut_val_t args) {
  taut_val_t xs = io.fields[0], width = io.fields[1], acc = io.fields[2];
  const char *reason = NULL, *path = "";
  if (width.s || width.i < 1 || width.i > 64) reason = "width";
  while (!reason && xs.tag == TAUT_TAG_LIST_CONS) {
    if (taut_cancel) {
      taut_channel q = {0};
      path = q.path = xs.fields[0].s;
      q.stop = taut_cancel;
      reason = taut_scan(&q, &io, &args, &acc);
      xs = xs.fields[1];
      continue;
    }
    taut_stop stop = 0;
    taut_channel channels[64] = {0};
    int started = 0, initialized = 0;
    while (started < width.i && xs.tag == TAUT_TAG_LIST_CONS) {
      taut_channel *q = &channels[started];
      q->path = xs.fields[0].s;
      q->stop = &stop;
      xs = xs.fields[1];
#ifdef _WIN32
      InitializeCriticalSection(&q->mutex);
      InitializeConditionVariable(&q->wake);
      ++initialized;
      q->thread = (HANDLE)_beginthreadex(NULL,0,taut_produce,q,0,NULL);
      if (!q->thread) break;
#else
      if (pthread_mutex_init(&q->mutex,NULL)) break;
      if (pthread_cond_init(&q->wake,NULL)) { pthread_mutex_destroy(&q->mutex); break; }
      ++initialized;
      if (pthread_create(&q->thread,NULL,taut_produce,q)) break;
#endif
      ++started;
    }
    if (started < width.i && channels[started].path) {
      reason = "start:";
      path = channels[started].path;
    }
    for (int i = 0; i < started && !reason; ++i) {
      taut_channel *q = &channels[i];
      path = q->path;
      for (;;) {
        GROUP_LOCK(q);
        while (!q->count && !q->done) GROUP_WAIT(q);
        if (!q->count) { reason = q->error; GROUP_UNLOCK(q); break; }
        char *line = q->slots[q->head];
        q->head = (q->head+1)%4;
        --q->count;
        GROUP_SIGNAL(q);
        GROUP_UNLOCK(q);
        taut_collect(io,args,acc);
        taut_val_t fn = taut_apply(io.fields[3],acc);
        taut_val_t result = taut_apply(fn,taut_owned(taut_copy(line,strlen(line))));
        free(line);
        if (result.tag != TAUT_TAG_OPT_SOME) { reason = "stop:"; break; }
        acc = result.fields[0];
      }
    }
    taut_stop_all(&stop);
    for (int i = 0; i < started; ++i) {
      taut_channel *q = &channels[i];
      GROUP_LOCK(q);
      GROUP_SIGNAL(q);
      GROUP_UNLOCK(q);
    }
    for (int i = 0; i < initialized; ++i) {
      taut_channel *q = &channels[i];
#ifdef _WIN32
      if (i < started) {
        if (WaitForSingleObject(q->thread,INFINITE) != WAIT_OBJECT_0) abort();
        CloseHandle(q->thread);
      }
      DeleteCriticalSection(&q->mutex);
#else
      if (i < started && pthread_join(q->thread,NULL)) abort();
      pthread_cond_destroy(&q->wake);
      pthread_mutex_destroy(&q->mutex);
#endif
      for (int j = 0; j < q->count; ++j) free(q->slots[(q->head+j)%4]);
    }
  }
  if (reason) acc = taut_str_concat(taut_str(reason),taut_str(path));
  return taut_ctor(reason ? TAUT_TAG_LEFT : TAUT_TAG_RIGHT,1,&acc);
}
