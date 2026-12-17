/* Child heaps may reference the frozen parent heap, never the reverse.
 * Copy only the UTF-8 outcome across the join boundary. */
static _Thread_local const char *taut_failure;
#ifdef _WIN32
typedef SRWLOCK taut_lock;
#define TAUT_LOCK_INIT SRWLOCK_INIT
#define READ_LOCK(l) AcquireSRWLockShared(&(l))
#define READ_UNLOCK(l) ReleaseSRWLockShared(&(l))
#define WRITE_LOCK(l) AcquireSRWLockExclusive(&(l))
#define WRITE_UNLOCK(l) ReleaseSRWLockExclusive(&(l))
#else
typedef pthread_rwlock_t taut_lock;
#define TAUT_LOCK_INIT PTHREAD_RWLOCK_INITIALIZER
#define READ_LOCK(l) pthread_rwlock_rdlock(&(l))
#define READ_UNLOCK(l) pthread_rwlock_unlock(&(l))
#define WRITE_LOCK(l) pthread_rwlock_wrlock(&(l))
#define WRITE_UNLOCK(l) pthread_rwlock_unlock(&(l))
#endif
static taut_lock taut_fs = TAUT_LOCK_INIT;
static taut_lock taut_stdin = TAUT_LOCK_INIT, taut_stdout = TAUT_LOCK_INIT;

/* Compare/replace already holds the lock across its read and publication.
 * Plain replacements only take it once their private file is complete. */
static int taut_publish(const char *tmp, const char *path, int shared) {
  int ok = 0;
  if (shared) WRITE_LOCK(taut_fs);
  if (!shared || !taut_stopped(taut_cancel)) {
#ifdef _WIN32
    ok = MoveFileExA(tmp, path, MOVEFILE_REPLACE_EXISTING) != 0;
#else
    ok = rename(tmp, path) == 0;
#endif
  }
  if (shared) WRITE_UNLOCK(taut_fs);
  return ok;
}

typedef struct taut_dispatch taut_dispatch;
typedef struct {
  taut_dispatch *pool;
  taut_val_t task;
  int argc;
  char **argv;
  taut_stop *stop;
  char *text;
  int failed;
#ifdef _WIN32
  HANDLE thread;
#else
  pthread_t thread;
#endif
} taut_job;

static taut_val_t taut_run_appio(taut_val_t, int, char**);
typedef struct { size_t next, end, cap, active; } taut_chunk;
struct taut_dispatch {
  taut_lock lock;
  taut_job *jobs;
  taut_chunk *chunks;
  size_t cursor, count;
};

static void taut_perform(taut_job *job) {
  taut_failure = NULL;
  taut_val_t action = taut_apply(job->task, taut_ctor0(TAUT_TAG_UNIT));
  taut_val_t value = taut_run_appio(action, job->argc, job->argv);
  job->failed = taut_failure != NULL;
  const char *text = job->failed ? taut_failure : value.s;
  if (text) {
    size_t n = strlen(text) + 1;
    job->text = malloc(n);
    if (!job->text) abort();
    memcpy(job->text, text, n);
  }
}

#ifdef _WIN32
static unsigned __stdcall taut_worker(void *ptr) {
#else
static void *taut_worker(void *ptr) {
#endif
  taut_job *job = ptr;
  taut_cancel = job->stop;
  if (taut_stopped(taut_cancel)) return 0;
  taut_dispatch *pool = job->pool;
  if (!pool) taut_perform(job);
  else while (!taut_stopped(taut_cancel)) {
    WRITE_LOCK(pool->lock);
    size_t g = pool->cursor;
    taut_chunk *q = NULL;
    do {
      taut_chunk *candidate = &pool->chunks[g];
      g = (g + 1) % pool->count;
      if (candidate->next < candidate->end && candidate->active < candidate->cap) {
        q = candidate;
        break;
      }
    } while (g != pool->cursor);
    if (!q || taut_stopped(taut_cancel)) {
      WRITE_UNLOCK(pool->lock);
      break;
    }
    pool->cursor = g;
    ++q->active;
    taut_job *current = &pool->jobs[q->next++];
    WRITE_UNLOCK(pool->lock);
    taut_perform(current);
    /* Only the copied UTF-8 reply survives reuse of this worker. */
    taut_sweep();
    WRITE_LOCK(pool->lock);
    --q->active;
    WRITE_UNLOCK(pool->lock);
  }
  taut_sweep();
  return 0;
}

static taut_val_t taut_parallel(taut_val_t prog, int argc, char **argv) {
  taut_val_t width = prog.fields[0], xs = prog.fields[1];
  taut_val_t values = taut_ctor0(TAUT_TAG_LIST_NIL);
  const char *error = NULL;
  size_t index = 0;
  if (width.s || width.i < 1 || width.i > 64) error = "width";
  taut_val_t specs = prog.fields[3];
  int dynamic = specs.tag == TAUT_TAG_LIST_CONS;
  taut_dispatch pool = { .lock = TAUT_LOCK_INIT };
  size_t total = 0, capacity = 0;
  if (!error && dynamic) {
    for (taut_val_t p = specs; p.tag == TAUT_TAG_LIST_CONS; p = p.fields[1]) ++pool.count;
    for (taut_val_t p = xs; p.tag == TAUT_TAG_LIST_CONS; p = p.fields[1]) ++total;
    pool.chunks = calloc(pool.count, sizeof(taut_chunk));
    pool.jobs = calloc(total, sizeof(taut_job));
    if (!pool.chunks || (total && !pool.jobs)) abort();
    size_t offset = 0;
    for (size_t g = 0; g < pool.count; ++g, specs = specs.fields[1]) {
      taut_val_t *pair = specs.fields[0].fields;
      if (pair[0].s || pair[0].i < 1 || (uint64_t)pair[0].i > total - offset ||
          pair[1].s || pair[1].i < 1 || pair[1].i > 64) { error = "width"; break; }
      pool.chunks[g] = (taut_chunk){offset, offset + pair[0].i, pair[1].i, 0};
      capacity += pair[0].i < pair[1].i ? pair[0].i : pair[1].i;
      offset += pair[0].i;
    }
    if (offset != total) error = "width";
  }
  while (!error && xs.tag == TAUT_TAG_LIST_CONS) {
    taut_stop stop = 0;
    taut_job jobs[64] = {0};
    if (dynamic) {
      for (size_t i = 0; i < total; ++i, xs = xs.fields[1]) {
        pool.jobs[i].task = xs.fields[0];
        pool.jobs[i].argc = argc;
        pool.jobs[i].argv = argv;
      }
    }
    int count = 0;
    while (count < width.i && (dynamic ? (size_t)count < capacity : xs.tag == TAUT_TAG_LIST_CONS)) {
      taut_job *j = &jobs[count];
      if (dynamic) j->pool = &pool;
      else {
        j->task = xs.fields[0];
        j->argc = argc;
        j->argv = argv;
        xs = xs.fields[1];
      }
      j->stop = &stop;
#ifdef _WIN32
      j->thread = (HANDLE)_beginthreadex(NULL,0,taut_worker,j,0,NULL);
      if (!j->thread) {
#else
      if (pthread_create(&j->thread,NULL,taut_worker,j)) {
#endif
        error = "worker";
        taut_stop_all(&stop);
        break;
      }
      ++count;
    }
    for (int i = 0; i < count; ++i) {
      taut_job *j = &jobs[i];
#ifdef _WIN32
      if (WaitForSingleObject(j->thread, INFINITE) != WAIT_OBJECT_0) abort();
      CloseHandle(j->thread);
#else
      if (pthread_join(j->thread,NULL)) abort();
#endif
    }
    size_t replies = dynamic ? total : (size_t)count;
    for (size_t i = 0; i < replies; ++i, ++index) {
      taut_job *j = dynamic ? &pool.jobs[i] : &jobs[i];
      if (!error && j->failed) {
        size_t cap = strlen(j->text) + 48;
        char *msg = taut_alloc(cap);
        snprintf(msg, cap, "child:%zu:%s", index, j->text);
        error = msg;
      } else if (!error && j->text) {
        taut_val_t pair[] = {taut_owned(taut_copy(j->text, strlen(j->text))), values};
        values = taut_ctor(TAUT_TAG_LIST_CONS, 2, pair);
      }
      free(j->text);
    }
  }
  if (dynamic && pool.chunks) {
#ifndef _WIN32
    pthread_rwlock_destroy(&pool.lock);
#endif
    free(pool.jobs);
    free(pool.chunks);
  }
  taut_val_t ordered = taut_ctor0(TAUT_TAG_LIST_NIL);
  if (error) ordered = taut_owned(taut_copy(error, strlen(error)));
  else while (values.tag == TAUT_TAG_LIST_CONS) {
    taut_val_t pair[] = {values.fields[0], ordered};
    ordered = taut_ctor(TAUT_TAG_LIST_CONS, 2, pair);
    values = values.fields[1];
  }
  taut_val_t reply = taut_ctor(error ? TAUT_TAG_LEFT : TAUT_TAG_RIGHT, 1, &ordered);
  return taut_apply(prog.fields[2], reply);
}
