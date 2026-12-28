/* Threads, files and text encoding on POSIX and Windows. */
#include <fcntl.h>
#include <sys/stat.h>
#ifdef _WIN32
#include <direct.h>
#include <io.h>
#include <process.h>
#include <shellapi.h>
/* windows.h defines TEXT for string literals. Restore the accessor from text.c. */
#undef TEXT
#define TEXT(v) PTR(taut_text, v)
typedef HANDLE taut_thread;
typedef SRWLOCK taut_lock;
typedef CONDITION_VARIABLE taut_cond;
#define TAUT_LOCK_INIT SRWLOCK_INIT
#define TAUT_COND_INIT CONDITION_VARIABLE_INIT
#define READ_LOCK(l) AcquireSRWLockShared(l)
#define READ_UNLOCK(l) ReleaseSRWLockShared(l)
#define LOCK(l) AcquireSRWLockExclusive(l)
#define UNLOCK(l) ReleaseSRWLockExclusive(l)
#define WAIT(c, l) SleepConditionVariableSRW(c, l, INFINITE, 0)
#define WAKE(c) WakeAllConditionVariable(c)
#define TAUT_THREAD unsigned __stdcall
#define GETC(f) _fgetc_nolock(f)
#define READ(f, to, n) _read(_fileno(f), to, n)
/* Moves to a place. 0 if that works. Only for files that READ reads. */
#define SEEK(f, at) (_lseeki64(_fileno(f), at, SEEK_SET) < 0)
#else
#include <dirent.h>
#include <pthread.h>
#include <time.h>
#include <unistd.h>
typedef pthread_t taut_thread;
typedef pthread_mutex_t taut_lock;
typedef pthread_cond_t taut_cond;
#define TAUT_LOCK_INIT PTHREAD_MUTEX_INITIALIZER
#define TAUT_COND_INIT PTHREAD_COND_INITIALIZER
#define LOCK(l) pthread_mutex_lock(l)
#define UNLOCK(l) pthread_mutex_unlock(l)
#define WAIT(c, l) pthread_cond_wait(c, l)
#define WAKE(c) pthread_cond_broadcast(c)
#define TAUT_THREAD void *
#define GETC(f) getc_unlocked(f)
#define READ(f, to, n) read(fileno(f), to, n)
#define SEEK(f, at) (lseek(fileno(f), at, SEEK_SET) < 0)
#endif

/* Recursion depth follows the size of the data, so every thread that runs the program
 * reserves a large stack. */
static int taut_spawn(taut_thread *t, TAUT_THREAD (*run)(void *), void *arg, size_t stack) {
#ifdef _WIN32
  *t = (HANDLE)_beginthreadex(NULL, (unsigned)stack, run, arg, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
  return *t != 0;
#else
  pthread_attr_t attr;
  if (pthread_attr_init(&attr)) return 0;
  int ok = !pthread_attr_setstacksize(&attr, stack) && !pthread_create(t, &attr, run, arg);
  pthread_attr_destroy(&attr);
  return ok;
#endif
}
/* Lets a thread end by itself. The end of the program does not wait for it. */
static void taut_detach(taut_thread t) {
#ifdef _WIN32
  CloseHandle(t);
#else
  pthread_detach(t);
#endif
}
static void taut_join(taut_thread t) {
#ifdef _WIN32
  if (WaitForSingleObject(t, INFINITE) != WAIT_OBJECT_0) abort();
  CloseHandle(t);
#else
  if (pthread_join(t, NULL)) abort();
#endif
}

/* Unpredictable enough for the order of a hash table. */
static uint64_t taut_random(void) {
#ifdef _WIN32
  LARGE_INTEGER t;
  QueryPerformanceCounter(&t);
  uint64_t v = (uint64_t)t.QuadPart ^ (uint64_t)GetCurrentProcessId() << 32;
#else
  struct timespec t;
  clock_gettime(CLOCK_REALTIME, &t);
  uint64_t v = 0;
  int fd = open("/dev/urandom", O_RDONLY);
  if (fd < 0 || read(fd, &v, sizeof v) != sizeof v) v = (uint64_t)t.tv_nsec ^ (uint64_t)getpid() << 32;
  if (fd >= 0) close(fd);
#endif
  return v ^ VAL(&v);
}

typedef _Atomic int taut_stop;
/* Set in the threads of a parallel group. */
static _Thread_local taut_stop *taut_cancel;
static int taut_cancelled(void) { return taut_cancel && *taut_cancel; }

/* The length of the character at p, or 0 if it is not valid UTF-8. */
static size_t taut_char(const unsigned char *p, size_t n) {
  unsigned c = p[0];
  if (c < 0x80) return 1;
  if (c < 0xc2 || c > 0xf4) return 0;
  size_t len = c < 0xe0 ? 2 : c < 0xf0 ? 3 : 4;
  if (n < len || (c == 0xe0 && p[1] < 0xa0) || (c == 0xed && p[1] >= 0xa0) ||
      (c == 0xf0 && p[1] < 0x90) || (c == 0xf4 && p[1] >= 0x90)) return 0;
  for (size_t i = 1; i < len; i++) if ((p[i] & 0xc0) != 0x80) return 0;
  return len;
}
static int taut_valid(const char *p, size_t n) {
  if (taut_ascii(p, n)) return 1;
  for (size_t i = 0, k; i < n; i += k) if (!(k = taut_char((const unsigned char *)p + i, n - i))) return 0;
  return 1;
}
static int taut_valid_str(taut_str s) { return s.ascii || taut_valid(s.p, s.n); }
/* Replaces each malformed sequence with U+FFFD. */
static V taut_lenient(const char *s, size_t n) {
  if (taut_valid(s, n)) return taut_text_of(s, n);
  const unsigned char *p = (const unsigned char *)s;
  taut_text *t = taut_text_new(3 * n, 0);
  size_t used = 0;
  for (size_t i = 0; i < n;) {
    size_t k = taut_char(p + i, n - i);
    if (k) memcpy(t->bytes + used, p + i, k);
    else {
      memcpy(t->bytes + used, "\xef\xbf\xbd", 3);
      unsigned c = p[i];
      size_t want = c < 0xc2 || c > 0xf4 ? 1 : c < 0xe0 ? 2 : c < 0xf0 ? 3 : 4;
      for (k = 1; k < want && i + k < n && (p[i + k] & 0xc0) == 0x80; k++)
        if (k == 1 && ((c == 0xe0 && p[i + 1] < 0xa0) || (c == 0xed && p[i + 1] >= 0xa0) ||
            (c == 0xf0 && p[i + 1] < 0x90) || (c == 0xf4 && p[i + 1] >= 0x90))) break;
      used += 3;
      i += k;
      continue;
    }
    used += k;
    i += k;
  }
  t->len = used;
  return VAL(t);
}
static void taut_print(FILE *out, V v) {
  taut_str s = taut_str_of(v);
  const char *p = s.p;
  size_t n = s.n;
  if (taut_valid_str(s)) { fwrite(p, 1, n, out); return; }
  for (size_t i = 0, k; i < n; i += k) {
    k = taut_char((const unsigned char *)p + i, n - i);
    if (k) fwrite(p + i, 1, k, out);
    else { fputc('?', out); k = 3; }
  }
}

#ifdef _WIN32
/* UTF-8 text for a wide string. */
static char *taut_narrow(const wchar_t *wide) {
  int size = WideCharToMultiByte(CP_UTF8, 0, wide, -1, NULL, 0, NULL, NULL);
  char *s = malloc((size_t)size);
  if (!s) abort();
  WideCharToMultiByte(CP_UTF8, 0, wide, -1, s, size, NULL, NULL);
  return s;
}
typedef wchar_t taut_path_char;
#define TAUT_PATH(s) L##s
#define taut_rename(a, b) (MoveFileExW(a, b, MOVEFILE_REPLACE_EXISTING) != 0)
#define taut_mkdir(p) _wmkdir(p)
#define taut_unlink(p) _wunlink(p)
#else
typedef char taut_path_char;
#define TAUT_PATH(s) s
#define taut_rename(a, b) (rename(a, b) == 0)
#define taut_mkdir(p) mkdir(p, 0777)
#define taut_unlink(p) unlink(p)
#endif
/* A path for the system with `suffix` appended, or NULL. */
static taut_path_char *taut_path(V v, const char *suffix) {
  taut_str s = taut_str_of(v);
  const char *p = s.p;
  size_t n = s.n, m = strlen(suffix) + 1;
  if (!n || memchr(p, 0, n) || !taut_valid_str(s)) return NULL;
#ifdef _WIN32
  int w = MultiByteToWideChar(CP_UTF8, 0, p, (int)n, NULL, 0);
  wchar_t *out = malloc(((size_t)w + m) * sizeof(wchar_t));
  if (!out) abort();
  MultiByteToWideChar(CP_UTF8, 0, p, (int)n, out, w);
  for (size_t i = 0; i < m; i++) out[(size_t)w + i] = (wchar_t)suffix[i];
#else
  char *out = malloc(n + m);
  if (!out) abort();
  memcpy(out, p, n);
  memcpy(out + n, suffix, m);
#endif
  return out;
}
static FILE *taut_open(V name, int regular) {
  taut_path_char *path = taut_path(name, "");
  if (!path) return NULL;
  FILE *f = NULL;
#ifdef _WIN32
  (void)regular;
  HANDLE h = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL,
                         OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
  if (h != INVALID_HANDLE_VALUE) {
    int fd = _open_osfhandle((intptr_t)h, _O_RDONLY | _O_BINARY);
    if (fd == -1) CloseHandle(h);
    else if (!(f = _fdopen(fd, "rb"))) _close(fd);
  }
#else
  struct stat st;
  if (!regular || (!stat(path, &st) && S_ISREG(st.st_mode))) f = fopen(path, "rb");
#endif
  free(path);
  return f;
}
/* The bytes of a file, or NULL. */
static taut_text *taut_load(V name, taut_stop *stop) {
  FILE *f = taut_open(name, 1);
  if (!f) return NULL;
  long size = fseek(f, 0, SEEK_END) ? -1 : ftell(f);
  if (size >= 0) rewind(f);
  /* One more byte, so that the end of the file is seen without growing. */
  taut_text *t = taut_text_new(0, size > 0 ? (size_t)size + 1 : 4096);
  size_t cap = taut_text_room(t), n = 0;
  int ok = 0;
  while (!(stop && *stop) && !taut_cancelled()) {
    if (n == cap) {
      taut_text *more = taut_text_new(0, cap * 2);
      memcpy(more->bytes, t->bytes, n);
      taut_release(t);
      t = more;
      cap = taut_text_room(t);
    }
    n += fread(t->bytes + n, 1, cap - n, f);
    if (ferror(f)) break;
    if (feof(f)) { ok = 1; break; }
  }
  if (fclose(f)) ok = 0;
  if (!ok) { taut_release(t); return NULL; }
  t->len = n;
  t->head.tag |= (uint16_t)taut_ascii(t->bytes, n);
  return t;
}
/* The whole file as text, or TAUT_NONE. */
static V taut_slurp(V name, int allow_nul, taut_stop *stop) {
  taut_text *t = taut_load(name, stop);
  if (!t) return TAUT_NONE;
  if (taut_valid(t->bytes, t->len) && (allow_nul || !memchr(t->bytes, 0, t->len))) return VAL(t);
  taut_release(t);
  return TAUT_NONE;
}
static int taut_store(V name, taut_str s, int append) {
  taut_path_char *path = taut_path(name, "");
  if (!path) return 0;
#ifdef _WIN32
#define OPEN_OUTPUT() _wfopen(path, append ? L"ab" : L"wb")
#else
#define OPEN_OUTPUT() fopen(path, append ? "ab" : "wb")
#endif
  FILE *f = OPEN_OUTPUT();
  if (!f && errno == ENOENT) {
    for (taut_path_char *p = path + 1; *p; p++) {
      if (*p != '/'
#ifdef _WIN32
          && (*p != '\\' || p[-1] == ':')
#endif
         ) continue;
      taut_path_char sep = *p;
      *p = 0;
      taut_mkdir(path);
      *p = sep;
    }
    f = OPEN_OUTPUT();
  }
  free(path);
  if (!f) return 0;
  int ok = fwrite(s.p, 1, s.n, f) == s.n;
  return fclose(f) == 0 && ok;
}
static int taut_write(V name, V content, int append) {
  taut_str s = taut_str_of(content);
  return taut_valid_str(s) && taut_store(name, s, append);
}

/* Deletes a file or an empty directory. */
static int taut_delete(V name) {
  taut_path_char *path = taut_path(name, "");
  if (!path) return 0;
#ifdef _WIN32
  int ok = DeleteFileW(path) || RemoveDirectoryW(path);
#else
  int ok = !remove(path);
#endif
  free(path);
  return ok;
}
/* Gives a file another name and replaces the file that has it. */
static int taut_move(V from, V to) {
  taut_path_char *a = taut_path(from, ""), *b = taut_path(to, "");
#ifdef _WIN32
  DWORD kind = a ? GetFileAttributesW(a) : INVALID_FILE_ATTRIBUTES;
  int ok = b && kind != INVALID_FILE_ATTRIBUTES && !(kind & FILE_ATTRIBUTE_DIRECTORY);
#else
  struct stat st;
  int ok = a && b && !stat(a, &st) && S_ISREG(st.st_mode);
#endif
  ok = ok && taut_rename(a, b);
  free(a);
  free(b);
  return ok;
}
/* Waits until the content and the name of a file are on the disk. */
static int taut_sync(V name) {
  taut_path_char *path = taut_path(name, "");
  if (!path) return 0;
#ifdef _WIN32
  HANDLE h = CreateFileW(path, GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL,
                         OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
  int ok = h != INVALID_HANDLE_VALUE && FlushFileBuffers(h);
  if (h != INVALID_HANDLE_VALUE) CloseHandle(h);
#else
  struct stat st;
  int fd = !stat(path, &st) && S_ISREG(st.st_mode) ? open(path, O_WRONLY | O_CLOEXEC) : -1, ok = fd >= 0;
#ifdef __APPLE__
  /* fsync of macOS leaves the data in the cache of the disk. Some file systems have only that. */
  ok = ok && (fcntl(fd, F_FULLFSYNC) != -1 || !fsync(fd));
#else
  ok = ok && !fsync(fd);
#endif
  if (fd >= 0) close(fd);
  if (ok) {
    char *end = strrchr(path, '/');
    if (end) end[end == path] = 0;
    fd = open(end ? path : ".", O_RDONLY | O_CLOEXEC);
    ok = fd >= 0 && !fsync(fd);
    if (fd >= 0) close(fd);
  }
#endif
  free(path);
  return ok;
}
static V taut_get_env(V name) {
  taut_path_char *key = taut_path(name, "");
  if (!key) return TAUT_NONE;
  V value = TAUT_NONE;
#ifdef _WIN32
  DWORD room = GetEnvironmentVariableW(key, NULL, 0);
  wchar_t *wide = room ? malloc(room * sizeof(wchar_t)) : NULL;
  if (wide && GetEnvironmentVariableW(key, wide, room) < room) {
    char *s = taut_narrow(wide);
    value = taut_lenient(s, strlen(s));
    free(s);
  }
  free(wide);
#else
  const char *s = getenv(key);
  if (s) value = taut_lenient(s, strlen(s));
#endif
  free(key);
  return value;
}
/* Milliseconds since the start of 1970. */
static int64_t taut_now(void) {
#ifdef _WIN32
  FILETIME t;
  GetSystemTimeAsFileTime(&t);
  return (int64_t)(((uint64_t)t.dwHighDateTime << 32 | t.dwLowDateTime) / 10000) - 11644473600000;
#else
  struct timespec t;
  clock_gettime(CLOCK_REALTIME, &t);
  return (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
#endif
}
static int taut_by_name(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }
/* The sorted names in a directory, or NULL. The caller frees them. */
static char **taut_names(V name, size_t *count) {
  size_t cap = 16, n = 0;
  char **names = NULL;
#ifdef _WIN32
  WIN32_FIND_DATAW entry;
  taut_path_char *path = taut_path(name, "\\*");
  if (!path) return NULL;
  HANDLE dir = FindFirstFileW(path, &entry);
  free(path);
  if (dir == INVALID_HANDLE_VALUE) return NULL;
#define NEXT_ENTRY() FindNextFileW(dir, &entry)
#else
  taut_path_char *path = taut_path(name, "");
  if (!path) return NULL;
  DIR *dir = opendir(path);
  free(path);
  if (!dir) return NULL;
  struct dirent *entry = readdir(dir);
#define NEXT_ENTRY() (entry = readdir(dir))
#endif
  if (!(names = malloc(cap * sizeof(*names)))) abort();
#ifdef _WIN32
  do {
    char *s = taut_narrow(entry.cFileName);
#else
  for (; entry; NEXT_ENTRY()) {
    char *s = strdup(entry->d_name);
#endif
    if (!s) abort();
    if (!strcmp(s, ".") || !strcmp(s, "..")) free(s);
    else {
      if (n == cap && !(names = realloc(names, (cap *= 2) * sizeof(*names)))) abort();
      names[n++] = s;
    }
#ifdef _WIN32
  } while (NEXT_ENTRY());
  FindClose(dir);
#else
  }
  closedir(dir);
#endif
  qsort(names, n, sizeof(*names), taut_by_name);
  *count = n;
  return names;
}

/* Readers can overlap. Every change of a file excludes all other file operations. */
#ifdef _WIN32
static SRWLOCK taut_files = SRWLOCK_INIT;
#define FILES_READ() AcquireSRWLockShared(&taut_files)
#define FILES_READ_END() ReleaseSRWLockShared(&taut_files)
#define FILES_WRITE() AcquireSRWLockExclusive(&taut_files)
#define FILES_WRITE_END() ReleaseSRWLockExclusive(&taut_files)
#else
static pthread_rwlock_t taut_files = PTHREAD_RWLOCK_INITIALIZER;
#define FILES_READ() pthread_rwlock_rdlock(&taut_files)
#define FILES_READ_END() pthread_rwlock_unlock(&taut_files)
#define FILES_WRITE() pthread_rwlock_wrlock(&taut_files)
#define FILES_WRITE_END() pthread_rwlock_unlock(&taut_files)
#endif

/* Writes a sibling file and publishes it with one rename. */
static int taut_replace(V name, V content, int locked) {
  static _Atomic unsigned serial;
  char suffix[64];
#ifdef _WIN32
  unsigned long pid = GetCurrentProcessId();
#else
  unsigned long pid = (unsigned long)getpid();
#endif
  taut_str s = taut_str_of(content);
  if (!taut_valid_str(s)) return 0;
  taut_path_char *path = taut_path(name, "");
  if (!path) return 0;
  taut_path_char *tmp = NULL;
  int fd = -1;
  for (int i = 0; i < 64 && fd < 0; i++) {
    free(tmp);
    snprintf(suffix, sizeof suffix, ".tautic-%lu-%u.tmp", pid, serial++);
    tmp = taut_path(name, suffix);
#ifdef _WIN32
    fd = _wopen(tmp, _O_CREAT | _O_EXCL | _O_WRONLY | _O_BINARY, _S_IREAD | _S_IWRITE);
#else
    fd = open(tmp, O_CREAT | O_EXCL | O_WRONLY, 0600);
#endif
    if (fd < 0 && errno != EEXIST) break;
  }
  int ok = 0;
  if (fd >= 0) {
#ifdef _WIN32
    FILE *f = _fdopen(fd, "wb");
#else
    FILE *f = fdopen(fd, "wb");
#endif
    if (f) {
      ok = fwrite(s.p, 1, s.n, f) == s.n;
      if (fclose(f)) ok = 0;
    }
    if (ok) {
      if (!locked) FILES_WRITE();
      ok = !taut_cancelled() && taut_rename(tmp, path);
      if (!locked) FILES_WRITE_END();
    }
    if (!ok) taut_unlink(tmp);
  }
  free(tmp);
  free(path);
  return ok;
}
/* 1 if replaced, 0 if the content differs, -1 after an error. The lock file stays, because
 * removing it would let another process lock a different file. */
static int taut_compare_replace(V name, V expected, V content) {
  taut_path_char *path = taut_path(name, ".tautic.lock");
  if (!path) return -1;
#ifdef _WIN32
  HANDLE h = CreateFileW(path, GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL,
                         OPEN_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
  free(path);
  if (h == INVALID_HANDLE_VALUE) return -1;
  OVERLAPPED at = {0};
  if (!LockFileEx(h, LOCKFILE_EXCLUSIVE_LOCK, 0, 1, 0, &at)) { CloseHandle(h); return -1; }
#else
  int h = open(path, O_RDWR | O_CREAT, 0600);
  free(path);
  if (h < 0) return -1;
  struct flock fl = {0};
  fl.l_type = F_WRLCK;
  fl.l_whence = SEEK_SET;
  fl.l_len = 1;
  if (fcntl(h, F_SETLKW, &fl)) { close(h); return -1; }
#endif
  int result = -1;
  V now = taut_slurp(name, 1, NULL);
  if (now != TAUT_NONE) {
    result = !taut_str_eq(now, expected) ? 0 : taut_replace(name, content, 1) ? 1 : -1;
    taut_drop(now);
  }
#ifdef _WIN32
  CloseHandle(h);
#else
  close(h);
#endif
  return result;
}
