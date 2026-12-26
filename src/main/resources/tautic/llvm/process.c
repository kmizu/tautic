/* Runs other programs. Programs.java does the same for `tautic run` and JAR files. */
#ifndef _WIN32
#include <signal.h>
#include <sys/wait.h>
#ifdef __linux__
#include <sys/syscall.h>
#endif
extern char **environ;
#endif

typedef struct {
  taut_path_char *file, *directory, **argv, **env;
  taut_str input;
  int64_t until;
  int code;
  taut_buffer out, err;
} taut_command;

static taut_path_char *taut_argument(V v) {
  if (taut_str_of(v).n) return taut_path(v, "");
  taut_path_char *empty = calloc(1, sizeof *empty);
  if (!empty) abort();
  return empty;
}
/* The texts of a list after `first`, with NULL at the end. NULL if one of them is not possible. */
static taut_path_char **taut_arguments_of(taut_path_char *first, V list) {
  size_t n = 0, i = 0;
  for (V p = list; !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1]) ++n;
  taut_path_char **all = calloc(n + 2, sizeof *all);
  if (!all) abort();
  if (first) all[i++] = first;
  for (V p = list; !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1])
    if (!(all[i++] = taut_argument(PTR(taut_ctor, p)->fields[0]))) {
      while (i-- > (first != NULL)) free(all[i]);
      free(all);
      return NULL;
    }
  return all;
}
/* The number of characters before `=`, or 0 if `s` does not set a variable. */
static size_t taut_variable_name(const taut_path_char *s) {
  size_t n = 0;
  while (s[n] && s[n] != '=') ++n;
  return s[n] ? n : 0;
}

#ifdef _WIN32
static const char *taut_program_reason(DWORD e) {
  return e == ERROR_FILE_NOT_FOUND || e == ERROR_PATH_NOT_FOUND ? "not found" : e == ERROR_ACCESS_DENIED ? "denied" : "failed";
}
static int taut_is_file(const wchar_t *path) {
  DWORD a = GetFileAttributesW(path);
  return a != INVALID_FILE_ATTRIBUTES && !(a & FILE_ATTRIBUTE_DIRECTORY);
}
/* The program for a name. Without a folder in the name, only PATH counts, not the current folder. */
static wchar_t *taut_find_program(const wchar_t *name) {
  size_t n = wcslen(name);
  wchar_t *found = NULL;
  if (wcspbrk(name, L"/\\:")) {
    found = malloc((n + 5) * sizeof *found);
    if (!found) abort();
    wcscpy(found, name);
    if (!taut_is_file(found)) wcscat(found, L".exe");
    if (taut_is_file(found)) return found;
    free(found);
    return NULL;
  }
  DWORD room = GetEnvironmentVariableW(L"PATH", NULL, 0), size = 0;
  wchar_t *path = room ? malloc(room * sizeof *path) : NULL;
  if (path && GetEnvironmentVariableW(L"PATH", path, room) < room) size = SearchPathW(path, name, L".exe", 0, NULL, NULL);
  if (size && (found = malloc(size * sizeof *found)) && (SearchPathW(path, name, L".exe", size, found, NULL) >= size || !taut_is_file(found))) {
    free(found);
    found = NULL;
  }
  free(path);
  return found;
}
/* `cmd.exe` reads the arguments of a script again, with rules of its own that let them run commands. */
static int taut_is_script(const wchar_t *file) {
  size_t n = wcslen(file);
  while (n && (file[n - 1] == ' ' || file[n - 1] == '.')) --n;
  return n >= 4 && (!_wcsnicmp(file + n - 4, L".bat", 4) || !_wcsnicmp(file + n - 4, L".cmd", 4));
}
static void taut_add_wide(taut_buffer *b, const wchar_t *s, size_t n) { taut_buffer_add(b, s, n * sizeof *s); }
/* Adds an argument so that the program reads it back unchanged. */
static void taut_quote(taut_buffer *line, const wchar_t *s) {
  if (taut_buffer_size(line)) taut_add_wide(line, L" ", 1);
  if (*s && !wcspbrk(s, L" \t\n\v\"")) { taut_add_wide(line, s, wcslen(s)); return; }
  taut_add_wide(line, L"\"", 1);
  for (;; s++) {
    size_t slashes = 0;
    while (*s == '\\') { ++s; ++slashes; }
    /* Backslashes are special only before a quotation mark. */
    size_t count = !*s ? 2 * slashes : *s == '"' ? 2 * slashes + 1 : slashes;
    while (count--) taut_add_wide(line, L"\\", 1);
    if (!*s) break;
    taut_add_wide(line, s, 1);
  }
  taut_add_wide(line, L"\"", 1);
}
/* The variables of this program with the changes of the command. */
static void taut_environment(taut_command *c, taut_buffer *block) {
  wchar_t *all = GetEnvironmentStringsW();
  for (wchar_t *p = all; p && *p; p += wcslen(p) + 1) {
    /* The names of hidden variables start with `=`. */
    size_t n = 1 + taut_variable_name(p + 1);
    int changed = 0;
    for (wchar_t **e = c->env; *e; e++) changed |= taut_variable_name(*e) == n && CompareStringOrdinal(*e, (int)n, p, (int)n, TRUE) == CSTR_EQUAL;
    if (!changed) taut_add_wide(block, p, wcslen(p) + 1);
  }
  if (all) FreeEnvironmentStringsW(all);
  for (wchar_t **e = c->env; *e; e++) {
    int again = 0;
    size_t n = taut_variable_name(*e);
    for (wchar_t **l = e + 1; *l; l++) again |= taut_variable_name(*l) == n && CompareStringOrdinal(*l, (int)n, *e, (int)n, TRUE) == CSTR_EQUAL;
    if (!again) taut_add_wide(block, *e, wcslen(*e) + 1);
  }
  taut_add_wide(block, L"\0", taut_buffer_size(block) ? 1 : 2);
}

typedef struct { HANDLE pipe; taut_buffer *to; taut_str from; } taut_pipe;
static TAUT_THREAD taut_pipe_run(void *arg) {
  taut_pipe *p = arg;
  enum { ROOM = 65536 };
  DWORD n;
  if (p->to) while (ReadFile(p->pipe, taut_buffer_room(p->to, ROOM), ROOM, &n, NULL)) p->to->n += n;
  else for (size_t at = 0; at < p->from.n; at += n) {
    size_t left = p->from.n - at;
    if (!WriteFile(p->pipe, p->from.p + at, left < ROOM ? (DWORD)left : ROOM, &n, NULL)) break;
  }
  CloseHandle(p->pipe);
  return 0;
}
/* Waits until `h` ends. Returns a reason, or NULL. */
static const char *taut_wait_for(HANDLE h, int64_t until) {
  for (;;) {
    int64_t left = until == INT64_MAX ? 100 : until - taut_ticks();
    if (WaitForSingleObject(h, (DWORD)(left < 0 ? 0 : left < 100 ? left : 100)) != WAIT_TIMEOUT) return NULL;
    if (taut_cancelled()) return "failed";
    if (until != INT64_MAX && taut_ticks() >= until) return "timeout";
  }
}
static const char *taut_execute(taut_command *c) {
  if (c->directory) {
    DWORD a = GetFileAttributesW(c->directory);
    if (a == INVALID_FILE_ATTRIBUTES || !(a & FILE_ATTRIBUTE_DIRECTORY)) return "no directory";
  }
  wchar_t *file = taut_find_program(c->file);
  if (!file) return "not found";
  if (taut_is_script(file)) { free(file); return "invalid"; }
  const char *reason = NULL;
  taut_buffer line = { 0 }, block = { 0 };
  for (wchar_t **a = c->argv; *a; a++) taut_quote(&line, *a);
  taut_add_wide(&line, L"", 1);
  taut_environment(c, &block);

  HANDLE ends[6] = { 0 }; /* for 0, 1 and 2: the end of the program, then this end */
  SECURITY_ATTRIBUTES inherit = { sizeof inherit, NULL, TRUE };
  int ok = CreatePipe(&ends[0], &ends[1], &inherit, 0) && CreatePipe(&ends[3], &ends[2], &inherit, 0) && CreatePipe(&ends[5], &ends[4], &inherit, 0);
  HANDLE theirs[3] = { ends[0], ends[2], ends[4] };
  SIZE_T size = 0;
  InitializeProcThreadAttributeList(NULL, 1, 0, &size);
  STARTUPINFOEXW start = { .StartupInfo = { .cb = sizeof start, .dwFlags = STARTF_USESTDHANDLES, .hStdInput = theirs[0], .hStdOutput = theirs[1], .hStdError = theirs[2] } };
  start.lpAttributeList = malloc(size);
  if (!start.lpAttributeList) abort();
  PROCESS_INFORMATION child = { 0 };
  int listed = ok && InitializeProcThreadAttributeList(start.lpAttributeList, 1, 0, &size);
  /* Only the three pipes, not what other threads have open. */
  ok = listed && UpdateProcThreadAttribute(start.lpAttributeList, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST, theirs, sizeof theirs, NULL, NULL);
  if (!ok) reason = "failed";
  else if (!CreateProcessW(file, (wchar_t *)line.p, NULL, NULL, TRUE, EXTENDED_STARTUPINFO_PRESENT | CREATE_UNICODE_ENVIRONMENT,
                           block.p, c->directory, &start.StartupInfo, &child)) reason = taut_program_reason(GetLastError());
  if (listed) DeleteProcThreadAttributeList(start.lpAttributeList);
  free(start.lpAttributeList);
  free(line.p);
  free(block.p);
  free(file);
  for (int i = 0; i < 6; i += 2) if (ends[i]) CloseHandle(ends[i]);
  if (reason) {
    for (int i = 1; i < 6; i += 2) if (ends[i]) CloseHandle(ends[i]);
    return reason;
  }
  CloseHandle(child.hThread);
  taut_pipe pipes[3] = { { .pipe = ends[1], .from = c->input }, { .pipe = ends[3], .to = &c->out }, { .pipe = ends[5], .to = &c->err } };
  taut_thread threads[3];
  int started = 0;
  while (started < 3 && taut_spawn(&threads[started], taut_pipe_run, &pipes[started], 1 << 20)) ++started;
  for (int i = started; i < 3; i++) { CloseHandle(pipes[i].pipe); reason = "failed"; }
  for (int i = 1; i < started && !reason; i++) reason = taut_wait_for(threads[i], c->until);
  if (!reason) reason = taut_wait_for(child.hProcess, c->until);
  if (reason) TerminateProcess(child.hProcess, 1);
  WaitForSingleObject(child.hProcess, INFINITE);
  DWORD code = 1;
  GetExitCodeProcess(child.hProcess, &code);
  c->code = (int)code;
  CloseHandle(child.hProcess);
  /* Another program can still hold the other end of a pipe. */
  for (int i = 0; i < started; i++) {
    while (WaitForSingleObject(threads[i], 10) == WAIT_TIMEOUT) CancelSynchronousIo(threads[i]);
    CloseHandle(threads[i]);
  }
  return reason;
}
#else
static const char *taut_program_reason(int e) {
  return e == ENOENT || e == ENOTDIR ? "not found" : e == EACCES || e == EPERM ? "denied" : "failed";
}
/* The program for a name, with the folders of PATH. `*reason` is set if there is none. */
static char *taut_find_program(const char *name, const char **reason) {
  size_t n = strlen(name);
  const char *path = strchr(name, '/') ? "" : getenv("PATH");
  if (!path) path = "/usr/bin:/bin";
  *reason = "not found";
  while (path) {
    const char *end = strchr(path, ':');
    size_t k = end ? (size_t)(end - path) : strlen(path);
    char *file = malloc(k + n + 2);
    if (!file) abort();
    memcpy(file, path, k);
    if (k) file[k++] = '/';
    memcpy(file + k, name, n + 1);
    if (strchr(name, '/')) return file;
    struct stat st;
    if (!stat(file, &st) && S_ISREG(st.st_mode)) {
      if (!access(file, X_OK)) {
        /* A folder that PATH leaves empty is the current one. */
        if (k) return file;
      } else *reason = "denied";
    }
    free(file);
    path = end ? end + 1 : NULL;
  }
  return NULL;
}
static char **taut_environment(taut_command *c) {
  size_t n = 0, count = 0;
  while (environ[n]) ++n;
  for (char **e = c->env; *e; e++) ++n;
  char **all = malloc((n + 1) * sizeof *all);
  if (!all) abort();
  /* The last entry with a name counts, and those of the command come last. */
  for (int own = 0; own < 2; own++)
    for (char **e = own ? c->env : environ; *e; e++) {
      int again = 0;
      size_t k = strcspn(*e, "=");
      for (char **l = own ? e + 1 : c->env; *l && !again; l++) again = !strncmp(*l, *e, k) && (*l)[k] == '=';
      if (!again) all[count++] = *e;
    }
  all[count] = NULL;
  return all;
}

/* A pipe that no other program inherits. Its ends are not 0, 1 or 2, which the child replaces. */
static int taut_pipe_open(int *ends) {
#ifdef __linux__
  if (pipe2(ends, O_CLOEXEC)) return 0;
#else
  if (pipe(ends)) return 0;
  for (int i = 0; i < 2; i++) fcntl(ends[i], F_SETFD, FD_CLOEXEC);
#endif
  for (int i = 0; i < 2; i++) if (ends[i] < 3) {
    int high = fcntl(ends[i], F_DUPFD_CLOEXEC, 3);
    close(ends[i]);
    ends[i] = high;
  }
  return ends[0] >= 0 && ends[1] >= 0;
}
static void taut_fd_done(int *fd) {
  if (*fd >= 0) close(*fd);
  *fd = -1;
}
/* In the child. Until the other program runs, only calls that a signal handler may make are safe. */
static void taut_become(taut_command *c, const char *file, char **env, int in, int out, int err, int report) {
  int failed = 0;
  if (dup2(in, 0) < 0 || dup2(out, 1) < 0 || dup2(err, 2) < 0) failed = errno;
  /* What the program has open is not for others. */
  int marked = 0;
#ifdef SYS_close_range
  marked = !syscall(SYS_close_range, 3u, ~0u, 4u /* CLOSE_RANGE_CLOEXEC */);
#endif
  if (!marked) {
    long most = sysconf(_SC_OPEN_MAX);
    for (int fd = 3; fd < (most > 0 && most < 65536 ? most : 65536); fd++) fcntl(fd, F_SETFD, FD_CLOEXEC);
  }
  if (!failed && c->directory && chdir(c->directory)) failed = errno;
  if (!failed) {
    environ = env;
    execvp(file, c->argv);
    failed = errno;
  }
  while (write(report, &failed, sizeof failed) < 0 && errno == EINTR) { }
  _exit(127);
}

static const char *taut_execute(taut_command *c) {
  struct stat st;
  if (c->directory && (stat(c->directory, &st) || !S_ISDIR(st.st_mode))) return "no directory";
  const char *reason = NULL;
  char *file = taut_find_program(c->file, &reason);
  if (!file) return reason;
  reason = NULL;
  char **env = taut_environment(c);
  /* The ends for reading are even: input, output, errors and the report of a failure. */
  int fd[8] = { -1, -1, -1, -1, -1, -1, -1, -1 };
  for (int i = 0; i < 8 && !reason; i += 2) if (!taut_pipe_open(fd + i)) reason = "failed";
  pid_t child = reason ? -1 : fork();
  if (!child) taut_become(c, file, env, fd[0], fd[3], fd[5], fd[7]);
  free(env);
  free(file);
  taut_fd_done(&fd[0]);
  taut_fd_done(&fd[3]);
  taut_fd_done(&fd[5]);
  taut_fd_done(&fd[7]);
  if (child < 0) reason = "failed";
  else {
    int failed = 0;
    ssize_t n;
    while ((n = read(fd[6], &failed, sizeof failed)) < 0 && errno == EINTR) { }
    if (n > 0) reason = taut_program_reason(failed);
  }
  int started = child > 0 && !reason, broken = 0, status = 0;
  if (started) {
    /* A program may end without reading its input. That must not end this one. */
    sigset_t blocked, before;
    sigemptyset(&blocked);
    sigaddset(&blocked, SIGPIPE);
    pthread_sigmask(SIG_BLOCK, &blocked, &before);
#ifdef F_SETNOSIGPIPE
    fcntl(fd[1], F_SETNOSIGPIPE, 1);
#endif
    for (int i = 1; i < 5; i += i == 1 ? 1 : 2) fcntl(fd[i], F_SETFL, O_NONBLOCK);
    size_t at = 0;
    pid_t ended = 0;
    int64_t nap = 1;
    while (!reason && !ended) {
      if (fd[1] >= 0 && at == c->input.n) taut_fd_done(&fd[1]);
      int64_t left = c->until == INT64_MAX ? 100 : c->until - taut_ticks();
      left = left < 0 ? 0 : left < 100 ? left : 100;
      if (fd[2] < 0 && fd[4] < 0) {
        /* All output is here, so the program ends now or soon. */
        ended = waitpid(child, &status, WNOHANG);
        if (ended) break;
        poll(NULL, 0, (int)(left < nap ? left : nap));
        if (nap < 50) nap *= 2;
      } else {
        struct pollfd p[3] = { { .fd = fd[1], .events = POLLOUT }, { .fd = fd[2], .events = POLLIN }, { .fd = fd[4], .events = POLLIN } };
        int n = poll(p, 3, (int)left);
        if (n > 0 && p[0].revents) {
          ssize_t k = write(fd[1], c->input.p + at, c->input.n - at);
          if (k > 0) at += (size_t)k;
          else if (k < 0 && errno != EAGAIN && errno != EINTR) {
            broken |= errno == EPIPE;
            taut_fd_done(&fd[1]);
          }
        }
        for (int i = 1; i < 3 && n > 0; i++) if (p[i].revents) {
          enum { ROOM = 65536 };
          taut_buffer *b = i == 1 ? &c->out : &c->err;
          ssize_t k = read(fd[2 * i], taut_buffer_room(b, ROOM), ROOM);
          if (k > 0) b->n += (size_t)k;
          else if (!k || (errno != EAGAIN && errno != EINTR)) taut_fd_done(&fd[2 * i]);
        }
      }
      if (taut_cancelled()) reason = "failed";
      else if (c->until != INT64_MAX && taut_ticks() >= c->until) reason = "timeout";
    }
#ifdef __linux__
    if (broken) sigtimedwait(&blocked, NULL, &(struct timespec){ 0 });
#endif
    pthread_sigmask(SIG_SETMASK, &before, NULL);
    if (reason && !ended) kill(child, SIGKILL);
    if (ended) child = -1;
  }
  if (child > 0) while (waitpid(child, &status, 0) < 0 && errno == EINTR) { }
  c->code = WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
  for (int i = 0; i < 8; i++) taut_fd_done(&fd[i]);
  return reason;
}
#endif

/* The bytes that a program wrote. */
static V taut_written(taut_buffer *b) {
  V bytes = taut_text_of(b->p ? (const char *)b->p + b->at : "", taut_buffer_size(b));
  free(b->p);
  return taut_value(taut_tag_value_Data, bytes);
}
/* Runs a program to its end. `*out` is the list of its exit code, output and errors. */
static const char *taut_run_program(V program, V args, V input, V env, V directory, V wait, V *out) {
  taut_command c = { .file = taut_path(program, ""), .input = taut_str_of(input), .until = taut_net_until(wait) };
  c.directory = taut_str_of(directory).n ? taut_path(directory, "") : NULL;
  c.argv = c.file ? taut_arguments_of(c.file, args) : NULL;
  c.env = taut_arguments_of(NULL, env);
  int ok = c.argv && c.env && (c.directory || !taut_str_of(directory).n);
  for (size_t i = 0; ok && c.env[i]; i++) ok = taut_variable_name(c.env[i]) > 0;
  fflush(stdout);
  const char *reason = ok ? taut_execute(&c) : "invalid";
  if (c.argv) for (size_t i = 1; c.argv[i]; i++) free(c.argv[i]);
  if (c.env) for (size_t i = 0; c.env[i]; i++) free(c.env[i]);
  free(c.argv);
  free(c.env);
  free(c.file);
  free(c.directory);
  if (reason) {
    free(c.out.p);
    free(c.err.p);
    return reason;
  }
  V errors = taut_cons(taut_written(&c.err), WORD(taut_tag_nil));
  V rest = taut_cons(taut_written(&c.out), errors);
  *out = taut_cons(taut_value(taut_tag_value_Number, WORD(c.code)), rest);
  return NULL;
}
