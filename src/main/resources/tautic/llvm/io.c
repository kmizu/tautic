/* Runs the effects of a program. The driver owns each request and gives its fields away. */
extern V taut_program(void);
extern const int32_t taut_main_kind,
  taut_tag_true, taut_tag_false, taut_tag_unit, taut_tag_nil, taut_tag_cons, taut_tag_none, taut_tag_some,
  taut_tag_left, taut_tag_right, taut_tag_pair, taut_tag_done, taut_tag_cell_read, taut_tag_cell_write,
  taut_tag_io_Pure, taut_tag_io_Raise, taut_tag_io_Print, taut_tag_io_PrintLine, taut_tag_io_ReadLine,
  taut_tag_io_ReadFile, taut_tag_io_WriteFile, taut_tag_io_GetArgs, taut_tag_io_ReplaceFile,
  taut_tag_io_CompareReplace, taut_tag_io_FoldLines, taut_tag_io_ReadBoth, taut_tag_io_StreamGroup, taut_tag_io_Local,
  taut_tag_io_Host, taut_tag_host_ReadInput, taut_tag_host_PrintError, taut_tag_host_SetExitCode, taut_tag_host_GetEnv,
  taut_tag_host_Now, taut_tag_host_AppendFile, taut_tag_host_DeleteFile, taut_tag_host_ListFiles,
  taut_tag_host_ReadBytes, taut_tag_host_ReadLines, taut_tag_host_WriteBytes, taut_tag_host_AppendBytes, taut_tag_host_MoveFile, taut_tag_host_SyncFile, taut_tag_host_RandomBytes, taut_tag_host_Connect,
  taut_tag_host_Listen, taut_tag_host_Accept, taut_tag_host_Receive, taut_tag_host_Send, taut_tag_host_SendSome, taut_tag_host_Ready, taut_tag_host_Close, taut_tag_host_StartTls, taut_tag_host_ServeTls, taut_tag_host_Dial, taut_tag_host_Dialed, taut_tag_host_Run, taut_tag_host_CallC,
  taut_tag_reply_Failed, taut_tag_reply_Texts, taut_tag_reply_Data, taut_tag_reply_Values,
  taut_tag_value_Number, taut_tag_value_Text, taut_tag_value_Data, taut_tag_value_Null;

static int taut_argc;
static char **taut_argv;
static _Atomic int taut_exit_code;
static _Thread_local V taut_failure = TAUT_NONE;
static taut_lock taut_stdin = TAUT_LOCK_INIT, taut_stdout = TAUT_LOCK_INIT;

static V taut_bool(int b) { return WORD(b ? taut_tag_true : taut_tag_false); }
static V taut_option(V v) { return v == TAUT_NONE ? WORD(taut_tag_none) : taut_make(taut_tag_some, 1, &v); }
static V taut_cons(V head, V tail) { return taut_make(taut_tag_cons, 2, (V[]){ head, tail }); }
/* Moves the fields out of a constructor and frees its block. */
static void taut_open_up(V v, uint32_t n, V *fields) {
  taut_ctor *c = PTR(taut_ctor, v);
  memcpy(fields, c->fields, 8 * (size_t)n);
  taut_release(c);
}
static V taut_call(V f, V arg) {
  V r = taut_apply(f, 1, &arg, 1);
  taut_drop(f);
  return r;
}
/* Folds one line. Returns 0 if the function rejects it. */
static int taut_step(V step, V *acc, V line) {
  V reply = taut_apply(step, 2, (V[]){ *acc, line }, 3);
  *acc = TAUT_NONE;
  if (IS_WORD(reply)) return 0;
  taut_open_up(reply, 1, acc);
  return 1;
}

static V taut_arguments(void) {
  V list = WORD(taut_tag_nil);
#ifdef _WIN32
  int n = 0;
  LPWSTR *wide = CommandLineToArgvW(GetCommandLineW(), &n);
  if (!wide) taut_panic("Cannot decode command-line arguments");
  for (int i = n - 1; i > 0; i--) {
    int size = WideCharToMultiByte(CP_UTF8, 0, wide[i], -1, NULL, 0, NULL, NULL);
    char *s = malloc((size_t)size);
    if (!s) abort();
    WideCharToMultiByte(CP_UTF8, 0, wide[i], -1, s, size, NULL, NULL);
    list = taut_cons(taut_lenient(s, (size_t)size - 1), list);
    free(s);
  }
  LocalFree(wide);
#else
  for (int i = taut_argc - 1; i > 0; i--) list = taut_cons(taut_lenient(taut_argv[i], strlen(taut_argv[i])), list);
#endif
  return list;
}
/* A line without its end, or TAUT_NONE at the end of the input. */
static V taut_read_line(void) {
  static int skip_lf;
  size_t cap = 256, n = 0;
  char *buf = malloc(cap);
  fflush(stdout);
  LOCK(&taut_stdin);
  int c = GETC(stdin);
  if (skip_lf && c == '\n') c = GETC(stdin);
  for (skip_lf = 0; buf && c != EOF && c != '\n' && c != '\r'; c = GETC(stdin)) {
    if (n == cap && !(buf = realloc(buf, cap *= 2))) break;
    buf[n++] = (char)c;
  }
  skip_lf = c == '\r';
  UNLOCK(&taut_stdin);
  if (!buf) abort();
  V line = c == EOF && !n ? TAUT_NONE : taut_lenient(buf, n);
  free(buf);
  return line;
}

/* Reads lines and passes each to `emit`, which returns 0 to stop. A line may have `limit` bytes.
 * `start` is NULL, or the place of the first byte to read, and then becomes the place after the last line. */
enum { SCAN_OK, SCAN_READ, SCAN_LONG, SCAN_STOP };
static int taut_scan_from(V path, int regular, int64_t *start, size_t limit, taut_stop *stop, int (*emit)(void *, V), void *to) {
  FILE *f = taut_open(path, regular);
  if (!f) return SCAN_READ;
  /* The bytes from `at` to `end` are read but not used yet, `seen` of them have no newline. */
  size_t cap = 65536, at = 0, end = 0, seen = 0;
  char *buf = malloc(cap);
  int result = SCAN_READ, eof = 0;
  if (start && *start && SEEK(f, *start)) { free(buf); fclose(f); return SCAN_READ; }
  while (buf && !(stop && *stop) && !taut_cancelled()) {
    char *line = buf + at, *nl = seen < end - at ? memchr(line + seen, '\n', end - at - seen) : NULL;
    size_t n = nl ? (size_t)(nl - line) : end - at;
    if (memchr(line + seen, 0, n > limit ? limit + 1 - seen : n - seen)) break;
    if (n > limit) { result = SCAN_LONG; break; }
    if (!nl && !eof) {
      seen = n;
      if (at) { memmove(buf, line, n); at = 0; end = n; }
      if (end == cap) {
        char *more = realloc(buf, cap *= 2);
        if (!more) break;
        buf = more;
      }
      size_t room = cap - end;
      long got;
      do got = (long)READ(f, buf + end, (unsigned)(room > 1 << 20 ? 1 << 20 : room)); while (got < 0 && errno == EINTR);
      if (got < 0) break;
      if (!got) eof = 1;
      end += (size_t)got;
      continue;
    }
    if (!nl && !n) { result = SCAN_OK; break; }
    at += n + (nl != NULL);
    if (start) *start += (int64_t)n + (nl != NULL);
    seen = 0;
    if (nl && n && line[n - 1] == '\r') --n;
    int ascii = taut_ascii(line, n);
    if (!ascii && !taut_valid(line, n)) break;
    if (!emit(to, taut_text_copy(line, n, ascii))) { result = SCAN_STOP; break; }
  }
  free(buf);
  if (fclose(f) && result == SCAN_OK) result = SCAN_READ;
  return result;
}
static int taut_scan(V path, int regular, size_t limit, taut_stop *stop, int (*emit)(void *, V), void *to) {
  return taut_scan_from(path, regular, NULL, limit, stop, emit, to);
}
/* Keeps lines until `at` reaches `stop`. */
typedef struct { V *end; int64_t at, stop; } taut_lines;
static int taut_keep_line(void *p, V line) {
  taut_lines *l = p;
  *l->end = taut_cons(line, WORD(taut_tag_nil));
  l->end = &PTR(taut_ctor, *l->end)->fields[1];
  return l->at < l->stop;
}
static const char *taut_read_lines(V path, V start, V count, V *out) {
  if (!IS_WORD(count) || !IS_WORD(start)) return "invalid";
  int64_t from = (int64_t)start >> 1, size = (int64_t)count >> 1;
  if (from < 0 || size < 1) return "invalid";
  V lines = WORD(taut_tag_nil);
  taut_lines l = { &lines, from, size > INT64_MAX - from ? INT64_MAX : from + size };
  int result = taut_scan_from(path, 1, &l.at, SIZE_MAX, NULL, taut_keep_line, &l);
  if (result != SCAN_OK && result != SCAN_STOP) { taut_drop(lines); return "failed"; }
  *out = taut_cons(taut_str_from_z(WORD(l.at)), lines);
  return NULL;
}
typedef struct { V step, acc; } taut_fold;
static int taut_fold_line(void *p, V line) { taut_fold *f = p; return taut_step(f->step, &f->acc, line); }

/* One file of a group: a thread reads ahead by up to four lines. */
typedef struct {
  taut_thread thread;
  taut_lock lock;
  taut_cond wake;
  taut_stop *stop;
  V path, lines[4];
  int head, count, done, result;
} taut_channel;
static int taut_send(void *p, V line) {
  taut_channel *q = p;
  LOCK(&q->lock);
  while (q->count == 4 && !*q->stop) WAIT(&q->wake, &q->lock);
  int ok = !*q->stop;
  if (ok) {
    q->lines[(q->head + q->count++) % 4] = line;
    WAKE(&q->wake);
  }
  UNLOCK(&q->lock);
  if (!ok) taut_drop(line);
  return ok;
}
static TAUT_THREAD taut_produce(void *p) {
  taut_channel *q = p;
  int result = taut_scan(q->path, 1, 65536, q->stop, taut_send, q);
  LOCK(&q->lock);
  q->result = result;
  q->done = 1;
  WAKE(&q->wake);
  UNLOCK(&q->lock);
  taut_thread_done();
  return 0;
}
static int taut_consume(taut_channel *q, taut_fold *fold) {
  for (;;) {
    LOCK(&q->lock);
    while (!q->count && !q->done) WAIT(&q->wake, &q->lock);
    if (!q->count) { UNLOCK(&q->lock); return q->result; }
    V line = q->lines[q->head];
    q->head = (q->head + 1) % 4;
    --q->count;
    WAKE(&q->wake);
    UNLOCK(&q->lock);
    if (!taut_fold_line(fold, line)) return SCAN_STOP;
  }
}
static V taut_reason(const char *what, V path) {
  V w = taut_text_of(what, strlen(what)), r = path == TAUT_NONE ? taut_clone(w) : taut_str_concat(w, path);
  taut_drop(w);
  return r;
}
/* Folds the lines of all files in order while up to `width` files are read. */
static V taut_group(V files, V width, taut_fold fold) {
  static const char *const names[] = { "", "read:", "line:", "stop:" };
  int64_t w = IS_WORD(width) ? (int64_t)width >> 1 : 0;
  V error = TAUT_NONE;
  if (w < 1 || w > 64) error = taut_reason("width", TAUT_NONE);
  V rest = files;
  while (error == TAUT_NONE && !IS_WORD(rest) && !taut_cancelled()) {
    if (taut_cancel) {
      V path = PTR(taut_ctor, rest)->fields[0];
      int r = taut_scan(path, 1, 65536, NULL, taut_fold_line, &fold);
      if (r) error = taut_reason(names[r], path);
      rest = PTR(taut_ctor, rest)->fields[1];
      continue;
    }
    taut_stop stop = 0;
    taut_channel *qs = calloc((size_t)w, sizeof(*qs));
    if (!qs) abort();
    int n = 0;
    for (; n < w && !IS_WORD(rest); n++, rest = PTR(taut_ctor, rest)->fields[1]) {
      qs[n] = (taut_channel){ .lock = TAUT_LOCK_INIT, .wake = TAUT_COND_INIT, .stop = &stop, .path = PTR(taut_ctor, rest)->fields[0] };
      if (!taut_spawn(&qs[n].thread, taut_produce, &qs[n], 1 << 20)) { error = taut_reason("start:", qs[n].path); break; }
    }
    for (int i = 0; i < n && error == TAUT_NONE; i++) {
      int r = taut_consume(&qs[i], &fold);
      if (r) error = taut_reason(names[r], qs[i].path);
    }
    stop = 1;
    for (int i = 0; i < n; i++) {
      LOCK(&qs[i].lock);
      WAKE(&qs[i].wake);
      UNLOCK(&qs[i].lock);
      taut_join(qs[i].thread);
      for (; qs[i].count; qs[i].count--) taut_drop(qs[i].lines[(qs[i].head + qs[i].count - 1) % 4]);
    }
    free(qs);
  }
  taut_drop(files);
  taut_drop(width);
  taut_drop(fold.step);
  if (error == TAUT_NONE) return taut_make(taut_tag_right, 1, &fold.acc);
  taut_drop(fold.acc);
  return taut_make(taut_tag_left, 1, &error);
}

typedef struct { taut_thread thread; V path, text; taut_stop *stop; } taut_reader;
static TAUT_THREAD taut_read_one(void *p) {
  taut_reader *r = p;
  r->text = taut_slurp(r->path, 0, r->stop);
  if (r->text == TAUT_NONE) *r->stop = 1;
  return 0;
}
static V taut_read_both(V a, V b) {
  taut_stop stop = 0;
  taut_reader x = { .path = a, .text = TAUT_NONE, .stop = &stop }, y = { .path = b, .text = TAUT_NONE, .stop = &stop };
  int spawned = !taut_cancel && taut_spawn(&y.thread, taut_read_one, &y, 1 << 20);
  taut_read_one(&x);
  if (spawned) taut_join(y.thread);
  else if (!stop) taut_read_one(&y);
  taut_drop(a);
  taut_drop(b);
  if (x.text != TAUT_NONE && y.text != TAUT_NONE) return taut_option(taut_make(taut_tag_pair, 2, (V[]){ x.text, y.text }));
  taut_drop(x.text);
  taut_drop(y.text);
  return WORD(taut_tag_none);
}

/* Runs a program over private cells. An index outside the table ends it. */
static V taut_local(V initial, V op) {
  size_t n = 0, i = 0;
  for (V p = initial; !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1]) ++n;
  V *cells = malloc(8 * n + 8), f[3];
  if (!cells) abort();
  while (!IS_WORD(initial)) {
    taut_open_up(initial, 2, f);
    cells[i++] = f[0];
    initial = f[1];
  }
  V result = TAUT_NONE;
  while (!taut_cancelled()) {
    int tag = PTR(taut_head, op)->tag;
    if (tag == taut_tag_done) {
      taut_open_up(op, 1, &result);
      op = TAUT_NONE;
      break;
    }
    V at = PTR(taut_ctor, op)->fields[0];
    int64_t k = IS_WORD(at) ? (int64_t)at >> 1 : -1;
    if (k < 0 || (uint64_t)k >= n) break;
    if (tag == taut_tag_cell_read) {
      taut_open_up(op, 2, f);
      op = taut_call(f[1], taut_clone(cells[k]));
    } else {
      taut_open_up(op, 3, f);
      taut_drop(cells[k]);
      cells[k] = f[1];
      op = f[2];
    }
  }
  taut_drop(op);
  for (i = 0; i < n; i++) taut_drop(cells[i]);
  free(cells);
  return taut_option(result);
}

/* Ends a line as the JVM does on this system. */
static void taut_end_line(FILE *out) {
#ifdef _WIN32
  putc('\r', out);
#endif
  putc('\n', out);
}
static void taut_newline(void) { taut_end_line(stdout); }

static const char *taut_net_connect(V host, V port, V wait, V *out);
static const char *taut_net_listen(V host, V port, V *out);
static const char *taut_net_accept(V id, V wait, V *out);
static const char *taut_net_receive(V id, V limit, V wait, V *out);
static const char *taut_net_send(V id, V bytes, V wait);
static const char *taut_net_send_some(V id, V bytes, V *out);
static void taut_net_ready(V reading, V writing, V timeout, V *out);
static int taut_net_close(V id);
static const char *taut_net_start_tls(V id, V host, V roots, V wait);
static const char *taut_net_serve_tls(V id, V certificate, V key);
static const char *taut_net_dial(V host, V port, V secure, V roots, V wait, V *out);
static const char *taut_net_dialed(V id, V *out);
static const char *taut_random_bytes(V count, V *out);
static const char *taut_foreign_call(V signature, V values, V *out);
static const char *taut_run_program(V program, V args, V input, V env, V directory, V wait, V *out);
static void taut_close_foreign(void);

/* Answers a request of `Host.taut`. */
static V taut_request(V op) {
  int tag = IS_WORD(op) ? (int)(op >> 1) : PTR(taut_head, op)->tag;
  /* The reply is a text, a list of texts, bytes or the reason for a failure. */
  V f[6], text = TAUT_NONE, data = TAUT_NONE, list = WORD(taut_tag_nil);
  const char *failure = NULL;
  int ok = 1;
  uint32_t n = IS_WORD(op) ? 0 : PTR(taut_head, op)->n;
  if (n) taut_open_up(op, n, f);
  if (tag == taut_tag_host_ReadInput) ok = (text = taut_read_line()) != TAUT_NONE;
  else if (tag == taut_tag_host_PrintError) {
    LOCK(&taut_stdout);
    fflush(stdout);
    taut_print(stderr, f[0]);
    taut_end_line(stderr);
    UNLOCK(&taut_stdout);
  } else if (tag == taut_tag_host_SetExitCode) {
    int64_t code = IS_WORD(f[0]) ? (int64_t)f[0] >> 1 : -1;
    ok = code >= 0 && code <= 255;
    if (ok) taut_exit_code = (int)code;
  } else if (tag == taut_tag_host_GetEnv) ok = (text = taut_get_env(f[0])) != TAUT_NONE;
  else if (tag == taut_tag_host_Now) text = taut_str_from_z(WORD(taut_now()));
  else if (tag == taut_tag_host_AppendFile) {
    FILES_WRITE();
    ok = taut_write(f[0], f[1], 1);
    FILES_WRITE_END();
  } else if (tag == taut_tag_host_WriteBytes || tag == taut_tag_host_AppendBytes) {
    FILES_WRITE();
    ok = taut_store(f[0], taut_str_of(f[1]), tag == taut_tag_host_AppendBytes);
    FILES_WRITE_END();
  } else if (tag == taut_tag_host_ReadBytes) {
    FILES_READ();
    taut_text *t = taut_load(f[0], NULL);
    FILES_READ_END();
    ok = t != NULL;
    if (ok) data = VAL(t);
  } else if (tag == taut_tag_host_ReadLines) {
    FILES_READ();
    failure = taut_read_lines(f[0], f[1], f[2], &list);
    FILES_READ_END();
  } else if (tag == taut_tag_host_MoveFile) {
    FILES_WRITE();
    ok = taut_move(f[0], f[1]);
    FILES_WRITE_END();
  } else if (tag == taut_tag_host_SyncFile) {
    FILES_READ();
    ok = taut_sync(f[0]);
    FILES_READ_END();
  } else if (tag == taut_tag_host_DeleteFile) {
    FILES_WRITE();
    ok = taut_delete(f[0]);
    FILES_WRITE_END();
  } else if (tag == taut_tag_host_ListFiles) {
    FILES_READ();
    size_t count = 0;
    char **names = taut_names(f[0], &count);
    FILES_READ_END();
    ok = names != NULL;
    if (ok) {
      while (count--) {
        list = taut_cons(taut_lenient(names[count], strlen(names[count])), list);
        free(names[count]);
      }
      free(names);
    }
  } else if (tag == taut_tag_host_RandomBytes) failure = taut_random_bytes(f[0], &data);
  else if (tag == taut_tag_host_Connect) failure = taut_net_connect(f[0], f[1], f[2], &list);
  else if (tag == taut_tag_host_Listen) failure = taut_net_listen(f[0], f[1], &list);
  else if (tag == taut_tag_host_Accept) failure = taut_net_accept(f[0], f[1], &list);
  else if (tag == taut_tag_host_Receive) failure = taut_net_receive(f[0], f[1], f[2], &data);
  else if (tag == taut_tag_host_Send) failure = taut_net_send(f[0], f[1], f[2]);
  else if (tag == taut_tag_host_SendSome) failure = taut_net_send_some(f[0], f[1], &list);
  else if (tag == taut_tag_host_Ready) taut_net_ready(f[0], f[1], f[2], &list);
  else if (tag == taut_tag_host_Close) failure = taut_net_close(f[0]) ? NULL : "closed";
  else if (tag == taut_tag_host_StartTls) failure = taut_net_start_tls(f[0], f[1], f[2], f[3]);
  else if (tag == taut_tag_host_ServeTls) failure = taut_net_serve_tls(f[0], f[1], f[2]);
  else if (tag == taut_tag_host_Dial) failure = taut_net_dial(f[0], f[1], f[2], f[3], f[4], &list);
  else if (tag == taut_tag_host_Dialed) failure = taut_net_dialed(f[0], &list);
  else if (tag == taut_tag_host_Run) failure = taut_run_program(f[0], f[1], f[2], f[3], f[4], f[5], &list);
  else if (tag == taut_tag_host_CallC) failure = taut_foreign_call(f[0], f[1], &list);
  else taut_panic("Unknown request");
  for (uint32_t i = 0; i < n; i++) taut_drop(f[i]);
  if (!ok && !failure) failure = "failed";
  if (failure) {
    V reason = taut_text_of(failure, strlen(failure));
    return taut_make(taut_tag_reply_Failed, 1, &reason);
  }
  if (tag == taut_tag_host_CallC || tag == taut_tag_host_Run) return taut_make(taut_tag_reply_Values, 1, &list);
  if (data != TAUT_NONE) return taut_make(taut_tag_reply_Data, 1, &data);
  if (text != TAUT_NONE) list = taut_cons(text, list);
  return taut_make(taut_tag_reply_Texts, 1, &list);
}

/* The result of the program, or TAUT_NONE with taut_failure set or after a cancellation. */
static V taut_run(V io) {
  V f[5];
  for (;;) {
    if (taut_cancelled()) { taut_drop(io); return TAUT_NONE; }
    int tag = PTR(taut_head, io)->tag;
    taut_open_up(io, PTR(taut_head, io)->n, f);
    if (tag == taut_tag_io_Pure) return f[0];
    if (tag == taut_tag_io_Raise) {
      if (taut_cancel) {
        taut_failure = f[0];
        *taut_cancel = 1;
        return TAUT_NONE;
      }
      fflush(stdout);
      fputs("Unhandled Fail effect: ", stderr);
      taut_print(stderr, f[0]);
      taut_end_line(stderr);
      exit(1);
    }
    if (tag == taut_tag_io_PrintLine || tag == taut_tag_io_Print) {
      LOCK(&taut_stdout);
      taut_print(stdout, f[0]);
      if (tag == taut_tag_io_Print) fflush(stdout);
      else taut_newline();
      UNLOCK(&taut_stdout);
      taut_drop(f[0]);
      io = taut_call(f[1], WORD(taut_tag_unit));
    } else if (tag == taut_tag_io_ReadLine) {
      V line = taut_read_line();
      io = taut_call(f[0], line == TAUT_NONE ? taut_text_of("", 0) : line);
    } else if (tag == taut_tag_io_Host) io = taut_call(f[1], taut_request(f[0]));
    else if (tag == taut_tag_io_GetArgs) io = taut_call(f[0], taut_arguments());
    else if (tag == taut_tag_io_ReadFile) {
      FILES_READ();
      V text = taut_slurp(f[0], 1, NULL);
      FILES_READ_END();
      taut_drop(f[0]);
      io = taut_call(f[1], taut_option(text));
    } else if (tag == taut_tag_io_WriteFile || tag == taut_tag_io_ReplaceFile) {
      int ok;
      if (tag == taut_tag_io_WriteFile) {
        FILES_WRITE();
        ok = taut_write(f[0], f[1], 0);
        FILES_WRITE_END();
      } else ok = taut_replace(f[0], f[1], 0);
      taut_drop(f[0]);
      taut_drop(f[1]);
      io = taut_call(f[2], taut_bool(ok));
    } else if (tag == taut_tag_io_CompareReplace) {
      FILES_WRITE();
      int r = taut_compare_replace(f[0], f[1], f[2]);
      FILES_WRITE_END();
      for (int i = 0; i < 3; i++) taut_drop(f[i]);
      V done = taut_bool(r);
      io = taut_call(f[3], r < 0 ? WORD(taut_tag_none) : taut_make(taut_tag_some, 1, &done));
    } else if (tag == taut_tag_io_FoldLines) {
      taut_fold fold = { f[2], f[1] };
      FILES_READ();
      int r = taut_scan(f[0], 0, SIZE_MAX, NULL, taut_fold_line, &fold);
      FILES_READ_END();
      taut_drop(f[0]);
      taut_drop(f[2]);
      if (r) { taut_drop(fold.acc); fold.acc = TAUT_NONE; }
      io = taut_call(f[3], taut_option(fold.acc));
    } else if (tag == taut_tag_io_StreamGroup) {
      FILES_READ();
      V reply = taut_group(f[0], f[1], (taut_fold){ f[3], f[2] });
      FILES_READ_END();
      io = taut_call(f[4], reply);
    } else if (tag == taut_tag_io_ReadBoth) {
      FILES_READ();
      V reply = taut_read_both(f[0], f[1]);
      FILES_READ_END();
      io = taut_call(f[2], reply);
    } else if (tag == taut_tag_io_Local) io = taut_call(f[2], taut_local(f[0], f[1]));
    else taut_panic("Unknown effect");
  }
}

/* Parallel jobs. A chunk is a run of consecutive jobs with its own limit. Without chunks,
 * the jobs run in waves of `width`. Values never move between running jobs. */
typedef struct { size_t next, end, limit, active; } taut_chunk;
typedef struct { V task, text; int failed; } taut_job;
typedef struct {
  taut_lock lock;
  taut_job *jobs;
  taut_chunk *chunks;
  size_t cursor, count;
  taut_stop stop;
} taut_pool;

static TAUT_THREAD taut_worker(void *p) {
  taut_pool *pool = p;
  taut_cancel = &pool->stop;
  for (;;) {
    taut_chunk *q = NULL;
    LOCK(&pool->lock);
    for (size_t i = 0; i < pool->count && !q && !pool->stop; i++) {
      taut_chunk *c = &pool->chunks[(pool->cursor + i) % pool->count];
      if (c->next < c->end && c->active < c->limit) {
        q = c;
        pool->cursor = (pool->cursor + i + 1) % pool->count;
      }
    }
    if (!q) { UNLOCK(&pool->lock); taut_thread_done(); return 0; }
    ++q->active;
    taut_job *job = &pool->jobs[q->next++];
    UNLOCK(&pool->lock);
    V unit = WORD(taut_tag_unit);
    job->text = taut_run(taut_apply(job->task, 1, &unit, 1));
    if (taut_failure != TAUT_NONE) {
      job->text = taut_failure;
      job->failed = 1;
      taut_failure = TAUT_NONE;
    }
    LOCK(&pool->lock);
    --q->active;
    UNLOCK(&pool->lock);
  }
}
/* Runs the chunks with up to `width` threads. */
static int taut_dispatch(taut_job *jobs, taut_chunk *chunks, size_t count, size_t width) {
  taut_pool pool = { .lock = TAUT_LOCK_INIT, .jobs = jobs, .chunks = chunks, .count = count };
  taut_thread threads[64];
  size_t n = 0;
  while (n < width && taut_spawn(&threads[n], taut_worker, &pool, (size_t)256 << 20)) n++;
  if (n < width) pool.stop = 1;
  for (size_t i = 0; i < n; i++) taut_join(threads[i]);
  return n == width;
}
static V taut_parallel(V program) {
  V f[4], error = TAUT_NONE;
  taut_open_up(program, 4, f);
  int64_t width = IS_WORD(f[0]) ? (int64_t)f[0] >> 1 : 0;
  size_t total = 0, count = 0;
  for (V p = f[1]; !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1]) ++total;
  for (V p = f[3]; !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1]) ++count;
  taut_job *jobs = calloc(total + 1, sizeof(*jobs));
  taut_chunk *chunks = calloc(count + 1, sizeof(*chunks));
  if (!jobs || !chunks) abort();
  size_t i = 0;
  for (V p = f[1]; !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1]) jobs[i++] = (taut_job){ PTR(taut_ctor, p)->fields[0], TAUT_NONE, 0 };
  int valid = width >= 1 && width <= 64;
  size_t offset = 0, capacity = 0, g = 0;
  for (V p = f[3]; valid && !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1]) {
    V *pair = PTR(taut_ctor, PTR(taut_ctor, p)->fields[0])->fields;
    int64_t size = IS_WORD(pair[0]) ? (int64_t)pair[0] >> 1 : 0, limit = IS_WORD(pair[1]) ? (int64_t)pair[1] >> 1 : 0;
    if (size < 1 || (uint64_t)size > total - offset || limit < 1 || limit > 64) valid = 0;
    else {
      chunks[g++] = (taut_chunk){ offset, offset + (size_t)size, (size_t)limit, 0 };
      capacity += (size_t)(size < limit ? size : limit);
      offset += (size_t)size;
    }
  }
  if (count && offset != total) valid = 0;
  int started = 1;
  if (!valid) error = taut_reason("width", TAUT_NONE);
  else if (count) started = taut_dispatch(jobs, chunks, count, capacity < (size_t)width ? capacity : (size_t)width);
  else for (size_t at = 0, failed = 0; at < total && started && !failed;) {
    size_t n = total - at < (size_t)width ? total - at : (size_t)width;
    taut_chunk wave = { at, at + n, n, 0 };
    started = taut_dispatch(jobs, &wave, 1, n);
    for (size_t end = at + n; at < end; at++) failed |= (size_t)jobs[at].failed;
  }
  for (i = 0; i < total && valid; i++) if (jobs[i].failed) {
    char prefix[48];
    snprintf(prefix, sizeof prefix, "child:%zu:", i);
    error = taut_reason(prefix, jobs[i].text);
    break;
  }
  if (error == TAUT_NONE && !started) error = taut_reason("worker", TAUT_NONE);
  V list = WORD(taut_tag_nil);
  for (i = total; i-- > 0;) {
    if (error == TAUT_NONE) list = taut_cons(jobs[i].text, list);
    else taut_drop(jobs[i].text);
  }
  free(jobs);
  free(chunks);
  taut_drop(f[0]);
  taut_drop(f[1]);
  taut_drop(f[3]);
  return taut_call(f[2], error == TAUT_NONE ? taut_make(taut_tag_right, 1, &list) : taut_make(taut_tag_left, 1, &error));
}

static void taut_show(V v) {
  switch (taut_main_kind) {
    case 1: { V s = taut_str_from_z(v); taut_print(stdout, s); taut_drop(s); break; }
    case 2: taut_print(stdout, v); break;
    case 3: fputs(v == WORD(taut_tag_true) ? "true" : "false", stdout); break;
    case 4: printf("%lld", (long long)(v >> 1)); break;
    case 5: fputs("()", stdout); break;
    default: fputs("<value>", stdout);
  }
  taut_newline();
}
static int taut_main(int argc, char **argv) {
  taut_argc = argc;
  taut_argv = argv;
#ifdef _WIN32
  _setmode(_fileno(stdin), _O_BINARY);
  _setmode(_fileno(stdout), _O_BINARY);
  _setmode(_fileno(stderr), _O_BINARY);
#endif
  if (taut_main_kind < 0) puts("Tautic native module compiled cleanly (0 axioms).");
  else {
    V v = taut_program();
    if (taut_main_kind == 8) {
      V build;
      taut_open_up(v, 1, &build);
      v = taut_call(build, taut_arguments());
    }
    if (taut_main_kind >= 7) v = taut_parallel(v);
    if (taut_main_kind >= 6) v = taut_run(v);
    else taut_show(v);
    taut_drop(v);
  }
  taut_close_foreign();
  int bad = fflush(stdout) != 0;
#ifdef TAUT_CHECK
  if (taut_blocks) { fprintf(stderr, "%lld blocks were not freed\n", (long long)taut_blocks); return 3; }
#endif
  return bad ? 1 : taut_exit_code;
}
typedef struct { int argc; char **argv; } taut_launch;
static TAUT_THREAD taut_start(void *p) {
  taut_launch *a = p;
  exit(taut_main(a->argc, a->argv));
}
/* The program defines `main`, which calls this. */
int taut_main_entry(int argc, char **argv) {
  taut_launch a = { argc, argv };
  taut_thread t;
  size_t size = (size_t)(sizeof(void *) >= 8 ? 1024 : 128) << 20;
  for (; size >= (size_t)16 << 20; size /= 4) if (taut_spawn(&t, taut_start, &a, size)) taut_join(t);
  return taut_main(argc, argv);
}
