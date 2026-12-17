/* UTF-8 text input. Reject embedded NUL, overlong sequences, surrogates
 * and code points beyond U+10FFFF before passing text to the program. */
static int taut_text(const char *p, size_t n) {
  const unsigned char *s = (const unsigned char *)p;
  for (size_t i = 0; i < n;) {
    unsigned c = s[i++];
    if (c == 0) return 0;
    if (c < 128) continue;
    if (c < 0xc2 || c > 0xf4) return 0;
    size_t more = c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
    if (n - i < more || (c == 0xe0 && s[i] < 0xa0) || (c == 0xed && s[i] >= 0xa0) ||
        (c == 0xf0 && s[i] < 0x90) || (c == 0xf4 && s[i] >= 0x90)) return 0;
    while (more--) if ((s[i++] & 0xc0) != 0x80) return 0;
  }
  return 1;
}
static FILE *taut_input(const char *name) {
#ifdef _WIN32
  HANDLE h = CreateFileA(name, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                         NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
  if (h == INVALID_HANDLE_VALUE) return NULL;
  int fd = _open_osfhandle((intptr_t)h, _O_RDONLY | _O_BINARY);
  if (fd == -1) { CloseHandle(h); return NULL; }
  FILE *file = _fdopen(fd, "rb");
  if (!file) _close(fd);
  return file;
#else
  return fopen(name, "rb");
#endif
}
static taut_val_t taut_some(taut_val_t v) { return taut_ctor(TAUT_TAG_OPT_SOME, 1, &v); }
static taut_val_t taut_fold_lines(taut_val_t io, taut_val_t args) {
  taut_val_t none = taut_ctor0(TAUT_TAG_OPT_NONE);
  FILE *input = taut_input(io.fields[0].s);
  if (!input) return none;
  taut_val_t acc = io.fields[1];
  size_t size = 256, n = 0;
  char *line = malloc(size);
  int ok = 0;
  while (line) {
    int ch = fgetc(input);
    if (ch == EOF && ferror(input)) break;
    if (ch == EOF && !n) { ok = 1; break; }
    if (ch != EOF && ch != '\n') {
      if (n == size) {
        if (size > SIZE_MAX/2) break;
        char *larger = realloc(line, size *= 2);
        if (!larger) break;
        line = larger;
      }
      line[n++] = (char)ch;
      continue;
    }
    if (ch == '\n' && n && line[n-1] == '\r') --n;
    if (!taut_text(line, n)) break;
    taut_collect(io, args, acc);
    taut_val_t fn = taut_apply(io.fields[2], acc);
    taut_val_t reply = taut_apply(fn, taut_owned(taut_copy(line, n)));
    if (reply.tag != TAUT_TAG_OPT_SOME) break;
    acc = reply.fields[0];
    n = 0;
    if (ch == EOF) { ok = 1; break; }
  }
  free(line);
  if (fclose(input)) ok = 0;
  return ok ? taut_some(acc) : none;
}

/* Lock the same persistent sibling as FileChannel.lock, not the inode
 * about to be replaced. Lock ownership ends when its handle closes. */
static taut_val_t taut_compare_replace(const char *path, const char *old, const char *content) {
  taut_val_t none = taut_ctor0(TAUT_TAG_OPT_NONE);
  size_t n = strlen(path);
  char *lock = taut_alloc(n + sizeof(".tautic.lock"));
  memcpy(lock, path, n);
  strcpy(lock+n, ".tautic.lock");
#ifdef _WIN32
  HANDLE handle = CreateFileA(lock, GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                              NULL, OPEN_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
  if (handle == INVALID_HANDLE_VALUE) return none;
  OVERLAPPED offset = {0};
  if (!LockFileEx(handle, LOCKFILE_EXCLUSIVE_LOCK, 0, 1, 0, &offset)) {
    CloseHandle(handle);
    return none;
  }
#else
  int handle = open(lock, O_RDWR | O_CREAT, 0600);
  if (handle < 0) return none;
  struct flock fl = {0};
  fl.l_type = F_WRLCK;
  fl.l_whence = SEEK_SET;
  fl.l_len = 1;
  if (fcntl(handle, F_SETLKW, &fl)) { close(handle); return none; }
#endif
  int result = -1;
  FILE *input = taut_input(path);
  if (input) {
    const unsigned char *p = (const unsigned char *)old;
    int c;
    while ((c = fgetc(input)) != EOF && *p && c == *p) ++p;
    int same = c == EOF && !*p, error = ferror(input);
    if (fclose(input) == 0 && !error) {
      if (!same) result = 0;
      else if (taut_replace_file(path, content)) result = 1;
    }
  }
#ifdef _WIN32
  CloseHandle(handle);
#else
  close(handle);
#endif
  return result < 0 ? none : taut_some(taut_bool(result));
}
