#include <sys/stat.h>
#include <errno.h>
#ifdef _WIN32
#include <direct.h>
#include <fcntl.h>
#include <io.h>
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#endif

static void taut_init_stdio(void) {
#ifdef _WIN32
  _setmode(_fileno(stdin), _O_BINARY);
  _setmode(_fileno(stdout), _O_BINARY);
#endif
}

static void taut_newline(void) {
#ifdef _WIN32
  putchar('\r');
#endif
  putchar('\n');
}

static void taut_print_val(taut_val_t value) {
  if (value.kind == TAUT_K_INT) {
    fputs(value.z, stdout);
  } else if (value.kind == TAUT_K_STR) {
    size_t length;
    char *bytes = taut_encode_utf8(value, 0, &length);
    fwrite(bytes, 1, length, stdout);
    free(bytes);
  } else if (value.tag == TAUT_TAG_BOOL_TRUE || value.tag == TAUT_TAG_BOOL_FALSE) {
    fputs(value.tag == TAUT_TAG_BOOL_TRUE ? "true" : "false", stdout);
  } else if (value.tag == TAUT_TAG_NAT_ZERO || value.tag == TAUT_TAG_NAT_SUCC) {
    size_t n = 0;
    while (value.tag == TAUT_TAG_NAT_SUCC) {
      ++n;
      value = value.fields[0];
    }
    printf("%zu", n);
  } else if (value.tag == TAUT_TAG_UNIT || value.kind == TAUT_K_UNIT) {
    fputs("()", stdout);
  } else {
    taut_panic("Unsupported native main result type");
  }
}

static int taut_read_text(FILE *input, int line, taut_val_t *result) {
  size_t len = 0, capacity = 4096;
  unsigned char *buffer = taut_alloc(capacity, 1);
  static int skip_lf = 0;
  int ch = fgetc(input);
  if (line && skip_lf) {
    if (ch == '\n') ch = fgetc(input);
    skip_lf = 0;
  }
  while (ch != EOF) {
    if (line && (ch == '\n' || ch == '\r')) {
      skip_lf = ch == '\r';
      break;
    }
    if (len == capacity) {
      if (capacity > SIZE_MAX / 2) taut_panic("Input too large");
      capacity *= 2;
      unsigned char *grown = realloc(buffer, capacity);
      if (!grown) taut_panic("Out of memory");
      buffer = grown;
    }
    buffer[len++] = (unsigned char)ch;
    ch = fgetc(input);
  }
  int ok = !ferror(input) && taut_decode_utf8(buffer, len, !line, result);
  free(buffer);
  return ok;
}

#ifdef _WIN32
typedef wchar_t taut_path_char;
static int taut_mkdir(const wchar_t *path) { return _wmkdir(path); }
static int taut_separator(wchar_t ch) { return ch == L'/' || ch == L'\\'; }
#else
typedef char taut_path_char;
static int taut_mkdir(const char *path) { return mkdir(path, 0777); }
static int taut_separator(char ch) { return ch == '/'; }
#endif

static FILE *taut_open(taut_val_t path, int writing) {
  if (path.len == 0) return NULL;
  for (size_t i = 0; i < path.len; ++i) {
    if (path.s[i] == 0) return NULL;
  }
#ifdef _WIN32
  wchar_t *name = taut_alloc(path.len + 1, sizeof(wchar_t));
  for (size_t i = 0; i < path.len; ++i) name[i] = (wchar_t)path.s[i];
#else
  size_t length;
  char *name = taut_encode_utf8(path, 1, &length);
  if (!name) return NULL;
#endif
  if (writing) {
    for (taut_path_char *p = name + 1; *p; ++p) {
      if (!taut_separator(*p) || taut_separator(p[-1])) continue;
#ifdef _WIN32
      if (p == name + 2 && name[1] == L':') continue;
#endif
      taut_path_char separator = *p;
      *p = 0;
      int ok = taut_mkdir(name) == 0 || errno == EEXIST;
      *p = separator;
      if (!ok) {
        free(name);
        return NULL;
      }
    }
  }
  FILE *file = NULL;
#ifdef _WIN32
  struct _stat64 info;
  if (writing || (_wstat64(name, &info) == 0 && (info.st_mode & _S_IFMT) == _S_IFREG)) {
    file = _wfopen(name, writing ? L"wb" : L"rb");
  }
#else
  struct stat info;
  if (writing || (stat(name, &info) == 0 && S_ISREG(info.st_mode))) {
    file = fopen(name, writing ? "wb" : "rb");
  }
#endif
  free(name);
  return file;
}

static taut_val_t taut_read_file(taut_val_t path) {
  FILE *file = taut_open(path, 0);
  if (!file) return taut_ctor0(TAUT_TAG_OPT_NONE);
  taut_val_t content;
  int ok = taut_read_text(file, 0, &content);
  if (fclose(file) != 0 || !ok) return taut_ctor0(TAUT_TAG_OPT_NONE);
  return taut_ctor(TAUT_TAG_OPT_SOME, 1, &content);
}

static taut_val_t taut_write_file(taut_val_t path, taut_val_t content) {
  size_t length;
  char *bytes = taut_encode_utf8(content, 1, &length);
  if (!bytes) return taut_bool(0);
  FILE *file = taut_open(path, 1);
  int ok = 0;
  if (file) {
    ok = fwrite(bytes, 1, length, file) == length;
    if (fclose(file) != 0) ok = 0;
  }
  free(bytes);
  return taut_bool(ok);
}

static taut_val_t taut_arguments(int argc, char **argv) {
  taut_val_t list = taut_ctor0(TAUT_TAG_LIST_NIL);
#ifdef _WIN32
  /* The CRT's narrow argv can lose characters before main is called. */
  typedef LPWSTR *(WINAPI *parse_args_t)(LPCWSTR, int *);
  HMODULE shell = LoadLibraryW(L"shell32.dll");
  parse_args_t parse_args = shell ? (parse_args_t)GetProcAddress(shell, "CommandLineToArgvW") : NULL;
  LPWSTR *wide = parse_args ? parse_args(GetCommandLineW(), &argc) : NULL;
  if (!wide) return taut_panic("Cannot decode command-line arguments");
  (void)argv;
#endif
  for (int i = argc - 1; i > 0; --i) {
    taut_val_t arg;
#ifdef _WIN32
    size_t len = wcslen(wide[i]);
    uint16_t *units = taut_string_buffer(len);
    for (size_t j = 0; j < len; ++j) units[j] = (uint16_t)wide[i][j];
    arg = taut_str(units, len);
#else
    taut_decode_utf8((const unsigned char *)argv[i], strlen(argv[i]), 0, &arg);
#endif
    taut_val_t fields[] = { arg, list };
    list = taut_ctor(TAUT_TAG_LIST_CONS, 2, fields);
  }
#ifdef _WIN32
  LocalFree(wide);
  FreeLibrary(shell);
#endif
  return list;
}

static taut_val_t taut_run_appio(taut_val_t io, int argc, char **argv) {
  for (;;) {
    if (io.kind != TAUT_K_CTOR) return taut_panic("Expected AppIO");
    taut_val_t *fields = io.fields;
    switch (io.tag) {
      case TAUT_TAG_APPIO_PURE:
        return io.arity ? fields[0] : taut_unit();
      case TAUT_TAG_APPIO_PRINT:
      case TAUT_TAG_APPIO_RAW:
        taut_print_val(fields[0]);
        if (io.tag == TAUT_TAG_APPIO_PRINT) taut_newline();
        fflush(stdout);
        io = taut_apply(fields[1], taut_ctor0(TAUT_TAG_UNIT));
        break;
      case TAUT_TAG_APPIO_READLN: {
        taut_val_t line;
        if (!taut_read_text(stdin, 1, &line)) return taut_panic("Cannot read stdin");
        io = taut_apply(fields[0], line);
        break;
      }
      case TAUT_TAG_APPIO_READF:
        io = taut_apply(fields[1], taut_read_file(fields[0]));
        break;
      case TAUT_TAG_APPIO_WRITEF:
        io = taut_apply(fields[2], taut_write_file(fields[0], fields[1]));
        break;
      case TAUT_TAG_APPIO_ARGS:
        io = taut_apply(fields[0], taut_arguments(argc, argv));
        break;
      default:
        return taut_panic("Unknown AppIO operation");
    }
  }
}
