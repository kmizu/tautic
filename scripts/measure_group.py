"""Linux probe: compile output from AsyncStreams.taut with a deliberately slow parent."""

from pathlib import Path
import subprocess
import sys
import tempfile

probe = r"""
#include <dirent.h>
#include <time.h>
static atomic_int active, blocked;
static int initial_fds;
static int fds(void) {
  DIR *d = opendir("/proc/self/fd");
  int n = 0;
  if (!d) abort();
  while (readdir(d)) ++n;
  closedir(d);
  return n;
}
static void report(void) {
  long peak = 0;
  FILE *f = fopen("/proc/self/status", "r");
  char line[256];
  while (fgets(line,sizeof(line),f))
    if (sscanf(line,"VmHWM: %ld",&peak)==1) break;
  fclose(f);
  if (active || !blocked || initial_fds != fds() || taut_bytes) abort();
  fprintf(stderr,"peak_kib=%ld waits=%d\n",peak,blocked);
}
"""


def run(source):
    code = source.read_text()
    for old, new in [
        (
            "static void *taut_produce(void *arg) {",
            probe
            + "\nstatic void *taut_produce(void *arg) {\n  if (++active > 3) abort();",
        ),
        ("q->done = 1;", "q->done = 1; --active;"),
        (
            "while (q->count == 4",
            "if (q->count == 4) ++blocked;\n    while (q->count == 4",
        ),
        (
            "taut_collect(io,args,acc);",
            """static int rows;
        if (++rows % 100 == 0) nanosleep(&(struct timespec){0,100000},NULL);
        taut_collect(io,args,acc);""",
        ),
        (
            "atexit(taut_sweep);",
            "initial_fds = fds(); atexit(report); atexit(taut_sweep);",
        ),
    ]:
        assert code.count(old) == 1, old
        code = code.replace(old, new)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        src, exe, data = root / "test.c", root / "test", root / "input"
        src.write_text(code)
        for sanitizer in (False, True):
            opts = (
                ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-no-pie"]
                if sanitizer
                else []
            )
            subprocess.run(
                ["gcc", "-O2", "-std=c11", "-pthread", *opts, src, "-o", exe],
                check=True,
            )
            for rows in [10000] if sanitizer else [10000, 100000]:
                for cancel in (False, True):
                    data.write_bytes(b"1\n" * rows + (b"bad\n" if cancel else b""))
                    p = subprocess.run(
                        [exe] + [data] * 7, capture_output=True, text=True, timeout=60
                    )
                    assert p.returncode == int(cancel), p.stderr
                    assert p.stdout == ("" if cancel else f"{rows * 7}\n")
                    if cancel:
                        assert p.stderr.startswith("Unhandled Fail effect: stop:")
                    print(
                        rows,
                        "cancel" if cancel else "ok",
                        "sanitized" if sanitizer else "normal",
                        p.stderr.splitlines()[-1],
                    )


if __name__ == "__main__":
    run(Path(sys.argv[1]))
