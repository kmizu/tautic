"""Run on Linux with the C output of examples/ParallelRead.taut."""

from pathlib import Path
import subprocess
import sys
import tempfile

# A rendezvous in the child entrypoint would hang a sequential implementation.
# Each call must return with no child-owned descriptor still open.
harness = r"""
#include <dirent.h>
static int fds(void) {
  DIR *d = opendir("/proc/self/fd");
  if (!d) abort();
  int n = 0;
  while (readdir(d)) ++n;
  closedir(d);
  return n;
}
int main(int argc, char **argv) {
  if (argc != 4 || pthread_barrier_init(&barrier, NULL, 2)) abort();
  int before = fds();
  for (int i = 0; i < 300; ++i) {
    const char *a = i%3 == 1 ? argv[3] : argv[1];
    const char *b = i%3 == 2 ? argv[3] : argv[2];
    taut_val_t result = taut_read_both(a,b);
    if (i%3 == 0) {
      if (result.tag != TAUT_TAG_OPT_SOME) abort();
      taut_val_t pair = result.fields[0];
      if (strcmp(pair.fields[0].s,"left") || strcmp(pair.fields[1].s,"right")) abort();
    } else if (result.tag != TAUT_TAG_OPT_NONE) abort();
    if (fds() != before) abort();
    taut_sweep();
  }
  pthread_barrier_destroy(&barrier);
  return 0;
}
"""


def check(source):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        path, exe = root / "scope.c", root / "scope"
        left, right = root / "a", root / "b"
        left.write_bytes(b"left")
        right.write_bytes(b"right")
        code = source.read_text()
        entry = "static void *taut_read_child(void *ptr) {"
        assert code.count(entry) == 1
        probe = code.replace(
            entry,
            "static pthread_barrier_t barrier;\n"
            + entry
            + "\n  pthread_barrier_wait(&barrier);",
        )
        path.write_text(
            "#define main generated_main\n" + probe + "\n#undef main\n" + harness
        )
        subprocess.run(
            [
                "gcc",
                "-std=c11",
                "-pthread",
                "-O1",
                "-g",
                "-no-pie",
                "-fsanitize=address,undefined",
                "-fno-sanitize-recover=all",
                path,
                "-o",
                exe,
            ],
            check=True,
        )
        subprocess.run([exe, left, right, root / "missing"], timeout=30, check=True)
        print(
            "300 scoped joins passed with both children at the barrier and no descriptor growth"
        )


if __name__ == "__main__":
    check(Path(sys.argv[1]))
