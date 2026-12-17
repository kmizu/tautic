"""Linux probe for the generated StreamSum C11 program. No external Python packages."""

from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

# Run the report after the runtime's own final sweep, including on Fail.
probe = r"""
#include <dirent.h>
static int descriptors(void) {
  DIR *dir = opendir("/proc/self/fd");
  if (!dir) abort();
  int count = 0;
  while (readdir(dir)) ++count;
  closedir(dir);
  return count - 3; /* dot entries and the probe itself */
}
static int baseline;
static void report(void) {
  FILE *f = fopen("/proc/self/status", "r");
  char line[256];
  long hwm = 0;
  while (fgets(line, sizeof(line), f)) {
    if (sscanf(line, "VmHWM: %ld", &hwm) == 1) break;
  }
  fclose(f);
  fprintf(stderr, "METRICS %ld %zu %zu %d\n", hwm, peak, taut_bytes, descriptors()-baseline);
}
"""


def instrument(c):
    main = "int main(int argc, char** argv) {"
    increment = "taut_bytes += b->bytes;"
    assert c.count(main) == c.count(increment) == 1 and "atexit(taut_sweep)" in c
    c = c.replace("size_t taut_bytes,", "size_t peak, taut_bytes,")
    c = c.replace(
        increment, increment + "\n  if (taut_bytes > peak) peak = taut_bytes;"
    )
    # The second workload repeats the same effect with identical input and
    # continuation, checking every result before resuming the program once.
    call = "taut_val_t reply = taut_fold_lines(io, args);"
    assert c.count(call) == 1
    c = c.replace(
        call,
        r"""
      taut_val_t reply = taut_unit();
      unsigned repeats = (unsigned)strtoul(argv[2], NULL, 10);
      for (unsigned i = 0; i < repeats; ++i) {
        reply = taut_fold_lines(io, args);
        if (argv[3][0] == '1') {
          if (reply.tag != TAUT_TAG_OPT_NONE) abort();
        } else if (reply.tag != TAUT_TAG_OPT_SOME || strcmp(reply.fields[0].s, argv[4])) abort();
      }""",
    )
    return c.replace(
        main, probe + main + "\n  baseline = descriptors(); atexit(report);"
    )


def run(source):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        c, exe, path = root / "sum.c", root / "sum", root / "data"
        c.write_text(instrument(source.read_text()))
        subprocess.run(
            [
                "gcc",
                "-O2",
                "-std=c11",
                "-Werror=implicit-function-declaration",
                c,
                "-o",
                exe,
            ],
            check=True,
        )
        print(
            "rows opens result median_ms max_RSS_KiB peak_managed_B final_managed_B FD_delta"
        )
        for n, opens in ((10000, 1), (100000, 1), (1, 10000), (1, 100000)):
            for cancel in (False, True):
                path.write_bytes(b"1\n" * n + (b"stop\n1\n" if cancel else b""))
                times, stats = [], []
                for _ in range(5):
                    start = time.perf_counter()
                    proc = subprocess.run(
                        [exe, path, str(opens), str(int(cancel)), str(n)],
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    times.append((time.perf_counter() - start) * 1000)
                    assert proc.returncode == int(cancel), proc.stderr
                    assert proc.stdout == ("" if cancel else f"{n}\n")
                    if cancel:
                        assert "Read failed or invalid number" in proc.stderr
                    mark, *values = proc.stderr.splitlines()[-1].split()
                    metrics = list(map(int, values))
                    assert (
                        mark == "METRICS" and metrics[0] > 0 and metrics[2:] == [0, 0]
                    ), metrics
                    assert metrics[1] < 1024 * 1024, "managed heap grew past 1 MiB"
                    stats.append(metrics)
                print(
                    n,
                    opens,
                    "cancel" if cancel else "ok",
                    round(statistics.median(times), 2),
                    *map(max, zip(*stats)),
                )


if __name__ == "__main__":
    run(Path(sys.argv[1]))
