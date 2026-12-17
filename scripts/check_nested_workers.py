"""Instrument the emitted NestedWorkers C runtime and check worker overlap."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

source = Path(sys.argv[1]).read_text(encoding="utf8")
windows = os.name == "nt"
compiler = next(([cc] for cc in ("clang", "gcc", "cc") if shutil.which(cc)), ["zig", "cc"])
if not windows:
    compiler.append("-pthread")

# Fail if any of the nested I/O operations attempts to start a worker.
lines = source.splitlines(keepends=True)
sites = 0
for i, line in enumerate(lines):
    if "_beginthreadex(" in line or "pthread_create(" in line:
        sites += 1
        if "taut_worker" not in line:
            lines[i] = '  abort(); /* unexpected nested spawn */\n' + line
assert sites == 6, "check the spawn sites in the generated runtime"
source = "".join(lines)
marker = "static _Thread_local const char *taut_failure;"
assert source.count(marker) == 1
source = source.replace(marker, marker + r"""
static taut_stop active, started;
#ifdef _WIN32
#define ADD(ptr,n) (InterlockedExchangeAdd((ptr),(n)) + (n))
#else
#define ADD(ptr,n) (atomic_fetch_add((ptr),(n)) + (n))
#endif
""")
entry = "taut_job *job = ptr;"
assert source.count(entry) == 1
source = source.replace(entry, entry + r"""
  if (ADD(&active,1) > 2) abort();
  ADD(&started,1);
  /* A serial fallback for the entire outer group would hang here. */
  while (taut_stopped(&started) < 2) {}
""")
leave = "taut_sweep();\n  return 0;"
assert source.count(leave) == 1
source = source.replace(leave, "ADD(&active,-1);\n  " + leave)
end = "taut_run_appio(prog, argc, argv);"
assert source.count(end) == 1
source = source.replace(end, end + "\n  if (taut_stopped(&started)!=3 || taut_stopped(&active)) abort();")
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)
    c = path / "instrumented.c"
    c.write_text(source, encoding="utf8")
    binary = path / ("jobs.exe" if windows else "jobs")
    subprocess.run(compiler + ["-std=c11", "-O2", str(c), "-o", str(binary)], check=True, timeout=120)
    for name in ("a", "b"):
        (path / name).write_bytes(name.encode())
    result = subprocess.run([str(binary)], cwd=path, capture_output=True, timeout=10, check=True)
    assert result.stdout.splitlines() == [b"left", b"right", b"last"]
    print("outer workers started=3 peak=2 nested spawns=0 active after join=0")
