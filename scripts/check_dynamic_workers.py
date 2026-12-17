"""Require a native ShardAudit worker to refill before a blocked sibling returns."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

source = Path(sys.argv[1]).read_text(encoding="utf8")
windows = os.name == "nt"
cc = next(([x] for x in ("clang", "gcc", "cc") if shutil.which(x)), ["zig", "cc"])
if not windows:
    cc.append("-pthread")


def insert(anchor, replacement):
    global source
    if source.count(anchor) != 1:
        raise ValueError(f"expected one runtime hook: {anchor}")
    source = source.replace(anchor, replacement)


anchor = "static _Thread_local const char *taut_failure;"
insert(anchor, anchor + r"""
static taut_stop threads, entered, refilled, active, running[4], started[12];
#ifdef _WIN32
#define INC(p,n) (InterlockedExchangeAdd((p),(n)) + (n))
#else
#define INC(p,n) (atomic_fetch_add((p),(n)) + (n))
#endif
""")
insert("taut_job *job = ptr;", "taut_job *job = ptr;\n  INC(&threads,1);")
insert("    taut_perform(current);", r"""
    size_t task = (size_t)(current - pool->jobs), group = task / 3;
    if (task >= 12 || INC(&started[task],1) != 1) abort();
    if (INC(&active,1) > 4 || INC(&running[group],1) > 2) abort();
    if (task % 3 == 0) {
      INC(&entered,1);
      while (taut_stopped(&entered) < 4) {}
    } else {
      taut_stop_all(&refilled);
    }
    /* A barrier between rounds would deadlock here. */
    if (!task) while (!taut_stopped(&refilled)) {}
    taut_perform(current);
    INC(&running[group],-1);
    INC(&active,-1);
""")
anchor = "taut_run_appio(prog, argc, argv);"
insert(anchor, anchor + r"""
  if (taut_stopped(&threads) != 4 || taut_stopped(&active)) abort();
  for (int i=0; i<12; ++i) if (taut_stopped(&started[i]) != 1) abort();
""")
with tempfile.TemporaryDirectory() as tmp:
    directory = Path(tmp)
    code = directory / "audit.c"
    exe = directory / ("audit.exe" if windows else "audit")
    code.write_text(source, encoding="utf8")
    subprocess.run(cc + ["-O2", "-std=c11", str(code), "-o", str(exe)], check=True, timeout=120)
    services = ["api", "billing", "search", "web"]
    for name in services:
        for i in range(3):
            (directory / f"{name}.{i}.log").write_bytes(b"ERROR\n" * (i + 1))
    for _ in range(10):
        r = subprocess.run([exe], cwd=directory, capture_output=True, text=True, check=True, timeout=10)
        if r.stdout.splitlines() != [f"{s} errors=6 peak=3 shard=2" for s in services]:
            raise RuntimeError(r.stdout)
    print("10 runs: 4 workers, 12 unique starts, group cap 2, refill before join, 0 active at exit")
