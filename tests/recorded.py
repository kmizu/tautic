#!/usr/bin/env python3
"""Asks the kernel and the search for counterexamples again what the compiler in Scala answered.

`recorded/*.trace.xz` has the questions and answers of its kernel: every declaration of the standard library and the examples of
December 2026, each also in wrong copies, and its tests. The two kernels were written independently, so these answers stay as
they are. They include all terms, and do not change with the library. `recorded/search.jsonl.xz` has the answers for the
machines and values in `rust/elab/tests/search` and `bench/automation/tasks`.
"""
import glob, lzma, os, subprocess, sys

from native import directory
from snapshot import ENV, ROOT, TAUTIC


def program(name):
    return os.path.join(os.path.dirname(TAUTIC), name + (".exe" if os.name == "nt" else ""))


def main():
    with directory() as where:
        files = []
        for packed in sorted(glob.glob(f"{ROOT}/tests/recorded/*.xz")):
            files.append(os.path.join(where, os.path.basename(packed)[:-3]))
            with lzma.open(packed) as f, open(files[-1], "wb") as out:
                out.write(f.read())
        traces, answers = ([f for f in files if f.endswith(end)] for end in (".trace", ".jsonl"))
        # With --labels, the variables have arbitrary names, and the answers have to stay the same.
        commands = [[program("tautic-kernel"), *traces], [program("tautic-kernel"), "--labels", *traces]] + [[program("tautic-search"), f] for f in answers]
        sys.exit(any([subprocess.run(c, cwd=ROOT, env=ENV).returncode != 0 for c in commands]))


if __name__ == "__main__":
    main()
