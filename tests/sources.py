#!/usr/bin/env python3
"""Checks and runs the small programs in `sources.txt` and compares with `answers/sources.txt`.

    python3 tests/sources.py [--write] [TEXT]    only the programs whose title contains TEXT

A program with a `main` runs in the evaluator and as native code. Only a difference between the two is written down.
"""
import concurrent.futures, os, re, subprocess, sys

from native import WINDOWS, directory, environment, settled
from snapshot import ENV, ROOT, TAUTIC, check, read, wanted


def run(*command, cwd, env=ENV):
    done = subprocess.run(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=300)
    return done.returncode, *(settled(t.decode("utf-8", "replace").replace("\r\n", "\n").replace(cwd, "<dir>")) for t in (done.stdout, done.stderr))


def shown(result):
    exit, out, err = result
    # What the linker says depends on the system.
    err = re.sub(r"clang failed \(exit \d+\):\n.*?\n\n", "clang failed\n", err, flags=re.S).replace("folder in LIB.", "folder in LIBRARY_PATH.")
    return f"exit {exit}\n{out}" + (f"--- errors\n{err}" if err else "")


def answer(title, source):
    file = title.split(" ")[-1]
    with directory() as where:
        with open(os.path.join(where, file), "w", encoding="utf-8", newline="") as f:
            f.write(source)
        checked = run(TAUTIC, "check", file, cwd=where)
        parts = [f"--- check\n{shown(checked)}"]
        if checked[0] != 0:
            return parts[0]
        parts.append(f"--- own\n{shown(run(TAUTIC, 'own', file, cwd=where))}")
        if re.search(r"(?<!partial )\bdef main\b", source):  # A partial one may have no end.
            result = run(TAUTIC, "run", file, cwd=where)
            parts.append(f"--- run\n{shown(result)}")
            compiled = run(TAUTIC, "compile", file, "--dev", "-o", "program.exe", cwd=where, env=environment("dev"))
            if compiled[0] != 0:
                if not (WINDOWS and "-lsqlite3" in compiled[2]):  # Its machines in CI do not have this library.
                    parts.append(f"--- compile\n{shown(compiled)}")
            elif (native := run(os.path.join(where, "program.exe"), cwd=where)) != result:
                parts.append(f"--- native\n{shown(native)}")
        return "\n".join(p.removesuffix("\n") for p in parts)


def main():
    sources = [(title, source) for title, source in read(f"{ROOT}/tests/sources.txt") if wanted(title)]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        answers = list(pool.map(lambda s: answer(*s), sources))
    sys.exit(not check("sources", [(title, text) for (title, _), text in zip(sources, answers)]))


if __name__ == "__main__":
    main()
