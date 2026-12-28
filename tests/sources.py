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
    return done.returncode, *(settled(t.decode("utf-8", "replace").replace("\r\n", "\n").replace(cwd, "<dir>").replace("<dir>\\", "<dir>/")) for t in (done.stdout, done.stderr))


def shown(result):
    exit, out, err = result
    # What the linker says depends on the system.
    err = re.sub(r"clang failed \(exit \d+\):\n.*?\n\n", "clang failed\n", err, flags=re.S).replace("folder in LIB.", "folder in LIBRARY_PATH.")
    return f"exit {exit}\n{out}" + (f"--- errors\n{err}" if err else "")


def files(at, sources):
    """The program at this position and the modules that it needs from its suite, or else from the examples."""
    suite, _, file = sources[at][0].split(" ")
    found, texts = {file: sources[at][1]}, [sources[at][1]]
    while texts:
        for module in re.findall(r"\bimport (\w+)", texts.pop()):
            name = f"{module}.taut"
            if name in found or os.path.exists(f"{ROOT}/stdlib/{name}"):
                continue
            near = [i for i, (t, _) in enumerate(sources) if t.startswith(f"{suite} ") and t.endswith(f" {name}")]
            if near:
                found[name] = sources[min(near, key=lambda i: abs(i - at))][1]
            elif os.path.exists(f"{ROOT}/examples/{name}"):
                with open(f"{ROOT}/examples/{name}", encoding="utf-8") as f:
                    found[name] = f.read()
            else:
                continue
            texts.append(found[name])
    return file, found


def answer(file, found):
    with directory() as where:
        for name, source in found.items():
            with open(os.path.join(where, name), "w", encoding="utf-8", newline="") as f:
                f.write(source)
        source = found[file]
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
    sources = read(f"{ROOT}/tests/sources.txt")
    asked = [i for i, (title, _) in enumerate(sources) if wanted(title)]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        answers = list(pool.map(lambda i: answer(*files(i, sources)), asked))
    sys.exit(not check("sources", [(sources[i][0], text) for i, text in zip(asked, answers)]))


if __name__ == "__main__":
    main()
