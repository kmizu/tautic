#!/usr/bin/env python3
"""Checks what `verify` can prove without help, with any program that has the command line of `tautic`.

usage: run.py [--tautic path] [name of a task file]...
"""
import argparse, json, os, pathlib, re, shutil, subprocess, sys, tempfile, time

here = pathlib.Path(__file__).resolve().parent
options = argparse.ArgumentParser()
options.add_argument("--tautic", default=str(here.parent.parent / "rust" / "target" / "release" / "tautic"))
options.add_argument("names", nargs="*")
options = options.parse_args()
os.environ.setdefault("TAUTIC_STDLIB", str(here.parent.parent / "stdlib"))

# The files with the ending .txt have errors on purpose, so commands for the whole project must not read them.
scratch = tempfile.TemporaryDirectory()
files = [(path, "proved") for path in sorted((here / "tasks").glob("*.taut"))]
for name, expected in (("Open", "open"), ("Wrong", "refuted")):
    files.append((pathlib.Path(shutil.copy(here / f"{name}.taut.txt", pathlib.Path(scratch.name) / f"{name}.taut")), expected))

wrong = 0
for path, expected in files:
    if options.names and path.stem not in options.names:
        continue
    properties = [(number, found[1]) for number, line in enumerate(path.read_text().splitlines(), 1)
                  if (found := re.match(r"property (\w+)", line))]
    started = time.time()
    done = subprocess.run([options.tautic, "check", "--json", str(path)], capture_output=True, text=True)
    seconds = time.time() - started
    try:
        errors = [d for d in json.loads(done.stdout).get("diagnostics", []) if d["severity"] == "error"]
    except ValueError:
        sys.exit(f"{path.name}: no JSON from {options.tautic}\n{done.stderr}")
    results = {name: "proved" for _, name in properties}
    for error in errors:
        name = [name for number, name in properties if number <= error["span"]["startLine"]][-1:]
        if not name:
            sys.exit(f"{path.name}: {error['message']}")
        results[name[0]] = {"T030": "open", "E090": "refuted"}.get(error["code"], error["code"])
    for name, result in results.items():
        if result != expected:
            wrong += 1
            print(f"{path.stem}.{name}: expected {expected}, but it is {result}")
    counts = ", ".join(f"{list(results.values()).count(r)} {r}" for r in sorted(set(results.values())))
    print(f"{path.stem}: {counts}, {seconds:.1f} s")
sys.exit(1 if wrong else 0)
