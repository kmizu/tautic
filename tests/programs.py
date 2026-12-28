#!/usr/bin/env python3
"""Runs programs with the evaluator and as native code, which have to do the same, and compares it with `answers/programs.txt`.

    python3 tests/programs.py [--write] [TEXT]    only the programs whose names contain TEXT
"""
import concurrent.futures, difflib, hashlib, os, subprocess, sys

from native import PROGRAMS, commands, directory, settled
from snapshot import ENV, ROOT, check, wanted

ALL = ("evaluator", "checks", "plain", "dev")
NATIVE = ALL[1:]


def step(*args, stdin="", **files):
    """One run. `files` are written before it, or deleted if they are `None`."""
    return list(args), stdin.encode() if isinstance(stdin, str) else stdin, files.pop("files", {})



LOGS = {f"{name}.{i}.log": "ERROR\n" * (i + 1) for name in ["api", "billing", "search", "web"] for i in range(3)}
PEAKS = {"api.log": "INFO", "api.log.1": "ERROR\nERROR", "billing.log": "INFO", "billing.log.1": "ok"}
BOOKING = [
    "hold:bad:1", "hold:1:0", "hold:1:1", "hold:2:2", "confirm:1:3", "confirm:1:3", "confirm:2:3", "cancel:1:3", "confirm:1:4", "cancel:1:5",
    "confirm:1:3", "cancel:1:5", "cancel:1:6", "release:2:7",
    # Cut to 64 bits, these are booking 1 and request 3.
    "hold:18446744073709551617:18446744073709551619", "release:18446744073709551617:8",
    *[f"hold:{i}:{i + 100}" for i in range(3, 53)], "hold:53:153", "release:3:154", "hold:53:153", "hold:53:155", "snapshot",
]
LINES = {
    "empty": "", "break": "\n", "breaks": "\n\n", "returns": "a\r\nb\rc\r\n\r", "one": "one", "stop": "a\nstop\nb", "zero": "a\0b\n", "wide": "é漢\n😀",
    "wrong": b"a\n\xc3\n",
}
# The parts of a file end after 262144 bytes, so some lines begin and end there.
LARGE = {"exact": "x" * 262143 + "\n" + "y" * 262142 + "\r\n" + "z" * 600000 + "\nend", "many": "".join(("aé漢😀 \r"[i * i % 7:i * i % 7 + i % 5] + "\n") for i in range(60000)) + "end"}
CHECKPOINT = [step("saved"), step("saved", "reset"), step("saved")] + [
    step("saved", files={"saved": text}) for text in ["7", "8", "9", "-1", "broken", "5\0009"]] + [step("blocked", "reset", files={"blocked/marker": "x"})]

# Programs without input, whose output is all that counts.
PLAIN = [
    "AlterWalk", "AttemptTalk", "ByteBranches", "ByteWalk", "DataLibrary", "FlagWalk", "Floats", "FoldWalk", "FunctionResults", "HashTalk", "Hashes",
    "LargeNumbers", "LlvmCollections", "LlvmFrames", "LlvmOwnership", "LlvmReuse", "LookupWalk", "Messages", "NestedPatterns", "NestedValues",
    "Patterns", "ScalaNames", "TextFormats", "Times", "TraitValues", "TypesAsValues",
]
EXAMPLES = ["Universes", "HelloApp", "VerifiedPayroll", "Traits", "PrivateMemory", "NestedTypes"]

SCENARIOS = {
    **{f"{name}.taut": (ALL, [step()]) for name in PLAIN},
    **{f"examples/{name}.taut": (ALL, [step()]) for name in EXAMPLES},
    "ConstantMemory.taut": (NATIVE, [step()]),
    "HostRequests.taut": (ALL, [step(".", stdin="a\n\nb")]),
    "FileSteps.taut": (ALL, [step(".")]),
    "FileFold.taut": (ALL, [step(*LINES, "missing", ".", files=LINES)]),
    "FileFold.taut large": (NATIVE, [step(*LARGE, files=LARGE)]),
    "examples/VerifiedCheckpoint.taut": (ALL, CHECKPOINT),
    "examples/VerifiedQuota.taut": (ALL, [
        step("nested/quota", stdin=" " * 5000 + "42\n"), step("nested/quota", stdin="101\n"), step(".", stdin="10\n")]),
    "examples/CheckedCopies.taut": (ALL, [
        step(), step("a"), step("a", "b", "b", files={"input.txt": "あ😀", "a": "unchanged"}), step("a", "invalid/key"), step("a", "../bad"),
        step("a", "nul.txt"), step("a", "input.txt"), step("b", "a", "d", "e", "f")]),
    "examples/AsyncStreams.taut": (ALL, [
        step(), step("one", "two", "one", "two", "two", "two", "one", files={"one": "1\r\n" * 1000, "two": "2"}), step("one", "third", "two", "one"),
        step("third", "one", "one", files={"third": "x"}), step("two", "third", files={"third": b"\xff"}), step("third", "one", files={"third": "1" * 65537})]),
    "examples/ShardAudit.taut": (ALL, [step("waves", files=LOGS), step(), step(files={"billing.1.log": None})]),
    "examples/NestedWorkers.taut": (ALL, [step(files={"a": "a", "b": "b"}), step(files={"b": None})]),
    "examples/ParallelEffects.taut": (ALL, [step("out", stdin="hello\n"), step()]),
    "examples/LogPeaks.taut": (ALL, [step("api", "1", "billing", "0", files=PEAKS), step("api", "1", "billing", "0", files={"api.log.1": None})]),
    "examples/EarlyYield.taut": (ALL, [step(files={"input.txt": text, "output.txt": "original"}) for text in ["", "あ😀"]]),
    "examples/QuickTasks.taut": (ALL, [step(files={"input.txt": "あ😀"}), step(files={"input.txt": None})]),
    "examples/OwnedFiles.taut": (ALL, [step(files={"input.txt": "input-あ😀\n" * 20000})]),
    "examples/ParallelRead.taut": (ALL, [
        step("left", "right", files={"left": "あ😀", "right": "B"}), step("right", "left"), step("left", "right", files={"left": ""}),
        step("left", "right", files={"left": b"\xff"}), step("left", "right", files={"left": None}), step("right", "left")]),
    "examples/StreamSum.taut": (ALL, [step("input")] + [
        step("input", files={"input": text}) for text in ["", "1\r\n" * 10000, "1\n" * 1000 + "stop\n1", "9223372036854775808\n2", b"1\n\xff"]]),
    "examples/StreamSum.taut large": (NATIVE, [step("input", files={"input": "1\r\n" * 100000})]),
    "examples/ConcurrentCounter.taut": (ALL, [step("count", "0", files={"count": "0"}), step("count", "0"), step("count", "1")]),
    "examples/VerifiedBookingApp.taut": (ALL, [step(*BOOKING)]),
    "examples/SalesReport.taut": (ALL, [step(files={"report.conf": "since=2024-02-29", "sales.csv": "date,shop,amount\n" + "2024-03-01,store,1.20\n" * 500})]),
}


def read(where):
    found = {}
    for base, _, names in os.walk(where):
        for name in names:
            path = os.path.join(base, name)
            with open(path, "rb") as f:
                found[os.path.relpath(path, where).replace(os.sep, "/")] = f.read()
    return found


def shown(data):
    if len(data) > 1000:
        return f"{len(data)} bytes, {hashlib.sha256(data).hexdigest()}"
    return data.decode(errors="backslashreplace")


def play(command, steps, evaluator):
    """What a program does, as text."""
    out = []
    with directory() as where:
        for args, stdin, files in steps:
            for name, text in files.items():
                path = os.path.join(where, name)
                if text is None:
                    os.remove(path)
                    continue
                os.makedirs(os.path.dirname(path), exist_ok=True)
                with open(path, "wb") as f:
                    f.write(text if isinstance(text, bytes) else text.encode())
            before = read(where)
            env = {**ENV, "TAUTIC_TEST_VALUE": "value"}
            done = subprocess.run([*command, *args], cwd=where, env=env, input=stdin, capture_output=True, timeout=300)
            errors = settled(done.stderr.decode().replace("\r\n", "\n").strip())
            if evaluator:
                errors = errors.removeprefix("Error: ")
            after = read(where)
            line = " ".join(args)
            out += [f"$ {line[:200]}", f"exit {done.returncode}", done.stdout.decode(errors="backslashreplace").replace("\r\n", "\n").rstrip("\n")]
            out += [f"errors: {errors}"] if errors else []
            out += [f"file {name}: {shown(data)}" for name, data in sorted(after.items()) if before.get(name) != data]
            out += [f"file {name} is gone" for name in sorted(before.keys() - after.keys())]
    return "\n".join(out)


def run(item):
    name, (kinds, steps) = item
    source = name.split(" ")[0]
    path = f"{ROOT}/{source}" if "/" in source else f"{PROGRAMS}/{source}"
    try:
        with directory() as out:
            answers = {kind: play(command, steps, kind == "evaluator") for kind, command in commands(path, out, kinds).items()}
    except Exception as e:
        return name, "", [f"===== {name}: {e}"]
    first, *others = answers.items()
    problems = [f"===== {name}: {first[0]} and {kind} differ\n" + "\n".join(line[:300] for line in list(
        difflib.unified_diff(first[1].split("\n"), answer.split("\n"), lineterm="", n=1))[2:30]) for kind, answer in others if answer != first[1]]
    return name, answers.get("plain", first[1]), problems


if __name__ == "__main__":
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(run, [(n, s) for n, s in SCENARIOS.items() if wanted(n)]))
    problems = [p for _, _, found in results for p in found]
    print("\n".join(problems), end="\n" if problems else "")
    same = check("programs", [(name, answer) for name, answer, _ in results])
    sys.exit(not same or bool(problems))
