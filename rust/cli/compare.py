#!/usr/bin/env python3
"""Runs the commands of the Scala compiler and of the one in Rust, and compares output, errors and exit codes.

    python3 rust/cli/compare.py [TEXT]    only the commands that contain TEXT

It needs `bin/tautic` and `cargo build --release`.
"""
import json, concurrent.futures
import difflib
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
PROGRAMS = [["bash", f"{ROOT}/bin/tautic"], [os.environ.get("TAUTIC_RUST", f"{ROOT}/rust/target/release/tautic")]]

# The property says nothing about a function that refuses too much.
BOOKING = """import Prelude.*
def overlaps(aStart: BigInt, aEnd: BigInt, bStart: BigInt, bEnd: BigInt): Bool = {
  aStart < bEnd && bStart < aEnd
}
property noDoubleBooking(
  aStart: BigInt, aEnd: BigInt, bStart: BigInt, bEnd: BigInt, validA: aStart < aEnd, validB: bStart < bEnd,
  free: overlaps(aStart, aEnd, bStart, bEnd) === false
): (aEnd <= bStart || bEnd <= aStart) === true = by {
  simp in free
  by_cases(aEnd <= bStart, before)
  refl
  by_cases(aStart < bEnd, c)
  rewrite(c) in free
  omega
  omega
}
"""

SYNTH = """import Prelude.*
import BigUInt.*
import List.*
def grow(n: BigUInt): BigUInt = {
  n match { case Zero => 1 case Succ(m) => Succ(grow(m)) }
}
property easy(x: BigInt): x + 0z === x = by { ?easy }
property more(n: BigUInt): grow(n) === Succ(n) = by { /* あ */ ?more }
property inner(a: BigUInt, b: BigUInt): grow(a) === Succ(a) = by { intros(a, b); ?inner }
property wrong(x: BigInt): (x < 5z) === true = by { ?wrong }
property open(x: BigInt, y: BigInt, h: x * x === y * y): (x === y) || (x === 0z - y) = by { ?open }
"""

OWNERS = """object Owners {
  import Prelude.*
  import List.*
  def label(name: String, times: BigInt): String = { "item: " ++ name }
  def twice(name: String): Pair[String, String] = { Pair(name, name) }
  def apply(f: BigInt => String, n: BigInt): String = { f(n) }
  property same(name: String): twice(name) === Pair(name, name) = by { refl }
}"""

# Runs a program for browsers.
DRIVER = """import { load, runIO } from "./WASM";
import fs from "node:fs";
const app = await load(fs.readFileSync("./WASM".replace(".mjs", ".wasm")));
const lines = fs.readFileSync(0, "utf8").split("\\n");
await runIO(app.main(), {
  args: ["a", "b"], newline: "\\n", readLine: () => lines.shift() ?? "", write: text => process.stdout.write(text),
  readFile(path) { try { return fs.readFileSync(path, "utf8"); } catch { return null; } },
  writeFile(path, text) { try { fs.writeFileSync(path, text); return true; } catch { return false; } },
});
"""

FILES = {
    "Good.taut": "import Prelude.*\nimport List.*\n\n/** Twice. */\nexport def twice(\n  x: BigInt\n): BigInt = { x + x }\nexport case class Point(x: BigInt, y: BigInt)\nexport enum Color {\n  case Red\n  case Mix(a: Color, b: Color)\n}\nval origin: Point = { Point(0z, 0z) }\npartial def loop(x: BigInt): BigInt = { loop(x) }\n#eval twice(4z)\n#check twice\n#print twice\n#print Color\n#axioms twice\n",
    "Two.taut": "import Prelude.*\ndef a: BigInt = { true }\ndef b: Bool = { missing }\ndef c: BigInt = { later }\ndef later: BigInt = { 1z }\n",
    "Syntax.taut": "import Prelude.*\ndef a: BigInt = { (1z }\ndef é: BigInt = { 😀 }\n",
    "Import.taut": "import Prelude.*\nimport Nowhere.*\ndef a: BigInt = { 1z }\n",
    "Bad.taut": "object Bad {\n  import Two.*\n}\n",
    "Former.taut": "import Prelude.*\nimport BigUInt.*\nexport def one: Nat = { Succ(Zero) }\n",
    "Holes.taut": "import Prelude.*\ndef a(n: BigInt, b: Bool): BigInt = { ?first }\ndef f(A: Type, x: A): A => A = { ? }\n",
    "Synth.taut": SYNTH,
    "Proved.taut": SYNTH[:SYNTH.index("property wrong")],
    "Gaps.taut": BOOKING,
    "Question.taut": BOOKING.replace("def overlaps", "// 会議 A と B の時間が重なるか\ndef overlaps"),
    "Refuted.taut": "import Prelude.*\nproperty p(x: BigInt, a: 0z < x): (5z < x) === true = verify\n",
    "Falsch.taut": "// あ\nimport Prelude.*\nproperty p(x: BigInt, a: 0z < x): (5z < x) === true = verify\n",
    "Axiom.taut": "import Prelude.*\naxiom anything: False\nexport def id[A](x: A): A = { x }\n",
    "Classic.taut": "import Prelude.*\nimport Classical.*\nexport def id[A](x: A): A = { x }\n",
    "Machine.taut": "import Prelude.*\nimport List.*\nmachine Door {\n  state { open: Bool = false, count: BigInt = 0z }\n  invariant { 0z <= count }\n  action push(hard: Bool) { state.copy(open = hard) }\n}\nexport def isOpen(d: Door): Bool = { d.open }\nexport def isShut(d: Door): Bool = { notBool(d.open) }\nexport def same(a: Door, b: Door): Bool = { a.count == b.count }\n",
    "trace.json": '[{"action": "push", "args": ["true"]}]',
    "bad-trace.json": '[{"action": "pull", "args": []}]',
    "no-trace.json": "[",
    "Bool.taut": "import Prelude.*\ndef a: BigInt = {\n  val wide = 1z\n    wide\n}\n",
    "Unshaped.taut": "import   Prelude.*\ndef a(x:BigInt):BigInt={\nx\n}\n",
    "Open.taut": "def a: BigInt = { \"open }\n",
    "project/tautic.toml": "[project]\nname = \"p\"\nstrict = false\ntotal = false\n",
    "project/src/Util.taut": "import Prelude.*\nexport def one: BigInt = { 1z }\npartial def loop(x: BigInt): BigInt = { loop(x) }\n",
    "project/src/Use.taut": "import Prelude.*\nimport Util.*\nexport def two: BigInt = { one + one }\n",
    "project/src/target/No.taut": "broken",
    "failing/tautic.toml": "name = 'failing'\n",
    "failing/src/A.taut": "import Prelude.*\nexport def a: BigInt = { true }\n",
    "old/tautic.toml": "tautic = \"99.0.0\"\n",
    "old/src/A.taut": "import Prelude.*\n",
    "empty/tautic.toml": "",
    "dependency/tautic.toml": "[dependencies]\nutil = { path = \"../project\" }\n",
    "dependency/src/Main.taut": "import Prelude.*\nimport util.Util.*\nexport def x: BigInt = { one }\n",
    "Talk.taut": """import Prelude.*
import AppIO.*
def main: AppIO[Unit] = {
  do {
    val line <- readLine
    val _ <- printLine("hi")
    val _ <- writeText("r", "2")
    printLine("end")
  }
}
""",
    "Owners.taut": OWNERS,
    "Public.taut": """import Prelude.*
import List.*
export def pair(own a: String, b: String): Pair[String, String] = { Pair(a, b) }
export def 長(名: String, f: String => String): String = { f("é😀" ++ 名) }
export def keep(xs: List[String], x: String): List[String] = { List.Cons(x, xs) }
""",
    "Uses.taut": "import Prelude.*\nimport Owners.*\ndef x: BigInt = { 1z }\n",
    "app/tautic.toml": "[project]\nname = \"app\"\n",
    "app/src/Main.taut": "import Prelude.*\nimport AppIO.*\nexport def main: AppIO[Unit] = { printLine(\"built\") }\n",
    "Talk.test.json": json.dumps([
        {"name": "good", "stdout": "hi\nend\n", "expectFiles": {"r": "2"}},
        {"name": "bad", "stdout": "ho\n", "stderr": "x", "exitCode": 3, "files": {"q": "1"}, "expectFiles": {"r": "3"},
         "clients": [{"sends": "a", "receives": "b"}], "requests": [{"path": "/x"}],
         "peers": [{"host": "h", "port": 1, "sends": "", "receives": "z"}], "expectCommands": [["a"]]},
        {"name": "rows", "stdout": "", "databases": {"d.db": "create table t(a, b, c, d); insert into t values (1, 2.5, 'x', x'00ff'), (null, 9007199254740993, '', '')"},
         "expectRows": [{"database": "d.db", "query": q, "rows": [[1, 2.5, "x", "x'00ff'"]]} for q in ["select * from t", "select 1; select 2", "nonsense", "attach 'x' as y"]]},
        {"name": "wrong", "stdout": "", "databases": {"d.db": "bad sql"}}]),
    "wrong/tautic.toml": "[dependencies]\nUtil = 3\n",
    "wrong/src/A.taut": "import Prelude.*\nimport util.Util.*\n",
}

CHECKED = ["Good", "Two", "Syntax", "Import", "Bad", "Former", "Holes", "Axiom", "Classic", "Open", "None", "Gaps", "Question", "Refuted", "Falsch"]
COMMANDS = [
    "", "help", "version", "--stdlib", "nonsense", "guide", "guide errors", "guide nothing", "check", "surface", "surface a b", "goals", "doc", "search Good.taut",
    *[f"check {f}.taut" for f in CHECKED],
    *[f"check {f}.taut --json" for f in CHECKED],
    *[f"check {f}.taut --format ai" for f in CHECKED],
    *[f"check {f}.taut --strict --total --format {form}" for f in ["Good", "Two", "Axiom", "Classic"] for form in ["sarif", "junit", "text"]],
    "check Classic.taut --strict --classical", "check Axiom.taut --strict --classical --json", "check Good.taut --total --json",
    *[f"surface {f}.taut{json}" for f in CHECKED if f != "None" for json in ["", " --json"]],
    "surface stdlib/List.taut", "surface stdlib/Task.taut --json", "surface stdlib/AppIO.taut", "surface stdlib/Classical.taut",
    "goals Holes.taut", "goals Holes.taut --json", "goals Good.taut", "goals Two.taut --json", "goals Two.taut",
    "synth Holes.taut", "synth Synth.taut", "synth Synth.taut --json", "synth Proved.taut --write --strict", "synth Proved.taut --json --strict",
    "synth Good.taut", "synth Two.taut --json", "synth None.taut", "synth",
    "doc Good.taut", "doc stdlib/List.taut", "doc stdlib/Task.taut", "doc Good.taut --out out/doc.md", "doc Two.taut",
    "search Good.taut twice", "search Good.taut color --json", "search stdlib/List.taut append", "search Two.taut a",
    "fmt --check Unshaped.taut Bool.taut", "fmt Unshaped.taut Open.taut", "fmt --check project", "fmt --wrong", "fmt nowhere", "fmt --stdin x",
    "verify-project project", "verify-project project --json", "verify-project project --strict --total --format sarif",
    "verify-project failing --format junit", "verify-project failing --json", "verify-project failing", "verify-project empty",
    "verify-project empty --json", "verify-project nowhere --json", "verify-project old", "verify-project dependency", "verify-project wrong",
    "build project", "build project --json", "build failing", "build empty", "build empty --json", "build old", "build dependency",
    "init new --name shop", "init project", "init", "doctor", "doctor --json", "doctor --stdlib nowhere", "doctor --wrong",
    "fetch project", "fetch project --json", "fetch wrong", "fetch wrong --json", "fetch dependency", "fetch a b", "add", "add --help", "add nowhere", "add x --tag a --rev b",
    *[f"model-check {a}{json}" for json in ["", " --json"] for a in [
        "", "None.taut", "Two.taut", "Good.taut", "Machine.taut", "Machine.taut Door", "Machine.taut Gate", "Machine.taut --reach isOpen",
        "Machine.taut --always isShut --depth 2", "Machine.taut --always missing", "Machine.taut --reach", "Machine.taut --reach isOpen --always isShut",
        "Machine.taut --depth -1", "Machine.taut --max-states 0", "Machine.taut --max-argument-tuples 1", "Machine.taut --max-states 1",
        "Machine.taut --replay trace.json", "Machine.taut --replay bad-trace.json", "Machine.taut --replay no-trace.json",
        "Machine.taut --replay nowhere.json", "Machine.taut --replay --depth", "Machine.taut --exhaustive", "Machine.taut --exhaustive --depth 2",
        "Machine.taut --mode reach --predicate isOpen", "Machine.taut --mode always --predicate isShut --exhaustive",
        "Machine.taut --mode step --predicate same", "Machine.taut --mode step", "Machine.taut --mode step --predicate same --depth 0",
        "Machine.taut --exhaustive --max-states x", "Machine.taut --mode safety --depth -1", "Machine.taut --exhaustive --wrong", "Two.taut --exhaustive",
        "Machine.taut a b --exhaustive", "examples/VerifiedQuota.taut", "examples/ScopeLifecycle.taut --exhaustive"]],
    "run", "run nowhere.taut", "run Good.taut", "run Two.taut", "run Talk.taut a b", "run Talk.taut -- a b", "run examples/VerifiedPayroll.taut",
    "run src/test/resources/BackendParity.taut -- nest", "run src/test/resources/HostRequests.taut", "run src/test/resources/Patterns.taut",
    "run examples/ParallelEffects.taut", "run src/test/resources/Floats.taut",
    *[f"test {t}{json}" for json in ["", " --json"] for t in ["", "Good.taut", "Talk.taut", "Talk.taut --total", "examples/StockCheck.taut", "examples/sales-server"]],
    "test --help", "test --wrong", "test Talk.taut --strict",
    "compile --backend jar", "compile --backend jar --json", "compile --out", "compile --fast", "compile nowhere.taut", "compile empty", "compile empty --json", "compile a b",
    "own", "own --wrong Good.taut", "own nowhere", *[f"own {f}.taut{o}" for f in ["Owners", "Public", "Uses", "Good", "Two", "Holes", "Axiom"] for o in ["", " --json"]],
    "own Owners.taut Uses.taut Two.taut Bad.taut", "own Good.taut --signatures", "own Public.taut --signatures", "own Public.taut --write", "own Public.taut --write --json",
    "own examples --signatures", "own examples --json", "own stdlib --signatures", "own project",
    "toolchain", "toolchain wrong", "toolchain install now", "toolchain remove",
    "compile Talk.taut", "compile Talk.taut --json --dev", "compile Talk.taut -o out/talk --debug", "compile Talk.taut --backend wasm -o out/talk",
    "compile Talk.taut --backend wasm --json", "compile Talk.taut --backend wasm --dev", "compile Talk.taut --backend wasm --debug", "compile Talk.taut --strict --total",
    "compile Good.taut", "compile Two.taut", "compile Two.taut --json", "compile Owners.taut", "compile Owners.taut --json", "compile Owners.taut --backend wasm", "compile Public.taut",
    "compile Axiom.taut --strict", "compile Holes.taut", "compile app", "compile app --json", "compile project", "compile --backend LLVM app -o x.y", "build app", "build app --json",
    *[f"compile {f}{b}" for b in ["", " --backend wasm"] for f in [
        "examples/VerifiedPayroll.taut", "examples/VerifiedQuota.taut", "examples/ParallelEffects.taut", "examples/SalesReport.taut",
        "src/test/resources/BackendParity.taut", "src/test/resources/HostRequests.taut", "src/test/resources/Patterns.taut", "src/test/resources/Floats.taut"]],
]

# Errors of ownership have no exact place until erased programs know the places of expressions.
WAITING = ["own Owners.taut", "own Owners.taut --json", "own Owners.taut Uses.taut Two.taut Bad.taut", "compile Owners.taut", "compile Owners.taut --json"]


def normal(text):
    text = re.sub(r"\d+ms\)", "ms)", text)
    text = re.sub(r'"elapsedMs": \d+', '"elapsedMs": 0', text)
    text = re.sub(r'time="[\d.]+"', 'time=""', text)
    # The Rust version needs no Java.
    text = re.sub(r"\[OK\] java: .*\n", "", text).replace("Check Java, Prelude", "Check Prelude")
    text = re.sub(r' *\{\s*"name": "java",[^}]*\},?\n', "", text)
    # The system says why a file cannot be read, in other words than Java.
    text = re.sub(r"(Cannot read [^:]*): .*", r"\1", text)
    # Declarations that fit a goal are found in no particular order there, and only the first five are shown.
    text = re.sub(r"(  suggestions: ).*", lambda m: m[1] + ", ".join(t for t in m[0].split(": ", 1)[1].split(", ") if not t.startswith("apply(")), text)
    text = re.sub(r'\{\s*"tactic": "apply\([^}]*\},?\s*', "", text)
    # Numbers of unknown types differ.
    text = re.sub(r"\?\d+ :", "? :", text)
    return text


def run(program, command, where):
    env = {**os.environ, "TAUTIC_STDLIB": f"{ROOT}/stdlib", "LC_ALL": "C.UTF-8", "TAUTIC_PROOFS": "off"}
    # Java tells on the error output that it has read them.
    env = {name: value for name, value in env.items() if name not in ("JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS")}
    for name, text in FILES.items():
        path = os.path.join(where, name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8", newline="") as f:
            f.write(text)
    for name in ["stdlib", "examples"]:
        os.symlink(f"{ROOT}/{name}", f"{where}/{name}")
    # A copy, since some commands write into `src`.
    shutil.copytree(f"{ROOT}/src/test/resources", f"{where}/src/test/resources")
    before = {name for name in FILES}
    done = subprocess.run([*program, *command.split()], cwd=where, env=env, capture_output=True, stdin=subprocess.DEVNULL, timeout=120)
    files, programs = [], []
    for base, dirs, names in os.walk(where):
        for name in sorted(names):
            path = os.path.relpath(os.path.join(base, name), where)
            # The Scala version keeps the headers of modules there.
            if not path.startswith(("target/", "src/test/")) and "/target/interfaces" not in path:
                with open(os.path.join(where, path), "rb") as f:
                    data = f.read()
                if data.startswith((b"\x7fELF", b"\0asm")):
                    programs.append(path)
                    continue
                text = data.decode()
                if path.endswith(".ll"):
                    # Another order of the parts. What the program does is compared below.
                    text = ""
                if path not in before or text != FILES[path]:
                    files.append(f"--- file {path}\n{text}")
    # Compiled programs run, since their bytes can differ.
    for path in sorted(programs):
        command = [os.path.join(where, path), "a", "b"]
        if path.endswith(".wasm"):
            driver = os.path.join(where, os.path.dirname(path), "driver.mjs")
            with open(driver, "w", encoding="utf-8") as f:
                f.write(DRIVER.replace("WASM", os.path.basename(path).replace(".wasm", ".mjs")))
            command = ["node", os.path.basename(driver)]
        ran = subprocess.run(command, cwd=os.path.join(where, os.path.dirname(path)), env=env, capture_output=True, input=b"one\ntwo\n", timeout=60)
        errors = ran.stderr.decode() if ran.returncode == 0 else ran.stderr.decode()[:300]
        files.append(f"--- program {path}: exit {ran.returncode}\n{ran.stdout.decode()}--- its errors\n{errors}")
    text = f"--- exit {done.returncode}\n--- output\n{done.stdout.decode()}--- errors\n{done.stderr.decode()}{''.join(sorted(files))}"
    return text.replace(where, "<dir>").replace(ROOT, "<root>").replace("\r\n", "\n")


def compare(command):
    answers = []
    for program in PROGRAMS:
        # The answers of the Scala version are kept until it, or its input changes.
        kept = os.path.join(CACHE, hashlib.sha256(f"{VERSION} {command}".encode()).hexdigest()) if program is PROGRAMS[0] else None
        if kept and os.path.exists(kept):
            with open(kept, encoding="utf-8") as f:
                answers.append(f.read())
            continue
        with tempfile.TemporaryDirectory(prefix="tautic-compare-") as where:
            answers.append(run(program, command, os.path.join(where, "work")))
        if kept:
            with open(kept, "w", encoding="utf-8") as f:
                f.write(answers[-1])
    return command, [normal(a) for a in answers]


def version():
    """Changes with the classes of the Scala version, the library and the input."""
    sha = hashlib.sha256(repr((FILES, "2")).encode())
    for top in ["target/scala-3", "kernel/target", "stdlib"]:
        for base, _, names in sorted(os.walk(os.path.join(ROOT, top))):
            for name in sorted(names):
                if name.endswith((".class", ".taut")):
                    path = os.path.join(base, name)
                    sha.update(f"{path} {os.path.getsize(path)} {os.path.getmtime(path)}".encode())
    return sha.hexdigest()


CACHE = f"{ROOT}/target/compare"


def main():
    global VERSION
    VERSION = version()
    os.makedirs(CACHE, exist_ok=True)
    commands = [c for c in COMMANDS if not sys.argv[1:] or any(word in c for word in sys.argv[1:])]
    different = 0
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        for command, (scala, rust) in pool.map(compare, commands):
            if command in WAITING:
                if scala == rust:
                    different += 1
                    print(f"===== tautic {command}: the same now. Take it out of WAITING.")
            elif scala != rust:
                different += 1
                print(f"===== tautic {command}")
                print("\n".join(list(difflib.unified_diff(scala.split("\n"), rust.split("\n"), "Scala", "Rust", lineterm="", n=1))[:40]))
    print(f"{len(commands)} commands, {different} with differences, {len(WAITING)} waiting")
    sys.exit(different > 0)


main()
