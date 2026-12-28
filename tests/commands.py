#!/usr/bin/env python3
"""Runs commands and compares output, errors, exit codes and written files with `answers/commands.txt`.

    python3 tests/commands.py [--write] [TEXT]    only the commands that contain TEXT
"""
import concurrent.futures, json, os, re, shutil, subprocess, sys, tempfile

from snapshot import ENV, ROOT, TAUTIC, check, wanted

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
    "run programs/BackendParity.taut -- nest", "run programs/HostRequests.taut", "run programs/Patterns.taut",
    "run examples/ParallelEffects.taut", "run programs/Floats.taut",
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
        "programs/BackendParity.taut", "programs/HostRequests.taut", "programs/Patterns.taut", "programs/Floats.taut"]],
]


def normal(text):
    text = re.sub(r"\d+ms\)", "ms)", text)
    text = re.sub(r'"elapsedMs": \d+', '"elapsedMs": 0', text)
    return re.sub(r'time="[\d.]+"', 'time=""', text)


def run(command, where):
    for name, text in FILES.items():
        path = os.path.join(where, name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8", newline="") as f:
            f.write(text)
    for name in ["stdlib", "examples"]:
        os.symlink(f"{ROOT}/{name}", f"{where}/{name}")
    shutil.copytree(f"{ROOT}/tests/programs", f"{where}/programs")
    before = {name for name in FILES}
    done = subprocess.run([TAUTIC, *command.split()], cwd=where, env=ENV, capture_output=True, stdin=subprocess.DEVNULL, timeout=120)
    files, programs = [], []
    for base, dirs, names in os.walk(where):
        for name in sorted(names):
            path = os.path.relpath(os.path.join(base, name), where)
            if not path.startswith(("target/", "programs/")):
                with open(os.path.join(where, path), "rb") as f:
                    data = f.read()
                if data.startswith((b"\x7fELF", b"\0asm")):
                    programs.append(path)
                    continue
                text = data.decode()
                if path.endswith(".ll"):
                    # What the program does is compared below.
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
        ran = subprocess.run(command, cwd=os.path.join(where, os.path.dirname(path)), env=ENV, capture_output=True, input=b"one\ntwo\n", timeout=60)
        errors = ran.stderr.decode() if ran.returncode == 0 else ran.stderr.decode()[:300]
        files.append(f"--- program {path}: exit {ran.returncode}\n{ran.stdout.decode()}--- its errors\n{errors}")
    text = f"--- exit {done.returncode}\n--- output\n{done.stdout.decode()}--- errors\n{done.stderr.decode()}{''.join(sorted(files))}"
    return text.replace(where, "<dir>").replace(ROOT, "<root>").replace("\r\n", "\n")


def answer(command):
    with tempfile.TemporaryDirectory(prefix="tautic-commands-") as where:
        return f"tautic {command}", normal(run(command, os.path.join(where, "work")))


with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
    answers = list(pool.map(answer, [c for c in COMMANDS if wanted(f"tautic {c}")]))
sys.exit(not check("commands", answers))
