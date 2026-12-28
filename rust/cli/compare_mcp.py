#!/usr/bin/env python3
"""Asks `tautic mcp` of both versions the same questions and shows where the answers differ.

    python3 cli/compare_mcp.py

Needs the classes of the Scala version (`sbt compile`) and `cargo build --release`.
"""
import concurrent.futures, difflib, json, os, re, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PROGRAMS = [["bash", f"{ROOT}/bin/tautic"], [os.environ.get("TAUTIC_RUST", f"{ROOT}/rust/target/release/tautic")]]

MODERN = {"io.modelcontextprotocol/protocolVersion": "2026-07-28", "io.modelcontextprotocol/clientCapabilities": {}}
COMMUTES = "forall (a: BigUInt, b: BigUInt) => a + b === b + a"
DRAFT = """object Draft {
  import Prelude.*
  def next(x: BigInt): BigInt = { x + 1z }
  property later(x: BigInt): next(x) === x + 1z = by { ?todo }
  property wrong(x: BigInt): next(x) === x = by { refl }
}"""
HOLES = "import Prelude.*\nimport BigUInt.*\nproperty p(a: BigUInt, b: BigUInt): a + b === b + a = by { ?go }\ndef f(b: Bool): BigInt = { ? }"

TALK = """import Prelude.*
import AppIO.*
import Option.*
def main: AppIO[Unit] = {
  do {
    val line <- readLine
    val _ <- writeText("r", "2")
    printLine(line match { case Option.Some(s) => s case Option.None => "none" })
  }
}
"""

LINES = [
    '{oops', '{"jsonrpc":"2.0","id":1,"method":"x\\u00zz"}', "[]", "3",
    '{"jsonrpc":"2.0","id":null,"method":"ping"}', '{"jsonrpc":"2.0","id":1,"method":"nothing"}', '{"jsonrpc":"2.0","id":"a","method":"ping"}',
    '{"jsonrpc":"2.0","method":"notifications/initialized"}', '{"jsonrpc":"2.0","id":4,"result":{}}', '{"jsonrpc":"2.0","id":4}',
]
REQUESTS = [
    ("initialize", {"protocolVersion": "2025-06-18"}), ("initialize", {"protocolVersion": "1999-01-01"}), ("initialize", {}),
    ("server/discover", {}), ("server/discover", {"_meta": MODERN}), ("tools/list", {}), ("tools/list", {"_meta": MODERN}), ("ping", {"_meta": MODERN}),
    ("tools/list", {"_meta": {"io.modelcontextprotocol/protocolVersion": "1900-01-01"}}),
    ("tools/list", {"_meta": {"io.modelcontextprotocol/protocolVersion": "2026-07-28"}}),
    ("tools/call", {"name": "check", "arguments": {"source": "#eval 1z"}, "_meta": MODERN}), ("tools/call", {"name": "nothing"}), ("tools/call", {}),
]
CALLS = [
    ("check", {}), ("check", {"path": "missing.taut"}), ("check", {"path": "Use.taut"}), ("check", {"path": "<dir>/Use.taut"}),
    ("check", {"path": "Use.taut", "source": "import Base.*\n#eval base + 2z"}), ("check", {"path": "<dir>/project/src/Use.taut"}),
    ("check", {"source": 'def a: BigInt = { "x" }\ndef b: String = { 1z }'}), ("check", {"source": "#eval 6z * 7z"}), ("check", {"source": HOLES}),
    ("check", {"source": "import Prelude.*\nproperty p: 1z === 2z = by { sorry }"}), ("check", {"source": "def a: BigInt = { (1z }"}),
    ("check", {"source": "import Prelude.*\npartial def f(x: BigInt): BigInt = { f(x) }\ndef g(n: Nat): Nat = { n }"}),
    ("check", {"source": "import Prelude.*\nproperty p(x: BigInt, a: 0z < x): (5z < x) === true = verify"}),
    ("check", {"source": "import Prelude.*\nproperty p(a: Bool, b: Bool): a === b = by { cases(a) }"}),
    ("check", {"source": "import Prelude.*\ndef small(a: BigInt): Bool = { a < 10z }\nproperty p(a: BigInt, b: a < 5z): small(a) === true = verify"}),
    ("check", {"source": "import Prelude.*\n" + "".join(f"def f{i}: BigInt = {{ true }}\n" for i in range(13))}),
    ("check", {"source": HOLES, "native": True}), ("check", {"source": "#eval 1z", "native": True}), ("check", {"path": "Use.taut", "source": "", "native": True}),
    ("prove", {}), ("prove", {"statement": COMMUTES, "attempts": ["refl", "intros(a, b)\narith"]}),
    ("prove", {"statement": COMMUTES, "attempts": ["intros(a, b); refl", "nonsense(", "intros(a, b); induction(a)", 'exact("x)', "intros(a, b); exact(c)"]}),
    ("prove", {"statement": COMMUTES, "attempts": ["sorry"]}), ("prove", {"statement": COMMUTES}),
    ("prove", {"statement": "next(1z) === 2z", "attempts": ["refl"], "source": DRAFT}), ("prove", {"statement": "next(1z === 2z", "attempts": ["refl"], "source": DRAFT}),
    ("prove", {"statement": "next(1z) === 1z", "attempts": ["exact(wrong(1z))"], "source": DRAFT}), ("prove", {"statement": "1z === 1z", "source": "import Missing.*"}),
    ("prove", {"statement": "forall (x: BigUInt) => x + 0 === x"}), ("prove", {"statement": "forall (x: BigInt) => (x <= 0z) === true"}),
    ("prove", {"statement": "forall (x: BigInt) => (x <= 0z) === true", "attempts": ["omega"]}),
    ("prove", {"statement": "forall (a: BigInt, b: BigInt) => a * b === b * a"}), ("prove", {"statement": "forall (a: BigInt, b: BigInt) => (a + b) % 1 === a % 1"}),
    ("prove", {"statement": "forall (x: Missing) => x === x"}), ("prove", {"statement": "3z"}), ("prove", {"statement": "1z === 1z )"}),
    ("prove", {"statement": "forall (A: Type, x: A) => x === x", "attempts": ["intros(A, x); refl"]}),
    ("prove", {"statement": "forall (P: Prop, Q: Prop, h: P /\\ Q) => Q /\\ P", "attempts": ["intros(P, Q, h); obtain(a, b) = h; split; exact(b); exact(a)", "tauto"]}),
    ("prove", {"statement": "0z === 0z", "attempts": ["refl; refl"]}),
    ("run", {}), ("run", {"path": "missing.taut"}), ("run", {"source": "import Prelude.*\ndef main: BigInt = { 6z * 7z }"}), ("run", {"source": "import Prelude.*\ndef a: BigInt = { 1z }"}),
    ("run", {"source": "import Prelude.*\ndef main: BigInt = { true }"}), ("run", {"source": TALK, "args": ["a"], "stdin": ["one"]}), ("run", {"source": TALK}),
    ("search", {}), ("search", {"query": "reverse length"}), ("search", {"query": "strSlice", "limit": 1}), ("search", {"module": "AppIO", "query": "AppWorld args"}),
    ("search", {"module": "String", "query": "strContains"}), ("search", {"module": "Nowhere"}), ("search", {"module": "Option"}), ("search", {"query": "no such thing here"}),
    ("search", {"query": "base", "path": "<dir>/Use.taut"}), ("search", {"query": "helper", "path": "<dir>/project/src/Use.taut"}), ("search", {"query": "map", "limit": 5}),
    ("guide", {}), ("guide", {"topic": "proofs"}), ("guide", {"topic": "nothing"}),
]
FILES = {
    "Base.taut": "export def base: BigInt = { 20z }", "Use.taut": "import Base.*\n#eval base + 1z",
    "project/tautic.toml": 'src = "src"\npaths = ["more"]\n', "project/more/More.taut": "export def helper: BigInt = { 1z }\n",
    "project/src/Use.taut": "import More.*\n#eval helper",
}


def run(program):
    with tempfile.TemporaryDirectory(prefix="tautic-mcp-") as where:
        where = os.path.realpath(where)
        for name, text in FILES.items():
            os.makedirs(os.path.dirname(os.path.join(where, name)), exist_ok=True)
            with open(os.path.join(where, name), "w", encoding="utf-8") as f:
                f.write(text)
        requests = REQUESTS + [("tools/call", {"name": name, "arguments": arguments}) for name, arguments in CALLS]
        lines = LINES + [json.dumps({"jsonrpc": "2.0", "id": i + 100, "method": m, "params": p}) for i, (m, p) in enumerate(requests)]
        env = {**os.environ, "TAUTIC_STDLIB": f"{ROOT}/stdlib", "LC_ALL": "C.UTF-8"}
        done = subprocess.run([*program, "mcp"], input="\n".join(lines).replace("<dir>", where).encode(), capture_output=True, cwd=where, env=env)
        out = done.stdout.decode().replace(where, "<dir>").splitlines()
        answers = []
        for i, line in enumerate(out):
            answer = json.loads(line)
            number = answer.get("id")
            answers.append((requests[number - 100] if isinstance(number, int) and number >= 100 else f"line {i}", answer))
        return answers


def normal(answer):
    text = json.dumps(answer, indent=1, sort_keys=True, ensure_ascii=False).replace("\\n", "\n")
    # The reason why a text is no JSON is said in other words.
    text = re.sub(r'Parse error: (\\"|[^"])*', "Parse error", text)
    # Only the Rust version judges a statement without variables.
    text = re.sub(r"FALSE\.   \(closed proposition.*\n  evaluates to: .*\n(?=NOT PROVED)", "", text)
    # Declarations that fit a goal are found in another order, and only the first ones are shown.
    text = re.sub(r"  try: .*", lambda m: " | ".join(t for t in m[0].split(" | ") if "apply(" not in t and t.strip('",') != "auto"), text)
    return re.sub(r"\n  may apply: .*", "", text)


def main():
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        scala, rust = pool.map(run, PROGRAMS)
    different = 0
    for (question, a), (_, b) in zip(scala, rust):
        a, b = normal(a), normal(b)
        if a != b:
            different += 1
            print(f"===== {json.dumps(question, ensure_ascii=False)[:200]}")
            print("\n".join(list(difflib.unified_diff(a.split("\n"), b.split("\n"), "Scala", "Rust", lineterm="", n=1))[2:40]))
    if len(scala) != len(rust):
        different += 1
        print(f"{len(scala)} answers of the Scala version, {len(rust)} of the Rust version")
    print(f"{len(rust)} answers, {different} with differences")
    sys.exit(different > 0)


main()
