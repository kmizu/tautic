#!/usr/bin/env python3
"""Asks `tautic mcp` and compares its answers with `answers/mcp.txt`.

    python3 tests/mcp.py [--write] [TEXT]    only the questions that contain TEXT
"""
import json, os, subprocess, sys, tempfile

from snapshot import ENV, ROOT, TAUTIC, check, wanted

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


def run():
    with tempfile.TemporaryDirectory(prefix="tautic-mcp-") as where:
        where = os.path.realpath(where)
        for name, text in FILES.items():
            os.makedirs(os.path.dirname(os.path.join(where, name)), exist_ok=True)
            with open(os.path.join(where, name), "w", encoding="utf-8") as f:
                f.write(text)
        requests = REQUESTS + [("tools/call", {"name": name, "arguments": arguments}) for name, arguments in CALLS]
        lines = LINES + [json.dumps({"jsonrpc": "2.0", "id": i + 100, "method": m, "params": p}) for i, (m, p) in enumerate(requests)]
        done = subprocess.run([TAUTIC, "mcp"], input="\n".join(lines).replace("<dir>", where).encode(), capture_output=True, cwd=where, env=ENV)
        out = done.stdout.decode().replace(where, "<dir>").splitlines()
        answers = []
        for i, line in enumerate(out):
            answer = json.loads(line)
            number = answer.get("id")
            answers.append((requests[number - 100] if isinstance(number, int) and number >= 100 else f"line {i}", answer))
        return answers


def shown(question):
    return question if isinstance(question, str) else " ".join([question[0], json.dumps(question[1], ensure_ascii=False)])


answers = [(shown(q), json.dumps(a, indent=1, sort_keys=True, ensure_ascii=False).replace("\\n", "\n")) for q, a in run()]
sys.exit(not check("mcp", [(q, a) for q, a in answers if wanted(q)]))
