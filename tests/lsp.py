#!/usr/bin/env python3
"""Asks `tautic lsp` about some files and compares its answers with `answers/lsp.txt`.

    python3 tests/lsp.py [--write] [TEXT]    only the questions that contain TEXT
"""
import concurrent.futures, json, os, re, subprocess, sys, tempfile, time

from snapshot import ENV, ROOT, TAUTIC, check, wanted

LIB = """// Shapes and their sizes.
import Prelude.*
import BigUInt.*

// A point in the plane.
export case class Point(x: BigInt, y: BigInt)

// The colours.
export enum Colour { case Red; case Blue(depth: BigUInt) }

/// Adds the parts of a point.
@simp
export def total(p: Point): BigInt = { p.x + p.y }
export property sameTotal(p: Point): total(p) === total(p) = by { refl }
def hidden(n: BigUInt): BigUInt = { n }
"""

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

DOCUMENTS = {
    "Good.taut": """import Prelude.*
import BigUInt.*
import List.*
import Lib.*

// Doubles a number.
def double(n: BigUInt): BigUInt = { n + n }

def swap[A, B](p: Pair[A, B]): Pair[B, A] = { p match { case Pair.Mk(a, b) => Pair.Mk(b, a) } }

enum Tree { case Leaf; case Node(left: Tree, value: BigUInt, right: Tree) }

def size(t: Tree): BigUInt = {
  t match {
    case Tree.Leaf => 0
    case Tree.Node(l, v, r) => { val here = size(l) + size(r)
      here + 1 }
  }
}

def moved(p: Point, dx: BigInt): Point = { p.copy(x = p.x + dx) }
def paint(c: Colour): String = { c match { case Colour.Red => "red" case Colour.Blue(d) => "blue" } }

property doubleZero: double(0) === 0 = { refl }
property both(P: Prop, Q: Prop, hp: P, hq: Q): Q and P = by {
  split
  exact(hq)
  exact(hp)
}
property commutes(n: BigUInt, m: BigUInt): n + m === m + n = by { omega }
property appendNil(xs: List[BigUInt]): append(xs, List.Nil) === xs = by {
  induction(xs) {
    case Nil => refl
    case Cons(h, t) => { simp(ih) }
  }
}
def main(): BigInt = { total(moved(Point(1z, 2z), 3z)) }
""",
    "Holes.taut": """import Prelude.*
import BigUInt.*
import List.*
def later(n: BigUInt): BigUInt = { ?body }
property term(n: BigUInt): n + 0 === n = { ?proof }
property both(P: Prop, Q: Prop, hp: P, hq: Q): Q and P = by {
  split
  ?left
  exact(hp)
}
property inside(b: Bool): b === b = by {
  cases(b) {
    case True => { refl }
    case False => { ?second }
  }
}
property chain(n: BigUInt, m: BigUInt, h: n === m): m === n = by {
  have(back: m === n) { symmetry exact(h) }
  exact(back)
}
property all(P: Prop, Q: Prop): P and Q => Q and P = by {
  intro(h)
  obtain(p, q) = h
  split
  all_goals { assumption }
}
""",
    "Failed.taut": """import Prelude.*
import BigUInt.*
def fine(n: BigUInt): BigUInt = { n }
property both(P: Prop, Q: Prop, hp: P, hq: Q): Q and P = by {
  split
  refl
}
property missing(P: Prop, Q: Prop, hp: P, hq: Q): Q and P = by {
  split
  exact(hq)
}
def wrong(n: BigUInt): Bool = { n }
def after(n: BigUInt): BigUInt = { fine(n) }
""",
    "Syntax.taut": """import Prelude.*
import BigUInt.*
def fine(n: BigUInt, m: BigUInt): BigUInt = { n }
def broken(n: BigUInt): BigUInt = { fine(n, }
""",
    "Token.taut": "import Prelude.*\ndef a: String = { \"open }\n",
    "Module.taut": "// module\nmodule Demo {\n}\n",
    "Import.taut": "import Prelude.*\nimport Missing.*\ndef a: Bool = { true }\n",
    "Outdated.taut": """import Nat.*
def f(n: Nat): BigInt = { natToBigInt(n) }
""",
    "Gaps.taut": BOOKING,
    "Question.taut": BOOKING.replace("def overlaps", "// 会議 A と B の時間が重なるか\ndef overlaps"),
    "Unformatted.taut": "import Prelude.*\ndef  a( x:Bool ):Bool={x}\n\n\n\ndef b: Bool = {\ntrue\n}",
}

OWNERS = """object Owners {
  import Prelude.*
  import List.*
  def label(name: String, times: BigInt): String = { "item: " ++ name }
  def twice(name: String): Pair[String, String] = { Pair(name, name) }
  def apply(f: BigInt => String, n: BigInt): String = { f(n) }
  property same(name: String): twice(name) === Pair(name, name) = by { refl }
}"""
DOCUMENTS["Owners.taut"] = OWNERS

# Documents whose text is not complete, with the cursor at `|`.
CURSORS = """
import |
import Lib.|
import Lib.{|
|
def f(n: BigUInt): BigUInt = { n.| }
def f(n: BigUInt): BigUInt = { do| }
def f(p: Point): BigInt = { p.| }
def f(p: Point): BigInt = { p.x + | }
def f(c: Colour): BigUInt = { c match { case | } }
def f(c: Colour): BigUInt = { c match { case Colour.Red => 0 case | } }
def f(c: Colour): BigUInt = { c match { case Colour.| } }
def f(xs: List[BigUInt]): BigUInt = { xs.| }
def f(xs: List[BigUInt]): BigUInt = { val first = xs.length; fi| }
def f(n: |): BigUInt = { 0 }
def f(n: BigUInt): | = { 0 }
def f(n: BigUInt): BigUInt = { if (n.isZero) | else 0 }
def f(n: BigUInt): BigUInt = { total(| }
def f(n: BigUInt): BigUInt = { max(n, | }
def f(p: Point): BigInt = { Point(1z, 2z).| }
property p(n: BigUInt, h: n === 0): 0 === n = by { | }
property p(n: BigUInt, h: n === 0): 0 === n = by { exact(| }
property p(n: BigUInt, h: n === 0): 0 === n = by { symmetry exact(|) }
property p(n: BigUInt): n.| === n = { refl }
def f: Colour = { Colour.| }
def f(n: BigUInt): String = { s"a ${n.|}" }
def f(n: BigUInt): BigUInt = { bigU| }
""".strip("\n").split("\n")

HEAD = "import Prelude.*\nimport BigUInt.*\nimport List.*\nimport Lib.*\n"


def pos(text, at):
    before = text[:at]
    line = before.count("\n")
    return {"line": line, "character": len(before[before.rfind("\n") + 1:].encode("utf-16-le")) // 2}


def questions(name, text, uri):
    """Method and parameters, for every name in the text."""
    doc = {"textDocument": {"uri": uri}}
    yield "textDocument/documentSymbol", doc
    yield "textDocument/formatting", doc
    yield "textDocument/inlayHint", doc
    yield "tautic/surface", doc
    for i, line in enumerate(text.split("\n")):
        yield "textDocument/codeAction", {**doc, "range": {"start": {"line": i, "character": 0}, "end": {"line": i, "character": len(line)}}}
    seen = set()
    for m in re.finditer(r"\w+|[({]", text):
        place = {**doc, "position": pos(text, m.start())}
        for method in ["hover", "definition", "documentHighlight", "references", "prepareRename"]:
            if (m[0], method) not in seen or method in ("hover", "definition"):
                yield f"textDocument/{method}", {**place, "context": {"includeDeclaration": True}}
            seen.add((m[0], method))
        yield "tautic/infoview", place
        after = {**doc, "position": pos(text, m.end())}
        if m[0] == "(":
            yield "textDocument/signatureHelp", after


def session(name, text, where):
    """The messages of a session."""
    uri = "file://" + os.path.join(where, name)
    yield "textDocument/didOpen", {"textDocument": {"uri": uri, "version": 1, "text": text.replace("|", "") if name == "Cursor.taut" else text}}
    if name == "Cursor.taut":
        for i, c in enumerate(CURSORS):
            text = HEAD + c
            at = text.index("|")
            text = text[:at] + text[at + 1:]
            yield "textDocument/didChange", {"textDocument": {"uri": uri, "version": i + 2}, "contentChanges": [{"text": text}]}
            for method in ["completion", "signatureHelp"]:
                yield f"textDocument/{method}", {"textDocument": {"uri": uri}, "position": pos(text, at)}
        return
    yield from questions(name, text, uri)
    if name == "Owners.taut":
        edits = [("++ name", "++ missing"), ("++ name }", "++\n name."), ('"item: " ++ name', "?todo"), ("Pair(name, name) }", "Pair(name, name.clone) }")]
        doc = {"textDocument": {"uri": uri}, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 99, "character": 0}}}
        for i, (old, new) in enumerate(edits):
            yield "textDocument/didChange", {"textDocument": {"uri": uri, "version": i + 2}, "contentChanges": [{"text": text.replace(old, new)}]}
            yield "textDocument/inlayHint", doc
        yield "textDocument/didChange", {"textDocument": {"uri": uri, "version": 9}, "contentChanges": [{"text": text}]}
        for settings in [{"diagnostics": "error", "hints": False}, {"diagnostics": "off", "hints": True}, {"diagnostics": "off"}, {"diagnostics": "warning"}, {}]:
            yield "workspace/didChangeConfiguration", {"settings": {"tautic": {"ownership": settings}}}
            yield "textDocument/inlayHint", doc
            yield "textDocument/codeAction", doc
    if name == "Good.taut":
        lib = "file://" + os.path.join(where, "Lib.taut")
        for word, to in [("double", "twice"), ("size", "count"), ("here", "sum"), ("double", "size"), ("double", "def"), ("total", "all"), ("commutes", "swaps")]:
            yield "textDocument/rename", {"textDocument": {"uri": uri}, "position": pos(text, re.search(rf"\b{word}\b", text).start()), "newName": to}
        yield "workspace/symbol", {"query": "to"}
        yield "textDocument/didOpen", {"textDocument": {"uri": lib, "version": 1, "text": LIB.replace("total(p: Point): BigInt", "total(p: Point): BigUInt")}}
        yield "textDocument/didChange", {"textDocument": {"uri": lib, "version": 2}, "contentChanges": [{"text": LIB}]}
        yield "textDocument/definition", {"textDocument": {"uri": uri}, "position": pos(text, text.index("total"))}
        yield "textDocument/didClose", {"textDocument": {"uri": lib}}


CAPABILITIES = {
    "textDocument": {"publishDiagnostics": {"relatedInformation": True, "versionSupport": True},
                     "completion": {"completionItem": {"snippetSupport": True}}},
    "workspace": {"workspaceEdit": {"documentChanges": True}},
}


def run(name, text):
    with tempfile.TemporaryDirectory(prefix="tautic-lsp-") as where:
        where = os.path.realpath(where)
        for n, t in {name: text, "Lib.taut": LIB}.items():
            with open(os.path.join(where, n), "w", encoding="utf-8") as f:
                f.write(t)
        messages = [("initialize", {"rootUri": "file://" + where, "capabilities": CAPABILITIES}), *session(name, text, where), ("shutdown", {})]
        asked = {}
        data = b""
        for i, (method, params) in enumerate(messages):
            message = {"jsonrpc": "2.0", "method": method, "params": params}
            if "/did" not in method:
                message["id"] = i
                asked[i] = method, params
            body = json.dumps(message).encode()
            data += b"Content-Length: %d\r\n\r\n%s" % (len(body), body)
        # The search for mistakes that no property notices starts with the first text and needs a moment.
        first = data.index(b"Content-Length", data.index(b"textDocument/didOpen"))
        with subprocess.Popen([TAUTIC, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=where, env=ENV) as server:
            server.stdin.write(data[:first])
            server.stdin.flush()
            time.sleep(0 if "property" not in text else 1)
            output, errors = server.communicate(data[first:])
        answers, rest = [], output
        while rest:
            head, rest = rest.split(b"\r\n\r\n", 1)
            size = int(head.split(b":")[1])
            answer = json.loads(rest[:size].decode().replace(where, "<dir>").replace(ROOT, "<root>"))
            rest = rest[size:]
            question = asked.get(answer.get("id"))
            if question:
                place = question[1].get("position") or question[1].get("range", {}).get("start") or question[1].get("query", "")
                answers.append([question[0], place, answer.get("result", answer.get("error"))])
            else:
                answers.append([answer["method"], "", answer["params"]])
        return answers, errors.decode()


def normal(method, answer):
    if method == "textDocument/completion":
        # The order of items with the same rank means nothing.
        return "\n".join([str(answer["isIncomplete"]), *sorted({json.dumps({k: v for k, v in i.items() if k != "data"}, sort_keys=True, ensure_ascii=False) for i in answer["items"]})])
    return json.dumps(answer, indent=1, sort_keys=True, ensure_ascii=False)


def talk(name):
    answers, errors = run(name, DOCUMENTS.get(name, HEAD))
    if errors:
        print(errors[-2000:])
    return [(f"{name} {method} {json.dumps(place)}", normal(method, answer)) for method, place, answer in answers]


with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
    talks = list(pool.map(talk, [*DOCUMENTS, "Cursor.taut"]))
sys.exit(not check("lsp", [(q, a) for t in talks for q, a in t if wanted(q)]))
