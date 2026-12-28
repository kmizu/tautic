#!/usr/bin/env python3
"""Talks to `tautic serve`, `repl`, `serve-web`, `serve-machine` and `studio` of both versions and shows where the answers differ.

    python3 cli/compare_serve.py [TEXT]    only the talks whose name contains TEXT

Needs the classes of the Scala version (`sbt compile`) and `cargo build --release`.
"""
import concurrent.futures, difflib, json, os, re, subprocess, sys, tempfile, urllib.error, urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PROGRAMS = [["bash", f"{ROOT}/bin/tautic"], [os.environ.get("TAUTIC_RUST", f"{ROOT}/rust/target/release/tautic")]]

COMMUTES = "forall (a: BigUInt, b: BigUInt) => a + b === b + a"
BASE = "import Prelude.*\nimport BigUInt.*\nimport List.*"
HOLES = """import Prelude.*
import BigUInt.*
def twice(n: BigUInt): BigUInt = { n + n }
property easy(x: BigInt): x + 0z === x = by { ?easy }
property step(a: BigUInt, b: BigUInt): twice(a) === a + a = by { intros(a, b); ?inner }
property wrong(x: BigInt): (x < 5z) === true = by { ?wrong }
property open(x: BigInt, y: BigInt, h: x * x === y * y): (x === y) || (x === y) = by { ?open }
"""
DOOR = """import Prelude.*
import BigUInt.*
import List.*
machine Door {
  state { open: Bool = false, count: BigInt = 0z, name: String = "a", size: BigUInt = 2 }
  invariant { 0z <= count }
  action push(hard: Bool) { state.copy(open = hard) }
  action rename(to: String, times: BigInt) { state.copy(name = to) }
  action resize(size: BigUInt) { state.copy(size = Succ(size)) }
}
"""
WEB = """import Prelude.*
import String.*
import BigInt.*
import Web.*
def app: WebApp[BigInt] = {
  WebApp.Mk(0z, (n: BigInt, r: HttpRequest) => r match {
    case HttpRequest.Mk(method, path, body) =>
      if (path == "/away") { StepOut.Mk(n, HttpResponse.Mk(302z, "redirect:/there", "")) }
      else { StepOut.Mk(n + 1z, HttpResponse.Mk(200z, "text/plain", strConcat(path, strConcat("|", strConcat(body, bigIntToString(n)))))) }
  })
}
"""
MISTAKE = "import Prelude.*\ndef a: BigInt = { true }"

# `<n>` in a request is the state that the n-th request has made.
SERVE = [
    ("ping", {}), ("nothing", {}), ("checkSource", {}), ("checkSource", {"source": BASE}), ("checkSource", {"source": MISTAKE}), ("envSummary", {}),
    ("loadFile", {}), ("loadFile", {"path": "missing.taut"}), ("loadSource", {"source": MISTAKE}), ("loadSource", {"source": BASE + "\n#eval 1z + 2z"}),
    ("envSummary", {}), ("listSymbols", {}), ("startProof", {}), ("startProof", {"statement": "3z"}), ("startProof", {"statement": COMMUTES, "name": "commutes"}),
    ("step", {"stateId": 99, "tactic": "refl"}), ("step", {"stateId": 1, "tactic": "refl"}), ("step", {"stateId": 1, "tactic": "intros(a, b)"}),
    ("suggest", {"stateId": 2}), ("diagnose", {"stateId": 2}), ("findSpecs", {"stateId": 2}), ("falsify", {"stateId": 2}),
    ("batchStep", {"stateId": 2, "tactics": ["refl", "arith", "induct(a)", "oops("]}), ("getProofTrace", {"stateId": 3}), ("step", {"stateId": 3, "tactic": "refl"}),
    ("autoVerify", {"stateId": 2}), ("autoVerify", {"stateId": 2, "using": ["Nat_add_comm"]}), ("autoSolve", {"stateId": 1}), ("diagnose", {"stateId": 3}),
    ("proveGoal", {"statement": COMMUTES, "tactics": ["intros(a, b)", "arith"], "name": "again"}), ("proveGoal", {"statement": COMMUTES, "tactics": ["intros(a, b)"]}),
    ("proveGoal", {"statement": COMMUTES, "tactics": ["intros(a, b)", "refl"]}), ("proveGoal", {"statement": COMMUTES}), ("proveGoal", {}),
    ("falsify", {"statement": "forall (x: BigInt) => (x < 5z) === true"}), ("falsify", {"statement": "forall (x: BigInt) => x === x"}), ("falsify", {}),
    ("eval", {"expr": "2z * 21z"}), ("eval", {}), ("eval", {"expr": "true + 1z"}), ("findSpecs", {"query": "append assoc"}), ("findSpecs", {"query": "length", "limit": 3}),
    ("searchRules", {"query": "reverse"}), ("inspectHoles", {"source": HOLES}), ("inspectHoles", {"source": MISTAKE}),
    ("synthHoles", {"source": HOLES}), ("synthHoles", {}), ("synthHoles", {"source": MISTAKE}), ("surface", {"source": "export def a: BigInt = { 1z }"}), ("syntaxGuide", {}),
    ("modelCheck", {}), ("modelReplay", {}), ("loadSource", {"source": DOOR}), ("modelCheck", {}), ("modelCheck", {"mode": "reach", "predicate": "Door_Inv"}),
    ("modelCheck", {"mode": "reach"}), ("modelCheck", {"mode": "other"}), ("modelCheck", {"maxDepth": -1}), ("modelCheck", {"maxDepth": 1.5}), ("modelCheck", {"exhaustive": 3}),
    ("modelCheck", {"exhaustive": False, "maxDepth": 1}), ("modelCheck", {"exhaustive": True, "maxDepth": 1}), ("modelCheck", {"machine": "Window"}),
    ("modelReplay", {"steps": [{"action": "push", "args": ["true"]}]}), ("modelReplay", {"steps": [{"action": "pull", "args": []}]}),
    ("loadSource", {"source": "import Door.*"}), ("loadSource", {"source": "def one: BigInt = { 1z }"}), ("loadSource", {"source": "def two: BigInt = { one + 1z }\n#eval two"}),
    ("eval", {"expr": "two"}), ("loadSource", {"source": "def one: BigInt = { 2z }"}), ("envSummary", {}),
]
REPL = [
    ":help", ":env", "", ":nothing", ":load missing.taut", "import Prelude.*", "def a(", "  x: BigInt", "): BigInt = {", "  x + 1z // {", "}", "#eval a(2z)", "#check a",
    "def b: Bool = { 1z }", "property p(x: BigInt): a(x) === x + 1z = verify", "#axioms p", ":load Door.taut", "#print Door", "#print Eq", ":env", ":reset", "#eval a(2z)", "enum E { case A }", "#eval 1z", ":q", "never",
]
MACHINE = [
    ("GET", "/state"), ("GET", "/spec"), ("GET", "/"), ("POST", "/action/push", '{"hard": true}'), ("POST", "/action/Push/?hard=0"), ("POST", "/action/push"), ("POST", "/action/pull"),
    ("POST", "/action/rename", "to=a%20b+c&times=3"), ("POST", "/action/rename", '{"to": "x", "times": "z"}'), ("POST", "/action/resize", '{"size": 4}'), ("POST", "/action/resize?size=-1"), ("GET", "/state"),
]
SITE = [("GET", "/"), ("POST", "/a%20b?x=%31", "body"), ("GET", "/away"), ("GET", "/end")]
STUDIO = [
    ("GET", "/"), ("GET", "/app.js"), ("GET", "/styles.css"), ("GET", "/favicon.svg"), ("GET", "/other"), ("GET", "/api/examples"), ("POST", "/api/examples"), ("GET", "/api/docs"), ("GET", "/api/docs?lang=ja"),
    ("POST", "/api/check", "{"), ("POST", "/api/check", json.dumps({"source": HOLES})), ("POST", "/api/check", json.dumps({"source": MISTAKE})),
    ("POST", "/api/check", json.dumps({"source": HOLES, "collectHoles": False})), ("POST", "/api/check", json.dumps({"source": DOOR})),
    ("POST", "/api/infoview", json.dumps({"source": HOLES, "line": 4, "character": 82})), ("POST", "/api/infoview", json.dumps({"source": HOLES, "line": 0, "character": 0})),
    ("POST", "/api/proof", json.dumps({"sessionId": "s", "method": "startProof", "params": {"statement": COMMUTES}})),
    ("POST", "/api/proof", json.dumps({"sessionId": "s", "method": "step", "params": {"stateId": 1, "tactic": "intros(a, b); arith"}})),
    ("POST", "/api/proof", json.dumps({"method": "ping"})),
]
FILES = {"Door.taut": DOOR, "Site.taut": WEB, "Empty.taut": "import Prelude.*\ndef app: BigInt = { 1z }\n"}


def lines(program, where, env, command, given):
    done = subprocess.run([*program, command], input=("\n".join(given) + "\n").encode(), capture_output=True, cwd=where, env=env, timeout=300)
    return done.stdout.decode() + done.stderr.decode()


def serve(program, where, env):
    requests = [("{oops", "{oops")] + [(f"{m} {json.dumps(p)[:150]}", json.dumps({"id": i, "method": m, "params": p})) for i, (m, p) in enumerate(SERVE)]
    out = lines(program, where, env, "serve", [r for _, r in requests]).splitlines()
    return [(name, json.dumps(normal(json.loads(line)), indent=1, ensure_ascii=False, sort_keys=True)) for (name, _), line in zip(requests, out)]


def repl(program, where, env):
    return [("", lines(program, where, env, "repl", REPL))]


def pages(command, questions):
    class Stay(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, *_):
            return None

    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), Stay)

    def talk(program, where, env):
        cwd = ROOT if command[0] == "studio" else where
        running = subprocess.Popen([*program, *command, "--port", "0"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=cwd, env=env)
        try:
            start = []
            while not start or "Press Ctrl+C" not in start[-1]:
                line = running.stdout.readline().decode()
                if not line:
                    return [("start", "".join(start).replace("VZLit(1)", "1"))]
                start.append(line)
            port = re.search(r"http://[\w.]+:(\d+)", "".join(start))[1]
            answers = [("start", "".join(start).replace(port, "<port>"))]
            for method, path, *body in questions:
                request = urllib.request.Request(f"http://127.0.0.1:{port}{path}", "".join(body).encode() if method == "POST" else None, method=method)
                try:
                    reply = opener.open(request, timeout=120)
                except urllib.error.HTTPError as e:
                    reply = e
                text = reply.read().decode()
                if text.startswith("{"):
                    text = json.dumps(normal(json.loads(text)), indent=1, ensure_ascii=False, sort_keys=True)
                kept = {k.lower(): v for k, v in reply.headers.items() if k.lower() in ("location", "cache-control", "access-control-allow-origin")}
                kind = reply.headers["Content-Type"]
                answers.append((f"{method} {path} {''.join(body)[:100]}", f"{reply.status} {kind} {sorted(kept.items())}\n{text}"))
            return answers
        finally:
            running.terminate()
            running.wait()

    return talk


TALKS = {
    "serve": serve, "repl": repl, "serve-machine": pages(["serve-machine", "Door.taut"], MACHINE), "serve-machine missing": pages(["serve-machine", "Door.taut", "Window"], []),
    "serve-web": pages(["serve-web", "Site.taut", "--strict"], SITE), "serve-web wrong": pages(["serve-web", "Empty.taut"], []), "studio": pages(["studio"], STUDIO),
}


def normal(answer):
    """Without what differs between two runs and what the versions are free to choose."""
    if isinstance(answer, list):
        return [normal(a) for a in answer]
    if not isinstance(answer, dict):
        return answer
    answer = {k: normal(v) for k, v in answer.items() if k not in ("elapsedMs", "proofTerm", "term")}
    if "sessionId" in answer and answer["sessionId"] != "s":
        answer["sessionId"] = "<new>"
    # Declarations that fit a goal are found in another order, and only the first ones are shown.
    if "suggestions" in answer:
        answer["suggestions"] = [s for s in answer["suggestions"] if "apply(" not in s["tactic"]]
    answer.pop("relevantProperties", None)
    if "matches" in answer:
        answer["matches"].sort(key=lambda m: m["name"])
    return answer


def main():
    wanted = [(name, talk) for name, talk in TALKS.items() if not sys.argv[1:] or sys.argv[1] in name]
    different = count = 0
    with tempfile.TemporaryDirectory(prefix="tautic-serve-") as where, concurrent.futures.ThreadPoolExecutor(4) as pool:
        for name, text in FILES.items():
            with open(os.path.join(where, name), "w", encoding="utf-8") as f:
                f.write(text)
        env = {**os.environ, "TAUTIC_STDLIB": f"{ROOT}/stdlib", "LC_ALL": "C.UTF-8"}
        # Java tells on its own which options it was given.
        env = {k: v for k, v in env.items() if k not in ("JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS")}
        talks = [(name, [pool.submit(talk, p, where, env) for p in PROGRAMS]) for name, talk in wanted]
        for name, both in talks:
            scala, rust = [b.result() for b in both]
            count += len(rust)
            for (question, a), (_, b) in zip(scala, rust):
                if a != b:
                    different += 1
                    print(f"===== {name}: {question}")
                    print("\n".join(line[:300] for line in list(difflib.unified_diff(a.split("\n"), b.split("\n"), "Scala", "Rust", lineterm="", n=1))[2:30]))
            if len(scala) != len(rust):
                different += 1
                print(f"===== {name}: {len(scala)} answers of the Scala version, {len(rust)} of the Rust version")
    print(f"{count} answers, {different} with differences")
    sys.exit(different > 0)


main()
