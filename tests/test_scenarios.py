"""`tautic test`: programs in the simulated computer of a scenario."""
import json, os, shutil, subprocess, unittest

from native import LINUX, PROGRAMS, directory, finish
from snapshot import ENV, ROOT, TAUTIC

SIMULATED = f"{PROGRAMS}/simulation"


def scenarios(file):
    """The errors of each scenario of a program, or one text if they could not run."""
    exit, out, err = finish([TAUTIC, "test", file, "--strict", "--total", "--json"])
    assert out, err
    answer = json.loads(out)
    assert (exit == 0) == answer["ok"], out
    return {t["name"]: t["errors"] for t in answer["tests"]} if "tests" in answer else answer["error"]


def write(path, text):
    with open(path, "w", encoding="utf-8", newline="") as f:
        f.write(text if isinstance(text, str) else json.dumps(text))


class ScenarioTest(unittest.TestCase):
    def setUp(self):
        self.where = self.enterContext(directory())

    def errors(self, file, *cases):
        """`cases` are scenarios without their names, or texts in JSON."""
        write(file.removesuffix(".taut") + ".test.json", "[" + ",".join(
            c if isinstance(c, str) else json.dumps({"name": str(i), **c}) for i, c in enumerate(cases)) + "]")
        found = scenarios(file)
        return found if isinstance(found, str) else [e for errors in found.values() for e in errors]

    def test_examples(self):
        found = 0
        for file in subprocess.run(["git", "ls-files", "examples/*.test.json"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split():
            with open(f"{ROOT}/{file}", encoding="utf-8") as f:
                names = [case["name"] for case in json.load(f)]
            if not LINUX and any(name in file for name in ("site-watch", "private-tasks")):
                continue  # They need SQLite.
            found += 1
            self.assertEqual(scenarios(f"{ROOT}/{file.removesuffix('.test.json')}.taut"), {name: [] for name in names}, file)
        self.assertGreater(found, 5)

    def test_cases_are_independent_and_do_not_reach_real_files(self):
        live = os.path.join(self.where, "private.txt").replace("\\", "/")
        write(live, "original")
        file = os.path.join(self.where, "Main.taut")
        write(file, f"""object Main {{
  import Prelude.*
  import AppIO.*
  def main: AppIO[Unit] = {{
    do {{
      val before <- readFile({json.dumps(live)})
      val ok <- writeFile({json.dumps(live)}, "new")
      val text: String = before match {{
        case Option.None => "empty"
        case Option.Some(s) => s
      }}
      print(text)
    }}
  }}
}}""")
        write(os.path.join(self.where, "Main.test.json"), [
            {"name": "mistake", "stdout": "wrong", "expectFiles": {}}, {"name": "fresh", "stdout": "empty", "expectFiles": {live: "new"}}])
        found = scenarios(file)
        self.assertEqual({name: len(errors) for name, errors in found.items()}, {"mistake": 2, "fresh": 0}, found)
        with open(live) as f:
            self.assertEqual(f.read(), "original")

    def test_bad_suites_fail_before_the_program_runs(self):
        file, cases = os.path.join(self.where, "Main.taut"), os.path.join(self.where, "Main.test.json")
        write(file, "object Main { import BigUInt.*; def main: BigUInt = { 1 } }")
        self.assertIsInstance(scenarios(file), str)
        for text in ["[]", "{", "[{}]", '[{"name":"x","stdout":"","typo":true}]', '[{"name":"x","stdout":"","stdout":"1"}]', '[{"name":"x","stdout":""},{"name":"x","stdout":""}]']:
            write(cases, text)
            self.assertIsInstance(scenarios(file), str, text)
        write(cases, [{"name": "one", "stdout": "1\n"}])
        self.assertEqual(scenarios(file), {"one": []})
        for source in ["partial def main: BigUInt = { 1 }", "def main: BigUInt = { 1 } property bad: 1 === 2 = by { reflexivity }"]:
            write(file, f"object Main {{ import Prelude.*; import BigUInt.*; {source} }}")
            self.assertIsInstance(scenarios(file), str, source)

    def both(self, program, module, run, world, scenario):
        """`stdlib/Simulation.taut` and the simulated computer of a scenario have to give the same results. Gives the lines of the library."""
        shutil.copy(f"{SIMULATED}/{program}.taut", self.where)
        inside, outside = (os.path.join(self.where, f"{name}.taut") for name in ("Inside", "Outside"))
        write(inside, f"""object Inside {{
  import Prelude.*
  import List.*
  import String.*
  import Option.*
  import Host.*
  import Bytes.*
  import Simulation.*
  import {program}.*
  import {module}.*
  def pairs(own xs: List[Pair[String, String]]): String = {{
    xs match {{ case [] => "" case Pair.Mk(k, v) :: rest => k ++ "=" ++ v ++ ";" ++ pairs(rest) }}
  }}
  def main: String = {{
    val result = {run}(everything, {world})
    val end = result.end match {{ case SimEnd.Returns(_) => "returns" case SimEnd.Raises(m) => "raises " ++ m case SimEnd.Waits => "waits" }}
    result.world.stdout ++ "END " ++ end ++ "|" ++ result.world.stderr ++ "|" ++ bigIntToString(result.world.exitCode) ++ "|" ++
      pairs(simWithout(result.world.files, "-"))
  }}
}}""")
        exit, library, err = finish([TAUTIC, "run", inside])
        self.assertEqual(exit, 0, err)
        effect = program == "EffectTalk"
        write(outside, f"object Outside {{\n  import Prelude.*\n  import {'Effect' if effect else 'AppIO'}.*\n  import {program}.*\n  def main: {'Eff[Row, Unit]' if effect else 'AppIO[Unit]'} = {{ everything }}\n}}\n")
        self.assertEqual(self.errors(outside, {"stdout": library[:library.index("END ")], **scenario}), [], library)
        return library.splitlines()

    def test_files_clock_and_connections_like_in_the_library(self):
        self.assertEqual(self.both("HostTalk", "SimulateApp", "simulateApp", """simWorld.copy(stdin = ["typed"], env = [Pair.Mk("HOME", "/me")], clock = 5000, denied = ["locked"],
           clients = [simClient(9000, "héllo")], peers = [simPeer("db", 5432, "welcome")],
           programs = [simProgram("git", "cleän", 0), simProgram("make", "stop", 2)])""", {
            "stdin": ["typed"], "env": {"HOME": "/me"}, "now": 5000, "denyWrites": ["locked"], "clients": [{"port": 9000, "sends": "héllo", "receives": "bye"}],
            "peers": [{"host": "db", "port": 5432, "sends": "welcome", "receives": "hello!"}],
            "programs": [{"program": "git", "stdout": "cleän"}, {"program": "make", "args": ["all"]}, {"program": "make", "args": [], "stdout": "stop", "exitCode": 2}],
            "expectCommands": [["git", "status"], ["make"], ["git", "log", "-1"]],
            "stderr": "trouble\n", "exitCode": 3, "expectFiles": {"log/a.txt": "one two", "log/deep/b.txt": "é"}}), [
            "yesyesnoyesnonoéyes",
            "yesnoyesyesyesno",
            "a.txt|deep/copy|log/none/one two",
            "4,0,1 nonoyes",
            "2",
            "/me none 5000 typed noneyesno",
            "2 3 46 none",
            "refused invalid",
            "welc,ome,",
            "in use",
            "2;timeout;;6500",
            "private",
            "127.0.0.1 3,3 héllo error closed",
            "invalid 4,5 error failed refused closed db db welcome closed closed",
            "0 cleän ,2 stop ,not found,invalid,<cleän>",
            "END returns|trouble",
            "|3|log/deep/b.txt=é;log/a.txt=one two;"])

    def test_effects_like_in_the_library(self):
        self.assertEqual(self.both("EffectTalk", "SimulateEffect", "simulateEffect[Row, Unit]", r"""simWorld.copy(args = ["a", "b"], stdin = ["in"], clock = 7, denied = ["locked"],
           files = [Pair.Mk("lines", "x\r\ny"), Pair.Mk("gap", "x\n\ny"), Pair.Mk("state", "0"), Pair.Mk("locked", "0")])""", {
            "args": ["a", "b"], "stdin": ["in"], "now": 7, "denyWrites": ["locked"], "files": {"lines": "x\r\ny", "gap": "x\n\ny", "state": "0", "locked": "0"},
            "stderr": "Unhandled Fail effect: enough\n", "exitCode": 1, "expectFiles": {"lines": "x\r\ny", "gap": "x\n\ny", "state": "9", "locked": "0"}}), [
            "a,b in <x><y> none none", "8 yes no none", "left read:nothing right <x><y><x><y> 9 7",
            "END raises enough||0|state=9;lines=x", "y;gap=x", "", "y;locked=0;"])

    @staticmethod
    def request(path):
        return f"GET {path} HTTP/1.1\r\nHost: a\r\n\r\n"

    def clients(self, second, *talks):
        return [{"port": 49152, "sends": self.request(path), "receives":
                 f"HTTP/1.1 200 OK\r\nDate: Thu, 01 Jan 1970 00:00:0{second} GMT\r\nConnection: keep-alive\r\nContent-Type: text/plain\r\nContent-Length: {len(body)}\r\n\r\n{body}"}
                for path, body in talks]

    def test_the_next_client_waits_for_the_answer_to_the_one_before(self):
        talks = [("/sum", "4950"), ("/state", "0"), ("/stop", "bye")]
        self.assertEqual(self.both("TurnTalk", "SimulateApp", "simulateApp",
                                   f"simWorld.copy(clients = [{', '.join(f'simClient(49152, {json.dumps(self.request(path))})' for path, _ in talks)}])",
                                   {"clients": self.clients(0, *talks)}), ["49152", "100", "END returns||0|"])
        # The answer to /wait needs a second client, which arrives after a thousand looks.
        self.assertEqual(self.errors(os.path.join(self.where, "Outside.taut"), {
            "stdout": "49152\n1000\n", "clients": self.clients(1, ("/wait", "after 1"), ("/go", "gone"), ("/stop", "bye"))}), [])

    def test_requests_to_a_server(self):
        file = shutil.copy(f"{ROOT}/examples/NoteServer.taut", self.where)

        def errors(**scenario):
            return self.errors(file, {"stdout": "listening at http://127.0.0.1:8000/notes\n", **scenario})
        notes = {"path": "/notes"}
        self.assertEqual(errors(requests=[{**notes, "body": "a", "status": 201, "response": '["a"]'}, {**notes, "response": '["a"]'}]), [])
        self.assertEqual(errors(requests=[{"path": "/other"}, {**notes, "response": "?"}, {**notes, "port": 1}]), ["Runtime execution error: The program waits for something that never happens in this test"])
        self.assertEqual(errors(requests=[{"path": "/other"}, {**notes, "response": "?"}]), [
            'GET /other: status expected 200, got 404: "Not found\\n"', 'GET /notes: response expected "?", got "[]"'])
        self.assertEqual(errors(requests=[{**notes, "headers": {"host": "a.example", "X-One": "1"}, "expectHeaders": {"content-type": "application/json", "Set-Cookie": None}, "contains": ["[", "]"]}]), [])
        self.assertEqual(errors(requests=[{**notes, "expectHeaders": {"Content-Type": "text/plain", "Allow": "GET", "Connection": None}, "contains": ["[", "x"]}]), [
            'GET /notes: header Content-Type expected "text/plain", got "application/json"', 'GET /notes: header Allow expected "GET", got <absent>',
            'GET /notes: header Connection expected <absent>, got "keep-alive"', 'GET /notes: response without "x": "[]"'])
        self.assertTrue(errors())
        for bad in [{"requests": {}}, {"requests": [{}]}, {"requests": [{"path": "a b"}]}, {"requests": [{"path": "/", "port": 0}]}, {"clients": [{"port": 1}]},
                    {"peers": [{"host": "a", "sends": ""}]}, {"exitCode": 300}, {"now": 1.5}, {"requests": [{"path": "/", "typo": 1}]}, {"requests": [{"path": "/", "headers": {"a b": "1"}}]},
                    {"requests": [{"path": "/", "headers": {"a": "1\nb: 2"}}]}, {"requests": [{"path": "/", "contains": "a"}]}, {"programs": [{"args": []}]}, {"expectCommands": ["git"]}]:
            self.assertIsInstance(errors(**bad), str, bad)

    @unittest.skipUnless(LINUX, "SQLite is there on Linux")
    def test_databases(self):
        file = shutil.copy(f"{SIMULATED}/Ask.taut", self.where)
        outside = os.path.join(self.where, "outside.db")
        # The statements reach the database of the scenario and no other file.
        self.assertEqual(self.errors(
            file,
            {"args": ["a.db", f"ATTACH '{outside}' AS x", "ATTACH ':memory:' AS m", f"VACUUM INTO '{outside}'", "VACUUM", f"PRAGMA temp_store_directory = '{self.where}'", "SELECT load_extension('x')"],
             "stdout": "error 23\n0\nerror 23\n0\nerror 23\nerror 1\n"},
            # What an open transaction changed is lost. The next scenario starts without the tables of this one.
            {"args": ["a.db", "CREATE TABLE t (a, b)", "INSERT INTO t VALUES (1, x'00ff'), (9223372036854775807, 'é'), (1.5, NULL)", "BEGIN", "DELETE FROM t"], "stdout": "0\n3\n0\n3\n",
             "expectFiles": {}, "expectRows": [{"database": "a.db", "query": "SELECT * FROM t", "rows": [[1, "x'00ff'"], ["9223372036854775807", "é"], [1.5, None]]}]},
            {"args": ["a.db", "SELECT * FROM t"], "stdout": "error 1\n"},
            {"args": ["a.db", "SELECT * FROM t"], "databases": {"a.db": "CREATE TABLE t (a); INSERT INTO t VALUES (3)"}, "stdout": "1\n"},
            {"args": ["a.db"], "denyWrites": ["a.db"], "stdout": "error 14\n"},
            {"args": ["a.txt", "SELECT 1 FROM sqlite_master"], "files": {"a.txt": "This is a text and no database"}, "stdout": "error 26\n"}), [])
        self.assertFalse(os.path.exists(outside))

        one = {"args": ["a.db"], "stdout": "", "databases": {"a.db": "CREATE TABLE t (a); INSERT INTO t VALUES (3)"}}

        def ask(query, *rows):
            return {"database": "a.db", "query": query, "rows": list(rows)}
        self.assertEqual(self.errors(
            file, {**one, "expectRows": [ask("SELECT a FROM t", [4]), ask("SELECT b FROM t"), ask("SELECT 1; SELECT 2"), ask("")]}, {**one, "databases": {"a.db": "CREAT"}}), [
            'rows of "SELECT a FROM t" in "a.db" expected [[4]], got [[3]]',
            'rows of "SELECT b FROM t" in "a.db": no such column: b',
            'rows of "SELECT 1; SELECT 2" in "a.db": Only one statement is allowed here',
            'rows of "" in "a.db": The query is empty',
            'database "a.db": near "CREAT": syntax error'])
        for bad in [{}, ask("SELECT 1", 1), ask("SELECT 1", [True])]:
            self.assertIsInstance(self.errors(file, {**one, "expectRows": [bad]}), str, bad)


if __name__ == "__main__":
    unittest.main()
