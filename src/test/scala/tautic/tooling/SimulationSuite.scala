package tautic.tooling

import java.nio.file.{Files, Path, StandardCopyOption}
import munit.FunSuite
import tautic.util.Json

/** `stdlib/Simulation.taut` and the simulated computer of `tautic test` have to give the same results. */
class SimulationSuite extends FunSuite {
  private val paths = ProjectTooling.resolveSearchPaths()

  private def both(program: String, imports: String, run: String, world: String, scenario: String)(implicit loc: munit.Location): List[String] = {
    val dir = Files.createTempDirectory("simulation")
    Files.copy(Path.of("src/test/resources/simulation", s"$program.taut"), dir.resolve(s"$program.taut"), StandardCopyOption.REPLACE_EXISTING)

    // The program in the world of the library. Its output is the output of a program without any input.
    val inside = dir.resolve("Inside.taut")
    Files.writeString(inside, s"""object Inside {
      |  import Prelude.*
      |  import List.*
      |  import String.*
      |  import Option.*
      |  import Host.*
      |  import Bytes.*
      |  import Simulation.*
      |  import $program.*
      |  import $imports.*
      |  def pairs(own xs: List[Pair[String, String]]): String = {
      |    xs match { case [] => "" case Pair.Mk(k, v) :: rest => k ++ "=" ++ v ++ ";" ++ pairs(rest) }
      |  }
      |  def main: String = {
      |    val result = $run(everything, $world)
      |    val end = result.end match { case SimEnd.Returns(_) => "returns" case SimEnd.Raises(m) => "raises " ++ m case SimEnd.Waits => "waits" }
      |    result.world.stdout ++ "END " ++ end ++ "|" ++ result.world.stderr ++ "|" ++ bigIntToString(result.world.exitCode) ++ "|" ++
      |      pairs(simWithout(result.world.files, "-"))
      |  }
      |}""".stripMargin)
    Files.writeString(dir.resolve("Inside.test.json"), """[{"name":"x","stdout":"?"}]""")
    val library = tautic.runtime.Runner.runFile(inside, paths, tautic.runtime.RuntimeHost.live(Nil).copy(printLine = _ => ()))
      .fold(e => fail(e), identity)

    // The same program in a scenario.
    val outside = dir.resolve("Outside.taut")
    Files.writeString(outside, s"object Outside {\n  import Prelude.*\n  import ${if (program == "EffectTalk") "Effect" else "AppIO"}.*\n  import $program.*\n  def main: ${if (program == "EffectTalk") "Eff[Row, Unit]" else "AppIO[Unit]"} = { everything }\n}\n")
    val output = library.take(library.indexOf("END "))
    Files.writeString(dir.resolve("Outside.test.json"), s"""[{"name":"same","stdout":${Json.Str(output).compact},$scenario}]""")
    val results = AppTests.run(outside, paths, strict = true, total = true).fold(e => fail(e), identity)
    assertEquals(results.flatMap(_.errors), Nil, library)
    library.linesIterator.toList
  }

  test("the library and scenario tests simulate the same files, clock and connections") {
    val end = both("HostTalk", "SimulateApp", "simulateApp",
      """simWorld.copy(stdin = ["typed"], env = [Pair.Mk("HOME", "/me")], clock = 5000, denied = ["locked"],
           clients = [simClient(9000, "héllo")], peers = [simPeer("db", 5432, "welcome")],
           programs = [simProgram("git", "cleän", 0), simProgram("make", "stop", 2)])""",
      """"stdin":["typed"],"env":{"HOME":"/me"},"now":5000,"denyWrites":["locked"],
         "clients":[{"port":9000,"sends":"héllo","receives":"bye"}],
         "peers":[{"host":"db","port":5432,"sends":"welcome","receives":"hello!"}],
         "programs":[{"program":"git","stdout":"cleän"},{"program":"make","args":["all"]},{"program":"make","args":[],"stdout":"stop","exitCode":2}],
         "expectCommands":[["git","status"],["make"],["git","log","-1"]],
         "stderr":"trouble\n","exitCode":3,"expectFiles":{"log/a.txt":"one two","log/deep/b.txt":"é"}""")
    assertEquals(end, List(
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
      "|3|log/deep/b.txt=é;log/a.txt=one two;"
    ))
  }

  test("the library and scenario tests simulate the same effects") {
    val end = both("EffectTalk", "SimulateEffect", "simulateEffect[Row, Unit]",
      """simWorld.copy(args = ["a", "b"], stdin = ["in"], clock = 7, denied = ["locked"],
           files = [Pair.Mk("lines", "x\r\ny"), Pair.Mk("gap", "x\n\ny"), Pair.Mk("state", "0"), Pair.Mk("locked", "0")])""",
      """"args":["a","b"],"stdin":["in"],"now":7,"denyWrites":["locked"],
         "files":{"lines":"x\r\ny","gap":"x\n\ny","state":"0","locked":"0"},
         "stderr":"Unhandled Fail effect: enough\n","exitCode":1,"expectFiles":{"lines":"x\r\ny","gap":"x\n\ny","state":"9","locked":"0"}""")
    assertEquals(end, List("a,b in <x><y> none none", "8 yes no none", "left read:nothing right <x><y><x><y> 9 7",
      "END raises enough||0|state=9;lines=x", "y;gap=x", "", "y;locked=0;"))
  }

  test("the scenarios of the key-value server pass") {
    val app = Path.of("examples/key-value-server/src/Main.taut")
    val results = AppTests.run(app, app.getParent +: paths, strict = true, total = true).fold(e => fail(e), identity)
    assertEquals(results.map(r => r.name -> r.errors), List("refuses a file that is not a log" -> Nil, "explains its arguments" -> Nil))
  }

  /** The command line also runs on a thread with a large stack. */
  private def largeStack(tests: => Either[String, List[AppTests.Result]]): Either[String, List[AppTests.Result]] = {
    var run: Either[String, List[AppTests.Result]] = Left("no result")
    val worker = new Thread(null, () => run = tests, "large-stack", 1L << 29)
    worker.start()
    worker.join()
    run
  }

  private def turnRequest(path: String) = s"GET $path HTTP/1.1\\r\\nHost: a\\r\\n\\r\\n"
  private def turnClients(second: Int, talks: List[(String, String)]): String = talks.map { (path, body) =>
    val head = s"HTTP/1.1 200 OK\\r\\nDate: Thu, 01 Jan 1970 00:00:0$second GMT\\r\\nConnection: keep-alive\\r\\nContent-Type: text/plain\\r\\nContent-Length: ${body.length}\\r\\n\\r\\n"
    s"""{"port":49152,"sends":"${turnRequest(path)}","receives":"$head$body"}"""
  }.mkString("\"clients\":[", ",", "]")

  test("the library and scenario tests let the next client wait for the answer to the one before") {
    val talks = List("/sum" -> "4950", "/state" -> "0", "/stop" -> "bye")
    val end = both("TurnTalk", "SimulateApp", "simulateApp",
      s"""simWorld.copy(clients = [${talks.map((path, _) => s"simClient(49152, \"${turnRequest(path)}\")").mkString(", ")}])""",
      turnClients(0, talks))
    assertEquals(end, List("49152", "100", "END returns||0|"))
  }

  // The answer to /wait needs a second client.
  test("scenario tests let the next client arrive after a thousand looks") {
    val dir = Files.createTempDirectory("turns")
    Files.copy(Path.of("src/test/resources/simulation/TurnTalk.taut"), dir.resolve("TurnTalk.taut"))
    Files.writeString(dir.resolve("Turns.taut"), "object Turns {\n  import Prelude.*\n  import AppIO.*\n  import TurnTalk.*\n  def main: AppIO[Unit] = { everything }\n}\n")
    Files.writeString(dir.resolve("Turns.test.json"),
      s"""[{"name":"x","stdout":"49152\\n1000\\n",${turnClients(1, List("/wait" -> "after 1", "/go" -> "gone", "/stop" -> "bye"))}}]""")
    val results = largeStack(AppTests.run(dir.resolve("Turns.taut"), paths, strict = true, total = true)).fold(e => fail(e), identity)
    assertEquals(results.flatMap(_.errors), Nil)
  }

  test("scenario tests send HTTP requests to a server") {
    val app = Path.of("examples/sales-server/src/Main.taut")
    val results = AppTests.run(app, app.getParent +: paths, strict = true, total = true).fold(e => fail(e), identity)
    assertEquals(results.map(_.name).size, 3)
    assertEquals(results.flatMap(_.errors), Nil)

    val dir = Files.createTempDirectory("scenarios")
    Files.copy(Path.of("examples/NoteServer.taut"), dir.resolve("NoteServer.taut"))
    def errors(scenario: String): Either[String, List[String]] = {
      Files.writeString(dir.resolve("NoteServer.test.json"), s"[{\"name\":\"x\",$scenario}]")
      AppTests.run(dir.resolve("NoteServer.taut"), paths, strict = true, total = true).map(_.flatMap(_.errors))
    }
    val out = "\"stdout\":\"listening at http://127.0.0.1:8000/notes\\n\""
    assertEquals(errors(s"""$out,"requests":[{"path":"/notes","body":"a","status":201,"response":"[\\"a\\"]"},{"path":"/notes","response":"[\\"a\\"]"}]"""), Right(Nil))
    assertEquals(errors(s"""$out,"requests":[{"path":"/other"},{"path":"/notes","response":"?"},{"path":"/notes","port":1}]"""),
      Right(List("The program waits for something that never happens in this test")).map(_.map("Runtime execution error: " + _)))
    assertEquals(errors(s"""$out,"requests":[{"path":"/other"},{"path":"/notes","response":"?"}]"""), Right(List(
      "GET /other: status expected 200, got 404: \"Not found\\n\"", "GET /notes: response expected \"?\", got \"[]\"")))
    val headers = """"headers":{"host":"a.example","X-One":"1"}"""
    assertEquals(errors(s"""$out,"requests":[{"path":"/notes",$headers,"expectHeaders":{"content-type":"application/json","Set-Cookie":null},"contains":["[","]"]}]"""), Right(Nil))
    assertEquals(errors(s"""$out,"requests":[{"path":"/notes","expectHeaders":{"Content-Type":"text/plain","Allow":"GET","Connection":null},"contains":["[","x"]}]"""), Right(List(
      "GET /notes: header Content-Type expected \"text/plain\", got \"application/json\"", "GET /notes: header Allow expected \"GET\", got <absent>",
      "GET /notes: header Connection expected <absent>, got \"keep-alive\"", "GET /notes: response without \"x\": \"[]\"")))
    assert(errors(out).exists(_.nonEmpty))
    for (bad <- List(""""requests":{}""", """"requests":[{}]""", """"requests":[{"path":"a b"}]""", """"requests":[{"path":"/","port":0}]""",
        """"clients":[{"port":1}]""", """"peers":[{"host":"a","sends":""}]""", """"exitCode":300""", """"now":1.5""", """"requests":[{"path":"/","typo":1}]""",
        """"requests":[{"path":"/","headers":{"a b":"1"}}]""", """"requests":[{"path":"/","headers":{"a":"1\nb: 2"}}]""", """"requests":[{"path":"/","contains":"a"}]""",
        """"programs":[{"args":[]}]""", """"expectCommands":["git"]"""))
      assert(errors(s"$out,$bad").isLeft, bad)
  }

  private def sqlite: Boolean = {
    val found = tautic.runtime.HostOps.request("CallC", "sqlite3 sqlite3_libversion str", Array.empty[AnyRef]).failure == null
    if (sys.env.get("TAUTIC_REQUIRE_NATIVE").contains("true") && System.getProperty("os.name") == "Linux") assert(found, "SQLite is required")
    found
  }

  test("scenario tests allow exactly the calls of Sqlite.taut") {
    val env = tautic.elab.Elaborator.checkFile(Path.of("stdlib/Sqlite.taut"), tautic.elab.ElabEnv(searchPaths = paths)).fold(d => fail(d.formatHuman()), identity)
    val declared = env.kernelEnv.defs.collect { case (name, d) if name.startsWith("sqlite3_") => "StrLit\\((sqlite3 [^)]*)\\)".r.findFirstMatchIn(d.body.toString).map(_.group(1)).getOrElse(name) }
    assertEquals(SimulatedDatabases.signatures.toList.sorted, declared.toList.sorted)
  }

  test("scenario tests run programs with databases") {
    assume(sqlite, "requires SQLite")
    for ((name, size) <- List("site-watch" -> 4, "private-tasks" -> 7)) {
      val app = Path.of(s"examples/$name/src/Main.taut")
      val results = largeStack(AppTests.run(app, app.getParent +: paths, strict = true, total = true)).fold(e => fail(e), identity)
      assertEquals(results.map(_.name).size, size)
      assertEquals(results.flatMap(_.errors), Nil)
    }

    val dir = Files.createTempDirectory("databases")
    val source = dir.resolve("Ask.taut")
    Files.copy(Path.of("src/test/resources/simulation/Ask.taut"), source)
    def json(texts: String*) = Json.Arr(texts.toList.map(Json.Str.apply)).compact
    def errors(scenarios: String*): List[String] = {
      Files.writeString(dir.resolve("Ask.test.json"), scenarios.zipWithIndex.map((s, i) => s"{\"name\":\"$i\",$s}").mkString("[", ",", "]"))
      AppTests.run(source, paths, strict = true, total = true).fold(e => fail(e), _.flatMap(_.errors))
    }
    val outside = dir.resolve("outside.db").toString.replace('\\', '/')

    // The statements reach the database of the scenario and no other file.
    assertEquals(errors(
      s""""args":${json("a.db", s"ATTACH '$outside' AS x", "ATTACH ':memory:' AS m", s"VACUUM INTO '$outside'", "VACUUM", s"PRAGMA temp_store_directory = '$dir'",
        "SELECT load_extension('x')")},"stdout":"error 23\\n0\\nerror 23\\n0\\nerror 23\\nerror 1\\n"""",
      // What an open transaction changed is lost. The next scenario starts without the tables of this one.
      s""""args":${json("a.db", "CREATE TABLE t (a, b)", "INSERT INTO t VALUES (1, x'00ff'), (9223372036854775807, 'é'), (1.5, NULL)", "BEGIN", "DELETE FROM t")},
        "stdout":"0\\n3\\n0\\n3\\n","expectFiles":{},"expectRows":[{"database":"a.db","query":"SELECT * FROM t","rows":[[1,"x'00ff'"],["9223372036854775807","é"],[1.5,null]]}]""",
      s""""args":${json("a.db", "SELECT * FROM t")},"stdout":"error 1\\n"""",
      s""""args":${json("a.db", "SELECT * FROM t")},"databases":{"a.db":"CREATE TABLE t (a); INSERT INTO t VALUES (3)"},"stdout":"1\\n"""",
      """"args":["a.db"],"denyWrites":["a.db"],"stdout":"error 14\n"""",
      """"args":["a.txt","SELECT 1 FROM sqlite_master"],"files":{"a.txt":"This is a text and no database"},"stdout":"error 26\n""""), Nil)
    assert(!Files.exists(Path.of(outside)))

    val rows = """"args":["a.db"],"stdout":"","databases":{"a.db":"CREATE TABLE t (a); INSERT INTO t VALUES (3)"},"expectRows""""
    assertEquals(errors(s"""$rows:[{"database":"a.db","query":"SELECT a FROM t","rows":[[4]]},{"database":"a.db","query":"SELECT b FROM t","rows":[]},
        {"database":"a.db","query":"SELECT 1; SELECT 2","rows":[]},{"database":"a.db","query":"","rows":[]}]""",
      """"args":["a.db"],"stdout":"","databases":{"a.db":"CREAT"}"""), List(
      "rows of \"SELECT a FROM t\" in \"a.db\" expected [[4]], got [[3]]",
      "rows of \"SELECT b FROM t\" in \"a.db\": no such column: b",
      "rows of \"SELECT 1; SELECT 2\" in \"a.db\": Only one statement is allowed here",
      "rows of \"\" in \"a.db\": The query is empty",
      "database \"a.db\": near \"CREAT\": syntax error"))
    for (bad <- List(s"$rows:[{}]", s"""$rows:[{"database":"a.db","query":"SELECT 1","rows":[1]}]""", s"""$rows:[{"database":"a.db","query":"SELECT 1","rows":[[true]]}]""")) {
      Files.writeString(dir.resolve("Ask.test.json"), s"[{\"name\":\"x\",$bad}]")
      assert(AppTests.run(source, paths, strict = true, total = true).isLeft, bad)
    }
  }
}
