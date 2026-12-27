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
    Files.writeString(outside, s"object Outside {\n  import Prelude.*\n  import ${if (program == "HostTalk") "AppIO" else "Effect"}.*\n  import $program.*\n  def main = { everything }\n}\n")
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
      "yesnoyesyesyesno",
      "a.txt|deep/copy|log/none/one two",
      "4,0,1 nonoyes",
      "2",
      "/me none 5000 typed noneyesno",
      "2none",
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
    assert(errors(out).exists(_.nonEmpty))
    for (bad <- List(""""requests":{}""", """"requests":[{}]""", """"requests":[{"path":"a b"}]""", """"requests":[{"path":"/","port":0}]""",
        """"clients":[{"port":1}]""", """"peers":[{"host":"a","sends":""}]""", """"exitCode":300""", """"now":1.5""", """"requests":[{"path":"/","typo":1}]""",
        """"programs":[{"args":[]}]""", """"expectCommands":["git"]"""))
      assert(errors(s"$out,$bad").isLeft, bad)
  }
}
