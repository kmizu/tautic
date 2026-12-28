package tautic.tooling

import java.nio.file.{Files, Paths}
import munit.FunSuite

class AppTestsSuite extends FunSuite {
  private val paths = ProjectTooling.resolveSearchPaths()

  test("the real interpreter agrees with both AppTest proof examples") {
    val results = AppTests.run(Paths.get("examples/VerifiedNote.taut"), paths, true, true)
      .fold(e => fail(e), identity)
    assertEquals(results.size, 2)
    assert(results.forall(_.errors.isEmpty), results.toString)
  }

  test("test cases have independent files, exact stdout and no access to live files") {
    val root = Files.createTempDirectory("isolated notes")
    val live = root.resolve("private.txt")
    Files.writeString(live, "original")
    val source = root.resolve("Main.taut")
    val key = tautic.util.Json.Str(live.toString.replace('\\', '/')).compact
    Files.writeString(source, s"""object Main {
      |  import Prelude.*
      |  import AppIO.*
      |  def main: AppIO[Unit] = {
      |    do {
      |      val before <- readFile($key)
      |      val ok <- writeFile($key, "new")
      |      val text: String = before match {
      |        case Option.None => "empty"
      |        case Option.Some(s) => s
      |      }
      |      print(text)
      |    }
      |  }
      |}""".stripMargin)
    Files.writeString(root.resolve("Main.test.json"), s"""[
      {"name":"mistake","stdout":"wrong","expectFiles":{}},
      {"name":"fresh","stdout":"empty","expectFiles":{$key:"new"}}
    ]""")
    val results = AppTests.run(source, paths, true, true).fold(e => fail(e), identity)
    assertEquals(results.map(_.errors.size), List(2, 0))
    assertEquals(Files.readString(live), "original")
  }

  test("missing, malformed, empty and ambiguous suites fail before execution") {
    val root = Files.createTempDirectory("bad cases")
    val file = root.resolve("Main.taut")
    Files.writeString(file, "object Main { def main: BigUInt = { 1 } }")
    def rejected() = assert(AppTests.run(file, paths, true, true).isLeft)
    rejected()
    for (data <- List("[]", "{", "[{}]", """[{"name":"x","stdout":"","typo":true}]""",
      """[{"name":"x","stdout":"","stdout":"1"}]""",
      """[{"name":"x","stdout":""},{"name":"x","stdout":""}]""")) {
      Files.writeString(root.resolve("Main.test.json"), data)
      rejected()
    }
    Files.writeString(root.resolve("Main.test.json"), """[{"name":"one","stdout":"1\n"}]""")
    Files.writeString(file, "object Main { partial def main: BigUInt = { 1 } }")
    rejected()
    Files.writeString(file, "object Main { def main: BigUInt = { 1 } property bad: 1 === 2 = by { reflexivity } }")
    rejected()
  }
}
