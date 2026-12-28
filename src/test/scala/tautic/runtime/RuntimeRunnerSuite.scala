package tautic.runtime

import java.nio.file.{Files, Paths}
import scala.collection.mutable
import munit.FunSuite
import tautic.backend.{LlvmCompiler, NativeCompiler}
import tautic.tooling.ProjectTooling

class RuntimeRunnerSuite extends FunSuite {

  private val searchPaths = ProjectTooling.resolveSearchPaths(Paths.get("."), Some(Paths.get("stdlib").toAbsolutePath))

  test("Runner executes examples/HelloApp.taut with CLI args and default fallback") {
    val stdout1 = mutable.ListBuffer.empty[String]
    val host1 = RuntimeHost(
      args = List("Alice"),
      readLine = () => "",
      print = s => stdout1 += s,
      printLine = s => stdout1 += s,
      readFile = _ => None,
      writeFile = (_, _) => false
    )
    val res1 = Runner.runFile(Paths.get("examples/HelloApp.taut"), searchPaths, host1, strict = true)
    assert(res1.isRight, s"HelloApp failed: $res1")
    assertEquals(stdout1.toList, List("Hello, Alice! Total = $1320"))

    val stdout2 = mutable.ListBuffer.empty[String]
    val host2 = host1.copy(args = Nil, printLine = s => stdout2 += s)
    val res2 = Runner.runFile(Paths.get("examples/HelloApp.taut"), searchPaths, host2, strict = true)
    assert(res2.isRight, s"HelloApp (default) failed: $res2")
    assertEquals(stdout2.toList, List("Hello, World! Total = $1320"))
  }

  test("Runner executes a partial main") {
    val file = Files.createTempDirectory("tautic-partial").resolve("Loop.taut")
    Files.writeString(file,
      """import Prelude.*
        |import AppIO.*
        |partial def echo: AppIO[Unit] = {
        |  do {
        |    line <- readLine
        |    if (line == "") printLine("end") else do { printLine(line) echo }
        |  }
        |}
        |partial def main: AppIO[Unit] = { echo }""".stripMargin)
    val input = mutable.Queue("a", "b", "")
    val out = mutable.ListBuffer.empty[String]
    val host = RuntimeHost.live(Nil).copy(readLine = () => input.dequeue(), printLine = s => { out += s; () })
    assert(Runner.runFile(file, searchPaths, host).isRight)
    assertEquals(out.toList, List("a", "b", "end"))
  }

  test("Runner executes AppIO ReadLine, WriteFile, and ReadFile end-to-end") {
    val tmpDir = Files.createTempDirectory("tautic-appio-files")
    val appFile = tmpDir.resolve("FileApp.taut")
    val dataFile = tmpDir.resolve("note.txt").toString.replace("\\", "/")
    Files.writeString(
      appFile,
      s"""import Prelude.*
         |import String.*
         |import AppIO.*
         |
         |def main: AppIO[Unit] = { do {
         |  val name <- readLine
         |  val ok <- writeFile("$dataFile", "Saved: " ++ name)
         |  val loaded <- readFile("$dataFile")
         |  val msg: String = loaded match {
         |    case Option.None    => "missing"
         |    case Option.Some(s) => s
         |  }
         |  printLine(msg)
         |} }
         |""".stripMargin
    )

    val stdout = mutable.ListBuffer.empty[String]
    val liveHost = RuntimeHost.live(Nil).copy(
      readLine = () => "Tautic Lang",
      printLine = s => stdout += s
    )
    val res = Runner.runFile(appFile, searchPaths, liveHost, strict = true)
    assert(res.isRight, s"FileApp failed: $res")
    assertEquals(stdout.toList, List("Saved: Tautic Lang"))
    assertEquals(Files.readString(tmpDir.resolve("note.txt")), "Saved: Tautic Lang")
  }

  test("HelloApp compiles and runs") {
    assume(LlvmCompiler.clang.isRight, "requires clang")
    val dir = Files.createTempDirectory("tautic-hello")
    try {
      val exe = NativeCompiler.compile(Paths.get("examples/HelloApp.taut"), searchPaths, dir.resolve("hello"), total = true).fold(e => fail(e), _.outputPath)
      assertEquals(scala.sys.process.Process(Seq(exe.toString, "Bob")).!!.trim, "Hello, Bob! Total = $1320")
    } finally scala.util.Using.resource(Files.walk(dir)) { files =>
      files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
    }
  }
}
