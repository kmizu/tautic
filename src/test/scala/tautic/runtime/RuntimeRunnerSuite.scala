package tautic.runtime

import java.nio.file.{Files, Paths}
import scala.collection.mutable
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, HaskellEmitter, JsEmitter, OCamlEmitter, Scala3Emitter, TsEmitter}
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

  test("extracts HelloApp (String + MachineInt + AppIO) to all 5 targets and executes Scala 3 on JVM") {
    val env = Elaborator
      .checkFile(Paths.get("examples/HelloApp.taut"), ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)

    val extracted = Erasure
      .extract(env, Erasure.ExtractionOptions(moduleName = "ExtractedHelloApp", requireAxiomFree = true, requireTotal = true))
      .fold(err => fail(err), identity)

    val scalaCode = Scala3Emitter.emit(extracted)
    val tsCode = TsEmitter.emit(extracted)
    val jsCode = JsEmitter.emit(extracted)
    val hsCode = HaskellEmitter.emit(extracted)
    val mlCode = OCamlEmitter.emit(extracted)

    assert(scalaCode.contains("java.lang.String"))
    assert(tsCode.contains("string"))
    assert(jsCode.contains("\"Hello, World!\""))
    assert(hsCode.contains("P.String"))
    assert(mlCode.contains("Stdlib.string"))

    // Compile extracted Scala 3 and run on JVM!
    val driver =
      s"""$scalaCode
         |
         |object HelloAppRunner {
         |  import ExtractedHelloApp.*
         |  def main(args: Array[String]): scala.Unit = {
         |    val r = formatReceipt("Bob", i32(scala.BigInt(500)), i32(scala.BigInt(50)))
         |    val p = parseBigInt("123") match {
         |      case Option.Some(n) => n.toString
         |      case Option.None()  => "none"
         |    }
         |    println(s"r=$$r|p=$$p")
         |  }
         |}
         |""".stripMargin

    val tmpDir = Files.createTempDirectory("tautic-extract-helloapp")
    val srcFile = tmpDir.resolve("ExtractedHelloApp.scala")
    val outClasses = tmpDir.resolve("classes")
    Files.createDirectories(outClasses)
    Files.writeString(srcFile, driver)

    val cp = System.getProperty("java.class.path")
    val cProc = new ProcessBuilder("java", "-cp", cp, "dotty.tools.dotc.Main", "-classpath", cp, "-d", outClasses.toString, srcFile.toString)
      .redirectErrorStream(true)
      .start()
    val cOut = new String(cProc.getInputStream.readAllBytes())
    assertEquals(cProc.waitFor(), 0, s"Extracted HelloApp Scala 3 failed to compile:\n$cOut")

    val runCp = s"${outClasses.toString}${java.io.File.pathSeparator}$cp"
    val rProc = new ProcessBuilder("java", "-cp", runCp, "HelloAppRunner").redirectErrorStream(true).start()
    val rOut = new String(rProc.getInputStream.readAllBytes()).trim
    assertEquals(rProc.waitFor(), 0, s"Extracted HelloApp JVM run failed:\n$rOut")
    assert(rOut.contains("r=Hello, Bob! Total = $550|p=123"), s"Unexpected output: $rOut")
  }
}
