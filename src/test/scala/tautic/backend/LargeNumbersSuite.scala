package tautic.backend

import java.nio.file.{Files, Path, Paths}
import scala.concurrent.duration.*
import scala.sys.process.*
import munit.FunSuite
import tautic.runtime.{Runner, RuntimeHost}

/** `BigUInt` has no upper limit when a program runs, whatever runs it. */
class LargeNumbersSuite extends FunSuite {
  override val munitTimeout: Duration = 3.minutes

  private val source = Paths.get("src/test/resources/LargeNumbers.taut")
  private val searchPaths = List(Paths.get("."), Paths.get("stdlib"))
  private val expected = List(
    "5000000000000000000001", "25000000000000000000000000000000000000000000", "4999999999999999999999", "0",
    "4999999999999999999999", "5000000000000000000002", "714285714285714285714", "2", "0", "0",
    "2502500000000000000000000000", "0", "123456789012345678901234567890", "1", "0")

  test("tautic run") {
    val out = new StringBuilder
    val host = RuntimeHost.live(Nil).copy(print = t => out.append(t), printLine = t => out.append(t).append('\n'))
    Runner.runFile(source, searchPaths, host, strict = true).fold(fail(_), identity)
    assertEquals(out.toString.linesIterator.toList, expected)
  }

  private def compiled(backend: CompileBackend)(command: Path => Seq[String]): Unit = {
    val directory = Files.createTempDirectory("tautic-large-numbers")
    val result = NativeCompiler.compile(source, searchPaths, directory.resolve("app"), backend, strict = true).fold(fail(_), identity)
    assertEquals(Process(command(result.outputPath), directory.toFile).!!.linesIterator.toList, expected)
  }

  test("LLVM") {
    assume(LlvmCompiler.clang.isRight, "requires clang")
    compiled(CompileBackend.Llvm)(p => Seq(p.toString))
  }

  test("C") {
    assume(NativeCompiler.detectCCompiler().isDefined, "requires a C11 compiler")
    compiled(CompileBackend.Native)(p => Seq(p.toString))
  }

  test("JAR") {
    compiled(CompileBackend.Jvm)(p => Seq("java", "-jar", p.toString))
  }

  test("WebAssembly") {
    compiled(CompileBackend.Wasm) { p =>
      val driver = Files.writeString(p.resolveSibling("driver.mjs"),
        """import { load, run } from './app.mjs';
          |import fs from 'node:fs';
          |await run(await load(fs.readFileSync('app.wasm')), { write: (text) => process.stdout.write(text) });
          |""".stripMargin)
      Seq("node", driver.toString)
    }
  }
}
