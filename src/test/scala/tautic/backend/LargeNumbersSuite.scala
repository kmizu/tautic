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
    var result: Either[String, Any] = Left("not run")
    // The command line runs programs with a large stack too.
    val thread = new Thread(null, () => result = Runner.runFile(source, searchPaths, host, strict = true), "run", 1L << 29)
    thread.start()
    thread.join()
    result.left.foreach(fail(_))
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
