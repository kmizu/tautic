package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.runtime.{Runner, RuntimeHost}

/** A `do` block over actions that can fail ends at the first error. */
class AttemptSuite extends FunSuite {
  override val munitTimeout: Duration = 3.minutes

  private val paths = List(Path.of("."), Path.of("stdlib"))
  private val program = Path.of("src/test/resources/AttemptTalk.taut")
  private val expected =
    """read 12
      |read 4
      |divide
      |= 3
      |read 0
      |= 0
      |read x
      |error: not a number: x
      |read 12
      |read 0
      |error: nobody
      |read 500
      |read 5
      |divide
      |error: too much
      |""".stripMargin.replace("\r\n", "\n")

  private def compiled(backend: CompileBackend)(command: Path => List[String]): String = {
    val dir = Files.createTempDirectory("tautic-attempt")
    try {
      val path = NativeCompiler.compile(program, paths, dir.resolve("app"), backend).fold(e => fail(e), _.outputPath)
      val p = new ProcessBuilder(command(path)*).redirectErrorStream(true).start()
      val out = new String(p.getInputStream.readAllBytes(), UTF_8)
      assertEquals(p.waitFor(), 0, out.take(2000))
      out.replace("\r\n", "\n")
    } finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p)) finally files.close()
    }
  }

  test("tautic run") {
    val out = new StringBuilder
    val host = RuntimeHost.live(Nil).copy(print = s => out.append(s), printLine = s => out.append(s).append('\n'))
    Runner.runFile(program, paths, host, strict = true).fold(e => fail(e), identity)
    assertEquals(out.result(), expected)
  }

  test("a JAR") { assertEquals(compiled(CompileBackend.Jvm)(path => List("java", "-jar", path.toString)), expected) }

  test("LLVM output") {
    assume(LlvmCompiler.clang.isRight, "requires clang")
    assertEquals(compiled(CompileBackend.Llvm)(path => List(path.toString)), expected)
  }
}
