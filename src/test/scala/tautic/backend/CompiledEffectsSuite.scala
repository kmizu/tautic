package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Paths}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, Scala3Emitter}
import tautic.runtime.{Runner, RuntimeHost}

class CompiledEffectsSuite extends FunSuite {
  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val file = Paths.get("examples/VerifiedQuota.taut")
  private lazy val env = Elaborator.checkFile(file, ElabEnv(searchPaths = paths))
    .fold(d => fail(d.formatHuman()), identity)

  test("outcome proofs are total and erased; an always-success specification is rejected") {
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
    assertEquals(env.kernelEnv.allPartialDefs, Set.empty[String])
    val extracted = Erasure.extract(env, Erasure.ExtractionOptions("QuotaExample", true, true))
      .fold(e => fail(e), identity)
    val scalaCode = Scala3Emitter.emit(extracted)
    val cCode = CNativeEmitter.emit(extracted)
    for (name <- List("effWP", "effWPBind", "effWPSound", "saveContract")) {
      assert(env.kernelEnv.defs.contains(name))
      assert(!scalaCode.contains(name))
      assert(!cCode.contains(name))
    }
    val bad =
      """import Prelude.*
        |import Effect.*
        |property alwaysSuccess:
        |  effWP[EffAdd[FileSys, Fail], Unit](writeChecked[EffAdd[FileSys, Fail]]("p", "data"),
        |    (u: Unit) => True, (msg: String) => False) = by {
        |  intro(ok)
        |  cases(ok) <;> exact(True.Intro)
        |}
        |""".stripMargin
    val base = ElabEnv(searchPaths = paths)
    val good = bad.replace("=> False", "=> True")
    Elaborator.checkSource("Good.taut", good, base).fold(d => fail(d.formatHuman()), _ => ())
    assert(Elaborator.checkSource("Bad.taut", bad, base).isLeft)
  }

  test("interpreter propagates a negative write reply before attempting read-back") {
    val events = scala.collection.mutable.ListBuffer.empty[String]
    val host = RuntimeHost(List("quota"), () => "25", s => events += s, s => events += s,
      _ => fail("must not read a stale snapshot"), (p, s) => { events += s"$p=$s"; false })
    assertEquals(Runner.runEnv(env.kernelEnv, host), Left("Unhandled Fail effect: Write failed: quota"))
    assertEquals(events.toList, List("Amount? ", "quota=25"))
    val denied = host.copy(writeFile = (_, _) => true, readFile = _ => None)
    assertEquals(Runner.runEnv(env.kernelEnv, denied), Left("Unhandled Fail effect: Cannot read snapshot"))
  }

  private def exercise(backend: CompileBackend): Unit = {
    val dir = Files.createTempDirectory("tautic-effects")
    try {
      val out = NativeCompiler.compile(file, paths, dir.resolve("app"), backend, strict = true)
        .fold(e => fail(e), identity).outputPath.toAbsolutePath.toString
      val command = if (backend == CompileBackend.Jvm) List("java", "-jar", out) else List(out)
      def run(input: String, path: String): (Int, String, String) = {
        val proc = new ProcessBuilder((command :+ path)*).directory(dir.toFile).start()
        val stdin = proc.getOutputStream
        try stdin.write((input + "\n").getBytes(UTF_8)) finally stdin.close()
        val stdout = new String(proc.getInputStream.readAllBytes(), UTF_8).replace("\r\n", "\n")
        val stderr = new String(proc.getErrorStream.readAllBytes(), UTF_8).trim
        (proc.waitFor(), stdout, stderr)
      }
      val path = "nested/quota.txt"
      assertEquals(run(" " * 5000 + "42", path), (0, "Amount? Reserved 42\n", ""))
      assertEquals(Files.readString(dir.resolve(path)), "42")
      assertEquals(run("101", path), (1, "Amount? ", "Unhandled Fail effect: Out of range"))
      assertEquals(Files.readString(dir.resolve(path)), "42")
      assertEquals(run("10", "."), (1, "Amount? ", "Unhandled Fail effect: Write failed: ."))
    } finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
      finally files.close()
    }
  }

  test("standalone JVM Eff driver executes the verified CLI with no external classpath") {
    exercise(CompileBackend.Jvm)
  }

  test("native Eff driver handles long lines, arguments, files, Print and Raise") {
    assume(NativeCompiler.detectCCompiler().isDefined, "requires a C compiler")
    exercise(CompileBackend.Native)
  }

  test("LLVM Eff driver handles long lines, arguments, files, Print and Raise") {
    assume(LlvmCompiler.clang.isRight, "requires clang")
    exercise(CompileBackend.Llvm)
  }
}
