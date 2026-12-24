package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, Paths}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}

class DeepRecursionSuite extends FunSuite {
  private val paths = List(Paths.get("stdlib").toAbsolutePath)
  private val repeat =
    """import Prelude.*
      |import List.*
      |import String.*
      |import AppIO.*
      |def fill(n: Nat, acc: List[BigInt]): List[BigInt] = {
      |  n match { case Nat.Zero => acc case Nat.Succ(m) => fill(m, 1z :: acc) }
      |}
      |def sum(xs: List[BigInt]): BigInt = { xs match { case [] => 0z case x :: rest => x + sum(rest) } }
      |""".stripMargin
  private val program = repeat +
    "def main: AppIO[Unit] = { printLine(bigIntToString(sum(fill(100 * 100 * 10, []).map { x => x + 1z }))) }\n"

  private def withDir(body: Path => Unit): Unit = {
    val dir = Files.createTempDirectory("tautic-deep")
    try body(dir)
    finally scala.util.Using.resource(Files.walk(dir)) { files =>
      files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
    }
  }

  private def execute(cmd: String*): (Int, String) = {
    val p = new ProcessBuilder(cmd*).redirectErrorStream(true).start()
    val out = new String(p.getInputStream.readAllBytes(), UTF_8)
    val lines = out.linesIterator.filterNot(_.startsWith("Picked up ")).mkString("\n")
    (p.waitFor(), lines)
  }

  private def cli(args: String*): (Int, String) =
    execute(("java" :: "-cp" :: System.getProperty("java.class.path") :: "tautic.Main" ::
      "--stdlib" :: paths.head.toString :: args.toList)*)

  // This runs on the ordinary test stack: checking must not evaluate the argument at all.
  test("checking an application does not run a closed argument") {
    val env = Elaborator.checkSource("test.taut", program, ElabEnv(searchPaths = paths))
    assert(env.isRight, env.left.toOption.map(_.formatHuman()).toString)
  }

  test("CLI, JAR and native programs recurse over 100000 elements") {
    withDir { dir =>
      val file = Files.writeString(dir.resolve("Deep.taut"), program)
      assertEquals(cli("run", file.toString), (0, "200000"))
      val native = if (NativeCompiler.detectCCompiler().isDefined) List(CompileBackend.Native) else Nil
      for (backend <- CompileBackend.Jvm :: native) {
        val out = NativeCompiler.compile(file, paths, dir.resolve("deep"), backend)
          .fold(e => fail(e), identity).outputPath.toString
        val cmd = if (backend == CompileBackend.Jvm) List("java", "-jar", out) else List(out)
        assertEquals(execute(cmd*), (0, "200000"), backend.toString)
      }
    }
  }

  test("compiled programs accept a large Nat literal") {
    withDir { dir =>
      val file = Files.writeString(dir.resolve("Literal.taut"),
        repeat + "def main: AppIO[Unit] = { printLine(bigIntToString(sum(fill(20000, [])))) }\n")
      val native = if (NativeCompiler.detectCCompiler().isDefined) List(CompileBackend.Native) else Nil
      for (backend <- CompileBackend.Jvm :: native) {
        val out = dir.resolve(if (backend == CompileBackend.Jvm) "literal.jar" else "literal.exe").toString
        val (exit, log) = cli("compile", file.toString, "--backend", backend.toString.toLowerCase, "-o", out)
        assertEquals(exit, 0, log)
        val cmd = if (backend == CompileBackend.Jvm) List("java", "-jar", out) else List(out)
        assertEquals(execute(cmd*), (0, "20000"), backend.toString)
      }
    }
  }

  test("CLI accepts a large Nat literal") {
    withDir { dir =>
      val file = Files.writeString(dir.resolve("Literal.taut"),
        repeat + "def main: AppIO[Unit] = { printLine(bigIntToString(sum(fill(50000, [])))) }\n")
      assertEquals(cli("run", file.toString), (0, "50000"))
    }
  }

  test("a check that reaches a limit reports the declaration instead of crashing") {
    withDir { dir =>
      val file = Files.writeString(dir.resolve("Limit.taut"), repeat +
        "property slow: sum(fill(100 * 100 * 100, [])) === 1000000z = by { refl }\ndef typo: BigInt = { missing }\n")
      val (exit, out) = cli("check", file.toString)
      assertEquals(exit, 1, out)
      assert(out.contains("Limit.taut:9:"), out)
      assert(out.contains("limit"), out)
      assert(out.contains("Undefined identifier 'missing'"), out)
      assert(!out.contains("Exception"), out)
    }
  }
}
