package tautic.tooling

import java.nio.file.{Files, Path}
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.elab.{AxiomPolicy, ElabEnv, Elaborator}
import tautic.kernel.KernelEnv
import tautic.util.Diagnostic

class ProofStoreSuite extends FunSuite {
  override val munitTimeout: Duration = 10.minutes

  private val stdlib = Path.of("stdlib")

  private def withDir[A](body: Path => A): A = {
    val dir = Files.createTempDirectory("tautic-proofs")
    try body(dir)
    finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
      finally files.close()
    }
  }

  private def check(file: Path, store: Option[Path], paths: List[Path] = Nil): Either[Diagnostic, ElabEnv] =
    ProofStore.reuse(ElabEnv(searchPaths = paths :+ stdlib), store)(Elaborator.checkFile(file, _))

  private def checked(file: Path, store: Option[Path], paths: List[Path] = Nil): ElabEnv =
    check(file, store, paths).fold(d => fail(d.formatHuman()), identity)

  private def stored(dir: Path): List[Path] = {
    val files = Files.list(dir)
    try files.toArray.toList.map(_.asInstanceOf[Path]).sorted finally files.close()
  }

  /** The same environment, except that some properties come without their proofs. */
  private def same(full: KernelEnv, short: KernelEnv, name: String): Unit = {
    assertEquals(short.inductives.keySet, full.inductives.keySet, name)
    assertEquals(short.defs.keySet, full.defs.keySet, name)
    assertEquals(short.axioms.keySet, full.axioms.keySet, name)
    for ((n, entry) <- short.defs) assert(entry.copy(body = full.defs(n).body) == full.defs(n) &&
      (entry.isRecalled || entry.body == full.defs(n).body), s"$name: $n")
  }

  private val lib =
    """object Lib {
      |  import BigUInt.*
      |  export def twice(n: BigUInt): BigUInt = { n + n }
      |  export property twiceTwo: twice(2) === 4 = by { refl }
      |}
      |""".stripMargin
  private val main =
    """object Main {
      |  import BigUInt.*
      |  import Lib.*
      |  property main: twice(2) === 4 = by { exact(twiceTwo) }
      |}
      |""".stripMargin

  /** A project whose library was already checked once. */
  private def project(library: String = lib, program: String = main)(body: (Path, Path, () => Either[Diagnostic, ElabEnv]) => Unit): Unit =
    withDir { dir =>
      Files.writeString(dir.resolve("Lib.taut"), library)
      Files.writeString(dir.resolve("Main.taut"), program)
      val again = () => check(dir.resolve("Main.taut"), Some(dir.resolve("proofs")), List(dir))
      again()
      body(dir.resolve("Lib.taut"), dir.resolve("proofs"), again)
    }

  test("a check that recalls proofs gives the same environment") {
    withDir { dir =>
      val files = List("EchoServer", "NestedTypes", "VerifiedQuota").map(n => Path.of("examples", s"$n.taut")) ++
        List("Effect", "Json", "Rational", "Ring", "WellFounded").map(n => stdlib.resolve(s"$n.taut"))
      for (file <- files) {
        val full = checked(file, None)
        checked(file, Some(dir))
        val short = checked(file, Some(dir))
        assert(short.kernelEnv.recalled.nonEmpty, file)
        same(full.kernelEnv, short.kernelEnv, file.toString)
        assertEquals(short.directives.map(_.output), full.directives.map(_.output))
      }
    }
  }

  test("only the properties of imports are recalled, and a strict check rejects them") {
    project() { (_, _, again) =>
      val env = again().fold(d => fail(d.formatHuman()), identity)
      assert(env.kernelEnv.recalled.contains("twiceTwo"))
      assert(!env.kernelEnv.defs("main").isRecalled)
      assert(AxiomPolicy.rejected(env.kernelEnv, strict = true, classical = true).contains("twiceTwo"))
      assertEquals(AxiomPolicy.rejected(env.kernelEnv, strict = false, classical = false), Nil)
    }
  }

  test("a changed import is proved again") {
    for ((from, to) <- List("by { refl }" -> "by { exact(3) }", "n + n" -> "n + 1", "=== 4" -> "=== 5")) project() { (file, _, again) =>
      Files.writeString(file, lib.replace(from, to))
      assert(again().left.exists(d => d.span.file.endsWith("Lib.taut") && !d.code.startsWith("P")), to)
      assert(again().left.exists(d => d.span.file.endsWith("Lib.taut") && !d.code.startsWith("P")), to)
      Files.writeString(file, lib)
      assert(again().isRight)
    }
  }

  test("a changed import of an import is proved again") {
    withDir { dir =>
      val base = dir.resolve("Base.taut")
      Files.writeString(base, "object Base {\n  import BigUInt.*\n  export def size: BigUInt = { 2 }\n}\n")
      Files.writeString(dir.resolve("Lib.taut"), "object Lib {\n  import BigUInt.*\n  import Base.*\n  export property small: size === 2 = by { refl }\n}\n")
      Files.writeString(dir.resolve("Main.taut"), "object Main {\n  import Lib.*\n}\n")
      def again() = check(dir.resolve("Main.taut"), Some(dir.resolve("proofs")), List(dir))
      assert(again().isRight)
      assert(again().fold(d => fail(d.formatHuman()), identity).kernelEnv.recalled.contains("small"))
      Files.writeString(base, Files.readString(base).replace("{ 2 }", "{ 3 }"))
      assert(again().isLeft)
    }
  }

  test("nothing is recalled after a declaration of the main file") {
    withDir { dir =>
      val base = "object Main {\n  import BigUInt.*\n  def size: BigUInt = { 0 }\n  import Lib.*\n}\n"
      Files.writeString(dir.resolve("Lib.taut"), "object Lib {\n  import BigUInt.*\n  export property small: size === 0 = by { refl }\n}\n")
      def again(text: String) = {
        Files.writeString(dir.resolve("Main.taut"), text)
        check(dir.resolve("Main.taut"), Some(dir.resolve("proofs")), List(dir))
      }
      for (_ <- 1 to 2) assertEquals(again(base).map(_.kernelEnv.recalled.contains("small")), Right(false))
      assert(again(base.replace("{ 0 }", "{ 1 }")).isLeft)
    }
  }

  test("an import with sorry or an axiom reports it every time") {
    project(lib.replace("by { refl }", "by { sorry }")) { (_, _, again) =>
      val env = again().fold(d => fail(d.formatHuman()), identity)
      assert(env.kernelEnv.allAxiomsUsed.nonEmpty && env.kernelEnv.defs("main").axiomsUsed.nonEmpty)
      assert(!env.kernelEnv.recalled.contains("twiceTwo"))
    }
    project(lib.replace("  export property", "  axiom magic: twice(2) === 4\n  export property").replace("by { refl }", "by { exact(magic) }")) { (_, _, again) =>
      val env = again().fold(d => fail(d.formatHuman()), identity)
      assert(env.kernelEnv.recalled.contains("twiceTwo"))
      assertEquals(env.kernelEnv.defs("main").axiomsUsed, Set("magic$private$Lib"))
    }
  }

  test("damaged files are ignored") {
    project() { (_, proofs, again) =>
      for (damage <- List[String => String](_ => "", _.dropRight(1), _.replace("0", "1"), _ => "x\ny z")) {
        stored(proofs).foreach(f => Files.writeString(f, damage(Files.readString(f))))
        assertEquals(again().map(_.kernelEnv.recalled), Right(Nil))
        assert(again().fold(d => fail(d.formatHuman()), identity).kernelEnv.recalled.nonEmpty)
      }
    }
  }

  test("computations that rest on termination proofs still finish") {
    val program =
      """object Main {
        |  import WellFounded.*
        |  #eval gcd(48, 18)
        |  property main: gcd(12, 8) === 4 = by { refl }
        |}
        |""".stripMargin
    project(lib, program) { (_, _, again) =>
      val env = again().fold(d => fail(d.formatHuman()), identity)
      assert(env.kernelEnv.recalled.nonEmpty)
      assertEquals(env.directives.map(_.output), List("6"))
    }
  }

  test("a proof that is needed in full is checked again") {
    val file = Path.of("examples", "Universes.taut")
    withDir { dir =>
      checked(file, Some(dir))
      same(checked(file, None).kernelEnv, checked(file, Some(dir)).kernelEnv, "Universes")
    }
    project(program = main.stripTrailing.stripSuffix("}") + "  #print twiceTwo\n}\n") { (_, _, again) =>
      val env = again().fold(d => fail(d.formatHuman()), identity)
      assert(env.directives.head.output.contains("Refl"), env.directives.head.output)
      assertEquals(env.kernelEnv.recalled, Nil)
    }
  }
}
