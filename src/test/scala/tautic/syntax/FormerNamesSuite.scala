package tautic.syntax

import java.nio.file.{Files, Path}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.util.Diagnostic

/** `BigUInt` was called `Nat`. Programs with the old names still work and get a warning. */
class FormerNamesSuite extends FunSuite {
  private val stdlib = Path.of("stdlib").toAbsolutePath

  private def check(files: (String, String)*): Either[List[Diagnostic], ElabEnv] = {
    val dir = Files.createTempDirectory("tautic-former")
    val paths = files.toList.map((n, s) => Files.writeString(dir.resolve(n), s))
    try Elaborator.checkFileAll(paths.last, ElabEnv(searchPaths = List(stdlib)))
    finally (paths :+ dir).foreach(Files.deleteIfExists(_))
  }

  /** The lines and texts of the warnings. */
  private def warned(files: (String, String)*): List[(Int, String)] =
    check(files*).fold(ds => fail(ds.map(_.formatHuman()).mkString), _.warnings.map(w => w.span.start.line -> w.message))

  private val old = List(
    "'Nat' is now called 'BigUInt'", "'natToBigInt' is now called 'bigUIntToBigInt'", "'bigIntToNat' is now called 'bigIntToBigUInt'")

  test("a program with the old names works, with one warning for each name") {
    val source =
      """import Prelude.*
        |import Nat.*
        |import List.*
        |def double(n: Nat): Nat = { n match { case Nat.Zero => 0 case Nat.Succ(m) => Nat.Succ(Nat.Succ(double(m))) } }
        |def big(n: Nat): BigInt = { natToBigInt(n) + Nat.natToBigInt(n) }
        |def text(n: Nat): String = { s"${natToBigInt(n)}" }
        |def sizes(xs: List[Nat]): Nat = { length(xs) }
        |property same(n: Nat): double(n) === n + n = by { induction(n) { case Zero => refl case Succ(m, ih) => { omega } } }
        |property back: bigIntToNat(5z) === 5 = by { refl }
        |""".stripMargin
    val env = check("Main.taut" -> source).fold(ds => fail(ds.map(_.formatHuman()).mkString), identity)
    assertEquals(env.warnings.map(w => w.span.start.line -> w.message), List(2 -> old(0), 5 -> old(1), 9 -> old(2)))
    assertEquals(env.warnings.map(_.code).distinct, List("W002"))
    assertEquals(env.warnings.map(_.severity).distinct, List(Diagnostic.Severity.Warning))
    assert(env.warnings.head.hint.exists(_.contains("13 times")), env.warnings.head.hint)
  }

  test("selectors and aliases take the old names") {
    assertEquals(warned("Main.taut" -> "import Prelude.*\nimport Nat.{Nat, natToBigInt}\ndef f(n: Nat): BigInt = { natToBigInt(n) }\n"),
      List(2 -> old(0), 2 -> old(1)))
    assertEquals(warned("Main.taut" -> "import Prelude.*\nimport Nat.natToBigInt\nval five: BigInt = { natToBigInt(5) }\n"),
      List(2 -> old(0), 2 -> old(1)))
    assertEquals(warned("Main.taut" -> "import Prelude.*\nimport Nat as N\ndef f(n: N.Nat): BigInt = { N.natToBigInt(N.add(n, n)) }\n"),
      List(2 -> old(0), 3 -> old(1)))
    assertEquals(warned("Main.taut" -> "import Prelude.*\nimport BigUInt as N\ndef f(n: N.BigUInt): N.Nat = { n }\n"), List(3 -> old(0)))
  }

  test("an imported file with the old names works with one that has the new names") {
    val other = "import Prelude.*\nimport Nat.*\nexport def next(n: Nat): Nat = { Nat.Succ(n) }\n"
    assertEquals(warned("Other.taut" -> other, "Main.taut" ->
      "import Other.*\nimport BigUInt.*\ndef two: BigUInt = { next(1) }\nproperty same: two === 2 = by { refl }\n"), Nil)
  }

  test("a project's own declarations with these names mean what the project says") {
    assertEquals(warned("Main.taut" ->
      """import Prelude.*
        |enum Nat { case Zero case Succ(pred: Nat) }
        |def one: Nat = { Nat.Succ(Nat.Zero) }
        |""".stripMargin), Nil)
    assertEquals(warned("Nat.taut" -> "import Prelude.*\nexport enum Nat { case Only }\nexport def natToBigInt(n: Nat): BigInt = { 7 }\n",
      "Main.taut" -> "import Nat.*\nimport BigUInt.*\nproperty own: natToBigInt(Nat.Only) === 7z = by { refl }\ndef n: BigUInt = { 3 }\n"), Nil)
    // Constructors of a type, for example in a compiler.
    val types = "import Prelude.*\nexport enum Ty { case Nat case Fun(from: Ty, to: Ty) }\n"
    assertEquals(warned("Types.taut" -> types, "Main.taut" ->
      """import Types.*
        |import BigUInt.*
        |def size(t: Ty): BigUInt = { t match { case Ty.Nat => 1 case Ty.Fun(a, b) => size(a) + size(b) } }
        |property one: size(Ty.Nat) === 1 = by { refl }
        |""".stripMargin), Nil)
  }

  test("the new names give no warning") {
    assertEquals(warned("Main.taut" -> "import Prelude.*\nimport BigUInt.*\ndef f(n: BigUInt): BigInt = { bigUIntToBigInt(n) }\n"), Nil)
  }
}
