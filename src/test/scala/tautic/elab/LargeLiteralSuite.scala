package tautic.elab

import java.nio.file.Path
import munit.FunSuite

/** Literals of `BigUInt` above a million, which proofs see as one constant. */
class LargeLiteralSuite extends FunSuite {
  private def check(source: String): Either[String, ElabEnv] =
    Elaborator.checkSource("Main.taut", s"import Prelude.*\nimport BigUInt.*\n$source\n", ElabEnv(searchPaths = List(Path.of("stdlib"))))
      .left.map(_.formatHuman())

  private def accepted(source: String): Unit = check(source).fold(fail(_), _ => ())

  test("omega knows the value of a large literal") {
    accepted("property next: 3000000 + 1 === 3000001 = by { omega }")
    accepted("property twice(n: BigUInt, h: (3000000 <= n) === Bool.True): (6000000 <= n + n) === Bool.True = by { omega }")
    assert(check("property wrong: 3000000 + 1 === 3000002 = by { omega }").isLeft)
  }

  test("the same literal is the same number") {
    accepted("property same: 3000000 === 3000000 = by { refl }")
    assert(check("property different: 3000000 === 3000001 = by { refl }").isLeft)
  }

  test("a literal above the range of an Int is a BigInt unless a BigUInt is expected") {
    accepted("def small: BigUInt = { 5000000000 }\ndef big: BigInt = { 5000000000 }\ndef next: BigInt = { 5000000000 + 1 }\ndef below: BigInt = { -5000000000 }")
    accepted("def isIt(n: BigUInt): Bool = { n == 5000000000 }\ndef isBig(n: BigInt): Bool = { n == 5000000000 }")
  }

  test("a program that replaces the type still rejects a large literal") {
    val replaced = Elaborator.checkSource("Main.taut",
      "enum BigUInt { case Zero case Succ(pred: BigUInt) }\ndef f: BigUInt = { 3000000 }\n", ElabEnv())
    assert(replaced.left.exists(_.code == "E050"), replaced.toString)
  }
}
