package tautic.tactic

import java.nio.file.Path
import munit.FunSuite
import tautic.elab.*

class RingSuite extends FunSuite {
  private val env = ElabEnv(searchPaths = List(Path.of("stdlib")))
  private def check(source: String) =
    Elaborator.checkSource("ring.taut", "import Prelude.*\nimport Ring.*\n" + source, env)
  private def accepts(source: String): Unit = {
    val checked = check(source).fold(d => fail(d.formatHuman()), identity)
    assertEquals(checked.kernelEnv.allAxiomsUsed, Set.empty[String])
  }
  private def rejects(code: String, source: String): Unit =
    assertEquals(check(source).left.map(_.code), Left(code), source)

  test("ring proves the equations of every commutative ring") {
    accepts("""def square[A](using r: CommRing[A])(x: A): A = { x.times(x) }
      |property twoSquares[A](using r: CommRing[A])(a: A, b: A, c: A, d: A):
      |  square(a).plus(square(b)).times(square(c).plus(square(d))) ===
      |    square(a.times(c).plus(b.times(d).negate)).plus(square(a.times(d).plus(b.times(c)))) = by { ring }
      |property calls[A](using r: CommRing[A])(f: A => A, x: A, y: A):
      |  f(x).times(y).plus(r.zero) === y.times(f(x)).times(r.one) = by { ring }""".stripMargin)
  }

  test("ring uses the given of a type, and rejects what needs more than the laws") {
    accepts("""case class Pair2(first: BigInt, second: BigInt)
      |property samePair(a: BigInt, b: BigInt, c: BigInt, d: BigInt, h: a === c, k: b === d): Pair2(a, b) === Pair2(c, d) = by {
      |  rewrite(h, k)
      |  refl
      |}
      |given pairs: CommRing[Pair2] {
      |  def zero = Pair2(0, 0)
      |  def one = Pair2(1, 1)
      |  def plus(x, y) = Pair2(x.first + y.first, x.second + y.second)
      |  def times(x, y) = Pair2(x.first * y.first, x.second * y.second)
      |  def negate(x) = Pair2(-x.first, -x.second)
      |  property plusAssoc(x, y, z) = by { apply(samePair) <;> arith }
      |  property plusComm(x, y) = by { apply(samePair) <;> arith }
      |  property plusZero(x) = by { cases(x) { case Mk(a, b) => { apply(samePair) <;> arith } } }
      |  property plusNegate(x) = by { apply(samePair) <;> arith }
      |  property timesAssoc(x, y, z) = by { apply(samePair) <;> arith }
      |  property timesComm(x, y) = by { apply(samePair) <;> arith }
      |  property timesOne(x) = by { cases(x) { case Mk(a, b) => { apply(samePair) <;> arith } } }
      |  property distribute(x, y, z) = by { apply(samePair) <;> arith }
      |}
      |property swap(x: Pair2, y: Pair2): pairs.plus(pairs.times(x, y), x) === pairs.plus(x, pairs.times(y, x)) = by { ring }
      |def twice(x: Pair2): Pair2 = { pairs.plus(x, x) }
      |property hidden(x: Pair2, y: Pair2): twice(pairs.times(x, y)) === pairs.times(twice(y), x) = by { ring }""".stripMargin)
    rejects("T062", "property wrong[A](using r: CommRing[A])(x: A): x.times(x) === x = by { ring }")
    rejects("T062", "property wrong[A](using r: CommRing[A])(x: A, y: A): x.plus(y) === x = by { ring }")
    rejects("T061", "property wrong(x: Bool): x === x = by { ring }")
  }

  test("ring reads the fields of a record that is written out") {
    accepts("""case class Two[A](a: A, b: A)
      |def swap[A](x: Two[A]): Two[A] = { Two(x.b, x.a) }
      |property swapped[A](using r: CommRing[A])(x: Two[A]): swap(x).a.times(swap(x).b) === x.a.times(x.b) = by { ring }""".stripMargin)
  }
}
