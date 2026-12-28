package tautic.elab

import java.nio.file.Paths
import munit.FunSuite

class TraitSuite extends FunSuite {
  private val env = ElabEnv(searchPaths = List(Paths.get("stdlib")))
  private val header = "import Prelude.*\nimport List.*\nimport BigUInt.*\n"

  private def check(source: String) = Elaborator.checkSource("test.taut", header + source, env)
  private def accepts(source: String): ElabEnv = check(source).fold(d => fail(d.formatHuman()), identity)
  private def rejects(code: String, source: String, message: String): Unit = {
    val error = check(source).left.toOption.getOrElse(fail(s"accepted: $source"))
    assertEquals(error.code, code, error.message)
    assert(error.message.contains(message), error.message)
  }

  private val zero = "trait Zero[A] { def zero: A }\ngiven number: Zero[BigInt] { def zero = 0z }\n"

  test("the example with proofs about every monoid has no axioms") {
    val checked = Elaborator.checkFile(Paths.get("examples", "Traits.taut"), env).fold(d => fail(d.formatHuman()), identity)
    assertEquals(checked.kernelEnv.defs("concatAppend").axiomsUsed, Set.empty[String])
    assertEquals(checked.givens, List("both", "sum"))
  }

  test("a call names the given values that it uses") {
    accepts(zero + """given pairs[A, B](using a: Zero[A], b: Zero[B]): Zero[Pair[A, B]] { def zero = Pair(a.zero, b.zero) }
      |def zeroOf[A](using Zero[A])(count: BigInt): A = { Zero.zero }
      |property nested: zeroOf(using pairs(using number, pairs(using number, number)))(1z) === Pair(0z, Pair(0z, 0z)) = by { refl }
      |""".stripMargin)
    rejects("E125", zero + "def zeroOf[A](using Zero[A])(count: BigInt): A = { Zero.zero }\ndef f: BigInt = { zeroOf(using number, number)(1z) }", "1 'using' parameter(s) expected, but 2 given")
    rejects("E042", zero + "def zeroOf[A](using Zero[A])(count: BigInt): A = { Zero.zero }\ndef f: Bool = { zeroOf(using Unit.Mk)(1z) }", "Type mismatch")
  }

  test("a given is not searched for") {
    val error = check(zero + "def f: BigInt = { Zero.zero }").left.toOption.get
    assertEquals(error.code, "E122")
    assert(error.hint.exists(_.contains("number")), error.hint.toString)
    rejects("E122", zero + "property p: Zero.zero[BigInt] === 0z = by { refl }", "'Zero[BigInt]'")
  }

  test("a value in scope wins, and a trait provides the traits in its fields") {
    accepts(zero + """trait One[A] { def base: Zero[A]  def one: A }
      |def f[A](using o: One[A]): A = { Zero.zero }
      |property viaField[A](using o: One[A]): f[A, o] === o.base.zero = by { refl }
      |def g(using other: Zero[BigInt]): BigInt = { Zero.zero }
      |property local(other: Zero[BigInt]): g[other] === other.zero = by { refl }""".stripMargin)
  }

  test("a missing value is an error at the expression") {
    rejects("E122", zero + "def f: Bool = { Zero.zero }", "'Zero[Bool]'")
    accepts(zero + "given other: Zero[BigInt] { def zero = 1z }\ndef f[A](using Zero[A]): A = { Zero.zero }\nproperty p: f[BigInt, other] === 1z = by { refl }")
    val error = check(zero + "def f: Bool = {\n  Zero.zero\n}").left.toOption.get
    assertEquals((error.span.start.line, error.span.start.col), (7, 3))
  }

  test("a given needs exactly the members of its trait") {
    rejects("E124", "trait Zero[A] { def zero: A }\ngiven g: Zero[BigInt] { }", "missing zero")
    rejects("E124", "trait Zero[A] { def zero: A }\ngiven g: Zero[BigInt] { def zero = 0z  def more = 1z }", "does not have more")
    rejects("E124", "trait Zero[A] { def zero: A }\ngiven g: Zero[BigInt] { def zero = 0z  def zero = 1z }", "repeats zero")
    rejects("E124", "given g: BigUInt { def zero = 0z }", "needs a trait")
  }

  test("a false law is rejected") {
    assert(check("""trait Unit1[A] { def op(x: A, y: A): A  def one: A  property left(x: A): op(one, x) === x }
      |given bad: Unit1[BigInt] { def op(x, y) = x + y  def one = 1z  property left(x) = by { omega } }""".stripMargin).isLeft)
  }

  test("the place of using is fixed, and the words stay free as names") {
    rejects("P093", "trait Zero[A] { def zero: A }\ndef f(x: BigUInt)(using Zero[BigUInt]): BigUInt = { x }", "right after the type parameters")
    accepts("def f(given: BigUInt, trait: BigUInt, using: BigUInt): BigUInt = { given + trait + using }")
  }
}
