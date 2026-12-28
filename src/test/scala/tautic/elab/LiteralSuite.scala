package tautic.elab

import java.nio.file.Paths
import munit.FunSuite

class LiteralSuite extends FunSuite {
  private def check(source: String) = Elaborator.checkSource("test.taut",
    s"import Prelude.*\nimport List.*\nimport BigUInt.*\n$source", ElabEnv(searchPaths = List(Paths.get("stdlib"))))

  private def accepts(source: String): Unit = check(source).left.foreach(d => fail(d.formatHuman()))

  test("the elements of a list take the type that is expected") {
    accepts("""def total(xs: List[BigInt]): BigInt = {
      |  xs match { case [] => 0z case x :: rest => x + total(rest) }
      |}
      |def written: List[BigInt] = { [3049323471, 1, -2] }
      |def passed: BigInt = { total([49, 50] ++ [2]) }
      |def joined: List[BigInt] = { 5 :: [6] }
      |def nested: List[List[BigInt]] = { [[1], [], [2, 3]] }
      |def bound: BigInt = { val xs: List[BigInt] = [70000, 1]; total(xs) }
      |property sum: passed === 101z = by { refl }
      |def counts: List[BigUInt] = { [1, 2] }""".stripMargin)
  }

  test("a named operation is a function value") {
    accepts("""import String.*
      |def shown: List[String] = { map(bigIntToString, [1z, 2]) }
      |def pair(f: String => String => String): String = { f("1", "2") }
      |def joined: String = { pair(strConcat) }
      |property once: joined === "12" = by { refl }
      |def seven: BigInt => BigInt = { bigIntMod(7) }
      |property rest: seven(4) === 3z = by { refl }
      |def own(strLen: String => BigUInt): BigUInt = { strLen("a") }""".stripMargin)
    assertEquals(check("def n: BigInt = { strLen(1z) }").left.toOption.get.code, "E042")
    assertEquals(check("""def n: BigInt = { strLen("a", "b") }""").left.toOption.get.code, "E064")
  }

  test("a name that is declared later is explained") {
    def hint(source: String) = check(source).left.toOption.get.hint.getOrElse("")
    assertEquals(hint("def a: BigUInt = { b }\nprivate def b: BigUInt = { 1 }"),
      "'b' is declared later, on line 5. Move it above this use")
    assertEquals(hint("def a: Side = { Side.L }\nenum Side { case L }"),
      "'Side' is declared later, on line 5. Move it above this use")
    assertEquals(hint("def a(n: BigUInt): BigUInt = { b(n) }\ndef b(n: BigUInt): BigUInt = { a(n) }"),
      "'b' is declared later, on line 5. The two use each other, so put them in one 'mutual' block")
  }

  test("an element of the wrong type is reported at the element") {
    val error = check("def xs: List[BigInt] = {\n  [1, \"two\"]\n}").left.toOption.get
    assertEquals((error.code, error.span.start.line, error.span.start.col), ("E042", 5, 7))
  }

  test("a match reports the missing case when several parts are tested at once") {
    val d = check("""def f(p: Pair[Option[BigUInt], Bool]): BigUInt = {
      |  p match { case Pair.Mk(Option.Some(x), true) => x  case Pair.Mk(Option.None, _) => 1 }
      |}""".stripMargin).left.toOption.get
    assertEquals(d.code, "E071")
    assert(d.message.contains("False"), d.message)
  }

  test("a function can call itself inside a text or a changed record") {
    accepts("""def dots(n: BigUInt): String = { n match { case BigUInt.Zero => ""  case BigUInt.Succ(m) => s".${dots(m)}" } }
      |case class Box(size: BigUInt, name: String)
      |def boxed(n: BigUInt): Box = { n match { case BigUInt.Zero => Box(0, "")  case BigUInt.Succ(m) => Box(n, "x").copy(size = boxed(m).size) } }
      |property three: dots(3) === "..." = by { refl }""".stripMargin)
  }

  test("a literal that is too large for BigUInt is an error, not a crash") {
    assertEquals(check("def n: BigUInt = { 2000000000 }").left.toOption.map(_.code), Some("E050"))
  }

  test("a condition is not computed while its branches are checked") {
    accepts("""def slow(n: BigUInt, acc: BigInt): BigInt = {
      |  n match { case 0 => acc case Succ(k) => slow(k, acc * 3z + 1z) }
      |}
      |def word: String = { if (slow(100 * 100 * 5, 1z) == 5z) "a" else "b" }
      |property dependent(b: Bool): (if (b) 1 else 1) === 1 = by { cases(b) { case True => refl case False => refl } }""".stripMargin)
  }

  test("a line that starts with a bracket or a parenthesis is a new expression") {
    accepts("""def pair(a: BigInt, b: BigInt): List[BigInt] = {
      |  val product = a * b
      |  [product, a]
      |}
      |def grouped(a: BigInt, b: BigInt): BigInt = {
      |  val product = a * b
      |  (product + a) * b
      |}
      |property value: grouped(2z, 3z) === 24z = by { refl }""".stripMargin)
  }
}
