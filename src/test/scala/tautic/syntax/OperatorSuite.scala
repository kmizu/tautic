package tautic.syntax

import java.nio.file.{Files, Path}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.util.{Diagnostic, Json}

class OperatorSuite extends FunSuite {
  private val paths = List(Path.of("."), Path.of("stdlib"))
  private def good[A](res: Either[Diagnostic, A]): A = res.fold(d => fail(d.formatHuman()), identity)
  private def checked(src: String) = good(Elaborator.checkSource("Check.taut", src, ElabEnv(searchPaths = paths)))
  private def reject(src: String, code: String): Unit =
    assertEquals(Parser.parseFile("Op.taut", src).left.toOption.map(_.code), Some(code), src)
  private def workspace(body: Path => Unit): Unit = {
    val dir = Files.createTempDirectory("tautic-ops-")
    try body(dir)
    finally {
      val stream = Files.walk(dir)
      try stream.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
      finally stream.close()
    }
  }

  test("logical words are functions with levels of their own") {
    checked("""import Prelude.*
      |def neg(x: BigInt, y: BigInt, h: not x === y): not(x === y) = { h }
      |def logic[A: Prop, B: Prop](p: not A and B): and(not(A), B) = { p }
      |def nested[A: Prop, B: Prop, C: Prop](p: A and B and C): (A and B) and C = { p }
      |def either[A: Prop, B: Prop, C: Prop](p: A or B and C): or(A, and(B, C)) = { p }
      |property proof: not False = by { intro(h) exact(h) }
      |property cmp: (1z < 2z) and (2z < 3z) = by { split refl refl }
      |""".stripMargin)
    assert(Elaborator.checkSource("Wrong.taut", "import Prelude.* property lie: not True = by { refl }",
      ElabEnv(searchPaths = paths)).isLeft)
  }

  test("each logical symbol means the same as its word") {
    checked("""import Prelude.*
      |def conj[A: Prop, B: Prop](p: ¬A∧B): not A and B = { p }
      |def disj[A: Prop, B: Prop](p: A ∨ B): A or B = { p }
      |def imp[A: Prop, B: Prop](p: A → B): A => B = { p }
      |property all: ∀ (n: BigInt) → n === n = by { intro(n) refl }
      |property compare: ((1z ≤ 2z) && (3z ≥ 2z)) === true = by { refl }
      |def differ(a: BigInt, b: BigInt, h: a ≠ b): a !== b = { h }
      |property text: "¬∧" === "¬∧" = by { refl }
      |""".stripMargin)
    reject("def wrong = { 1z ⊕ 2z }", "P089")
  }

  test("built-in operators that do not group need parentheses") {
    for (expr <- List("1 < 2 == 3", "1 === 2 !== 3", "1 ≤ 2 ≤ 3")) reject("def bad = { " + expr + " }", "P087")
    checked("import Prelude.* property compact: 1z+-2z === -1z = by { refl }")
  }

  test("a file cannot declare operators") {
    for (src <- List("prefix(75) def twice(n: BigInt): BigInt = { n + n }",
        "infix(70, left) def <+> alias plus(a: BigInt, b: BigInt): BigInt = { a + b }"))
      reject(src, "P083")
  }

  test("arithmetic operators call the method of the type on their left") {
    val money = """import Prelude.*
      |case class Money(yen: BigInt)
      |@method(plus) def addMoney(a: Money, b: Money): Money = { Money(a.yen + b.yen) }
      |@method(minus) def subMoney(a: Money, b: Money): Money = { Money(a.yen - b.yen) }
      |@method(times) def scale(a: Money, k: BigInt): Money = { Money(a.yen * k) }
      |@method(div) def share(a: Money, k: BigInt): Money = { Money(a.yen / k) }
      |@method(mod) def rest(a: Money, k: BigInt): Money = { Money(a.yen % k) }
      |""".stripMargin
    checked(money + """property sum: Money(1z) + Money(2z) * 3z - Money(4z) === Money(3z) = by { refl }
      |property parts: Money(7z) / 2z === Money(3z) = by { refl }
      |property left: Money(7z) % 2z === Money(1z) = by { refl }
      |property same(a: Money, b: Money): a + b === addMoney(a, b) = by { refl }
      |""".stripMargin)
    for (bad <- List("Money(1z) + 2z", "2z + Money(1z)"))
      assert(Elaborator.checkSource("Bad.taut", money + s"def bad: Money = { $bad }", ElabEnv(searchPaths = paths)).isLeft, bad)
    assert(Elaborator.checkSource("Bad.taut", "case class P(x: BigInt) def bad(p: P): P = { p + p }",
      ElabEnv(searchPaths = paths)).isLeft)
  }

  test("a long chain of operators is checked in linear time") {
    checked("""case class P(x: BigInt)
      |@method(plus) def add(a: P, b: P): P = { P(a.x + b.x) }
      |def total(p: P): P = { """.stripMargin + List.fill(60)("p").mkString(" + ") + " }")
  }

  test("the header ignores balanced bodies and records names") {
    val src = """object Demo {
      |  def example = { plus(1z, 2z) }
      |  def plus(a: BigInt, b: BigInt): BigInt = { a + b }
      |  def text = { "prefix(0) def nope { " }
      |  // infix(20, none) def fake
      |  mutual { def ident[A](x: A): A = { x } }
      |}""".stripMargin
    val h = good(SurfaceHeader.extract("Demo.taut", src))
    assertEquals(h.declarations, List("example", "plus", "text", "ident"))
    good(Parser.parseFile("Demo.taut", src))
    val broken = src.replace("a + b", "a +")
    assertEquals(good(SurfaceHeader.extract("Demo.taut", broken)).declarations, h.declarations)
    assert(Parser.parseFile("Demo.taut", broken).isLeft)
  }

  test("imports need headers only, the cache recovers, and edits recheck but reuse the caller's tree") {
    workspace { dir =>
      val dep = dir.resolve("Arithmetic.taut")
      val file = dir.resolve("Client.taut")
      val cache = dir.resolve("interfaces")
      val src = "import Prelude.* import Arithmetic.* property checkValue: plus(1z, 6z) === 7z = by { refl }"
      Files.writeString(file, src)
      def change(body: String) = Files.writeString(dep, s"object Arithmetic { export def plus(a: BigInt,b: BigInt): BigInt = { $body } }")
      def tree = good(good(SurfaceModules.resolve(file.toString, src, paths, cache = cache)).parse())
      def verify = Elaborator.checkFile(file, ElabEnv(searchPaths = paths))
      change("a + b")
      val original = tree
      good(verify)
      val index = cache.resolve("Arithmetic.tauti")
      Files.writeString(index, "broken")
      assert(tree eq original)
      assert(Json.parse(Files.readString(index)).isRight)
      for (body <- List("a - b", "a +")) {
        change(body)
        assert(tree eq original)
        assert(verify.isLeft)
      }
    }
  }

  test("an import cycle is reported") {
    workspace { dir =>
      Files.writeString(dir.resolve("A.taut"), "object A { import B.* }")
      Files.writeString(dir.resolve("B.taut"), "object B { import A.* }")
      assertEquals(SurfaceModules.resolve("Client.taut", "import B.*", List(dir), cache = dir.resolve("idx"))
        .left.toOption.map(_.code), Some("P086"))
    }
  }
}
