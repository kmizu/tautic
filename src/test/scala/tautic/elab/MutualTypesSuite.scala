package tautic.elab

import java.nio.file.Paths
import munit.FunSuite

class MutualTypesSuite extends FunSuite {
  private val header = "import Prelude.*\nimport List.*\nimport BigUInt.*\n"

  private def check(source: String) =
    Elaborator.checkSource("test.taut", header + source, ElabEnv(searchPaths = List(Paths.get("stdlib"))))
  private def accepts(source: String): ElabEnv = check(source).fold(d => fail(d.formatHuman()), identity)
  private def rejects(code: String, line: Int, source: String): Unit = {
    val error = check(source).left.toOption.getOrElse(fail(s"accepted: $source"))
    assertEquals((error.code, error.span.start.line - 3), (code, line), error.message)
  }

  private val trees = """mutual {
    |  enum Tree[A] { case Node(value: A, below: Forest[A]) }
    |  case class Forest[A](trees: List[Tree[A]])
    |}
    |mutual {
    |  def size[A](t: Tree[A]): BigUInt = { t match { case Node(_, below) => sizes(below.trees) } }
    |  def sizes[A](ts: List[Tree[A]]): BigUInt = { ts match { case Nil => 1 case Cons(t, rest) => size(t) + sizes(rest) } }
    |}
    |""".stripMargin

  test("an enum and a case class refer to each other and to a list") {
    // The library has a tree as well.
    val tree = "Tree$own$"
    val env = accepts(trees).kernelEnv
    assertEquals(env.inductives(tree).family, Set(tree, "Forest"))
    assertEquals(env.inductives(tree).containers, Set("List"))
    assertEquals(env.declOrder.filter(Set(tree, "Forest")), List(tree, "Forest"))
  }

  test("properties about nested types prove each other, and their axioms are recorded") {
    val proofs = """mutual {
      |  property sizeStays[A](t: Tree[A]): size(t) === size(t) + 0 = { t match { case Node(_, below) => FIRST } }
      |  property sizesStay[A](ts: List[Tree[A]]): sizes(ts) === sizes(ts) + 0 = {
      |    ts match { case Nil => by { refl } case Cons(t, rest) => by { rewrite(addZeroRight(size(t) + sizes(rest)))  refl } }
      |  }
      |}
      |""".stripMargin
    val env = accepts(trees + proofs.replace("FIRST", "sizesStay(below.trees)")).kernelEnv
    assert(env.defs("sizeStays").isProperty && !env.defs("sizesStay").transparent)
    assertEquals(env.defs("sizeStays").axiomsUsed, Set.empty[String])
    val assumed = accepts("axiom any(n: BigUInt): n === n + 0\n" + trees + proofs.replace("FIRST", "any(sizes(below.trees))"))
    assertEquals(assumed.kernelEnv.defs("sizesStay").axiomsUsed, Set("any"))
  }

  test("a proof cannot assume its own claim") {
    rejects("K020", 1, """mutual {
      |  property first(n: BigUInt): False = { n match { case Zero => second(n) case Succ(m) => second(m) } }
      |  property second(n: BigUInt): False = { n match { case Zero => first(n) case Succ(m) => first(m) } }
      |}""".stripMargin)
  }

  test("types that are not strictly positive are reported at their declaration") {
    rejects("K006", 3, """mutual {
      |  enum Good { case Leaf case More(bad: Bad) }
      |  enum Bad { case Mk(run: List[Good => BigUInt]) }
      |}""".stripMargin)
    rejects("K006", 1, "enum Rose { case Node(below: List[Rose] => BigUInt) }")
    rejects("K037", 1, "mutual { enum A[T] { case Mk } enum B { case Mk } }")
  }

  test("a mutual block holds only types, only functions or only properties") {
    rejects("P008", 1, "mutual { enum A { case Mk } def f(n: BigUInt): BigUInt = { n } }")
    rejects("E017", 1, "mutual { def f(n: BigUInt): BigUInt = { n } property p(n: BigUInt): n === n = { by { refl } } }")
  }

  test("contracts in a mutual block are not dropped silently") {
    rejects("E017", 1, "mutual { def f(n: BigUInt): BigUInt ensures (r => r === 5) = { n match { case Zero => Zero case Succ(m) => f(m) } } }")
  }
}
