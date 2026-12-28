package tautic.elab

import munit.FunSuite
import java.nio.file.Path
import tautic.util.Diagnostic

class UnreachableCasesSuite extends FunSuite {
  private val env = ElabEnv(searchPaths = List(Path.of("stdlib")))
  private val header =
    """object T {
      |  import Prelude.*
      |  import BigUInt.*
      |  import List.*
      |  import Option.*
      |  import String.*
      |  enum Color { case Red; case Green; case Blue }
      |  enum Tree { case Leaf; case Node(l: Tree, c: Color, r: Tree) }
      |""".stripMargin

  /** The patterns that the warnings about `body` point at. */
  private def unreachable(body: String): List[String] = {
    val source = s"$header$body\n}\n"
    val checked = Elaborator.collectErrors(env, "t.taut")(Elaborator.checkSource("t.taut", source, _))
    checked.fold(e => fail(e.map(_.formatHuman(Some(source))).mkString), _.warnings).map { w =>
      assertEquals(w.code -> w.severity, "W001" -> Diagnostic.Severity.Warning)
      source.substring(w.span.start.offset, w.span.end.offset)
    }
  }

  test("cases after those that take everything") {
    assertEquals(unreachable("def f(c: Color): BigInt = { c match { case Red => 1z; case Green => 2z; case Blue => 3z; case _ => 4z } }"), List("_"))
    assertEquals(unreachable("def f(c: Color): BigInt = { c match { case other => 1z; case Green => 2z; case Blue => 3z } }"), List("Green", "Blue"))
    assertEquals(unreachable("def f(c: Color): BigInt = { c match { case Red => 1z; case Red => 2z; case _ => 3z } }"), List("Red"))
    assertEquals(unreachable("def f(b: Bool): BigInt = { b match { case true => 1z; case false => 2z; case _ => 3z } }"), List("_"))
  }

  test("numbers and strings") {
    assertEquals(unreachable("""def f(x: BigInt): BigInt = { x match { case 1 => 1z; case 1z => 2z; case _ => 3z; case 5 => 6z } }"""), List("1z", "5"))
    assertEquals(unreachable("""def f(s: String): BigInt = { s match { case "a" => 1z; case "b" => 2z; case "a" => 3z; case _ => 4z } }"""), List("\"a\""))
    assertEquals(unreachable("def f(n: BigUInt): BigInt = { n match { case 0 => 1z; case Succ(m) => 2z; case 3 => 3z } }"), List("3"))
    assertEquals(unreachable("def f(n: BigUInt): BigInt = { n match { case 0 => 1z; case 1 => 2z; case Succ(Succ(m)) => 3z; case _ => 4z } }"), List("_"))
    assertEquals(unreachable("def f(n: BigUInt): BigInt = { n match { case 0 => 1z; case 2 => 2z; case _ => 3z } }"), Nil)
  }

  test("nested patterns") {
    assertEquals(unreachable(
      """def f(p: Pair[Color, Bool]): BigInt = { p match {
        |  case Mk(Red, _) => 1z; case Mk(_, true) => 2z; case Mk(Red, false) => 3z; case Mk(Green, false) => 4z
        |  case Mk(Blue, false) => 5z; case _ => 6z } }""".stripMargin), List("Mk(Red, false)", "_"))
    assertEquals(unreachable("def f(xs: List[BigInt]): BigInt = { xs match { case [] => 0z; case [a] => a; case a :: b :: _ => b; case _ :: _ => 1z } }"), List("_ :: _"))
    assertEquals(unreachable("def f(xs: List[BigInt]): BigInt = { xs match { case 1 :: _ => 1z; case 2 :: 1 :: _ => 2z; case _ => 0z } }"), Nil)
    assertEquals(unreachable(
      """def f(t: Tree): BigInt = { t match {
        |  case Node(Node(_, Red, _), Blue, _) => 1z; case Node(_, Blue, Leaf) => 2z
        |  case Node(Node(_, Red, Leaf), Blue, Leaf) => 3z; case _ => 4z } }""".stripMargin), List("Node(Node(_, Red, Leaf), Blue, Leaf)"))
  }

  test("a case with a guard leaves its values to the cases after it") {
    assertEquals(unreachable("def f(x: BigInt): BigInt = { x match { case n if n > 3z => 1z; case 5 => 2z; case _ => 3z } }"), Nil)
    assertEquals(unreachable(
      """def f(o: Option[BigInt]): BigInt = { o match {
        |  case Some(x) if x > 3z => 1z; case Some(x) => 2z; case Some(x) if x < 0z => 3z; case None => 4z } }""".stripMargin), List("Some(x)"))
  }

  test("proofs, inner matches and lambdas") {
    assertEquals(unreachable(
      """def f(c: Color, xs: List[Color]): List[BigInt] = { c match {
        |  case Red => xs.map { d => d match { case Red => 1z; case _ => 2z; case Blue => 3z } }
        |  case _ => Nil } }""".stripMargin), List("Blue"))
  }

  test("warnings of an imported file stay with that file") {
    val dir = java.nio.file.Files.createTempDirectory("tautic-warnings")
    val inner = dir.resolve("Inner.taut")
    val outer = dir.resolve("Outer.taut")
    try {
      java.nio.file.Files.writeString(inner, "object Inner {\n  import Prelude.*\n  export def f(b: Bool): Bool = { b match { case _ => true; case false => false } }\n}\n")
      java.nio.file.Files.writeString(outer, "object Outer {\n  import Prelude.*\n  import Inner.*\n  def g(b: Bool): Bool = { f(b) }\n}\n")
      def warnings(file: Path) = Elaborator.checkFileAll(file, env).fold(e => fail(e.toString), _.warnings.map(_.span.start.line))
      assertEquals(warnings(outer), Nil)
      assertEquals(warnings(inner), List(3))
    } finally {
      List(inner, outer, dir).foreach(java.nio.file.Files.deleteIfExists)
    }
  }

  test("a match that would take too long to analyse has no warning") {
    val fields = (0 until 14).map(i => s"f$i: Bool").mkString(", ")
    val rows = (0 until 14).map(i => s"case W(${(0 until 14).map(j => if (i == j) "true" else "_").mkString(", ")}) => ${i}z").mkString("; ")
    val checked = Elaborator.collectErrors(env, "t.taut")(Elaborator.checkSource("t.taut",
      s"$header  enum Wide { case W($fields) }\n  def f(w: Wide): BigInt = { w match { $rows; case _ => 0z } }\n}\n", _))
    assertEquals(checked.map(_.warnings), Right(Nil))
  }
}
