package tautic.syntax

import java.nio.file.{Files, Path, Paths}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erased, Erasure}
import tautic.util.Diagnostic

class LocalNamesSuite extends FunSuite {
  private val stdlib = Paths.get("stdlib").toAbsolutePath

  private val left =
    """import Prelude.*
      |import BigUInt.*
      |def helper(n: BigUInt): BigUInt = { n match { case BigUInt.Zero => 0 case BigUInt.Succ(m) => helper(m) + 2 } }
      |export def double(n: BigUInt): BigUInt = { helper(n) }
      |property two: helper(1) === 2 = by { refl }
      |export property usesLocal: double(1) === 2 = by { exact(two) }
      |""".stripMargin
  private val right =
    """import Prelude.*
      |import String.*
      |val helper: BigInt = { 2z }
      |def twice(helper: BigInt): BigInt = { helper + helper }
      |export def shown: String = { s"${twice(helper)} $helper" }
      |export def called: BigInt = { helper.twice() }
      |export def plus(a: BigInt, b: BigInt): BigInt = { a + b }
      |""".stripMargin

  /** Checks `Main.taut` beside the two modules above. */
  private def check(main: String): Either[List[Diagnostic], ElabEnv] = {
    val dir = Files.createTempDirectory("tautic-names")
    val files = List("Left.taut" -> left, "Right.taut" -> right, "Main.taut" -> main).map((n, s) => Files.writeString(dir.resolve(n), s))
    try Elaborator.checkFileAll(files.last, ElabEnv(searchPaths = List(stdlib)))
    finally (files :+ dir).foreach(Files.deleteIfExists(_))
  }

  private def errors(main: String): List[(Int, String)] =
    check(main).fold(_.map(d => d.span.start.line -> (d.message + d.hint.fold("")(" / " + _))), _ => Nil)

  test("two files can use the same local name and importers can reuse it") {
    val env = check(
      """import Prelude.*
        |import BigUInt.*
        |import Left.*
        |import Right.*
        |def helper: Bool = { true }
        |property uses: double(2) === 4 = by { refl }
        |property text: shown === "4 2" = by { refl }
        |property method: called === 4z = by { refl }
        |property own: helper === true = by { refl }
        |""".stripMargin).fold(ds => fail(ds.map(_.formatHuman()).mkString), identity)
    val module = Erasure.extract(env).fold(fail(_), identity)
    assertEquals(module.defDecls.map(_.name).distinct.size, module.defDecls.size)
    assert(Erased.names(module).contains("helper$private$Left"))
  }

  test("a name without export is unknown to other files, with or without a qualifier") {
    val found = errors(
      """import BigUInt.*
        |import Left.*
        |def direct: BigUInt = { helper(1) }
        |def qualified: BigUInt = { Left.helper(1) }
        |property proof: double(1) === 2 = by { exact(two) }
        |""".stripMargin)
    assertEquals(found.map(_._1), List(3, 4, 5))
    assert(found.forall(_._2.contains("is in 'Left' without 'export'")), found.toString)
    assert(!found.exists(_._2.contains("$")), found.toString)
  }

  test("errors and goals show the source spelling of a local name") {
    val source = "import Prelude.*\ndef one: BigInt = { 1z }\nproperty bad: one === 2z = by { simp }\n"
    val error = Elaborator.checkSource("Bad.taut", source, ElabEnv(searchPaths = List(stdlib))).left.toOption.get
    assert(!error.formatHuman().contains("$"), error.formatHuman())
  }

  test("an import alias qualifies names and leaves them out of the unqualified scope") {
    assertEquals(errors(
      """import BigUInt.*
        |import Left as L
        |def ok: BigUInt = { L.double(2) }
        |property proof: L.double(1) === 2 = by { exact(L.usesLocal) }
        |def local(double: BigUInt): BigUInt = { double }
        |def bad: BigUInt = { double(2) }
        |""".stripMargin), List(6 -> "Undefined identifier 'double' / Write 'L.double', or import the module without 'as'"))
    assertEquals(errors("import BigUInt.*\nimport Left as L\nimport Left.*\ndef both: BigUInt = { L.double(double(1)) }\n"), Nil)
    assertEquals(errors("import Left as L\ndef double(x: BigUInt): BigUInt = { L.double(x) }\n").map(_._1), List(2))
  }

  test("a name of an aliased module needs its alias") {
    assertEquals(errors("import Right as R\ndef ok: BigInt = { R.plus(1z, 2z) }\n"), Nil)
    assertEquals(errors("import Right as R\ndef bad: BigInt = { plus(1z, 2z) }\n").map(_._1), List(2))
  }

  test("aliases and exports that cannot work are rejected") {
    val env = ElabEnv(searchPaths = List(stdlib))
    def codes(source: String) = Elaborator.checkSource("test.taut", source, env).left.toOption.map(_.code)
    assertEquals(codes("import List as l\n"), Some("P006"))
    assertEquals(codes("import List as X\nimport BigUInt as X\n"), Some("P097"))
    assertEquals(codes("import List as Shape\nenum Shape { case Dot }\n"), Some("P097"))
    assertEquals(codes("private def one: BigInt = { 1z }\n"), Some("P091"))
    assertEquals(codes("export mutual { def one: BigInt = { 1z } }\n"), Some("P091"))
  }

  test("export and as remain ordinary names elsewhere") {
    val source = "import Prelude.*\ndef export(as: BigInt): BigInt = { as }\nproperty p: export(1z) === 1z = by { refl }\n"
    assert(Elaborator.checkSource("test.taut", source, ElabEnv(searchPaths = List(stdlib))).isRight)
  }

  test("types and constructors without export stay in their file") {
    val dir = Files.createTempDirectory("tautic-names")
    def write(name: String, text: String) = Files.writeString(dir.resolve(name), text)
    val files = List(
      write("Shapes.taut", """import Prelude.*
        |enum Shape { case Dot case Line(size: BigInt) }
        |case class Box(size: BigInt)
        |def sizeOf(s: Shape): BigInt = { s match { case Dot => 0z case Shape.Line(size) => size } }
        |export def total: BigInt = { sizeOf(Shape.Line(2z)) + Box(3z).size }
        |""".stripMargin),
      write("Names.taut", "import Shapes.*\nexport { total }\n"),
      write("Main.taut", """import Prelude.*
        |import Names.*
        |enum Shape { case Dot }
        |case class Box(size: String)
        |property sum: total === 5z = by { refl }
        |def dot: Shape = { Shape.Dot }
        |""".stripMargin))
    def problems(name: String) = Elaborator.checkFileAll(dir.resolve(name), ElabEnv(searchPaths = List(stdlib)))
      .fold(_.map(d => d.message + d.hint.fold("")(" / " + _)), _ => Nil)
    try {
      assertEquals(problems("Main.taut"), Nil)
      write("Main.taut", "import Prelude.*\nimport Shapes.*\ndef dot: Shape = { Shape.Dot }\n")
      assert(problems("Main.taut").exists(_.contains("'Shape' is in 'Shapes' without 'export'")), problems("Main.taut").toString)
      write("Names.taut", "import Shapes.*\nexport { sizeOf }\n")
      assertEquals(problems("Names.taut"), List("No import of 'Names' has the name 'sizeOf'"))
    } finally { files.foreach(Files.deleteIfExists(_)); Files.deleteIfExists(dir) }
  }

  test("a declaration at the top level needs its type") {
    def hint(source: String) = Elaborator.checkSource("test.taut", "import Prelude.*\nimport List.*\n" + source, ElabEnv(searchPaths = List(stdlib)))
      .left.toOption.map(d => (d.code, d.hint.getOrElse("")))
    assertEquals(hint("def f[A](xs: List[A]) = { length(xs) }\n"), Some("E126", "Write ': BigUInt' before '='"))
    assertEquals(hint("val some = Option.Some([1z])\n"), Some("E126", "Write ': Option[List[BigInt]]' before '='"))
    assertEquals(hint("def f(x: BigInt): BigInt = { val y = x + 1z y }\n"), None)
  }
}
