package tautic.syntax

import java.nio.file.{Files, Path, Paths}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, Scala3Emitter}
import tautic.util.Diagnostic

class LocalNamesSuite extends FunSuite {
  private val stdlib = Paths.get("stdlib").toAbsolutePath

  private val left =
    """import Prelude.*
      |import BigUInt.*
      |private def helper(n: BigUInt): BigUInt = { n match { case BigUInt.Zero => 0 case BigUInt.Succ(m) => helper(m) + 2 } }
      |def double(n: BigUInt): BigUInt = { helper(n) }
      |private property two: helper(1) === 2 = by { refl }
      |property usesPrivate: double(1) === 2 = by { exact(two) }
      |""".stripMargin
  private val right =
    """import Prelude.*
      |import String.*
      |private val helper: BigInt = { 2z }
      |private def twice(helper: BigInt): BigInt = { helper + helper }
      |def shown: String = { s"${twice(helper)} $helper" }
      |def called: BigInt = { helper.twice() }
      |infix(70, left) def <+> alias plus(a: BigInt, b: BigInt): BigInt = { a + b }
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

  test("two files can use the same private name and importers can reuse it") {
    val env = check(
      """import Left.*
        |import Right.*
        |def helper: Bool = { true }
        |property uses: double(2) === 4 = by { refl }
        |property text: shown === "4 2" = by { refl }
        |property method: called === 4z = by { refl }
        |property own: helper === true = by { refl }
        |""".stripMargin).fold(ds => fail(ds.map(_.formatHuman()).mkString), identity)
    val module = Erasure.extract(env).fold(fail(_), identity)
    assertEquals(module.defDecls.map(_.name).distinct.size, module.defDecls.size)
    assert(Scala3Emitter.emit(module).contains("helper$private$Left"))
  }

  test("a private name is unknown to other files, with or without a qualifier") {
    val found = errors(
      """import Left.*
        |def direct: BigUInt = { helper(1) }
        |def qualified: BigUInt = { Left.helper(1) }
        |property proof: double(1) === 2 = by { exact(two) }
        |""".stripMargin)
    assertEquals(found.map(_._1), List(2, 3, 4))
    assert(found.forall(_._2.contains("is private to the file that declares it")), found.toString)
    assert(!found.exists(_._2.contains("$")), found.toString)
  }

  test("errors and goals show the source spelling of a private name") {
    val source = "import Prelude.*\nprivate def one: BigInt = { 1z }\nproperty bad: one === 2z = by { simp }\n"
    val error = Elaborator.checkSource("Bad.taut", source, ElabEnv(searchPaths = List(stdlib))).left.toOption.get
    assert(!error.formatHuman().contains("$"), error.formatHuman())
  }

  test("an import alias qualifies names and leaves them out of the unqualified scope") {
    assertEquals(errors(
      """import Left as L
        |def ok: BigUInt = { L.double(2) }
        |property proof: L.double(1) === 2 = by { exact(L.usesPrivate) }
        |def local(double: BigUInt): BigUInt = { double }
        |def bad: BigUInt = { double(2) }
        |""".stripMargin), List(5 -> "Undefined identifier 'double' / Write 'L.double', or import the module without 'as'"))
    assertEquals(errors("import Left as L\nimport Left.*\ndef both: BigUInt = { L.double(double(1)) }\n"), Nil)
    assertEquals(errors("import Left as L\ndef double(x: BigUInt): BigUInt = { L.double(x) }\n").map(_._1), List(2))
  }

  test("operators of an aliased module need its alphabetic name") {
    assertEquals(errors("import Right as R\ndef ok: BigInt = { R.plus(1z, 2z) }\n"), Nil)
    assertEquals(errors("import Right as R\ndef bad: BigInt = { 1z <+> 2z }\n").map(_._1), List(2))
  }

  test("aliases and private declarations that cannot work are rejected") {
    val env = ElabEnv(searchPaths = List(stdlib))
    def codes(source: String) = Elaborator.checkSource("test.taut", source, env).left.toOption.map(_.code)
    assertEquals(codes("import List as l\n"), Some("P006"))
    assertEquals(codes("import List as X\nimport BigUInt as X\n"), Some("P097"))
    assertEquals(codes("import List as Shape\nenum Shape { case Dot }\n"), Some("P097"))
    assertEquals(codes("private enum Shape { case Dot }\n"), Some("P091"))
    assertEquals(codes("private def size: BigInt = { 1z }\ncase class Box(size: BigInt)\n"), Some("P097"))
  }

  test("private and as remain ordinary names elsewhere") {
    val source = "import Prelude.*\ndef private(as: BigInt): BigInt = { as }\nproperty p: private(1z) === 1z = by { refl }\n"
    assert(Elaborator.checkSource("test.taut", source, ElabEnv(searchPaths = List(stdlib))).isRight)
  }
}
