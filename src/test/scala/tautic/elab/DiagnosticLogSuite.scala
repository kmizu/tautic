package tautic.elab

import java.nio.file.{Files, Path, Paths}
import munit.FunSuite
import tautic.util.Diagnostic

class DiagnosticLogSuite extends FunSuite {
  private val env = ElabEnv(searchPaths = List(Paths.get("stdlib")))

  private def errors(source: String): List[Diagnostic] =
    Elaborator.collectErrors(env, "test.taut")(Elaborator.checkSource("test.taut", source, _)).fold(identity, _ => Nil)

  private def summary(source: String): List[(String, Int)] = errors(source).map(d => d.code -> d.span.start.line)

  test("one check reports each independent mistake and omits its consequences") {
    val source =
      """object Report {
        |  import Prelude.*
        |  import BigUInt.*
        |  def first(x: BigUInt): BigUInt = { x + tru }
        |  def second(x: BigUInt): Bool = { x + 1 }
        |  def usesFirst(x: BigUInt): BigUInt = { first(x) }
        |  def usesUses(x: BigUInt): Bool = { usesFirst(x) }
        |  property wrong(x: BigUInt): x === x + 1 = by { refl }
        |  def fine(x: BigUInt): BigUInt = { x }
        |  def last(x: BigUInt): BigUInt = { missing(fine(x)) }
        |}
        |""".stripMargin
    assertEquals(summary(source).map(_._2), List(4, 5, 8, 10))
  }

  test("a broken data type hides errors that mention its cases") {
    val source =
      """import Prelude.*
        |enum Shape: Type { case Square(side: Missing) case Dot }
        |def area(s: Shape): BigInt = { s match { case Square(n) => n case Dot => 0z } }
        |def dot = { Dot }
        |def other: Bool = { 1z }
        |""".stripMargin
    assertEquals(summary(source).map(_._2), List(2, 5))
  }

  test("a broken automation rule ends the check, since later proofs may need it") {
    val source =
      """import Prelude.*
        |import BigUInt.*
        |def double(n: BigUInt): BigUInt = { n + n }
        |@simp
        |property rule(n: BigUInt): double(n) === n = by { refl }
        |property client(n: BigUInt): double(n) === n = by { simp }
        |""".stripMargin
    assertEquals(summary(source).map(_._2), List(5))
  }

  test("syntax errors are reported per declaration") {
    val source =
      """object Syntax {
        |  import Prelude.*
        |  def first(x: BigInt): BigInt = { x + }
        |  @simp
        |  property fine: 1z === 1z = by { refl }
        |  def second(x BigInt): BigInt = { x }
        |  enum Good { case A, B }
        |  private enum Third { case C }
        |  def fourth: BigInt = 1z
        |}
        |""".stripMargin
    val found = summary(source)
    assertEquals(found.map(_._2), List(3, 6, 8, 9))
    assert(found.forall(_._1.startsWith("P")), found.toString)
  }

  test("an unbalanced declaration does not produce follow-up errors") {
    val source =
      """object Unbalanced {
        |  def first: BigInt = { (1z
        |  def second: BigInt = { 2z }
        |}
        |""".stripMargin
    assertEquals(errors(source).size, 1)
  }

  test("errors in an imported file are collected once and stop the importer") {
    val dir = Files.createTempDirectory("tautic-errors")
    val lib = dir.resolve("Broken.taut")
    val client = dir.resolve("Client.taut")
    try {
      Files.writeString(lib, "def a: BigInt = { missing }\ndef b: BigInt = { absent }\n")
      Files.writeString(client, "import Broken.*\ndef c: BigInt = { unknown }\n")
      val found = Elaborator.checkFileAll(client, env).fold(identity, _ => Nil)
      assertEquals(found.map(d => Path.of(d.span.file).getFileName.toString -> d.span.start.line),
        List("Broken.taut" -> 1, "Broken.taut" -> 2))
    } finally List(lib, client, dir).foreach(Files.deleteIfExists(_))
  }

  test("the single-error interface keeps returning the first error") {
    val source = "def a: BigInt = { missing }\ndef b: BigInt = { absent }\n"
    assertEquals(Elaborator.checkSource("test.taut", source, env).left.toOption, errors(source).headOption)
    assertEquals(errors(source).size, 2)
  }
}
