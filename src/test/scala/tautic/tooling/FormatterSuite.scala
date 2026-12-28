package tautic.tooling

import java.nio.file.{Files, Paths}
import munit.FunSuite

class FormatterSuite extends FunSuite {
  private def format(source: String): String = Formatter.format("test.taut", source).fold(d => fail(d.formatHuman()), identity)

  private def check(source: String, expected: String): Unit = {
    assertEquals(format(source), expected)
    assertEquals(format(expected), expected)
  }

  test("indents by brackets, keeps deeper bodies and normalizes spacing") {
    check(
      """
        |import   Prelude.*
        |
        |
        |
        |def f[A](x:BigInt,ys :List[A]):BigInt={
        |      x match {
        |      case 0z=>1z
        |      case _   =>
        |          val y = [x,2z ]
        |          x+1z   // why
        |      }
        | }
        |""".stripMargin,
      """import Prelude.*
        |
        |def f[A](x: BigInt, ys: List[A]): BigInt = {
        |  x match {
        |    case 0z => 1z
        |    case _ =>
        |      val y = [x, 2z]
        |      x+1z   // why
        |  }
        |}
        |""".stripMargin)
  }

  test("a body after a wrapped signature lines up with the declaration") {
    check(
      """def addSafe(x: BigInt)
        |  : BigInt
        |  requires (x <= 100z) = {
        | x
        |}
        |def g = {
        |  if (a) {
        |  b
        |  } else {
        |  c
        |  }
        |}
        |""".stripMargin,
      """def addSafe(x: BigInt)
        |  : BigInt
        |  requires (x <= 100z) = {
        |  x
        |}
        |def g = {
        |  if (a) {
        |    b
        |  } else {
        |    c
        |  }
        |}
        |""".stripMargin)
  }

  test("comments, strings and symbol runs are copied as they are") {
    val source =
      """/* outer /* inner */
        |     kept */
        |def s = { "a ,b  {" }
        |def t = { s"${f( 1z )}  x" }  // tail
        |def u = { a ∧ b → ¬ c }
        |def v = { -1z }
        |// last
        |""".stripMargin
    check(source, source)
  }

  test("line endings stay the same and a broken file is refused") {
    assertEquals(format("def a = { 1z }  \r\n\r\n\r\ndef b = { 2z }"), "def a = { 1z }\r\n\r\ndef b = { 2z }\r\n")
    assert(Formatter.format("test.taut", "def a = { \"open }\n").isLeft)
    assertEquals(format(""), "")
  }

  test("every file in the repository is formatted and stays the same") {
    val files = ProjectSources.scan(List("stdlib", "examples", "web").map(Paths.get(_)))
    assert(files.size > 100, files.size.toString)
    assertEquals(files.filter { f => val s = Files.readString(f); format(s) != s }, Nil)
  }
}
