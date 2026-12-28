package tautic.elab

import java.nio.file.Paths
import munit.FunSuite

class InferenceSuite extends FunSuite {
  private val header = "import Prelude.*\nimport BigUInt.*\nimport List.*\nimport Option.*\nenum Dir { case Up, Down }\n"

  private def check(source: String): Either[String, Unit] =
    Elaborator.checkSource("Test.taut", header + source, ElabEnv(searchPaths = List(Paths.get("stdlib"))))
      .map(_ => ()).left.map(_.message)

  test("a function inside another needs no type for its parameter") {
    for (body <- List("map(n => Pair(m => m, n), ns)", "ns.map { n => Pair(m => m, n) }"))
      assertEquals(check(s"def f(ns: List[BigUInt]): List[Pair[BigUInt => BigUInt, BigUInt]] = { $body }"), Right(()), body)
    assertEquals(check("def f(ns: List[BigUInt]): List[BigUInt => BigUInt] = { ns.map { n => { m => m + n } } }"), Right(()))
    assertEquals(check("def f(n: BigUInt): BigUInt = { val same = (m => m) same(n) }"), Right(()))
  }

  test("an arrow between types is still a type") {
    assertEquals(check("def f(n: BigUInt): Type = { val t = BigUInt => BigUInt t }"), Right(()))
  }

  test("an unknown name in a function is the one that is reported") {
    assertEquals(check("def f(ns: List[BigUInt]): List[BigUInt => BigUInt] = { ns.map { n => { m => other } } }"),
      Left("Undefined identifier 'other'"))
  }

  test("discriminate looks inside equal constructors") {
    for (tactic <- List("discriminate(h)", "contradiction"); h <- List(
      "Up === Down", "Some(Up) === Some(Down)", "Some(Some(Succ(a))) === Some(Some(Zero))", "[a, 1] === [a, 2]", "[a] === [a, 2]"
    )) assertEquals(check(s"property p(a: BigUInt, h: $h): False = by { $tactic }"), Right(()), s"$h by $tactic")
    assert(check("property p(a: BigUInt, b: BigUInt, h: [a, 1] === [b, 1]): False = by { discriminate(h) }").isLeft)
  }
}
