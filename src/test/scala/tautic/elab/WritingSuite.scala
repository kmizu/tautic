package tautic.elab

import java.nio.file.Paths
import munit.FunSuite

/** Programs written the obvious way: numbers without a suffix, methods by type, and `do` for several types. */
class WritingSuite extends FunSuite {
  private def check(source: String) = Elaborator.checkSource("test.taut",
    s"import AppIO.*\nimport Prelude.*\nimport List.*\nimport BigUInt.*\nimport Option.*\nimport Result.*\nimport String.*\n${source.stripMargin}",
    ElabEnv(searchPaths = List(Paths.get("stdlib"))))

  private def accepts(source: String): Unit = check(source).left.foreach(d => fail(d.formatHuman()))
  private def code(source: String): String = check(source).fold(_.code, _ => "none")

  test("the wanted result of a call reaches its arguments") {
    accepts("""def joined: List[BigInt] = { append(reverse([1]), append([2], [])) }
      |def nested: Option[Result[String, BigInt]] = { Option.Some(Result.Ok(1)) }
      |def program: AppIO[Result[String, BigInt]] = { do { printLine("x"); pure(Result.Ok(1)) } }
      |property same: joined === [1z, 2z] = by { refl }""")
    assertEquals(code("def wrong: List[BigUInt] = { append([1z], [2z]) }"), "E042")
  }

  test("numbers without a suffix fit the definition") {
    accepts("""def mapped: List[BigInt] = { [1, 2].map { x => x + 1 } }
      |def local: BigInt = { val x = 1 + 2 * 3; val y = x; y * (2 + 3) }
      |def large: BigInt = { val limit = 100000; limit * 2 }
      |def counted(n: BigUInt, m: BigInt): BigUInt = { val k: BigUInt = 2; if (m == 1 + 2) n + k + (1 + 1) else 0 }
      |def size(xs: List[BigInt]): BigUInt = { val one: BigUInt = 1; xs.length + 1 + one }
      |def negative: BigInt = { 1 - 2 - 3 }
      |property a: mapped === [2, 3] = by { refl }
      |property b: local === 35 = by { refl }
      |property c: negative === -4 = by { refl }""")
    assertEquals(code("def wrong(n: BigUInt): BigInt = { n + 1 }"), "E042")
  }

  test("a number is a BigInt unless a BigUInt is expected") {
    accepts("property whole: 2 - 3 === -1 = by { refl }\nproperty truncated(n: BigUInt, h: n === 2): n - 3 === 0 = by { rewrite(h) refl }")
    assertEquals(code("def wrong: BigUInt = { val n = 5; n }"), "E042")
  }

  test("a method belongs to the type of the value before the dot") {
    accepts("""def half(n: BigInt): Option[BigInt] = { if (n % 2 == 0) Option.Some(n / 2) else Option.None }
      |def options(o: Option[BigInt]): BigInt = { o.flatMap(half).map { x => x * 3 }.filter { x => x > 2 }.getOrElse(0) }
      |def results(r: Result[String, BigInt]): BigInt = { r.map { x => x + 1 }.mapErr { e => e + "!" }.getOrElse(7) }
      |def lists(xs: List[BigInt]): List[BigInt] = { xs.map { x => x + 1 }.filter { x => x > 1 } }
      |def known(r: Result[String, BigInt]): Bool = { r.isOk }
      |property a: options(Option.Some(4)) === 6 = by { refl }
      |property b: results(Result.Ok(4)) === 5 = by { refl }""")
  }

  test("lists, texts, dictionaries and arrays have the usual methods") {
    accepts("""import Sequence.*
      |import Ordering.*
      |import Aggregate.*
      |import Dict.*
      |import Array.*
      |def xs: List[BigInt] = { [3, 1, 2] }
      |property a: [xs.sum, xs.size, xs.max.getOrElse(0z), xs.min.getOrElse(0z), xs.first.getOrElse(0z), xs.last.getOrElse(0z)] === [6z, 3z, 3z, 1z, 3z, 2z] = by { refl }
      |property b: xs.foldLeft("", (text, x) => text + bigIntToString(x)) === "312" = by { refl }
      |property c: xs.flatMap(x => [x, x]).take(3z).drop(1z) === [3z, 1z] = by { refl }
      |property d: xs.sorted === xs.sortBy(x => x) = by { refl }
      |property e: xs.sortWith((x, y) => y < x) === [3z, 2z, 1z] = by { refl }
      |property f: [xs.isEmpty, xs.nonEmpty, xs.any(x => x == 2z), xs.all(x => x == 2z)] === [false, true, true, false] = by { refl }
      |property g: xs.zip(["x", "y"]).map((n, s) => s) === ["x", "y"] = by { refl }
      |property h: "a,b,,c".split(",").join("-") === "a-b--c" = by { refl }
      |property i: ["be", "am", "by"].groupBy(w => strSlice(w, 0z, 1z)).size === 2z = by { refl }
      |property j: dictEmpty[BigInt].put("a", 1z).update("a", 0z, n => n + 5z).get("a") === Option.Some(6z) = by { refl }
      |property k: arrayOf([5z, 4z]).push(6z).set(0z, 1z).toList === [1z, 4z, 6z] = by { refl }""")
  }

  test("an error names the module of a missing method or function") {
    def hint(body: String): Option[String] = Elaborator.checkSource("test.taut",
      s"import Prelude.*\nimport List.*\ndef f(own xs: List[BigInt]): BigInt = { $body }", ElabEnv(searchPaths = List(Paths.get("stdlib"))))
      .fold(d => Some(s"${d.code} ${d.hint.getOrElse("")}"), _ => None)
    assertEquals(hint("xs.sum"), Some("E063 Add 'import Sequence.*' for 'sum'"))
    assertEquals(hint("xs.sortBy(x => x).length"), Some("E063 Add 'import Ordering.*' for 'sortBy'"))
    assertEquals(hint("listSum(xs)"), Some("E061 Add 'import Sequence.*' for 'listSum'"))
    assertEquals(hint("xs.nothing"), Some("E063 "))
    assertEquals(hint("xs.toUpperCase"), Some("E063 "))
  }

  test("a project declares its own methods") {
    accepts("""case class Box(value: BigInt)
      |@method(map)
      |def mapBox(box: Box, f: BigInt => BigInt): Box = { Box(f(box.value)) }
      |@method(map, option)
      |def sameOption(f: BigInt => BigInt, option: Option[BigInt]): Option[BigInt] = { option }
      |property a: Box(1).map { x => x + 1 } === Box(2) = by { refl }
      |def kept(o: Option[BigInt]): Option[BigInt] = { o.map { x => x + 1 } }
      |property b: kept(Option.Some(1)) === Option.Some(1z) = by { refl }""")
    for (wrong <- List("@method\ndef a(n: BigInt): BigInt = { n }", "@method(twice, z)\ndef a(n: BigInt): BigInt = { n }",
        "@method(same)\ndef a[A](n: A): A = { n }",
        "@method(twice)\ndef a(n: BigInt): BigInt = { n }\n@method(twice)\ndef b(n: BigInt): BigInt = { n }"))
      assertEquals(code(wrong), "E078", wrong)
  }

  test("do works for each type in one file") {
    accepts("""def half(n: BigInt): Option[BigInt] = { if (n % 2 == 0) Option.Some(n / 2) else Option.None }
      |def twice(n: BigInt): Option[BigInt] = { do { val x <- half(n); val y <- half(x); yield x + y } }
      |def both(r: Result[String, BigInt], s: Result[String, BigInt]): Result[String, BigInt] = {
      |  do { val x <- r; val y <- s; yield x * y }
      |}
      |def main: AppIO[Unit] = { do {
      |  val total = (do { val x <- half(12); yield x + 1 }).getOrElse(0)
      |  printLine(s"$total")
      |} }
      |property a: twice(12) === Option.Some(9) = by { refl }
      |property b: both(Result.Ok(2), Result.Err("no")) === Result.Err("no") = by { refl }""")
  }

  test("a function of a pair can name its parts, and text can hold a BigUInt") {
    accepts("""def shown(xs: List[Pair[String, BigInt]]): List[String] = { xs.map { (k, v) => s"$k=$v" } }
      |def values(xs: List[Pair[String, BigInt]]): List[BigInt] = { xs.map { (_, v) => v } }
      |def count(xs: List[BigInt]): String = { s"${xs.length} items" }
      |property a: shown([Pair("a", 1)]) === ["a=1"] = by { refl }
      |property b: count([5, 6]) === "2 items" = by { refl }""")
  }
}
