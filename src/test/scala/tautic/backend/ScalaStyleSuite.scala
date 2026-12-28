package tautic.backend

import java.nio.file.{Files, Paths}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{Runner, RuntimeHost}
import tautic.syntax.SyntaxGuide

class ScalaStyleSuite extends FunSuite {
  private val initial = ElabEnv(searchPaths = List(Paths.get("."), Paths.get("stdlib")))
  private lazy val base = Elaborator.checkSource("Imports.taut",
    "import Pooled.*\nimport CheckedTasks.*", initial).fold(d => fail(d.formatHuman()), identity)
  private def check(src: String) = Elaborator.checkSource("Style.taut", src, base)
  private def ok(src: String) = check(src).fold(d => fail(d.formatHuman(Some(src))), identity)

  test("BigInt conversion, validation, modulo, and migration hints use the public names") {
    ok("""def readNumber(borrow text: String): BigInt = { strToBigInt(text) }
      |property signed: strIsBigInt("  -12 ") === true = by { refl }
      |property large: bigIntToString(strToBigInt("-18446744073709551617")) === "-18446744073709551617" = by { refl }
      |property invalid: strToBigInt("12x") === 0z = by { refl }
      |property remainder: bigIntMod(-7z, 3z) === 2z = by { refl }""".stripMargin)
    for ((old, replacement) <- List("strToZ" -> "strToBigInt", "strIsZ" -> "strIsBigInt",
        "zToString" -> "bigIntToString", "parseZ" -> "parseBigInt", "zMod" -> "bigIntMod", "absZ" -> "absBigInt")) {
      val err = check(s"def probe = { $old(1z) }").swap.toOption.get
      assertEquals(err.code, "E061")
      assert(err.formatHuman().contains(replacement))
    }
    ok("def strToZ(x: String): String = { x } def probe: String = { strToZ(\"test\") }")
  }

  test("logical constructors and patterns share names and keep the Prop elimination restriction") {
    ok(Files.readString(Paths.get("examples/ProofValues.taut")))
    assert(check("def wrong[A: Prop, B: Prop](a: A): A or B = { Or.Right(a) }").isLeft)
    val leak = """def leak(p: True or True): BigUInt = {
      |  p match { case Or.Left(_) => 0 case Or.Right(_) => 1 }
      |}""".stripMargin
    assert(check(leak).isLeft)
  }

  test("BigInt is the public signed integer type and retains arbitrary precision") {
    ok("""def abs(n: BigInt): BigInt = { if (n < 0) 0 - n else n }
      |def huge: BigInt = { 18446744073709551616z }
      |property magnitude: abs(0z - huge) === 18446744073709551616z = by { refl }
      |property exact: huge + 1z === 18446744073709551617z = by { refl }
      |def count: BigUInt = { 3 }""".stripMargin)
    val old = check("def old: Z = { 0z }").swap.toOption.get
    assertEquals(old.code, "E061")
    assert(old.formatHuman().contains("BigInt"))
    val mismatch = check("""def bad: BigInt = { "text" }""").swap.toOption.get
    assert(mismatch.formatHuman().contains("BigInt"))
  }

  test("quick syntax examples check independently with only their documented imports") {
    val guide = Files.readString(Paths.get("docs/ja/QUICK_SYNTAX.md")).replace("\r\n", "\n")
    val snippets = "(?ms)^~~~tautic\n(.*?)\n~~~$".r.findAllMatchIn(guide).map(_.group(1)).toList
    assert(snippets.nonEmpty)
    snippets.foreach { src =>
      Elaborator.checkSource("Quick.taut", src, initial).fold(d => fail(d.formatHuman(Some(src))), _ => ())
    }
  }

  test("a missing Bool declaration gives an import hint at the condition") {
    val src = "def choose(n: BigInt): BigInt = { if (n < 0) 0 else n }"
    val err = Elaborator.checkSource("Missing.taut", src, initial).swap.toOption.get
    assert(err.formatHuman().contains("import Prelude.*"))
  }

  test("brackets, parenthesized conditions, comma cases and trailing callbacks") {
    val env = ok(Files.readString(Paths.get("examples/ScalaStyle.taut")))
    for (n <- List("ordered","picked","swapped","invoked"))
      assert(env.kernelEnv.defs(n).isProperty)
    assert(env.kernelEnv.allPartialDefs.isEmpty && env.kernelEnv.allAxiomsUsed.isEmpty)
    ok("""object Legacy {
      |  def xs: List[String] = { [] }
      |  def size(s: String): BigInt = { if (s == "") 0 else strLen(s) }
      |  def f(x: String, y: String): String = { x ++ y }
      |  property empty: xs === [] = by { refl }
      |}""".stripMargin)
    for (bad <- List(
      """def bad: List[String] = { List("x", "y") }""",
      """def bad: String = { if true then "yes" else "no" }""",
      """def bad: String = { if (true) then "yes" else "no" }""",
      """def bad: Eff[Console,String] = { do { if true then yield "yes" yield "no" } }"""
    )) assert(check(bad).isLeft, bad)
  }

  test("list and string methods, parameterized domains, tuple-style callbacks and Unit") {
    ok("""def run(f: (List[String], String) => BigInt): BigInt = { f(["hi"], "ok") }
      |def answer = { run { (xs, prefix) =>
      |  val filtered = xs.filter { s => s.startsWith("h") }
      |  prefix.length
      |} }
      |def tick: Unit = { () }
      |def clean(s: String): String = { s.trim.replace("!", "?").slice(0, 3) }
      |property effect: answer === 2z = by { refl }
      |property edited: clean(" hi! ") === "hi?" = by { refl }
      |property search: "hello".indexOf("ll") === 2z = by { refl }
      |property asText: 21z.toString === "21" = by { refl }
      |property unit: tick === Unit.Mk = by { refl }""".stripMargin)
  }

  test("private reads, writes, old values and isolation in the new syntax") {
    ok("""def edit: Eff[Pure, Option[String]] = { localMemory(["old"]) { buf =>
      |  val before = buf(0)
      |  buf(0) = "new"
      |  val after = buf(0)
      |  before + after
      |} }
      |property snapshot: runEffect[Pure, Option[String]](edit, emptyWorld).outcome ===
      |  Either.Right[String, Option[String]](Option.Some[String]("oldnew")) = by { refl }
      |def direct = { Region { a =>
      |  a(0) = a(0) + a(1)
      |  a(1) + a(0)
      |} }
      |property combined: simulateRegion(direct, ["a", "b"]) ===
      |  Option.Some[String]("bab") = by { refl }
      |property bounds: simulateRegion(Region { a => a(2) }, ["one"]) ===
      |  Option.None[String] = by { refl }""".stripMargin)
    for (body <- List("a", "val a = a(0) a", "a(0) = \"x\"", "val f = a f(0)", "a(1) = a a(1)"))
      assertEquals(check("def invalid = { Region { a => " + body + " } }").left.toOption.map(_.code), Some("P081"), body)
  }

  test("shared pool syntax and checked map preserve task boundaries") {
    val src = """def first: () => Eff[ResourceRow,String] = { () => do {
      |  if (true) yield "early"
      |  printLine("skipped")
      |  yield "late"
      |} }
      |def demoGroup = { parallel.group(limit = 1)(first, first,) }
      |def main = { parallel.dynamic(limit = 2)(demoGroup, demoGroup) }
      |def fixed = { parallel.pooled([demoGroup], limit = 1) }
      |def mapped(names: List[String]) = { parallel.checked(limit = 2)(
      |  do { yield "start" }, names.map { key => do { yield key } }) }
      |property joined: serialSchedule[ResourceRow](fixed, emptyWorld).world.stdout ===
      |  ["early","early"] = by { refl }""".stripMargin
    val env = ok(src)
    val out = scala.collection.mutable.ListBuffer.empty[String]
    assert(Runner.runEnv(env.kernelEnv, RuntimeHost.live(Nil).copy(printLine = s => { out += s; () })).isRight)
    assertEquals(out.toList, List.fill(4)("early"))
    for (form <- List("parallel.dynamic()", "parallel.pooled(limit = 1, limit = 2)",
        "parallel.dynamic(limit = 1, dir = \".\")", "parallel.group(size = 1)"))
      assertEquals(check(s"def bad = { $form() }").left.toOption.map(_.code), Some("P079"))
  }

  test("the syntax guide exposes runnable forms and preserves ownership checks") {
    val guide = SyntaxGuide.templates.map(t => t.label -> t.text).toMap
    ok(guide("def"))
    ok("def demo: Eff[Pure, Option[String]] = { " + guide("localMemory") + " }")
    ok("def demo = { " + guide("map") + " }")
    assert(guide("parallel.dynamic").contains("limit ="))
    val src = """def take[A](own x: A, own y: A, takes f: (A, A) => A): A =
      |  { f(move(x), move(y)) }
      |def pick(a: String, b: String): String = { own (x = a, y = b) {
      |  take[String](move(x), move(y)) { (l, r) => discard(r); release(l) }
      |} }
      |property good: pick("a","b") === "a" = by { refl }""".stripMargin
    ok(src)
    assertEquals(check(src.replace("discard(r); ", "")).left.toOption.map(_.code), Some("E095"))
    assertEquals(check(src.replace("release(l)", "release(x)")).left.toOption.map(_.code), Some("E095"))
  }
}
