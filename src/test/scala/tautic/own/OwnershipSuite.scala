package tautic.own

import java.nio.file.{Files, Path, Paths}
import munit.FunSuite

class OwnershipSuite extends FunSuite {
  private val stdlib = Paths.get("stdlib").toAbsolutePath
  private val header =
    """import Prelude.*
      |import BigUInt.*
      |import List.*
      |import Effect.*
      |import Rc.*
      |case class Two(a: String, b: String)
      |def twice(f: String => String, x: String): String = { f(f(x)) }
      |""".stripMargin
  private val offset = header.count(_ == '\n')

  private def report(source: String): OwnershipReport = {
    val file = Files.createTempFile("tautic-own", ".taut")
    try {
      Files.writeString(file, header + source.stripMargin)
      OwnershipReport.of(file, List(stdlib)).fold(ds => fail(ds.map(_.formatHuman()).mkString("\n")), identity)
    } finally Files.deleteIfExists(file)
  }

  private def accepts(source: String)(using munit.Location): Unit =
    assertEquals(report(source).errors.map(_.message), Nil)

  /** Expects one error at `line` and `column` of `source`. */
  private def rejects(source: String, message: String, line: Int, column: Int)(using munit.Location): Unit =
    assertEquals(report(source).errors.map(e => (e.code, e.message, e.span.start.line - offset, e.span.start.col)),
      List(("E120", message, line, column)))

  test("a value has one owner and clone makes another") {
    rejects("def f(x: String): Two = { Two(x, x) }", "'x' is used after it was moved", 1, 34)
    accepts("def f(x: String): Two = { Two(x.clone, x) }")
    accepts("def f(n: BigInt, b: Bool, k: BigUInt): List[Pair[BigInt, Pair[Bool, BigUInt]]] = { [Pair(n, Pair(b, k)), Pair(n, Pair(b, k))] }")
    rejects("def f(xs: List[String]): Pair[List[String], List[String]] = { Pair(xs.map { x => x }, xs) }",
      "'xs' is used after it was moved", 1, 87)
  }

  test("reading does not move, and arguments that read come first") {
    accepts("def f(x: String): Pair[String, BigInt] = { Pair(x, strLen(x)) }")
    accepts("def f(x: String): Pair[String, String] = { Pair(x, x ++ x) }")
    accepts("def f(xs: List[String]): Pair[List[String], BigUInt] = { Pair(xs, length(xs)) }")
  }

  test("uses in properties and types do not count") {
    accepts(
      """def id(x: String): String = { x }
        |property same(x: String): Two(x, x) === Two(id(x), x) = by { refl }
        |def pick(x: String, h: x === x): String = { x }
        |def use(x: String): String = { pick(x, refl) }""")
  }

  test("fields move one at a time") {
    accepts("def f(t: Two): Two = { Two(t.b, t.a) }")
    accepts("def f(t: Two): Two = { t match { case Two.Mk(a, b) => Two(b, a) } }")
    rejects("def f(t: Two): Pair[String, Two] = { t match { case Two.Mk(a, _) => Pair(a, t) } }",
      "'t' is used after 'a', which shares data with it, was moved", 1, 77)
  }

  test("fields inside of fields move one at a time") {
    val deep = "case class Deep(two: Two, c: String)\n"
    accepts(deep + "def f(d: Deep): Two = { Two(d.two.b, d.two.a) }")
    accepts(deep + "def f(d: Deep): Deep = { d.copy(two = d.two.copy(a = d.c.clone)) }")
    rejects(deep + "def f(d: Deep): Two = { Two(d.two.a, d.two.a) }", "'a' is used after it was moved", 2, 38)
    rejects(deep + "def f(d: Deep): Pair[String, Two] = {\n  val a = d.two.a ++ \"\"\n  val b = Two(d.two.a, a)\n  Pair(b.a, d.two)\n}",
      "'two' is used after 'a', which shares data with it, was moved", 5, 13)
  }

  test("a function takes only the fields that it uses if another one has moved") {
    val held = "def held(own x: String): String => Two = { y => Two(x, y) }\n"
    accepts(held + "def f(t: Two): Pair[String => Two, String => String] = {\n  val g = held(t.a)\n  Pair(g, (y: String) => y ++ t.b)\n}")
    accepts("def f(t: Two): Eff[Console, Two] = {\n  val a = Two(t.a, \"\")\n  do {\n    printLine[Console](a.a.clone)\n    yield t.copy(a = a.b)\n  }\n}")
    rejects(held + "def f(t: Two): Pair[String => Two, String => String] = {\n  val g = held(t.a)\n  Pair(g, (y: String) => y ++ t.a)\n}",
      "'t.a' is used after it was moved", 4, 31)
    rejects(held + "def f(t: Two): Pair[String => Two, String => Two] = {\n  val g = held(t.a)\n  Pair(g, (y: String) => t)\n}",
      "'t' is used after 'a', which shares data with it, was moved", 4, 26)
  }

  test("another name for a value shares its owner") {
    rejects("def f(x: String): Two = {\n  val y = x\n  Two(y, x)\n}",
      "'x' is used after 'y', which shares data with it, was moved", 3, 10)
    accepts("def f(b: Bool, x: String, y: String): String = {\n  val s = if (b) x else y\n  s\n}")
    rejects("def f(b: Bool, x: String): Pair[Two, String] = {\n  val s = if (b) x else \"k\"\n  val t = Two(s, \"z\")\n  Pair(t, x)\n}",
      "'x' is used after 's', which shares data with it, was moved", 4, 11)
  }

  test("a function that gives away a captured value runs once") {
    val gone = "'p' is moved out of a function that can run more than once"
    rejects("def f(p: String): String = { twice(x => p, \"a\") }", gone, 1, 41)
    accepts("def f(p: String): String = { twice(x => p.clone, \"a\") }")
    accepts("def f(p: String): String = { twice(x => p ++ x, \"a\") }")
    accepts("def once(f: () => String): String = { f() }\ndef f(p: String): String = { once(() => p) }")
    // The callee does not call `g` twice itself. It passes `g` to a function that does.
    rejects("def pass(g: String => String): String = { twice(g, \"x\") }\ndef f(p: String): String = { pass(x => p) }", gone, 2, 40)
    rejects(
      """def rec(n: BigUInt, g: String => String): String = { n match {
        |  case BigUInt.Zero => ""
        |  case BigUInt.Succ(k) => g("s") ++ rec(k, g)
        |} }
        |def f(p: String): String = { rec(3, x => p) }""", gone, 5, 42)
    rejects("def f(p: String): String = {\n  val g = (x: String) => p\n  g(\"a\") ++ g(\"b\")\n}", gone, 2, 26)
  }

  test("a stored function owns what it captures") {
    rejects("def f(x: String): Pair[String => String, String] = { Pair((y: String) => x ++ y, x) }",
      "'x' is used after it was moved", 1, 82)
    rejects("def f(x: String): String = {\n  val g = (y: String) => x ++ y\n  val t = Two(x, \"q\")\n  g(t.a)\n}",
      "'g' is used after 'x', which shares data with it, was moved", 4, 3)
  }

  test("an argument lent to a function cannot be kept") {
    rejects("def both(g: String => String, x: String): Two = { Two(g(x), x) }\ndef f(x: String): Two = { both(y => y, x) }",
      "'y' is only lent to this function and cannot be kept", 2, 37)
    accepts("def both(g: String => String, x: String): Two = { Two(g(x), x) }\ndef f(x: String): Two = { both(y => y.clone, x) }")
  }

  test("a continuation of an effect runs once") {
    accepts("def f(x: String): Eff[Console, String] = { do {\n  printLine[Console](x.clone)\n  yield x\n} }")
    assertEquals(report(
      """def f(e: Eff[Console, Unit]): Eff[Console, Unit] = { e match {
        |  case Eff.PrintLine(_, _, k) => bind[Console, Unit, Unit](k(()), (u: Unit) => k(()))
        |  case _ => pure[Console, Unit](())
        |} }""").errors.map(_.message), List("'k' can be called only once"))
  }

  test("the content of an Rc stays shared") {
    assertEquals(report("def f(r: Rc[String]): String = { r.value }").errors.map(_.message),
      List("'value' is shared and cannot be moved out"))
    accepts("def f(r: Rc[String]): Pair[Rc[String], BigInt] = { Pair(r.clone, strLen(r.value)) }")
  }

  test("signatures show how arguments are passed") {
    val shown = report(
      """def f(a: String, b: String, n: BigInt, g: String => String): String = { a ++ g(b) }
        |def h(g: String => String): String = { g(g("")) }""").signatures.filterNot(_.name == "twice")
    import Passing.*
    assertEquals(shown, List(Signature("f", List("a" -> Borrow, "b" -> Own, "n" -> Copy, "g" -> Once)),
      Signature("h", List("g" -> Borrow))))
  }

  test("an error is located at the use, whatever order the branches are checked in") {
    rejects("def f(o: Option[Two], t: Two): Two = { o match {\n  case Option.Some(u) => u\n  case Option.None => Two(t.a, Two(t.a, t.b).a)\n} }",
      "'a' is used after it was moved", 3, 27)
  }

  test("clone changes nothing in proofs") {
    val source = "property p(x: String): x.clone ++ \"a\" === x ++ \"a\" = by { simp }\nproperty q[A](x: A): share[A](x.clone).value === x = by { refl }"
    accepts(source)
  }

  test("a written way of passing binds the body and the callers") {
    rejects("def f(borrow x: String): String = { x }", "'x' is declared 'borrow' and cannot be kept", 1, 37)
    accepts("def f(borrow x: String): String = { x.clone }")
    rejects("def f(borrow t: Two): String = { t.a }",
      "'a' is a part of 't', which is declared 'borrow' and cannot be kept", 1, 34)
    rejects(
      """def size(own x: String): BigInt = { strLen(x) }
        |def f(x: String): Pair[BigInt, String] = { val n = size(x) Pair(n, x) }""",
      "'x' is used after it was moved", 2, 68)
    accepts("def f(own n: BigInt): Pair[BigInt, BigInt] = { Pair(n, n) }")
    rejects("def f(once g: String => String, x: String): String = { g(g(x)) }",
      "'g' is declared 'once', but it can be called more than once here", 1, 56)
    // The body calls `g` once, but the signature allows more calls later.
    rejects(
      """def call(borrow g: BigInt => String): String = { g(1z) }
        |def f(x: String): String = { call(n => x) }""",
      "'x' is moved out of a function that can run more than once", 2, 40)
    accepts(
      """def call(once g: BigInt => String): String = { g(1z) }
        |def f(x: String): String = { call(n => x) }""")
  }

  test("a clone inside a kept function comes too late, and the advice says where it belongs") {
    def advice(source: String): List[Option[String]] = report(source).errors.map(_.hint)
    val hint = Some("Write 'val copy = s.clone' before the inner function that uses 's', and use 'copy' inside it")
    assertEquals(advice("def f(s: String): Pair[BigUInt => String, String] = { Pair(n => s.clone, s) }"), List(hint))
    accepts("def f(s: String): Pair[BigUInt => String, String] = { val copy = s.clone Pair(n => copy.clone, s) }")
    assertEquals(advice("def f(s: String, ns: List[BigUInt]): List[Pair[BigUInt => String, BigUInt]] = { ns.map { n => Pair((m: BigUInt) => s.clone, n) } }"), List(hint))
    accepts("def f(s: String, ns: List[BigUInt]): List[Pair[BigUInt => String, BigUInt]] = { ns.map { n => { val copy = s.clone Pair((m: BigUInt) => copy.clone, n) } } }")
  }

  test("a function inside a borrowed value can be called") {
    accepts(
      """enum Job { case Now(n: BigInt) case Later(run: Unit => Job) }
        |def go(borrow job: Job): BigInt = { job match { case Now(n) => n case Later(run) => go(run(Unit.Mk)) } }""")
  }

  test("the ways that a library has not written are listed") {
    val r = report(
      """export def f(x: String, n: BigInt, own y: String): Two = { Two(x, y) }
        |def g(x: String): String = { x }
        |export def size(x: String): BigInt = { strLen(g(x.clone)) }""")
    assertEquals(r.unwritten.filter(_.span.start.line > offset).map(d => (d.code, d.hint)), List("E121" -> Some("Write 'own x'"), "E121" -> Some("Write 'borrow x'")))
  }

  test("a continuation that is kept for one call is 'own once'") {
    val r = report(
      """enum Steps { case Done(n: BigInt) case More(next: BigInt => Steps) }
        |export def after(own steps: Steps, next: BigInt => Steps): Steps = {
        |  steps match { case Steps.Done(n) => next(n) case Steps.More(k) => Steps.More((n: BigInt) => after(k(n), next)) }
        |}""")
    assertEquals(r.unwritten.filter(_.span.start.line > offset).flatMap(_.hint), List("Write 'own once next'"))
    accepts(
      """enum Steps { case Done(n: BigInt) case More(next: BigInt => Steps) }
        |def after(own steps: Steps, own once next: BigInt => Steps): Steps = {
        |  steps match { case Steps.Done(n) => next(n) case Steps.More(k) => Steps.More((n: BigInt) => after(k(n), next)) }
        |}""")
    rejects("def f(own once g: String => String, x: String): String = { g(g(x)) }",
      "'g' is declared 'once', but it can be called more than once here", 1, 60)
  }

  test("callers depend on the written word and the type of a callback, not on the body") {
    // The type of `rows` lets it keep both arguments, whatever the caller passes.
    rejects("def paired(once rows: String => String => String, own x: String): String = { rows(x, x) }",
      "'x' is used after it was moved", 1, 86)
    accepts("def paired(once rows: String => String => String, own x: String): String = { rows(x.clone, x) }")
  }

  test("a property has no way of passing") {
    val e = tautic.elab.Elaborator.checkSource("P.taut", "property p(own x: String): x === x = by { reflexivity }", tautic.elab.ElabEnv(searchPaths = List(stdlib)))
    assertEquals(e.left.map(_.code), Left("P092"))
  }
}
