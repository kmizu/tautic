package tautic.syntax

import munit.FunSuite

class ParserSuite extends FunSuite {

  test("object is reserved and module is an ordinary identifier") {
    val src = "object Demo { def module = { 1 } def use = { module } }"
    assertEquals(SurfaceHeader.extract("Other.taut", src).map(_.module), Right("Demo"))
    assert(Parser.parseFile("Other.taut", src).isRight)
    assert(Parser.parseFile("Other.taut", "def object = { 1 }").isLeft)
  }

  test("legacy declarations report the migration in headers and full parsing") {
    for (src <- List("module Demo {}", "object Outer { module Inner {} }")) {
      val err = SurfaceHeader.extract("Old.taut", src).swap.toOption.get
      assertEquals(err.code, "P090")
      assert(err.message.contains("Replace 'module' with 'object'"))
      assertEquals(Parser.parseFile("Old.taut", src).left.toOption, Some(err))
    }
  }

  test("def bodies always require a complete block, including partial and mutual definitions") {
    for (src <- List("def f = 1", "def abs(n: BigInt): BigInt = if (n < 0) 0 - n else n",
        "partial def loop(n: BigInt): BigInt = loop(n)", "mutual { def one = 1 }",
        "def f = do { yield 1 }", "def f = x match { case _ => x }")) {
      val err = Parser.parseFile("Body.taut", src).swap.toOption.get
      assertEquals(err.code, "P082", src)
    }
    assert(Parser.parseFile("Body.taut", "def f = { 1 } + 2").isLeft)
    assert(Parser.parseFile("Body.taut", "def f = { 1 } def g = { f } property ok: f === g = by { refl }").isRight)
  }

  test("multi-line and single-line minified files parse to identical ASTs (zero indent sensitivity)") {
    val multiLine =
      """
        |object Demo {
        |  enum BigUInt: Type {
        |    case Zero
        |    case Succ(pred: BigUInt)
        |  }
        |
        |  def add(m: BigUInt, n: BigUInt): BigUInt = {
        |    m match {
        |      case BigUInt.Zero => n
        |      case BigUInt.Succ(k) => BigUInt.Succ(add(k, n))
        |    }
        |  }
        |
        |  @simp
        |  property addZeroRight(n: BigUInt): add(n, 0) === n = by {
        |    induction(n) {
        |      case Zero => {
        |        refl
        |      }
        |      case Succ(k, ih) => {
        |        simp
        |        rewrite(ih)
        |        refl
        |      }
        |    }
        |  }
        |}
      """.stripMargin

    val singleLine = multiLine.replaceAll("\\s+", " ").trim

    val parsedMulti = Parser.parseFile("multi.taut", multiLine)
    val parsedSingle = Parser.parseFile("single.taut", singleLine)

    assert(parsedMulti.isRight, s"Multi-line parse failed: $parsedMulti")
    assert(parsedSingle.isRight, s"Single-line parse failed: $parsedSingle")

    // Strip spans by comparing structure via recursive string representation ignoring spans
    def stripSpans(value: Any): String = value match {
      case _: tautic.util.Span => "<span?>"
      case p: Product =>
        val fields = (0 until p.productArity).map(i => stripSpans(p.productElement(i)))
        s"${p.productPrefix}(${fields.mkString(",")})"
      case xs: Iterable[?] =>
        s"[${xs.map(stripSpans).mkString(",")}]"
      case other => other.toString
    }

    assertEquals(stripSpans(parsedMulti.toOption.get), stripSpans(parsedSingle.toOption.get))
  }

  test("parses case class, indexed enum, forall, exists, if/else, blocks, and operators") {
    val src =
      """
        |case class Pair[A, B](first: A, second: B)
        |
        |enum Vec[A](length: BigUInt): Type {
        |  case Nil: Vec[A](0)
        |  case Cons(len: BigUInt, head: A, tail: Vec[A](len)): Vec[A](BigUInt.Succ(len))
        |}
        |
        |def clamp(x: BigUInt): BigUInt = {
        |  val y = x + 1
        |  if (y == 0) { 0 } else { y }
        |}
        |
        |property logicDemo(P: Prop, Q: Prop): (P /\ Q) => (Q \/ P) = by {
        |  intro(h)
        |  cases(h) {
        |    case Intro(hp, hq) => {
        |      left
        |      exact(hq)
        |    }
        |  }
        |}
      """.stripMargin

    val parsed = Parser.parseFile("demo.taut", src)
    assert(parsed.isRight, s"Parse failed: $parsed")
    assertEquals(parsed.toOption.get.length, 4)
  }
}
