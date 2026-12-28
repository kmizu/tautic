package tautic.kernel

import java.nio.file.Paths
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, HaskellEmitter, JsEmitter, OCamlEmitter, Scala3Emitter, TsEmitter}

/**
 * Red-team / adversarial soundness, boundary, and non-divergence test suite.
 *
 * Systematically attempts to break the Trusted Kernel, tactic solvers (`omega`, `cc`, `tauto`),
 * combinators (`repeat`, `try`, `obtain`, `in hyp`), `#eval` partial evaluation, and all 5 code
 * extraction backends.
 */
class AdversarialSoundnessSuite extends FunSuite {

  private val baseEnv = ElabEnv(searchPaths = List(Paths.get("."), Paths.get("stdlib")))

  private def assertRejected(source: String, expectedCodeOpt: Option[String] = None, label: String = ""): Unit = {
    Elaborator.checkSource("attack.taut", source, baseEnv) match {
      case Right(_) =>
        fail(s"SECURITY / SOUNDNESS FAILURE [$label]: Expected rejection, but code was accepted!\n$source")
      case Left(diag) =>
        expectedCodeOpt.foreach { code =>
          assertEquals(
            diag.code,
            code,
            s"[$label] Expected error code '$code', got '${diag.code}': ${diag.message}"
          )
        }
    }
  }

  private def checkOkAxiomFree(source: String): ElabEnv = {
    Elaborator.checkSource("edge.taut", source, baseEnv) match {
      case Left(diag) => fail(s"Expected success, got error:\n${diag.formatHuman(Some(source))}")
      case Right(env) =>
        assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
        env
    }
  }

  // =========================================================================
  // 1. Trusted Kernel Soundness & Paradox Attacks
  // =========================================================================

  test("attack: fake index-forced subsingleton Prop with unforced computational field is rejected (K025)") {
    val attack =
      """
        |import Prelude.*
        |import BigUInt.*
        |
        |enum FakeSub(idx: BigUInt): Prop {
        |  case Mk(forced: BigUInt, hiddenSecret: BigUInt): FakeSub(forced)
        |}
        |
        |def leakSecret(n: BigUInt, pf: FakeSub(n)): BigUInt = {
        |  pf match {
        |    case FakeSub.Mk(forced, secret) => secret
        |  }
        |}
      """.stripMargin
    assertRejected(attack, Some("K025"), "fake-subsingleton-unforced-field")
  }

  test("attack: nested non-strictly-positive inductive via container Box[Bad] is rejected (K006)") {
    val attack =
      """
        |import Prelude.*
        |
        |enum Box[A: Type]: Type {
        |  case Mk(callback: A => False)
        |}
        |
        |enum BadNested: Type {
        |  case Mk(boxed: Box[BadNested])
        |}
      """.stripMargin
    assertRejected(attack, Some("K006"), "nested-non-positive-box")
  }

  test("attack: partial def cannot sneak into Prop, Type, enum, axiom, property type, mixed mutual, or termination_by") {
    // 1. Curried partial def returning Prop (`BigUInt => False`)
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |partial def sneakProp(n: BigUInt): BigUInt => False = { sneakProp(n) }
      """.stripMargin,
      Some("K030"),
      "partial-curried-prop"
    )

    // 2. Type-level partial def returning Type
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |partial def sneakType(n: BigUInt): Type = { sneakType(n) }
      """.stripMargin,
      Some("K030"),
      "partial-type-level"
    )

    // 3. Partial def leaked into a property's type (not just body!)
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |partial def diverge(n: BigUInt): BigUInt = { diverge(n) }
        |property leakInType: diverge(0) === diverge(0) = by { refl }
      """.stripMargin,
      Some("K031"),
      "partial-in-property-type"
    )

    // 4. Partial def leaked into an inductive type field
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |partial def diverge(n: BigUInt): BigUInt = { diverge(n) }
        |enum SneakyInd: Prop {
        |  case Mk(eq: diverge(0) === 0)
        |}
      """.stripMargin,
      Some("K031"),
      "partial-in-inductive"
    )

    // 5. Partial def leaked into an axiom type
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |partial def diverge(n: BigUInt): BigUInt = { diverge(n) }
        |axiom sneakyAx: diverge(0) === 0
      """.stripMargin,
      Some("K031"),
      "partial-in-axiom"
    )

    // 6. Mutual block mixing total `def` and `partial def`
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |mutual {
        |  def totalSide(n: BigUInt): BigUInt = { partialSide(n) }
        |  partial def partialSide(n: BigUInt): BigUInt = { totalSide(n) }
        |}
      """.stripMargin,
      None,
      "mixed-total-partial-mutual"
    )

    // 7. Partial def used as termination_by measure
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |import WellFounded.*
        |partial def badMeasure(n: BigUInt): BigUInt = { badMeasure(n) }
        |def sneakyWf(n: BigUInt): BigUInt = { sneakyWf(n) } termination_by { badMeasure(n) }
      """.stripMargin,
      None,
      "partial-in-termination-measure"
    )
  }

  test("attack: #eval on non-terminating partial def fails cleanly with E033 (no JVM StackOverflowError)") {
    val infiniteEval =
      """
        |import Prelude.*
        |import BigUInt.*
        |partial def infiniteLoop(n: BigUInt): BigUInt = { infiniteLoop(n) }
        |#eval infiniteLoop(0)
      """.stripMargin
    assertRejected(infiniteEval, Some("E033"), "eval-infinite-partial-loop")
  }

  test("attack: subtle mutual/structural termination bypass attempts are all rejected (K020)") {
    // 1. 3-cycle where one edge fails to decrease
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |mutual {
        |  def fA(n: BigUInt): BigUInt = {
        |    n match {
        |      case BigUInt.Zero => 0
        |      case BigUInt.Succ(p) => fB(p)
        |    }
        |  }
        |  def fB(n: BigUInt): BigUInt = {
        |    n match {
        |      case BigUInt.Zero => 0
        |      case BigUInt.Succ(p) => fC(p)
        |    }
        |  }
        |  def fC(n: BigUInt): BigUInt = { fA(n) }
        |}
      """.stripMargin,
      Some("K020"),
      "mutual-3-cycle-one-nondecreasing"
    )

    // 2. Argument-swapping mutual infinite loop
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |mutual {
        |  def swapF(x: BigUInt, y: BigUInt): BigUInt = { swapG(y, x) }
        |  def swapG(x: BigUInt, y: BigUInt): BigUInt = { swapF(y, x) }
        |}
      """.stripMargin,
      Some("K020"),
      "mutual-arg-swap-loop"
    )

    // 3. Higher-order unapplied recursive self-reference
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |def applyBigUInt(fn: BigUInt => BigUInt, x: BigUInt): BigUInt = { fn(x) }
        |def sneakyHoLoop(n: BigUInt): BigUInt = { applyBigUInt(sneakyHoLoop, n) }
      """.stripMargin,
      Some("K020"),
      "unapplied-ho-recursion"
    )

    // 4. termination_by with increasing measure
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |import WellFounded.*
        |def badMeasureInc(n: BigUInt): BigUInt = {
        |  n match {
        |    case BigUInt.Zero => 0
        |    case BigUInt.Succ(p) => badMeasureInc(BigUInt.Succ(BigUInt.Succ(p)))
        |  }
        |} termination_by { n }
      """.stripMargin,
      Some("K020"),
      "termination-by-increasing"
    )
  }

  test("kernel proof irrelevance never conflates Eq.Refl[BigUInt, 0] with Eq.Refl[BigUInt, 1]") {
    val env = checkOkAxiomFree("import Prelude.*\nimport BigUInt.*").kernelEnv
    val refl0 = Term.apps(Term.Ctor("Eq", "Refl"), List(Term.Ind("BigUInt"), Term.Ctor("BigUInt", "Zero")))
    val refl1 = Term.apps(
      Term.Ctor("Eq", "Refl"),
      List(Term.Ind("BigUInt"), Term.App(Term.Ctor("BigUInt", "Succ"), Term.Ctor("BigUInt", "Zero")))
    )
    val v0 = NbE.evaluate(env, Nil, refl0)
    val v1 = NbE.evaluate(env, Nil, refl1)
    assert(!NbE.areConvertible(env, 0, v0, v1), "Eq.Refl[BigUInt, 0] must NOT be convertible to Eq.Refl[BigUInt, 1]")
  }

  // =========================================================================
  // 2. `omega` Adversarial Soundness & Edge Cases
  // =========================================================================

  test("omega rejects false arithmetic/inequality claims (including truncated BigUInt subtraction!)") {
    val falseProperties = List(
      "omega-reverse-le" -> "property t(a: BigUInt, b: BigUInt, h: Le(a, b)): Le(b, a) = by { omega }",
      "omega-le-to-lt" -> "property t(a: BigUInt, b: BigUInt, h: Le(a, b)): Lt(a, b) = by { omega }",
      "omega-slack-drop" -> "property t(a: BigUInt, b: BigUInt, h: Le(a, b + 1)): Le(a, b) = by { omega }",
      "omega-neq0-to-ge2" -> "property t(a: BigUInt, h: a !== 0): Le(2, a) = by { omega }",
      "omega-sum-eq-split" -> "property t(a: BigUInt, b: BigUInt, c: BigUInt, d: BigUInt, h: a + b === c + d): a === c = by { omega }",
      "omega-truncated-sub" -> "property t(a: BigUInt, b: BigUInt): (a - b) + b === a = by { omega }",
      "omega-consistent-to-false" -> "property t(a: BigUInt, b: BigUInt, h: Le(a, b)): False = by { omega }"
    )
    for ((label, thm) <- falseProperties) {
      assertRejected(
        s"import Prelude.*\nimport BigUInt.*\nimport WellFounded.*\n$thm",
        None,
        label
      )
    }
  }

  test("omega safely handles opaque sub/mul atoms, nested And hyps, 0*x, and shadowed hyps") {
    val validEdgeCases =
      """
        |import Prelude.*
        |import BigUInt.*
        |import WellFounded.*
        |
        |property opaqueSubChain(a: BigUInt, b: BigUInt, c: BigUInt, d: BigUInt, h1: Le(a - b, c), h2: Le(c, d)):
        |  Le(a - b, d) = by {
        |  omega
        |}
        |
        |property nonlinearAtomChain(a: BigUInt, b: BigUInt, c: BigUInt, d: BigUInt, h1: Le(a * b, c), h2: Le(c, d)):
        |  Le(a * b, d) = by {
        |  omega
        |}
        |
        |property zeroMulBound(a: BigUInt, b: BigUInt): Le(0 * a, b) = by {
        |  omega
        |}
        |
        |property nestedAndHyps(a: BigUInt, b: BigUInt, c: BigUInt, d: BigUInt, h: Le(a, b) /\ (Le(b, c) /\ Lt(c, d))):
        |  Lt(a, d) = by {
        |  omega
        |}
        |
        |property shadowedHypOmega(a: BigUInt, b: BigUInt, c: BigUInt, hEq: a === b, h: Le(a + 1, c)):
        |  Le(b, c) = by {
        |  rewrite(hEq) in h
        |  omega
        |}
      """.stripMargin
    checkOkAxiomFree(validEdgeCases)
  }

  // =========================================================================
  // 3. `cc` Adversarial Soundness & Dependent-Type Safety
  // =========================================================================

  test("cc rejects false equalities (non-injective functions) and safely handles cycles & dependent Vec functions") {
    // Arbitrary function is NOT injective!
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |property fakeInj(f: BigUInt => BigUInt, a: BigUInt, b: BigUInt, h: f(a) === f(b)): a === b = by { cc }
      """.stripMargin,
      Some("T075"),
      "cc-non-injective-fn"
    )

    // Unrelated equalities cannot bridge
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |property unrelated(a: BigUInt, b: BigUInt, c: BigUInt, d: BigUInt, h1: a === b, h2: c === d): a === c = by { cc }
      """.stripMargin,
      Some("T075"),
      "cc-unrelated"
    )

    // Cyclic equalities + dependent Vec function in scope must NOT loop or crash!
    val trickyValid =
      """
        |import Prelude.*
        |import BigUInt.*
        |import Vec.*
        |
        |property ccCycle(a: BigUInt, b: BigUInt, c: BigUInt, h1: a === b, h2: b === c, h3: c === a): c === b = by {
        |  cc
        |}
        |
        |property ccWithDependentVecInScope(
        |  n: BigUInt,
        |  v1: Vec[BigUInt](n),
        |  v2: Vec[BigUInt](n),
        |  f: Vec[BigUInt](n) => BigUInt,
        |  h: v1 === v2
        |): f(v1) === f(v2) = by {
        |  cc
        |}
      """.stripMargin
    checkOkAxiomFree(trickyValid)
  }

  // =========================================================================
  // 4. `tauto` Intuitionistic Soundness & Non-Divergence
  // =========================================================================

  test("tauto rejects classical-only tautologies and terminates quickly on cyclic implications") {
    val classicalOnly = List(
      "tauto-lem" -> "property t(p: Prop): p \\/ ~p = by { tauto }",
      "tauto-dne" -> "property t(p: Prop): ~~p => p = by { tauto }",
      "tauto-peirce" -> "property t(p: Prop, q: Prop): ((p => q) => p) => p = by { tauto }",
      "tauto-rev-demorgan" -> "property t(p: Prop, q: Prop): ~(p /\\ q) => (~p \\/ ~q) = by { tauto }",
      "tauto-cyclic-unprovable" -> "property t(p: Prop, q: Prop, r: Prop, h1: p => q, h2: q => p): r = by { tauto }"
    )
    for ((label, thm) <- classicalOnly) {
      assertRejected(s"import Prelude.*\n$thm", Some("T076"), label)
    }
  }

  // =========================================================================
  // 5. Combinators & Ergonomic Tactics Edge Cases
  // =========================================================================

  test("combinators: repeat+try never diverges, invalid obtain/rename/in-hyp fail cleanly") {
    // `repeat { try { refl } }` makes no progress on `a === b` -> must terminate and fail cleanly on incomplete goal (not hang!)
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |property noHang(a: BigUInt, b: BigUInt): a === b = by {
        |  repeat { try { refl } }
        |}
      """.stripMargin,
      None,
      "repeat-try-no-hang"
    )

    // `obtain` on multi-constructor type (`Or`) must fail with T072
    assertRejected(
      """
        |import Prelude.*
        |property badObtain(p: Prop, q: Prop, h: p \/ q): p = by {
        |  obtain(x) = h
        |  exact(x)
        |}
      """.stripMargin,
      Some("T072"),
      "obtain-on-or"
    )

    // `rename` on missing hypothesis must fail with T073
    assertRejected(
      """
        |import Prelude.*
        |property badRename(p: Prop, h: p): p = by {
        |  rename(missingHyp, renamed)
        |  exact(h)
        |}
      """.stripMargin,
      Some("T073"),
      "rename-missing"
    )

    // `rewrite(...) in missing` must fail with T015
    assertRejected(
      """
        |import Prelude.*
        |import BigUInt.*
        |property badRewriteIn(a: BigUInt, b: BigUInt, hEq: a === b): a === a = by {
        |  rewrite(hEq) in missingHyp
        |  refl
        |}
      """.stripMargin,
      Some("T039"),
      "rewrite-in-missing"
    )
  }

  // =========================================================================
  // 6. All-5-Target Code Extraction Edge Cases (Empty Enum, 3-Way Mutual, Keywords)
  // =========================================================================

  test("extraction edge cases: empty Type enum, 3-way mutual recursion, keyword identifiers across all 5 targets") {
    val trickyExtract =
      """
        |import Prelude.*
        |import BigUInt.*
        |
        |enum EmptyData: Type {
        |}
        |
        |def elimEmpty[A](e: EmptyData): A = {
        |  e match {
        |  }
        |}
        |
        |mutual {
        |  def mod3Zero(n: BigUInt): Bool = {
        |    n match {
        |      case BigUInt.Zero => true
        |      case BigUInt.Succ(p) => mod3Two(p)
        |    }
        |  }
        |  def mod3One(n: BigUInt): Bool = {
        |    n match {
        |      case BigUInt.Zero => false
        |      case BigUInt.Succ(p) => mod3Zero(p)
        |    }
        |  }
        |  def mod3Two(n: BigUInt): Bool = {
        |    n match {
        |      case BigUInt.Zero => false
        |      case BigUInt.Succ(p) => mod3One(p)
        |    }
        |  }
        |}
        |
        |def trickyKeywords(typeArg: BigUInt, data: BigUInt, where: BigUInt, mod: BigUInt, fun: BigUInt, rec: BigUInt, end: BigUInt): BigUInt = {
        |  add(add(typeArg, data), add(add(where, mod), add(fun, add(rec, end))))
        |}
      """.stripMargin

    val env = checkOkAxiomFree(trickyExtract)
    val extracted = Erasure
      .extract(env, Erasure.ExtractionOptions("EdgeExtract", requireAxiomFree = true, requireTotal = true))
      .fold(err => fail(err), identity)

    val scalaCode = Scala3Emitter.emit(extracted)
    val tsCode = TsEmitter.emit(extracted)
    val jsCode = JsEmitter.emit(extracted)
    val hsCode = HaskellEmitter.emit(extracted)
    val mlCode = OCamlEmitter.emit(extracted)

    assert(scalaCode.contains("def mod3Zero") && scalaCode.contains("def mod3Two"))
    assert(tsCode.contains("export function mod3Zero"))
    assert(jsCode.contains("export function mod3Zero"))
    assert(hsCode.contains("data EmptyData") && hsCode.contains("mod3Zero :: BigUInt -> Bool"))
    assert(hsCode.contains("trickyKeywords typeArg data_ where_ mod fun rec_ end ="))
    assert(mlCode.contains("type emptyData = |"))
    assert(mlCode.contains("let rec mod3Zero (n : bigUInt) : bool ="))
    assert(mlCode.contains("and mod3One (n : bigUInt) : bool ="))
    assert(mlCode.contains("and mod3Two (n : bigUInt) : bool ="))
    assert(mlCode.contains("let trickyKeywords (typeArg : bigUInt) (data : bigUInt) (where : bigUInt) (mod_ : bigUInt) (fun_ : bigUInt) (rec_ : bigUInt) (end_ : bigUInt) : bigUInt ="))
  }

  // =========================================================================
  // 5. Kernel `ZFarkasVerifier` Adversarial Soundness (Forged Certificates -> K035)
  // =========================================================================

  test("kernel ZFarkasVerifier rejects forged certificates (negative weight, bogus False, wrong slack)") {
    val env = checkOkAxiomFree("import Prelude.*").kernelEnv
    val falseTy = Term.Ind("False")

    // 1. Empty witness list claiming False
    val forgedFalse = Term.ZFarkas(falseTy, Nil, Nil)
    val res1 = TypeChecker.check(env, LocalCtx.empty, forgedFalse, falseTy)
    assert(res1.isLeft, "Forged empty ZFarkas for False must be rejected")
    assertEquals(res1.left.toOption.get.code, "K035")

    // 2. Negative weight on an inequality hypothesis: `x <= 10` with weight `-1` trying to prove `10 <= x`
    val xVar = Term.Var(1)
    val leX10 = Term.apps(
      Term.Ind("Eq"),
      List(Term.Ind("Bool"), Term.ZOp(ZPrimOp.Le, List(xVar, Term.ZLit(10))), Term.Ctor("Bool", "True"))
    )
    val le10X = Term.apps(
      Term.Ind("Eq"),
      List(Term.Ind("Bool"), Term.ZOp(ZPrimOp.Le, List(Term.ZLit(10), xVar)), Term.Ctor("Bool", "True"))
    )
    val ctx = LocalCtx.empty.push("x", Term.ZType).push("h", Term.apps(
      Term.Ind("Eq"),
      List(Term.Ind("Bool"), Term.ZOp(ZPrimOp.Le, List(Term.Var(0), Term.ZLit(10))), Term.Ctor("Bool", "True"))
    ))
    val forgedNegWeight = Term.ZFarkas(le10X, List(ZFarkasTerm(Term.Var(0), BigInt(-1))), Nil)
    val res2 = TypeChecker.check(env, ctx, forgedNegWeight, le10X)
    assert(res2.isLeft, "Negative weight on inequality in ZFarkas must be rejected")
    assertEquals(res2.left.toOption.get.code, "K035")

    // 3. Wrong constant slack: `x <= 10` trying to prove `x <= 9` with weight `+1`
    val leX9 = Term.apps(
      Term.Ind("Eq"),
      List(Term.Ind("Bool"), Term.ZOp(ZPrimOp.Le, List(xVar, Term.ZLit(9))), Term.Ctor("Bool", "True"))
    )
    val forgedSlack = Term.ZFarkas(leX9, List(ZFarkasTerm(Term.Var(0), BigInt(1))), Nil)
    val res3 = TypeChecker.check(env, ctx, forgedSlack, leX9)
    assert(res3.isLeft, "Tightening inequality slack in ZFarkas must be rejected")
    assertEquals(res3.left.toOption.get.code, "K035")

    // 4. Valid Farkas certificate: `x <= 10` proves `x <= 11` with weight `+1` (sanity check)
    val leX11 = Term.apps(
      Term.Ind("Eq"),
      List(Term.Ind("Bool"), Term.ZOp(ZPrimOp.Le, List(xVar, Term.ZLit(11))), Term.Ctor("Bool", "True"))
    )
    val validCert = Term.ZFarkas(leX11, List(ZFarkasTerm(Term.Var(0), BigInt(1))), Nil)
    assert(TypeChecker.check(env, ctx, validCert, leX11).isRight, "Valid Farkas certificate must be accepted")
    val _ = leX10
  }

  test("a certificate multiplies out both sides, and a product needs two bounds") {
    val env = checkOkAxiomFree("import Prelude.*").kernelEnv
    val (x, y) = (Term.Var(1), Term.Var(0))
    val ctx = LocalCtx.empty.push("x", Term.ZType).push("y", Term.ZType)
    def op(o: ZPrimOp, a: Term, b: Term) = Term.ZOp(o, List(a, b))
    def times(a: Term, b: Term) = op(ZPrimOp.Mul, a, b)
    def eqZ(a: Term, b: Term) = Term.apps(Term.Ind("Eq"), List(Term.ZType, a, b))
    def holds(o: ZPrimOp, a: Term, b: Term) = Term.apps(Term.Ind("Eq"), List(Term.Ind("Bool"), op(o, a, b), Term.Ctor("Bool", "True")))
    def accepts(kernel: KernelEnv, scope: LocalCtx, goal: Term, witnesses: ZFarkasTerm*) =
      TypeChecker.check(kernel, scope, Term.ZFarkas(goal, witnesses.toList), goal).isRight

    assert(accepts(env, ctx, eqZ(times(x, y), times(y, x))))
    assert(accepts(env, ctx, eqZ(times(op(ZPrimOp.Add, x, y), op(ZPrimOp.Sub, x, y)), op(ZPrimOp.Sub, times(x, x), times(y, y)))))
    assert(!accepts(env, ctx, eqZ(times(x, x), x)))
    assert(!accepts(env, ctx, eqZ(times(x, y), times(x, x))))
    assert(!accepts(env, ctx, eqZ(op(ZPrimOp.Div, times(x, y), y), x)))

    val zero = Term.ZLit(0)
    val both = Term.apps(Term.Ind("And"), List(holds(ZPrimOp.Le, zero, x), holds(ZPrimOp.Le, zero, y)))
    val either = Term.apps(Term.Ind("Or"), List(holds(ZPrimOp.Le, zero, x), holds(ZPrimOp.Le, zero, y)))
    val equal = Term.apps(Term.Ind("And"), List(eqZ(x, zero), holds(ZPrimOp.Le, zero, y)))
    val notNegative = holds(ZPrimOp.Le, zero, times(Term.Var(1), Term.Var(2)))
    val notPositive = holds(ZPrimOp.Le, times(Term.Var(1), Term.Var(2)), zero)
    val h = Term.Var(0)
    assert(accepts(env, ctx.push("h", both), notNegative, ZFarkasTerm(h, 1)))
    assert(!accepts(env, ctx.push("h", both), notPositive, ZFarkasTerm(h, 1)))
    assert(!accepts(env, ctx.push("h", both), notPositive, ZFarkasTerm(h, -1)))
    assert(!accepts(env, ctx.push("h", either), notNegative, ZFarkasTerm(h, 1)))
    assert(!accepts(env, ctx.push("h", equal), notNegative, ZFarkasTerm(h, 1)))

    // An `And` that can be built from one side proves nothing about the other.
    val and = env.inductives("And")
    val intro = and.constructors.head
    val weak = env.copy(inductives = env.inductives.updated("And",
      and.copy(constructors = List(intro, intro.copy(name = "Left", fields = intro.fields.take(1))))))
    assert(!accepts(weak, ctx.push("h", both), notNegative, ZFarkasTerm(h, 1)))

    // Multiplying this out would give 2^40 terms.
    val large = (1 to 40).foldLeft(Term.ZLit(1): Term)((product, i) =>
      times(product, op(ZPrimOp.Add, Term.App(Term.Var(0), Term.ZLit(i)), Term.ZLit(1))))
    val function = LocalCtx.empty.push("f", Term.Pi("_", Term.ZType, Term.ZType))
    assert(!accepts(env, function, eqZ(large, large)))
  }
}
