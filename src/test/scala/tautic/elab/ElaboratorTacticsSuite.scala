package tautic.elab

import java.nio.file.Paths
import munit.FunSuite

class ElaboratorTacticsSuite extends FunSuite {

  private val baseEnv = ElabEnv(searchPaths = List(Paths.get("."), Paths.get("stdlib")))

  private def checkOk(source: String): ElabEnv = {
    Elaborator.checkSource("test.taut", source, baseEnv) match {
      case Left(diag) => fail(s"Expected success, got error:\n${diag.formatHuman(Some(source))}")
      case Right(env) => env
    }
  }

  test("programmer-friendly features: case class, dot projection, UFCS, operators, blocks, and #eval") {
    val source =
      """
        |import Prelude.*
        |import BigUInt.*
        |import List.*
        |
        |def swap[A, B](pair: Pair[A, B]): Pair[B, A] = {
        |  Pair(pair.second, pair.first)
        |}
        |
        |def doubleLength[A](items: List[A]): BigUInt = {
        |  val len = items.length
        |  len + len
        |}
        |
        |property swapSwap[A, B](pair: Pair[A, B]): swap(swap(pair)) === pair = by {
        |  cases(pair) {
        |    case Mk(first, second) => { refl }
        |  }
        |}
        |
        |property concreteArithmetic: (2 + 3) * 4 === 20 = by {
        |  decide
        |}
        |
        |property concreteOrder: Le(2, 5) = by {
        |  decide
        |}
        |
        |#eval doubleLength(1 :: 2 :: 3 :: List.Nil[BigInt])
        |#axioms swapSwap
      """.stripMargin

    val env = checkOk(source)
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
    assert(env.directives.exists(d => d.directive == "eval" && d.output == "6"), s"Expected readable eval output '6', got ${env.directives}")
    assert(env.directives.exists(d => d.directive == "axioms" && d.output.contains("100% axiom-free")))
  }

  test("floating point literals and operators") {
    val source =
      """import Prelude.*
        |import Float.*
        |def average(a: Float64, b: Float64): Float64 = { -(-(a + b) / 2.0) }
        |property exact: average(1.5, 1_0.25e-1) === 1.2625 = by { refl }
        |property order: (1.0 < 1.5 && 2.0 >= 2.0 && 0.1 + 0.2 != 0.3) === true = by { refl }
        |property integers(n: BigInt): 1 + n === n + 1 = by { omega }
      """.stripMargin
    checkOk(source)
    def error(text: String) = Elaborator.checkSource("test.taut", text, baseEnv).swap.getOrElse(fail(s"accepted: $text"))
    assertEquals(error("import Prelude.*\ndef a: BigInt = { 1.5 }").hint, Some("Add 'import Float.*'"))
    val mixed = error("import Prelude.*\nimport Float.*\ndef twice(x: Float64): Float64 = { x * 2 }")
    assert(mixed.hint.exists(_.contains("'2.0'")), mixed)
  }

  test("tactics: have, trans, congr, exists, auto, and sorry tracking") {
    val source =
      """
        |import Prelude.*
        |import BigUInt.*
        |
        |property existsWitness: exists (x: BigUInt) => x + 2 === 5 = by {
        |  exists(3)
        |  refl
        |}
        |
        |property haveAndCongr(left: BigUInt, right: BigUInt, eqProof: left === right): (left + 1) === (right + 1) = by {
        |  have(step: BigUInt.Succ(left) === BigUInt.Succ(right)) {
        |    congr
        |    exact(eqProof)
        |  }
        |  rewrite(eqProof)
        |  refl
        |}
        |
        |property autoLogic(first: Prop, second: Prop, third: Prop):
        |  (first => second) => (second => third) => (first /\ second) => third = by {
        |  auto
        |}
      """.stripMargin

    val env = checkOk(source)
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
  }

  test("surface soundness: rejects non-terminating def, negative enum, non-exhaustive match, and Prop->Type leak") {
    val nonTerminating =
      """
        |import Prelude.*
        |import BigUInt.*
        |def infiniteLoop(value: BigUInt): False = { infiniteLoop(value) }
      """.stripMargin
    assert(Elaborator.checkSource("bad1.taut", nonTerminating, baseEnv).isLeft)

    val nonPositive =
      """
        |import Prelude.*
        |enum BadLoop: Type {
        |  case Mk(callback: BadLoop => False)
        |}
      """.stripMargin
    assert(Elaborator.checkSource("bad2.taut", nonPositive, baseEnv).isLeft)

    val nonExhaustive =
      """
        |import Prelude.*
        |import BigUInt.*
        |def partialPred(value: BigUInt): BigUInt = {
        |  value match {
        |    case BigUInt.Succ(pred) => pred
        |  }
        |}
      """.stripMargin
    assert(Elaborator.checkSource("bad3.taut", nonExhaustive, baseEnv).isLeft)

    val propToTypeLeak =
      """
        |import Prelude.*
        |import BigUInt.*
        |def leakOr(disjunction: Or[True, True]): BigUInt = {
        |  disjunction match {
        |    case Or.Inl(_) => 0
        |    case Or.Inr(_) => 1
        |  }
        |}
      """.stripMargin
    assert(Elaborator.checkSource("bad4.taut", propToTypeLeak, baseEnv).isLeft)
  }

  test("sorry is explicitly tracked as an axiom and rejected by strict extraction") {
    val withSorry =
      """
        |import Prelude.*
        |property unproven: False = by {
        |  sorry
        |}
      """.stripMargin
    val env = checkOk(withSorry)
    assert(env.kernelEnv.allAxiomsUsed.nonEmpty, "sorry must be tracked in axiomsUsed")
    val strictExt = tautic.extract.Erasure.extract(env, tautic.extract.Erasure.ExtractionOptions(requireAxiomFree = true))
    assert(strictExt.isLeft, "strict extraction must reject files using sorry")
  }

  test("multi-clause nested patterns, qualified module access, revert, exfalso, subst, and specialize") {
    val source =
      """
        |import Prelude.*
        |import BigUInt.*
        |import List.*
        |
        |def classifySmall(number: BigUInt): BigUInt = {
        |  number match {
        |    case 0 => 10
        |    case 1 => 20
        |    case 2 => 30
        |    case _ => 99
        |  }
        |}
        |
        |def qualifiedSum(left: BigUInt, right: BigUInt): BigUInt = {
        |  BigUInt.add(left, right)
        |}
        |
        |property classifyChecks:
        |  (classifySmall(0) === 10) /\ (classifySmall(1) === 20) /\ (classifySmall(2) === 30) /\ (classifySmall(5) === 99) = by {
        |  decide
        |}
        |
        |property revertDemo(left: BigUInt, right: BigUInt): (ble(left, right) === true) \/ (ble(right, left) === true) = by {
        |  revert(right)
        |  exact(bleTotal(left))
        |}
        |
        |property exfalsoAndSpecialize(pred: BigUInt => Prop, witness: forall (n: BigUInt) => pred(n) => False, proofZero: pred(0)): 1 === 2 = by {
        |  exfalso
        |  specialize(witness, 0, proofZero)
        |  exact(witness)
        |}
        |
        |property substDemo(left: BigUInt, right: BigUInt, eqProof: left === right): left + 1 === right + 1 = by {
        |  subst(eqProof)
        |  refl
        |}
      """.stripMargin

    val env = checkOk(source)
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
  }

  test("pragmatic readable features: list literals, calc blocks, arith semiring solver, multi-rewrite, and simp(*)") {
    val source =
      """
        |import Prelude.*
        |import BigUInt.*
        |import List.*
        |
        |def sampleList: List[BigUInt] = { [1, 2, 3] }
        |
        |property listLitPattern(xs: List[BigUInt]): Bool = {
        |  xs match {
        |    case [] => false
        |    case [_, _] => true
        |    case _ => false
        |  }
        |}
        |
        |property arithLinear(a: BigUInt, b: BigUInt, c: BigUInt): (a + b) + BigUInt.Succ(c) === BigUInt.Succ(c + a) + b = by {
        |  arith
        |}
        |
        |property arithSemiring(a: BigUInt, b: BigUInt, c: BigUInt, d: BigUInt):
        |  (a + b) * (c + d) === (d * b + a * c) + (b * c + d * a) = by {
        |  arith
        |}
        |
        |property calcProof(a: BigUInt, b: BigUInt): (a + b) + 0 === b + a = {
        |  calc {
        |    (a + b) + 0
        |    === a + b by { simp }
        |    === b + a by { arith }
        |  }
        |}
        |
        |property multiRewriteAndSimpStar(a: BigUInt, b: BigUInt, c: BigUInt, h1: a === b, h2: b === c): a + 1 === c + 1 = by {
        |  rewrite(h1, h2)
        |  refl
        |}
        |
        |property simpStarDemo(a: BigUInt, b: BigUInt, eqAB: a === b): a + 0 === b = by {
        |  simp(*)
        |}
        |
        |#eval sampleList
      """.stripMargin

    val env = checkOk(source)
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
    assert(env.directives.exists(d => d.directive == "eval" && d.output == "[1, 2, 3]"), s"Got ${env.directives}")
  }

  test("mutual recursion, well-founded termination_by / decreasing_by, and sound isolated partial def") {
    val validSource =
      """
        |import Prelude.*
        |import BigUInt.*
        |import List.*
        |import WellFounded.*
        |
        |mutual {
        |  def evenCheck(n: BigUInt): Bool = {
        |    n match {
        |      case BigUInt.Zero => true
        |      case BigUInt.Succ(p) => oddCheck(p)
        |    }
        |  }
        |  def oddCheck(n: BigUInt): Bool = {
        |    n match {
        |      case BigUInt.Zero => false
        |      case BigUInt.Succ(p) => evenCheck(p)
        |    }
        |  }
        |}
        |
        |property even4: evenCheck(4) === true = by { refl }
        |property odd5: oddCheck(5) === true = by { refl }
        |
        |def countDownStep(n: BigUInt): BigUInt = {
        |  n match {
        |    case BigUInt.Zero => 0
        |    case BigUInt.Succ(p) => 1 + countDownStep(p)
        |  }
        |} termination_by {
        |  n
        |} decreasing_by {
        |  rewrite(_wf_eq_6)
        |  apply(ltSelfSucc)
        |}
        |
        |property countDown3: countDownStep(3) === 3 = by { refl }
        |
        |mutual {
        |  partial def ping(n: BigUInt): BigUInt = {
        |    if (n == 0) { 0 } else { pong(n - 1) }
        |  }
        |  partial def pong(n: BigUInt): BigUInt = {
        |    if (n == 0) { 1 } else { ping(n - 1) }
        |  }
        |}
        |
        |#eval ping(5)
      """.stripMargin

    val env = checkOk(validSource)
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
    assertEquals(env.kernelEnv.allPartialDefs, Set("ping", "pong"))
    assert(env.directives.exists(d => d.directive == "eval" && d.output == "1"), s"Got ${env.directives}")

    // Non-decreasing mutual recursion rejected (K020)
    val badMutual = Elaborator.checkSource(
      "badMutual.taut",
      """
        |import Prelude.*
        |import BigUInt.*
        |mutual {
        |  def a(n: BigUInt): False = { b(n) }
        |  def b(n: BigUInt): False = { a(n) }
        |}
      """.stripMargin,
      baseEnv
    )
    assert(badMutual.isLeft && badMutual.left.toOption.get.code == "K020", s"Expected K020, got $badMutual")

    // Non-decreasing termination_by rejected (K020)
    val badWf = Elaborator.checkSource(
      "badWf.taut",
      """
        |import Prelude.*
        |import BigUInt.*
        |import WellFounded.*
        |def badLoop(n: BigUInt): BigUInt = { badLoop(n) } termination_by { n }
      """.stripMargin,
      baseEnv
    )
    assert(badWf.isLeft && badWf.left.toOption.get.code == "K020", s"Expected K020, got $badWf")

    // partial def returning Prop rejected (K030)
    val badPartialProp = Elaborator.checkSource(
      "badPartialProp.taut",
      """
        |import Prelude.*
        |import BigUInt.*
        |partial def fakeProof(n: BigUInt): False = { fakeProof(n) }
      """.stripMargin,
      baseEnv
    )
    assert(badPartialProp.isLeft && badPartialProp.left.toOption.get.code == "K030", s"Expected K030, got $badPartialProp")

    // Total function calling partial def rejected (K031)
    val badPartialLeak = Elaborator.checkSource(
      "badPartialLeak.taut",
      """
        |import Prelude.*
        |import BigUInt.*
        |partial def diverge(n: BigUInt): BigUInt = { diverge(n) }
        |def totalWrapper(n: BigUInt): BigUInt = { diverge(n) }
      """.stripMargin,
      baseEnv
    )
    assert(badPartialLeak.isLeft && badPartialLeak.left.toOption.get.code == "K031", s"Expected K031, got $badPartialLeak")
  }

  test("documentation examples: Proofs for Programmers side-by-side function vs tactic proofs") {
    val source =
      """
        |import Prelude.*
        |import BigUInt.*
        |
        |def andCommAsFunction(left: Prop, right: Prop, both: left /\ right): right /\ left = {
        |  both match {
        |    case And.Intro(leftProof, rightProof) => And.Intro[right, left](rightProof, leftProof)
        |  }
        |}
        |
        |property andCommWithTactics(left: Prop, right: Prop, both: left /\ right): right /\ left = by {
        |  cases(both) {
        |    case Intro(leftProof, rightProof) => {
        |      split
        |      exact(rightProof)
        |      exact(leftProof)
        |    }
        |  }
        |}
        |
        |def addZeroRightAsFunction(value: BigUInt): value + 0 === value = {
        |  value match returning (n: BigUInt) => n + 0 === n {
        |    case BigUInt.Zero => Eq.Refl[BigUInt, 0]
        |    case BigUInt.Succ(pred) =>
        |      congrArg[BigUInt, BigUInt](
        |        (k: BigUInt) => BigUInt.Succ(k),
        |        pred + 0,
        |        pred,
        |        addZeroRightAsFunction(pred)
        |      )
        |  }
        |}
        |
        |property addZeroRightWithTactics(value: BigUInt): value + 0 === value = by {
        |  induction(value) {
        |    case Zero => { refl }
        |    case Succ(pred, ih) => {
        |      rewrite(ih)
        |      refl
        |    }
        |  }
        |}
      """.stripMargin

    val env = checkOk(source)
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
  }

  test("practical property proving: omega, cc, tauto, combinators (<;>, all, try, repeat, first), in-hyp rewrite/simp, obtain, by_cases, rename") {
    val source =
      """
        |import Prelude.*
        |import BigUInt.*
        |import List.*
        |import WellFounded.*
        |
        |property omegaSuite(a: BigUInt, b: BigUInt, c: BigUInt, h1: Le(a, b), h2: Lt(b, c)):
        |  Le(a + 1, c) /\ (ble(a, c) === true) /\ (blt(c, a) === false) = by {
        |  omega
        |}
        |
        |property omegaNeqStrict(a: BigUInt, b: BigUInt, hLe: Le(a, b), hNeq: a !== b): Lt(a, b) = by {
        |  omega
        |}
        |
        |property ccSuite[A](f: A => A, g: A => A, x: A, y: A, z: A, h1: x === y, h2: f(y) === z):
        |  g(f(x)) === g(z) = by {
        |  cc
        |}
        |
        |property ccInjectDisjoint(f: BigUInt => BigUInt, a: BigUInt, b: BigUInt, h: BigUInt.Succ(a) === BigUInt.Succ(b)):
        |  f(a) === f(b) = by {
        |  cc
        |}
        |
        |property tautoSuite(p: Prop, q: Prop, r: Prop):
        |  ((p => q) /\ (q => r)) => (p \/ q) => r = by {
        |  tauto
        |}
        |
        |property rewriteInStarAndRename(a: BigUInt, b: BigUInt, c: BigUInt, hEq: a === b, hLe: Le(a, c)):
        |  Le(b, c) = by {
        |  rename(hLe, bound)
        |  rewrite(hEq) in *
        |  exact(bound)
        |}
        |
        |property simpInStarDemo(a: BigUInt, b: BigUInt, h: (a + 0) === (b + 0)): a === b = by {
        |  simp in *
        |  exact(h)
        |}
        |
        |property repeatTryAllDemo(a: BigUInt, b: BigUInt): (a === b) \/ (a !== b) => (a + 0 === b) \/ (a !== b) = by {
        |  intro(h)
        |  cases(h)
        |  all {
        |    try { left; simp; assumption }
        |    try { right; assumption }
        |  }
        |}
        |
        |property seqAllObtainDemo(p: BigUInt => Prop, q: BigUInt => Prop, h: exists (x: BigUInt) => p(x) /\ q(x)):
        |  exists (x: BigUInt) => q(x) /\ p(x) = by {
        |  obtain(w, hp, hq) = h
        |  exists(w)
        |  split <;> assumption
        |}
        |
        |property byCasesFirstDemo(a: BigUInt, b: BigUInt): (ble(a, b) === true) \/ (ble(b, a) === true) = by {
        |  by_cases(ble(a, b), cmp) <;> first { { left; omega } | { right; omega } }
        |}
        |
        |property repeatSplitDemo: (1 + 1 === 2) /\ (2 + 2 === 4) /\ (3 + 3 === 6) = by {
        |  repeat { split }
        |  all { refl }
        |}
        |
        |property decideRefuteLe: ~Le(7, 3) = by {
        |  decide
        |}
      """.stripMargin

    val env = checkOk(source)
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
  }

  test("do-notation, higher-order structural induction, and explicit wildcard lambdas verify axiom-free") {
    val source =
      """
        |import Prelude.*
        |import BigUInt.*
        |import List.*
        |import IO.*
        |
        |// `do` remains usable as a normal identifier outside `do { ... }`
        |def contextualDoIdent(do: BigUInt): BigUInt = { do + 1 }
        |
        |// Explicit wildcard `(_: BigUInt)` must NOT shadow the type `BigUInt` in the lambda body
        |def wildcardDoesNotShadowType(f: BigUInt => BigUInt): BigUInt => BigUInt = {
        |  (_: BigUInt) => f(0)
        |}
        |
        |// Custom higher-order inductive (tree with function-valued continuation)
        |enum Script: Type {
        |  case Stop(v: BigUInt)
        |  case Ask(k: BigUInt => Script)
        |}
        |
        |def evalScript(s: Script, input: BigUInt): BigUInt = {
        |  s match {
        |    case Script.Stop(v) => v
        |    case Script.Ask(k) => evalScript(k(input), input)
        |  }
        |}
        |
        |def mapScript(s: Script, f: BigUInt => BigUInt): Script = {
        |  s match {
        |    case Script.Stop(v) => Script.Stop(f(v))
        |    case Script.Ask(k) => Script.Ask((n: BigUInt) => mapScript(k(n), f))
        |  }
        |}
        |
        |// Higher-order structural induction generates `ih: forall (n: BigUInt) => ...` for `Ask(k: BigUInt => Script)`
        |property evalMapScript(s: Script, f: BigUInt => BigUInt, input: BigUInt):
        |  evalScript(mapScript(s, f), input) === f(evalScript(s, input)) = by {
        |  induction(s) {
        |    case Stop(v) => { refl }
        |    case Ask(k, ih) => {
        |      exact(ih(input))
        |    }
        |  }
        |}
        |
        |// Monadic `do { ... }` syntax with `val x <- ...`, `val y = ...`, and side-effect statements
        |def echoPlusOne: IO[BigUInt] = {
        |  do {
        |    val x <- readBigUInt
        |    val y = x + 1
        |    printBigUInt(y)
        |    putState(y)
        |    pure[BigUInt](y)
        |  }
        |}
        |
        |property echoPlusOneSpec(n: BigUInt, rest: List[BigUInt], st: BigUInt):
        |  runIO[BigUInt](echoPlusOne, n :: rest, st) === IOResult[BigUInt](n + 1, rest, [n + 1], n + 1) = by {
        |  refl
        |}
      """.stripMargin

    val env = checkOk(source)
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
  }

  test("documentation examples: CoC/CIC guide Curry-Howard, 0 !== 1 from scratch, Eq laws, and direct induction verify axiom-free") {
    val source =
      """
        |import Prelude.*
        |import BigUInt.*
        |
        |def propId[P: Prop](p: P): P = { p }
        |def modusPonensTerm[P: Prop, Q: Prop](p: P, f: P => Q): Q = { f(p) }
        |def implTrans[P: Prop, Q: Prop, R: Prop](f: P => Q, g: Q => R): P => R = {
        |  (p: P) => g(f(p))
        |}
        |def weaken[P: Prop, Q: Prop](p: P): Q => P = {
        |  (_: Q) => p
        |}
        |def andCommTerm[P: Prop, Q: Prop](h: P /\ Q): Q /\ P = {
        |  h match {
        |    case And.Intro(hp, hq) => And.Intro[Q, P](hq, hp)
        |  }
        |}
        |def orCommTerm[P: Prop, Q: Prop](h: P \/ Q): Q \/ P = {
        |  h match {
        |    case Or.Inl(hp) => Or.Inr[Q, P](hp)
        |    case Or.Inr(hq) => Or.Inl[Q, P](hq)
        |  }
        |}
        |def exFalsoTerm[P: Prop](absurd: False): P = {
        |  absurd match {}
        |}
        |def contrapositiveTerm[P: Prop, Q: Prop](f: P => Q): (~Q) => (~P) = {
        |  (notQ: Q => False) => (p: P) => notQ(f(p))
        |}
        |def doubleNegIntroTerm[P: Prop](p: P): ~(~P) = {
        |  (notP: P => False) => notP(p)
        |}
        |
        |def isZeroProp(n: BigUInt): Prop = {
        |  n match {
        |    case BigUInt.Zero    => True
        |    case BigUInt.Succ(_) => False
        |  }
        |}
        |
        |def zeroNeqOneFromScratch(h: Eq[BigUInt, 0](1)): False = {
        |  h match returning ((y: BigUInt, _: Eq[BigUInt, 0](y)) => isZeroProp(y)) {
        |    case Eq.Refl => True.Intro
        |  }
        |}
        |
        |def eqSubst[A: Type](P: A => Prop, x: A, y: A, eqProof: Eq[A, x](y), px: P(x)): P(y) = {
        |  eqProof match returning ((z: A, _: Eq[A, x](z)) => P(z)) {
        |    case Eq.Refl => px
        |  }
        |}
        |
        |def eqSymTerm[A: Type](x: A, y: A, h: x === y): y === x = {
        |  eqSubst[A]((z: A) => z === x, x, y, h, Eq.Refl[A, x])
        |}
        |
        |def eqTransTerm[A: Type](x: A, y: A, z: A, h1: x === y, h2: y === z): x === z = {
        |  eqSubst[A]((w: A) => x === w, y, z, h2, h1)
        |}
        |
        |def eqCongrTerm[A: Type, B: Type](f: A => B, x: A, y: A, h: x === y): f(x) === f(y) = {
        |  eqSubst[A]((w: A) => f(x) === f(w), x, y, h, Eq.Refl[B, f(x)])
        |}
        |
        |def addZeroRightDirect(n: BigUInt): n + 0 === n = {
        |  n match returning ((k: BigUInt) => k + 0 === k) {
        |    case BigUInt.Zero =>
        |      Eq.Refl[BigUInt, BigUInt.Zero]
        |    case BigUInt.Succ(pred) => {
        |      val ih: pred + 0 === pred = addZeroRightDirect(pred)
        |      eqCongrTerm[BigUInt, BigUInt]((k: BigUInt) => BigUInt.Succ(k), pred + 0, pred, ih)
        |    }
        |  }
        |}
      """.stripMargin

    val env = checkOk(source)
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
  }

  test("tactic-free proof mode: refl, prove, sym/trans/cong, flow-sensitive if, expression calc, and shadowing safety") {
    val source =
      """
        |import Prelude.*
        |import BigUInt.*
        |
        |// Contextual shadowing safety: user parameters named refl/prove/cong/sym/trans still work!
        |def shadowSafe(refl: BigUInt, prove: BigUInt, cong: BigUInt, sym: BigUInt, trans: BigUInt): BigUInt = {
        |  refl + prove + cong + sym + trans
        |}
        |
        |def clampLocal(x: BigUInt, cap: BigUInt): BigUInt = {
        |  if (x <= cap) { x } else { cap }
        |}
        |
        |property clampLocalBound(x: BigUInt, cap: BigUInt): Le(clampLocal(x, cap), cap) = {
        |  if (x <= cap) { prove } else { prove }
        |}
        |
        |property addZeroShort(n: BigUInt): n + 0 === n = {
        |  n match {
        |    case BigUInt.Zero => refl
        |    case BigUInt.Succ(p) => cong(BigUInt.Succ, addZeroShort(p))
        |  }
        |}
        |
        |property eqChainShort(a: BigUInt, b: BigUInt, c: BigUInt, h1: a === b, h2: c === b): a === c = {
        |  trans(h1, sym(h2))
        |}
        |
        |property calcUsingAndImplicit(a: BigUInt, b: BigUInt): 0 + (a + b) === b + a = {
        |  calc {
        |    0 + (a + b)
        |    === a + b
        |    === b + a using prove
        |  }
        |}
      """.stripMargin

    val env = checkOk(source)
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])

    // Negative test: `prove` must reject false statements cleanly (E057)
    val badSource =
      """
        |import Prelude.*
        |import BigUInt.*
        |property bogus: 2 === 3 = prove
      """.stripMargin
    val err = Elaborator.checkSource("badProve.taut", badSource, baseEnv)
    assert(err.isLeft, "`prove` must reject false statements")
    assertEquals(err.left.toOption.get.code, "E057")
  }

  test("program contracts: requires, ensures, assert, and refinement types verify and reject violations cleanly") {
    // 1. Precondition violation rejected with E066
    val badPre =
      """
        |import Prelude.*
        |import BigUInt.*
        |def incPositive(x: BigUInt): BigUInt requires (Le(1, x)) = { x + 1 }
        |def caller: BigUInt = { incPositive(0) }
      """.stripMargin
    val preErr = Elaborator.checkSource("badPre.taut", badPre, baseEnv)
    assert(preErr.isLeft, "Unprovable precondition must be rejected")
    assertEquals(preErr.left.toOption.get.code, "E066")

    // 2. Postcondition violation rejected with E069
    val badPost =
      """
        |import Prelude.*
        |import BigUInt.*
        |import WellFounded.*
        |def badInc(x: BigUInt): BigUInt ensures (res => Lt(x, res)) = { x }
      """.stripMargin
    val postErr = Elaborator.checkSource("badPost.taut", badPost, baseEnv)
    assert(postErr.isLeft, "False postcondition must be rejected")
    assert(
      Set("E069", "E090").contains(postErr.left.toOption.get.code),
      s"Expected E069 or E090, got ${postErr.left.toOption.get.code}"
    )

    // 3. Inline assert failure rejected with E067
    val badAssert =
      """
        |import Prelude.*
        |import BigUInt.*
        |def badAssertFn(x: BigUInt): BigUInt = {
        |  assert(2 === 3)
        |  x
        |}
      """.stripMargin
    val assertErr = Elaborator.checkSource("badAssert.taut", badAssert, baseEnv)
    assert(assertErr.isLeft, "False inline assert must be rejected")
    assertEquals(assertErr.left.toOption.get.code, "E067")

    // 4. Refinement check failure rejected with E068
    val badRefine =
      """
        |import Prelude.*
        |import BigUInt.*
        |import WellFounded.*
        |def badPos: { x: BigUInt | Lt(0, x) } = { refine(0) }
      """.stripMargin
    val refineErr = Elaborator.checkSource("badRefine.taut", badRefine, baseEnv)
    assert(refineErr.isLeft, "Unsatisfied refinement predicate must be rejected")
    assertEquals(refineErr.left.toOption.get.code, "E068")
  }

  test("machine integers: overflow, division-by-zero, and unsafe narrowing rejected at compile time (E066)") {
    // 1. Int32 overflow rejected at compile time
    val overflowSrc =
      """
        |import Prelude.*
        |import MachineInt.*
        |def badOverflow: Int32 = { i32Add(i32Max, i32One) }
      """.stripMargin
    val overflowErr = Elaborator.checkSource("badOverflow.taut", overflowSrc, baseEnv)
    assert(overflowErr.isLeft, "Int32Max + 1 must be rejected at compile time")
    assertEquals(overflowErr.left.toOption.get.code, "E066")

    // 2. Out-of-range Int32 literal rejected at compile time
    val outOfRangeSrc =
      """
        |import Prelude.*
        |import MachineInt.*
        |def tooBig: Int32 = { i32(3_000_000_000z) }
      """.stripMargin
    val rangeErr = Elaborator.checkSource("tooBig.taut", outOfRangeSrc, baseEnv)
    assert(rangeErr.isLeft, "i32(3_000_000_000z) must be rejected at compile time")
    assertEquals(rangeErr.left.toOption.get.code, "E066")

    // 3. Division by zero rejected at compile time
    val divZeroSrc =
      """
        |import Prelude.*
        |import MachineInt.*
        |def badDiv(a: Int32): Int32 = { i32Div(a, i32Zero) }
      """.stripMargin
    val divErr = Elaborator.checkSource("badDiv.taut", divZeroSrc, baseEnv)
    assert(divErr.isLeft, "Division by zero must be rejected at compile time")
    assertEquals(divErr.left.toOption.get.code, "E066")

    // 4. Unchecked Int64 -> Int32 narrowing rejected at compile time
    val narrowSrc =
      """
        |import Prelude.*
        |import MachineInt.*
        |def badNarrow(x: Int64): Int32 = { i64ToI32(x) }
      """.stripMargin
    val narrowErr = Elaborator.checkSource("badNarrow.taut", narrowSrc, baseEnv)
    assert(narrowErr.isLeft, "Unchecked Int64 -> Int32 narrowing must be rejected at compile time")
    assertEquals(narrowErr.left.toOption.get.code, "E066")

    // 5. UInt32 underflow rejected at compile time
    val u32UnderflowSrc =
      """
        |import Prelude.*
        |import MachineInt.*
        |def badSub: UInt32 = { u32Sub(u32(5z), u32(10z)) }
      """.stripMargin
    val underflowErr = Elaborator.checkSource("badSub.taut", u32UnderflowSrc, baseEnv)
    assert(underflowErr.isLeft, "UInt32 5 - 10 underflow must be rejected at compile time")
    assertEquals(underflowErr.left.toOption.get.code, "E066")
  }

  test("String and BigInt literal pattern matching + else-if chaining work and enforce exhaustiveness (E071)") {
    val okSrc =
      """import Prelude.*
        |
        |def route(path: String): BigInt = {
        |  path match {
        |    case "/"      => 200z
        |    case "/login" => 201z
        |    case _        => 404z
        |  }
        |}
        |
        |def signLabel(n: BigInt): String = {
        |  n match {
        |    case -1z => "minus-one"
        |    case 0z  => "zero"
        |    case 1z  => "one"
        |    case _   => "other"
        |  }
        |}
        |
        |def grade(score: BigInt): String = {
        |  if (90z <= score) { "A" }
        |  else if (80z <= score) { "B" }
        |  else { "C" }
        |}
        |
        |property routeSpec: route("/login") === 201z = by { refl }
        |property signSpec: signLabel(-1z) === "minus-one" = by { refl }
        |property gradeSpec: grade(85z) === "B" = by { refl }
        |""".stripMargin
    val okRes = Elaborator.checkSource("CleanMatch.taut", okSrc, baseEnv)
    assert(okRes.isRight, s"Expected valid String/BigInt match & else-if, got: $okRes")
    assertEquals(okRes.toOption.get.kernelEnv.allAxiomsUsed, Set.empty[String])

    // Non-exhaustive String match (missing `case _`) must be rejected with E071
    val nonExhaustive =
      """import Prelude.*
        |def badRoute(p: String): BigInt = {
        |  p match {
        |    case "/" => 200z
        |  }
        |}
        |""".stripMargin
    val err = Elaborator.checkSource("BadStrMatch.taut", nonExhaustive, baseEnv)
    assert(err.isLeft, "Non-exhaustive String match must be rejected")
    assertEquals(err.left.toOption.get.code, "E071")
  }

  private def checkFails(source: String): tautic.util.Diagnostic =
    Elaborator.checkSource("test.taut", source, baseEnv) match {
      case Left(diag) => diag
      case Right(_)   => fail("Expected an error")
    }

  test("a failed unification leaves no partial solution behind") {
    checkOk("""
        |import Prelude.*
        |import BigUInt.*
        |
        |property later(P: BigUInt => Prop, R: BigUInt => Prop, h: forall (a: BigUInt) => P(a) => P(0) => R(a), p1: P(1)): P(0) => R(1) = by {
        |  apply(h)
        |  exact(p1)
        |}
      """.stripMargin)
  }

  test("induction shows its hypotheses but not the recursive function behind them") {
    val failed = checkFails("""
        |import Prelude.*
        |import BigUInt.*
        |
        |property impossible(n: BigUInt): False = by {
        |  induction(n)
        |  auto
        |  auto
        |}
      """.stripMargin)
    assertEquals(failed.code, "T050")
    val named = checkFails("""
        |import Prelude.*
        |import BigUInt.*
        |
        |property impossible(n: BigUInt): False = by {
        |  induction(n)
        |  exact(_ih_n(BigUInt.Zero))
        |  exact(ih)
        |}
      """.stripMargin)
    assert(!named.code.startsWith("K"), named.code)
  }

  test("omega proves facts about products of BigInt, also without BigUInt") {
    val env = checkOk("""
        |import Prelude.*
        |
        |property commute(x: BigInt, y: BigInt): x * y === y * x = by { arith }
        |property twoSquares(a: BigInt, b: BigInt, c: BigInt, d: BigInt):
        |  (a * a + b * b) * (c * c + d * d) === (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) = by { omega }
        |property positive(x: BigInt, y: BigInt, h: 0 < x, k: 0 < y): 0 < x * y = by { omega }
        |property square(x: BigInt): 0 <= x * x = by {
        |  cases(0 <= x, h) { case True => omega  case False => omega }
        |}
        |property means(x: BigInt, y: BigInt): 2 * x * y <= x * x + y * y = by {
        |  have(h: 0 <= (x - y) * (x - y)) { exact(square(x - y)) }
        |  omega
        |}
      """.stripMargin)
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
    val sign = "import Prelude.*\nproperty wrong(x: BigInt, y: BigInt, h: x < 0, k: 0 < y): 0 < x * y = by { omega }"
    assertEquals(checkFails(sign).code, "T071")
    assertEquals(checkFails("import Prelude.*\nproperty wrong(x: BigInt): x * x === x = by { arith }").code, "T062")
  }

  test("omega proves facts about BigUInt with subtraction, inequalities and products") {
    val header = "import Prelude.*\nimport BigUInt.*\n"
    val env = checkOk(header + """
        |property takeBack(k: BigUInt, m: BigUInt, h: Le(k, m)): m === k + (m - k) = by { omega }
        |property twice(a: BigUInt, b: BigUInt, c: BigUInt): (a - b) - c === a - (b + c) = by { omega }
        |property strict(a: BigUInt, b: BigUInt, h: ~(a === b), k: Le(a, b)): Le(BigUInt.Succ(a), b) = by { omega }
        |property tested(k: BigUInt, m: BigUInt, h: Le(k, BigUInt.Succ(m)), l: beq(k, BigUInt.Succ(m)) === false): Le(k, m) = by { omega }
        |property differs(a: BigUInt, b: BigUInt, h: Le(BigUInt.Succ(a), b)): beq(a, b) === false = by { omega }
        |property multiple(d: BigUInt, m: BigUInt, k: BigUInt, b: BigUInt, whole: d * k + b === d * m): b === d * (m - k) = by { omega }
        |property both(a: BigUInt, b: BigUInt, h: a === 3 and b === 4): ~(a === b) = by { omega }
      """.stripMargin)
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
    for (wrong <- List("Le(a - b, 3)", "a - b + b === a", "beq(a, b) === false", "Le(a * b, a + b)"))
      assertEquals(checkFails(s"${header}property wrong(a: BigUInt, b: BigUInt): $wrong = by { omega }").code, "T071", wrong)
  }

  test("an opaque function shows its ensures and nothing else") {
    val source = """import Prelude.*
        |@opaque
        |def twice(x: BigInt): BigInt ensures (r => r === x + x) = { x + x }
        |property known(x: BigInt): twice(x) === 2 * x = by { rewrite(twice_ensures(x)); omega }
      """.stripMargin
    checkOk(source)
    assertEquals(checkFails(source + "\nproperty hidden(x: BigInt): twice(x) === x + x = by { refl }").code, "T010")
    assertEquals(checkFails("import Prelude.*\n@opaque\ndef wrong(x: BigInt): BigInt ensures (r => r === x + 1) = { x + x }").code, "E090")
  }

  test("a field wins over a function of the same name") {
    checkOk("""import Prelude.*
        |import BigUInt.*
        |trait Sums[V] { def add(v: V, w: V): V }
        |given bigs: Sums[BigInt] { def add(v, w) = v + w }
        |property field[V](s: Sums[V], v: V, h: forall (w: V) => s.add(w, w) === w): s.add(v, v) === v = by { exact(h(v)) }
        |property function(n: BigUInt): n.add(0) === n = by { arith }
      """.stripMargin)
  }

  test("#eval takes using arguments") {
    val header = "import Prelude.*\nimport Ring.*\n"
    val env = checkOk(header + "def square[A](using r: CommRing[A])(x: A): A = { x.times(x) }\n#eval square(using integers)(3z)")
    assertEquals(env.directives.map(_.output), List("9z"))
    assertEquals(checkFails(header + "def square[A](using r: CommRing[A])(x: A): A = { x.times(x) }\n#eval square(true)").code, "E122")
  }
}
