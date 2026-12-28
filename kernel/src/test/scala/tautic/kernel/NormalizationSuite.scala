package tautic.kernel

import tautic.kernel.Recorded.{NbE, TypeChecker}
import munit.FunSuite

private[kernel] object NatRegression {
  import Term.*
  val nat = Ind("N")
  val zero = Ctor("N", "Z")
  val decl = IndEntry("N", Nil, Nil, Sort.Type(0), List(
    CtorEntry("Z", Nil, Nil), CtorEntry("S", List(Binder("p", nat)), Nil)))
  val ty = Pi("n", nat, nat)
  def body(j: Int): Term =
    Lam("n", nat, Match("N", Nil, Lam("n", nat, nat), Var(0), List(
      MatchBranch("Z", Nil, zero), MatchBranch("S", List("p"), App(Var(j+2), Var(0))))))
  val countdown = Fix("down", 0, ty, body(0))
  val defs = List(MutualFixDef("first", 0, ty, body(0)), MutualFixDef("second", 0, ty, body(1)))
  val functions = List("countdown" -> countdown,
    "alternate false" -> MutualFix(defs, 0), "alternate true" -> MutualFix(defs, 1))

  val twice = Lam("f", ty, Lam("n", nat, App(Var(1), App(Var(1), Var(0)))))
  val client = App(App(twice, MutualFix(defs, 1)), App(Ctor("N", "S"), App(countdown, zero)))
  val predicate = Pi("n", nat, USort(Sort.Prop))
  val goalAt = App(Var(0), client)
  val theoremTerm = Lam("P", predicate, Lam("h", goalAt, Var(0)))
  val theoremType = Pi("P", predicate, Pi("h", goalAt, Term.shift(goalAt, 1)))

  def atIndex(x: Term) = Pi("P", predicate, Pi("h", App(Var(0), x), App(Var(1), x)))
  val atZero = Lam("P", predicate, Lam("h", App(Var(0), zero), Var(0)))

  def emit(out: StringBuilder): Unit = {
    val env = TypeChecker.checkInductive(KernelEnv.empty, decl).toOption.get
    val result = NbE.normalize(env, LocalCtx.empty, client)
    out.append("\nnamespace Tautic.Kernel.Regression\n")
    out.append("open Tautic.Dependent.Link.Source.Dynamic.Tests\n")
    out.append(s"example : ${LeanRaw.encode(result)} = NatExample.zero := by rfl\n")
    out.append(s"example : ${LeanRaw.encode(atIndex(zero))} = atIndex NatExample.zero := by rfl\n")
    out.append(s"example : ${LeanRaw.encode(atZero)} = identityAt NatExample.zero := by rfl\n")
    for ((name, term) <- functions) {
      out.append(s"example : ${LeanRaw.encode(term)} = NatExample.$name := by rfl\n")
    }
    out.append("open Tautic.Dependent.Link.Naturals\n")
    for ((name, term) <- List("client" -> client, "theoremTerm" -> theoremTerm, "theoremType" -> theoremType)) {
      out.append(s"example : ${LeanRaw.encode(term)} = subst values (Embed.raw $name) := by rfl\n")
    }
    out.append("end Tautic.Kernel.Regression\n")
  }
}

private[kernel] object GuardRegression {
  import Term.*
  import NatRegression.{body, nat, ty}

  val ord = Ind("Ord")
  val domain = Pi("i", ZType, ord)
  val decl = IndEntry("Ord", Nil, Nil, Sort.Type(0), List(
    CtorEntry("Leaf", Nil, Nil), CtorEntry("Lim", List(Binder("f", domain)), Nil)))
  val signature = Pi("i", ZType, Pi("o", ord, ord))
  val descend = Fix("descend", 1, signature, Lam("i", ZType, Lam("o", ord,
    Match("Ord", Nil, Lam("o", ord, ord), Var(0), List(
      MatchBranch("Leaf", Nil, Ctor("Ord", "Leaf")),
      MatchBranch("Lim", List("f"), Let("g", domain, Var(0),
        App(App(Var(4), Var(3)), App(Var(0), Var(3))))))))))
  val loop = Fix("loop", 0, ty, Lam("n", nat, App(Var(1), Var(0))))
  val badGroup = MutualFix(List(MutualFixDef("first", 0, ty, body(0)),
    MutualFixDef("second", 0, ty, Lam("n", nat, App(Var(2), Var(0))))), 0)

  def emit(out: StringBuilder): Unit = {
    out.append("\nnamespace Tautic.Kernel.Regression\n")
    for ((name, family) <- List("number" -> NatRegression.decl, "ordinal" -> decl)) {
      out.append(s"example : ${LeanRaw.family(family)} = Dependent.Link.Source.Dynamic.Tests.$name := by rfl\n")
    }
    for ((name, term) <- List("signature" -> signature, "descend" -> descend,
        "loop" -> loop, "badGroup" -> badGroup)) {
      out.append(s"example : ${LeanRaw.encode(term)} = Sized.Tests.$name := by rfl\n")
    }
    out.append("end Tautic.Kernel.Regression\n")
  }
}

private[kernel] object ProgramRegression {
  import Term.*
  import NatRegression.{countdown, defs, nat, predicate, ty, zero}
  val aliasType = USort(Sort.Type(0))
  val idType = Pi("x", Const("Number"), Const("Number"))
  val idBody = Lam("x", nat, Var(0))
  private val premise = App(Var(1), App(Const("id"), Var(0)))
  val conversionGoal = Pi("P", predicate, Pi("x", nat, Pi("h", premise, App(Var(2), Var(1)))))
  val conversionProof = Lam("P", predicate, Lam("x", Const("Number"), Lam("h", premise, Var(0))))

  val first = Let("A", USort(Sort.Type(0)), nat,
    Lam("x", Var(0), App(MutualFix(defs, 1), App(Ctor("N", "S"), Var(0)))))
  val second = App(Const("run"), App(countdown, zero))
  val goal = Pi("P", predicate,
    Pi("h", App(Var(0), Const("result")), App(Var(1), Const("result"))))
  val proof = Lam("P", predicate, Lam("h", App(Var(0), Const("result")), Var(0)))

  def emit(out: StringBuilder): Unit = {
    out.append("\nnamespace Tautic.Kernel.Regression\n")
    for ((name, term) <- List("aliasTy.ty" -> aliasType, "aliasTy.value.body" -> nat,
        "ident.ty" -> idType, "ident.value.body" -> idBody, "goal" -> conversionGoal, "proof" -> conversionProof)) {
      out.append(s"example : ${LeanRaw.encode(term)} = Dependent.Link.Source.Conversion.$name := by rfl\n")
    }
    for ((name, term) <- List("first.ty" -> ty, "first.value.body" -> first,
        "second.ty" -> nat, "second.value.body" -> second, "goal" -> goal, "proof" -> proof)) {
      out.append(s"example : ${LeanRaw.encode(term)} = Dependent.Link.Source.Example.$name := by rfl\n")
    }
    out.append("end Tautic.Kernel.Regression\n")
  }
}

private[kernel] object VectorRegression {
  import Term.*
  import NatRegression.{nat, zero}
  def vec(x: Term): Term = App(Ind("V"), x)
  def succ(x: Term): Term = App(Ctor("N", "S"), x)
  val empty = Ctor("V", "Nil")
  def cons(k: Term, a: Term, t: Term): Term = apps(Ctor("V", "Cons"), List(k, a, t))

  val decl = IndEntry("V", Nil, List(Binder("n", nat)), Sort.Type(0), List(
    CtorEntry("Nil", Nil, List(zero)),
    CtorEntry("Cons", List(Binder("k", nat), Binder("a", ZType), Binder("t", vec(Var(1)))),
      List(succ(Var(2))))))

  val motive = Lam("n", nat, vec(Var(0)))
  val step = Lam("k", nat, Lam("tail", vec(Var(0)), cons(Var(1), ZLit(0), Var(0))))
  val build = Fix("build", 0, Pi("n", nat, App(motive, Var(0))),
    Lam("n", nat, Match("N", Nil, motive, Var(0), List(
      MatchBranch("Z", Nil, empty),
      MatchBranch("S", List("k"), App(App(step, Var(0)), App(Var(2), Var(0))))))))
  val sizeTy = Pi("n", nat, Pi("v", vec(Var(0)), nat))
  private def sizeBody(slot: Int) =
    Lam("n", nat, Lam("v", vec(Var(0)), Match("V", Nil,
      Lam("i", nat, Lam("s", vec(Var(0)), nat)), Var(0), List(
        MatchBranch("Nil", Nil, zero),
        MatchBranch("Cons", List("k", "a", "tail"), succ(App(App(Var(slot), Var(2)), Var(0))))))))
  val size = Fix("size", 1, sizeTy, sizeBody(5))
  val loopBody = Lam("n", nat, Lam("v", vec(Var(0)), App(App(Var(2), Var(1)), Var(0))))
  val loop = Fix("loop", 1, sizeTy, loopBody)
  def twins(body: Term): Term = MutualFix(List(
    MutualFixDef("left", 1, sizeTy, sizeBody(5)), MutualFixDef("right", 1, sizeTy, body)), 0)
  val alternating = twins(sizeBody(6))
  val badSibling = twins(loopBody)
  val prepend = Lam("n", nat, Lam("a", ZType, Lam("t", vec(Var(1)), cons(Var(2), Var(1), Var(0)))))
  def roundTrip(n: Term): Term = App(App(size, n), App(build, n))
  val predicate = Pi("n", nat, Pi("v", vec(Var(0)), USort(Sort.Prop)))
  val premise = App(App(Var(1), Var(0)), App(build, Var(0)))
  val proof = Lam("P", predicate, Lam("n", nat, Lam("h", premise, Var(0))))
  val goal = Pi("P", predicate, Pi("n", nat, Pi("h", premise, Term.shift(premise, 1))))
  val wrong = Pi("n", nat, vec(succ(Var(0))))

  def emit(out: StringBuilder): Unit = {
    out.append("\nnamespace Tautic.Kernel.Regression\n")
    val env = List(NatRegression.decl, decl).foldLeft(KernelEnv.empty) { (e, d) =>
      TypeChecker.checkInductive(e, d).toOption.get
    }
    val v = env.inductives("V")
    out.append("open Tautic.Dependent.Link.Inductive\n")
    for ((name, family) <- List("numbers" -> env.inductives("N"), "vectors" -> v)) {
      out.append(s"example : ${LeanRaw.family(family)} = Dependent.Link.Inductive.Tests.$name := by rfl\n")
    }
    for ((name, term) <- List("prepend" -> prepend, "loop" -> loop,
        "twins Dependent.Link.Inductive.Tests.back" -> alternating,
        "twins Dependent.Link.Inductive.Tests.loopBody" -> badSibling)) {
      out.append(s"example : ${LeanRaw.encode(term)} = Dependent.Link.Inductive.Tests.$name := by rfl\n")
    }
    out.append(s"""example : Vector.registry.inductives "V" = some ${LeanRaw.family(v)} := by rfl\n""")
    for ((name, term) <- List("goal" -> goal, "proof" -> proof, "wrong" -> wrong,
        "consTy" -> v.ctorType(v.ctor("Cons").get))) {
      out.append(s"example : ${LeanRaw.encode(term)} = Vector.$name := by rfl\n")
    }
    for ((name, term) <- List("build" -> build, "size" -> size,
        "roundTrip (Term.var 0)" -> roundTrip(Var(0)))) {
      out.append(s"example : ${LeanRaw.encode(term)} = Vectors.$name := by rfl\n")
    }
    out.append("end Tautic.Kernel.Regression\n")
  }
}

private[kernel] object GenericRegression {
  import Term.*
  import NatRegression.{nat, zero}
  import VectorRegression.succ

  val u = USort(Sort.Type(0))
  def listOf(a: Term): Term = App(Ind("L"), a)
  def emptyAt(a: Term): Term = App(Ctor("L", "Empty"), a)
  def push(a: Term, x: Term, xs: Term): Term = apps(Ctor("L", "Push"), List(a, x, xs))
  val decl = IndEntry("L", List(Binder("A", u)), Nil, Sort.Type(0), List(
    CtorEntry("Empty", Nil, Nil),
    CtorEntry("Push", List(Binder("x", Var(0)), Binder("xs", listOf(Var(1)))), Nil)))
  val lengthTy = Pi("A", u, Pi("xs", listOf(Var(0)), nat))
  val lengthMot = Lam("xs", listOf(Var(1)), nat)
  val length = Fix("length", 1, lengthTy, Lam("A", u, Lam("xs", listOf(Var(0)),
    Match("L", List(Var(1)), lengthMot, Var(0), List(MatchBranch("Empty", Nil, zero),
      MatchBranch("Push", List("x", "t"), succ(apps(Var(4), List(Var(3), Var(0))))))))))
  val concatTy = Pi("A", u, Pi("ys", listOf(Var(0)), Pi("xs", listOf(Var(1)), listOf(Var(2)))))
  val concatMot = Lam("xs", listOf(Var(2)), listOf(Var(3)))
  val concatStep = push(Var(4), Var(1), apps(Var(5), List(Var(4), Var(3), Var(0))))
  val concat = Fix("concat", 2, concatTy, Lam("A", u, Lam("ys", listOf(Var(0)), Lam("xs", listOf(Var(1)),
    Match("L", List(Var(2)), concatMot, Var(0),
      List(MatchBranch("Empty", Nil, Var(1)), MatchBranch("Push", List("x","t"), concatStep)))))))
  val singleN = push(nat, zero, emptyAt(nat))
  val countN = apps(length, List(nat, apps(concat, List(nat, singleN, singleN))))
  val badBuild = Fix("bad", 0, Pi("n", nat, App(VectorRegression.motive, Var(0))),
    Lam("n", nat, Match("N", Nil, VectorRegression.motive, Var(0), List(
      MatchBranch("Z", Nil, VectorRegression.empty), MatchBranch("S", List("k"), VectorRegression.empty)))))

  def emit(out: StringBuilder): Unit = {
    val e = List(NatRegression.decl, decl).foldLeft(KernelEnv.empty) { (env, d) =>
      TypeChecker.checkInductive(env, d).toOption.get
    }
    val l = e.inductives("L")
    out.append("\nnamespace Tautic.Kernel.Regression\n")
    val tests = "Dependent.Link.Inductive.Tests"
    out.append(s"example : ${LeanRaw.family(l)} = $tests.lists := by rfl\n")
    for ((name, t) <- List("length" -> length, "concat" -> concat, "badBuild" -> badBuild, "countN" -> countN)) {
      out.append(s"example : ${LeanRaw.encode(t)} = $tests.$name := by rfl\n")
    }
    val result = LeanRaw.encode(NbE.normalize(e, LocalCtx.empty, countN))
    out.append(s"example : Steps $tests.listRules $tests.countN $result := $tests.count_reduces\n")
    for (c <- l.constructors) {
      val branch = l.branchBodyType(c, List(Var(2)), concatMot)
      val check = s"""Dependent.Link.Inductive.Branches.branchBodyType $tests.lists $tests.lists.constructors[${l.constructors.indexOf(c)}] [Term.var 2] $tests.concatMot"""
      out.append(s"example : ${LeanRaw.encode(branch)} = $check := by rfl\n")
    }
    out.append("end Tautic.Kernel.Regression\n")
  }
}

private[kernel] object ScalarRegression {
  import Term.*
  val bool = Ind("Bool")
  val intInc = (x: Term) => ZOp(ZPrimOp.Add, List(x, ZLit(1)))
  def predicateAt(x: Term): Term =
    ZOp(ZPrimOp.Le, List(intInc(StrOp(StrPrimOp.ToZ, List(x))), ZLit(5)))
  val predicate = Pi("b", bool, USort(Sort.Prop))
  val premise = App(Var(1), predicateAt(Var(0)))
  val goal = Pi("P", predicate, Pi("s", StrType,
    Pi("h", premise, App(Var(2), predicateAt(Var(1))))))
  val proof = Lam("P", predicate, Lam("s", StrType, Lam("h", premise, Var(0))))
  val increment = Lam("x", ZType, intInc(Var(0)))
  val five = App(Const("inc"), ZLit(4))

  def emit(out: StringBuilder): Unit = {
    out.append("\nnamespace Tautic.Kernel.Regression\n")
    for ((name, term) <- List("goal" -> goal, "proof" -> proof, "f.value.body" -> increment, "five" -> five)) {
      out.append(s"example : ${LeanRaw.encode(term)} = Dependent.Link.Source.Dynamic.ScalarTests.$name := by rfl\n")
    }
    out.append("end Tautic.Kernel.Regression\n")
  }
}

private[kernel] object ArithmeticRegression {
  import Term.*
  val absurd = Ind("False")
  private def eqBool(x: Term): Term =
    apps(Ind("Eq"), List(Ind("Bool"), x, Ctor("Bool", "True")))
  def upper(x: Term): Term = eqBool(ZOp(ZPrimOp.Le, List(x, ZLit(0))))
  def lower(x: Term): Term = eqBool(ZOp(ZPrimOp.Lt, List(ZLit(0), x)))
  val translated = eqBool(ZOp(ZPrimOp.Le, List(ZOp(ZPrimOp.Add, List(Var(2), ZLit(1))), ZLit(1))))
  val inner = ZFarkas(translated, List(ZFarkasTerm(Var(1), 1)))
  val derive = ZFarkas(absurd, List(ZFarkasTerm(inner, 1), ZFarkasTerm(Var(0), 1)))
  val missing = ZFarkas(absurd, List(ZFarkasTerm(inner, 1)))
  def bind(body: Term): Term = Lam("x", ZType, Lam("u", upper(Var(0)), Lam("l", lower(Var(1)), body)))
  val theoremType = Pi("x", ZType, Pi("u", upper(Var(0)), Pi("l", lower(Var(1)), absurd)))
  val declarations = List(
    IndEntry("False", Nil, Nil, Sort.Prop, Nil),
    IndEntry("Bool", Nil, Nil, Sort.Type(0), List(CtorEntry("True", Nil, Nil), CtorEntry("False", Nil, Nil))),
    IndEntry("Eq", List(Binder("A", USort(Sort.Type(0))), Binder("x", Var(0))),
      List(Binder("y", Var(1))), Sort.Prop, List(CtorEntry("Refl", Nil, List(Var(0))))))

  def emit(out: StringBuilder): Unit = {
    out.append("\nnamespace Tautic.Kernel.Regression\n")
    for ((name, term) <- List("theoremType" -> theoremType, "theoremTerm" -> bind(derive),
        "derive" -> derive, "missing" -> missing)) {
      out.append(s"example : ${LeanRaw.encode(term)} = Linear.Test.$name := by rfl\n")
    }
    out.append("end Tautic.Kernel.Regression\n")
  }
}

private[kernel] object EmptyRegression {
  import Term.*
  val bot = Ind("False")
  val prop = USort(Sort.Prop)
  val goal = Pi("P", prop, Pi("bad", bot, Var(1)))
  val exFalso = Lam("P", prop, Lam("bad", bot,
    Match("False", Nil, Lam("_", bot, Var(2)), Var(0), Nil)))
  val alias = Let("proof", goal, Const("absurdElim"), Var(0))

  def emit(out: StringBuilder): Unit = {
    out.append("\nnamespace Tautic.Kernel.Regression\n")
    for ((name, term) <- List("goal" -> goal, "exFalso" -> exFalso, "alias" -> alias)) {
      out.append(s"example : ${LeanRaw.encode(term)} = RawCheck.Tests.$name := by rfl\n")
    }
    out.append("end Tautic.Kernel.Regression\n")
  }
}

class NormalizationSuite extends FunSuite {
  import Term.*
  import NatRegression.*

  test("the three recursive functions in the Lean theorem typecheck and compute on N") {
    val env = TypeChecker.checkInductive(KernelEnv.empty, decl).fold(e => fail(e.toString), identity)
    for ((name, f) <- functions) {
      assertEquals(TypeChecker.infer(env, LocalCtx.empty, f), Right(ty), name)
      val ns = Iterator.iterate[Term](zero)(x => App(Ctor("N", "S"), x))
      for (n <- ns.take(12)) {
        assertEquals(NbE.normalize(env, LocalCtx.empty, App(f, n)), zero, name)
      }
    }
  }

  test("the size checker and Scala guard track higher-order children and check all members") {
    val env = TypeChecker.checkInductive(KernelEnv.empty, decl).fold(e => fail(e.toString), identity)
    val ordEnv = TypeChecker.checkInductive(env, GuardRegression.decl).fold(e => fail(e.toString), identity)
    assertEquals(TypeChecker.infer(ordEnv, LocalCtx.empty, GuardRegression.descend),
      Right(GuardRegression.signature))
    val leaf = Ctor("Ord", "Leaf")
    val limit = (0 until 5).foldLeft[Term](leaf) { (child, _) =>
      App(Ctor("Ord", "Lim"), Lam("i", ZType, child))
    }
    assertEquals(NbE.normalize(ordEnv, LocalCtx.empty,
      App(App(GuardRegression.descend, ZLit(7)), limit)), leaf)
    for (f <- List(GuardRegression.loop, GuardRegression.badGroup)) {
      assertEquals(TypeChecker.infer(env, LocalCtx.empty, f).left.map(_.code), Left("K020"))
    }
  }

  test("data and mutual recursion remain usable in higher-order terms and dependent types") {
    val env = TypeChecker.checkInductive(KernelEnv.empty, decl).fold(e => fail(e.toString), identity)
    assertEquals(TypeChecker.check(env, LocalCtx.empty, client, nat), Right(()))
    assertEquals(NbE.normalize(env, LocalCtx.empty, client), zero)
    assertEquals(TypeChecker.check(env, LocalCtx.empty, theoremTerm, theoremType), Right(()))
    assertEquals(TypeChecker.check(env, LocalCtx.empty, theoremTerm, atIndex(zero)), Right(()))
    assertEquals(TypeChecker.check(env, LocalCtx.empty, atZero, theoremType), Right(()))
    assert(TypeChecker.check(env, LocalCtx.empty, theoremTerm, atIndex(App(Ctor("N", "S"), zero))).isLeft)
  }

  test("dependent local type aliases and ordered declarations match the raw program checker") {
    import ProgramRegression.{first, second, proof, goal}
    val env = TypeChecker.checkInductive(KernelEnv.empty, decl).fold(e => fail(e.toString), identity)
    assert(TypeChecker.checkDef(env, "result", nat, second, transparent = false).isLeft)
    val run = TypeChecker.checkDef(env, "run", ty, first, groundOnly = true).fold(e => fail(e.toString), identity)
    val result = TypeChecker.checkDef(run, "result", nat, second, transparent = false)
      .fold(e => fail(e.toString), identity)
    assertEquals(TypeChecker.check(result, LocalCtx.empty, proof, goal), Right(()))
    assert(TypeChecker.check(result, LocalCtx.empty, proof, nat).isLeft)
    assertEquals(NbE.normalize(run, LocalCtx.empty, second), zero)
    assertEquals(NbE.normalize(result, LocalCtx.empty, Const("result")), Const("result"))
  }

  test("transparent unfolding and beta conversion inside a dependent predicate") {
    import ProgramRegression.{aliasType, idType, idBody, conversionProof, conversionGoal}
    val base = TypeChecker.checkInductive(KernelEnv.empty, decl).fold(e => fail(e.toString), identity)
    val alias = TypeChecker.checkDef(base, "Number", aliasType, nat).fold(e => fail(e.toString), identity)
    val env = TypeChecker.checkDef(alias, "id", idType, idBody).fold(e => fail(e.toString), identity)
    assertEquals(TypeChecker.check(env, LocalCtx.empty, conversionProof, conversionGoal), Right(()))
    val opaque = TypeChecker.checkDef(alias, "id", idType, idBody, transparent = false)
      .fold(e => fail(e.toString), identity)
    assert(TypeChecker.check(opaque, LocalCtx.empty, conversionProof, conversionGoal).isLeft)
  }

  test("type parameters in recursive fields and result indices in branches agree with Lean") {
    import GenericRegression.{length, concat, countN, lengthTy, concatTy, badBuild, push, singleN, emptyAt}
    val env = List(decl, GenericRegression.decl, VectorRegression.decl).foldLeft(KernelEnv.empty) { (e,d) =>
      TypeChecker.checkInductive(e, d).fold(err => fail(err.toString), identity)
    }
    assertEquals(TypeChecker.check(env, LocalCtx.empty, length, lengthTy), Right(()))
    assertEquals(TypeChecker.check(env, LocalCtx.empty, concat, concatTy), Right(()))
    assertEquals(TypeChecker.check(env, LocalCtx.empty, countN, nat), Right(()))
    assertEquals(NbE.normalize(env, LocalCtx.empty, countN), VectorRegression.succ(VectorRegression.succ(zero)))
    assert(TypeChecker.infer(env, LocalCtx.empty, push(nat, singleN, emptyAt(nat))).isLeft)
    assert(TypeChecker.infer(env, LocalCtx.empty, badBuild).isLeft)
  }

  test("indexed recursion checks the nonselected mutual body and its second guard") {
    import VectorRegression.{sizeTy, alternating, badSibling, loop, prepend, vec}
    val env = List(decl, VectorRegression.decl).foldLeft(KernelEnv.empty) { (e,d) =>
      TypeChecker.checkInductive(e, d).fold(err => fail(err.toString), identity)
    }
    val v = env.inductives("V")
    assertEquals(TypeChecker.check(env, LocalCtx.empty, prepend, v.ctorType(v.ctor("Cons").get)), Right(()))
    assert(TypeChecker.check(env, LocalCtx.empty, VectorRegression.empty, vec(VectorRegression.succ(zero))).isLeft)
    assertEquals(TypeChecker.check(env, LocalCtx.empty, alternating, sizeTy), Right(()))
    for (f <- List(loop, badSibling)) {
      assertEquals(TypeChecker.infer(env, LocalCtx.empty, f).left.map(_.code), Left("K020"))
    }
    val n = VectorRegression.succ(VectorRegression.succ(zero))
    assertEquals(NbE.normalize(env, LocalCtx.empty, App(App(alternating, n), App(VectorRegression.build, n))), n)
  }

  test("indexed construction and recursion on the second argument preserve the exact length") {
    import VectorRegression.{build, size, sizeTy, vec, succ, roundTrip}
    val base = TypeChecker.checkInductive(KernelEnv.empty, decl).fold(e => fail(e.toString), identity)
    val env = TypeChecker.checkInductive(base, VectorRegression.decl).fold(e => fail(e.toString), identity)
    assertEquals(TypeChecker.check(env, LocalCtx.empty, build, Pi("n", nat, vec(Var(0)))), Right(()))
    assertEquals(TypeChecker.check(env, LocalCtx.empty, size, sizeTy), Right(()))
    assertEquals(TypeChecker.check(env, LocalCtx.empty, VectorRegression.proof, VectorRegression.goal), Right(()))
    assert(TypeChecker.check(env, LocalCtx.empty, build, VectorRegression.wrong).isLeft)
    val ctx = LocalCtx.empty.push("n", nat)
    assertEquals(TypeChecker.check(env, ctx, roundTrip(Var(0)), nat), Right(()))
    for (n <- Iterator.iterate[Term](zero)(succ).take(12)) {
      assertEquals(TypeChecker.check(env, LocalCtx.empty, App(build, n), vec(n)), Right(()))
      assert(TypeChecker.check(env, LocalCtx.empty, App(build, n), vec(succ(n))).isLeft)
      assertEquals(NbE.normalize(env, LocalCtx.empty, roundTrip(n)), n)
    }
  }

  test("string reflexivity is stable under substitution of a neutral expression") {
    val env = TypeChecker.checkInductive(KernelEnv.empty, ArithmeticRegression.declarations(1))
      .fold(e => fail(e.toString), identity)
    val ctx = LocalCtx.empty.push("x", StrType).push("y", StrType)
    val truth = Ctor("Bool", "True")
    def trim(s: Term) = StrOp(StrPrimOp.Trim, List(s))
    def same(x: Term, y: Term) = StrOp(StrPrimOp.Eq, List(x, y))
    val reflexive = Lam("s", StrType, same(Var(0), Var(0)))
    val open = App(reflexive, trim(Var(0)))
    val different = same(trim(Var(0)), trim(Var(1)))
    assertEquals(TypeChecker.check(env, ctx, open, Ind("Bool")), Right(()))
    assertEquals(NbE.normalize(env, ctx, reflexive), Lam("s", StrType, truth))
    assertEquals(NbE.normalize(env, ctx, open), truth)
    assertEquals(NbE.normalize(env, ctx, same(trim(Var(0)), trim(Var(0)))), truth)
    assertEquals(NbE.normalize(env, ctx, different), different)
  }

  test("open integer and string operations in dependent indices match the Lean checker") {
    import ScalarRegression.{goal, proof, increment, five, intInc}
    val env = TypeChecker.checkInductive(KernelEnv.empty, ArithmeticRegression.declarations(1))
      .fold(e => fail(e.toString), identity)
    assertEquals(TypeChecker.check(env, LocalCtx.empty, proof, goal), Right(()))
    val checked = TypeChecker.checkDef(env, "inc", Pi("x", ZType, ZType), increment)
      .fold(e => fail(e.toString), identity)
    assertEquals(NbE.normalize(checked, LocalCtx.empty, five), ZLit(5))
    assert(TypeChecker.infer(env, LocalCtx.empty, Lam("s", StrType, intInc(Var(0)))).isLeft)
    assert(TypeChecker.infer(env, LocalCtx.empty, ZOp(ZPrimOp.Add, List(ZLit(2)))).isLeft)
  }

  test("nested arithmetic certificates derive a contradiction only with both hypotheses") {
    import ArithmeticRegression.{bind, declarations, derive, missing, theoremType as goal}
    val env = declarations.foldLeft(KernelEnv.empty) { (e, d) =>
      TypeChecker.checkInductive(e, d).fold(err => fail(err.toString), identity)
    }
    assert(TypeChecker.checkDef(env, "incompatible", goal, bind(derive), isProperty = true).isRight)
    assertEquals(TypeChecker.checkDef(env, "missing", goal, bind(missing), isProperty = true)
      .left.toOption.map(_.code), Some("K035"))
  }

  test("closed empty elimination and its ground-only alias match the raw Lean certificate") {
    import EmptyRegression.{alias, exFalso, goal}
    val base = TypeChecker.checkInductive(KernelEnv.empty,
      IndEntry("False", Nil, Nil, Sort.Prop, Nil)).fold(e => fail(e.toString), identity)
    val env = TypeChecker.checkDef(base, "absurdElim", goal, exFalso, groundOnly = true)
      .fold(e => fail(e.toString), identity)
    val d = env.defs("absurdElim")
    assert(d.transparent && d.groundOnly && !d.isPartial && d.paramArity == 2)
    assertEquals(TypeChecker.check(env, LocalCtx.empty, alias, goal), Right(()))
    assert(TypeChecker.check(env, LocalCtx.empty, alias, Ind("False")).isLeft)
  }

  // A = Z, B = A => A, n = 5, outermost first.
  private val scope = LocalCtx.empty
    .push("A", USort(Sort.Type(0)), Some(ZType))
    .push("B", USort(Sort.Type(0)), Some(Pi("_", Var(0), Var(1))))
    .push("n", ZType, Some(ZLit(5)))

  test("comparing types keeps the let values that a type reaches through another value") {
    val env = KernelEnv.empty
    assertEquals(TypeChecker.withReachedValues(scope, Var(1)).entries.map(_.value.isDefined), List(false, true, true))
    assertEquals(TypeChecker.withReachedValues(scope, Var(2)).entries.map(_.value.isDefined), List(false, false, true))
    assertEquals(TypeChecker.withReachedValues(scope, Pi("_", ZType, Var(0))).entries.map(_.value.isDefined), List(false, false, false))
    val identity = Lam("x", ZType, Var(0))
    assertEquals(TypeChecker.check(env, scope, identity, Var(1)), Right(()))
    assertEquals(TypeChecker.check(env, scope, App(Lam("f", Var(1), App(Var(0), Var(1))), identity), Var(2)), Right(()))
    assertEquals(TypeChecker.check(env, scope, Lam("x", StrType, Var(0)), Var(1)).left.toOption.map(_.code), Some("K011"))
    assertEquals(TypeChecker.check(env, scope, StrLit(""), Var(2)).left.toOption.map(_.code), Some("K011"))
    assert(TypeChecker.inferSort(env, scope, Var(0)).isLeft)
  }

  test("a let value that no type mentions is not computed") {
    // Doubling a function 40 times takes 2^40 steps to run.
    val step = Pi("_", ZType, ZType)
    val twice = Lam("f", step, Lam("x", ZType, App(Var(1), App(Var(1), Var(0)))))
    val slow = App((1 to 40).foldLeft[Term](Lam("x", ZType, ZOp(ZPrimOp.Add, List(Var(0), ZLit(1)))))((f, _) => App(twice, f)), ZLit(0))
    val ctx = LocalCtx.empty.push("slow", ZType, Some(slow))
    intercept[FuelExceededException](NbE.buildEvalEnv(KernelEnv.empty, ctx))
    assertEquals(TypeChecker.check(KernelEnv.empty, ctx, ZOp(ZPrimOp.Add, List(Var(0), ZLit(1))), ZType), Right(()))
  }
}
