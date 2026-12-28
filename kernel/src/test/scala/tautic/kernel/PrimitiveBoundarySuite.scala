package tautic.kernel

import tautic.kernel.Recorded.{NbE, TypeChecker}
import munit.FunSuite

/** Closed counterexamples. No external environment, axioms or elaborator. */
class PrimitiveBoundarySuite extends FunSuite {
  import Term.*
  private val ctx = LocalCtx.empty
  private val zero = Sort.Type(0)
  private def extend(env: KernelEnv, d: IndEntry) =
    TypeChecker.checkInductive(env, d).fold(e => fail(e.toString), identity)
  private val base = extend(KernelEnv.empty, IndEntry("False", Nil, Nil, Sort.Prop, Nil))
  private val eq = IndEntry("Eq", List(Binder("A", USort(zero)), Binder("x", Var(0))),
    List(Binder("y", Var(1))), Sort.Prop, List(CtorEntry("Refl", Nil, List(Var(0)))))
  private def reflCert = ZFarkas(apps(Ind("Eq"), List(ZType, ZLit(0), ZLit(0))), Nil)

  test("empty Bool cannot give a closed inhabitant of False through comparison and empty match") {
    val env = extend(base, IndEntry("Bool", Nil, Nil, zero, Nil))
    val motive = Lam("_", Ind("Bool"), Ind("False"))
    val bogus = Match("Bool", Nil, motive, ZOp(ZPrimOp.Eq, List(ZLit(0), ZLit(0))), Nil)
    assertEquals(TypeChecker.checkDef(env, "absurd", Ind("False"), bogus, isProperty = true)
      .left.toOption.map(_.code), Some("K034"))
    assertEquals(TypeChecker.infer(env, ctx, StrOp(StrPrimOp.Eq, List(StrLit(""), StrLit(""))))
      .left.toOption.map(_.code), Some("K036"))
  }

  test("empty equality cannot be inhabited by a reflexive arithmetic certificate") {
    val env = extend(base, eq.copy(constructors = Nil))
    val bogus = Match("Eq", List(ZType, ZLit(0)),
      Lam("y", ZType, Lam("h", apps(Ind("Eq"), List(ZType, ZLit(0), Var(0))), Ind("False"))), reflCert, Nil)
    assertEquals(TypeChecker.checkDef(env, "absurd", Ind("False"), bogus, isProperty = true)
      .left.toOption.map(_.code), Some("K035"))
    assert(TypeChecker.infer(extend(base, eq), ctx, reflCert).isRight)
  }

  test("strCodeAt and strFromCode count code points and are total") {
    def run(op: StrPrimOp, args: Term*) = NbE.normalize(base, ctx, StrOp(op, args.toList))
    val text = StrLit("a漢😀")
    for ((index, code) <- List[(BigInt, Int)](BigInt(0) -> 97, BigInt(1) -> 0x6f22, BigInt(2) -> 0x1f600, BigInt(3) -> -1, BigInt(-1) -> -1, BigInt(2).pow(64) -> -1))
      assertEquals(run(StrPrimOp.CodeAt, text, ZLit(index)), ZLit(code), index.toString)
    for ((code, made) <- List[(BigInt, String)](BigInt(0) -> "\u0000", BigInt(97) -> "a", BigInt(0x1f600) -> "😀", BigInt(-1) -> "", BigInt(0xd7ff) -> "\ud7ff",
        BigInt(0xd800) -> "", BigInt(0xdfff) -> "", BigInt(0xe000) -> "\ue000", BigInt(0x110000) -> "", BigInt(2).pow(64) + 97 -> ""))
      assertEquals(run(StrPrimOp.FromCode, ZLit(code)), StrLit(made), code.toString)
    val open = StrOp(StrPrimOp.CodeAt, List(text, Var(0)))
    assertEquals(NbE.normalize(base, ctx.push("i", ZType), open), open)
    assertEquals(TypeChecker.infer(base, ctx, StrOp(StrPrimOp.CodeAt, List(text, ZLit(0)))), Right(ZType))
    assertEquals(TypeChecker.infer(base, ctx, StrOp(StrPrimOp.FromCode, List(ZLit(0)))), Right(StrType))
    assert(TypeChecker.infer(base, ctx, StrOp(StrPrimOp.CodeAt, List(ZLit(0), text))).isLeft)
  }

  test("a counterfeit equality witness cannot certify False") {
    val anyEq = eq.copy(constructors = List(CtorEntry("Any", List(Binder("z", Var(1))), List(Var(0)))))
    val env = extend(base, anyEq)
    val witness = apps(Ctor("Eq", "Any"), List(ZType, ZLit(1), ZLit(0)))
    val bogus = ZFarkas(Ind("False"), List(ZFarkasTerm(witness, 1)))
    assertEquals(TypeChecker.checkDef(env, "absurd", Ind("False"), bogus, isProperty = true)
      .left.toOption.map(_.code), Some("K035"))
  }

  test("universe successor must not wrap to a negative level") {
    assertEquals(TypeChecker.infer(base, ctx, USort(Sort.Type(Int.MaxValue))).left.toOption.map(_.code), Some("K002"))
    assertEquals(TypeChecker.infer(base, ctx, USort(Sort.Type(Int.MaxValue - 1))), Right(USort(Sort.Type(Int.MaxValue))))
  }

  test("dependency audit crosses inductive fields, axioms and cyclic partial blocks") {
    val e = TypeChecker.checkAxiom(base, "A", USort(zero)).toOption.get
    val env = TypeChecker.checkAxiom(e, "x", Const("A")).toOption.get
    val box = extend(env, IndEntry("Box", Nil, Nil, zero, List(CtorEntry("mk", List(Binder("a", Const("A"))), Nil))))
    assertEquals(box.collectAxioms(Ind("Box")), Set("A"))
    assertEquals(box.collectAxioms(Ctor("Box", "mk")), Set("A"))
    assertEquals(box.collectAxioms(Const("x")), Set("x", "A"))
    val mutual = TypeChecker.checkMutualPartialDefs(box, List(
      ("f", ZType, Const("g")),
      ("g", ZType, Let("y", Const("A"), Const("x"), Const("f"))),
      ("independent", ZType, ZLit(1))
    )).fold(e => fail(e.toString), identity)
    assertEquals(mutual.defs("f").axiomsUsed, Set("A", "x"))
    assertEquals(mutual.defs("independent").axiomsUsed, Set.empty[String])
    assertEquals(TypeChecker.checkDef(mutual, "leak", ZType, Const("f")).left.toOption.map(_.code), Some("K031"))
  }

  test("unused certificate fields cannot smuggle open terms into a closed proof") {
    val env = extend(base, eq)
    val goal = Pi("_", apps(Ind("Eq"), List(ZType, ZLit(0), ZLit(1))), Ind("False"))
    assert(TypeChecker.checkDef(env, "valid", goal, ZFarkas(goal, Nil), isProperty = true).isRight)
    val malformed = ZFarkas(goal, Nil, List(ZFarkasTerm(Var(0), 1)))
    assertEquals(TypeChecker.checkDef(env, "open", goal, malformed, isProperty = true)
      .left.toOption.map(_.code), Some("K035"))
  }

  test("structural guard visits lambda domains up to and including the decreasing argument") {
    val n = Ind("N")
    val z = Ctor("N", "O")
    val env = extend(base, IndEntry("N", Nil, Nil, zero, List(CtorEntry("O", Nil, Nil))))
    // The let disappears in the type. NbE still evaluates its bound term on every unfold.
    val ty = Pi("x", n, n)
    val domain = Let("_", n, App(Var(0), z), n)
    val loop = Fix("loop", 0, ty, Lam("x", domain, z))
    assertEquals(TypeChecker.checkDef(env, "bad", ty, loop).left.toOption.map(_.code), Some("K020"))
    val ty2 = Pi("first", n, ty)
    val later = Let("_", n, apps(Var(1), List(z,z)), n)
    val member = MutualFixDef("bad", 1, ty2, Lam("first", n, Lam("x", later, z)))
    assertEquals(TypeChecker.infer(env, ctx, MutualFix(List(member), 0)).left.toOption.map(_.code), Some("K020"))
  }

  test("tentative declarations cannot forge proof fields by transporting Bit into Prop") {
    import DeclarationRegression.{bit, declaration, empty, proof, loop}
    val pre = extend(extend(base, eq), IndEntry("Bit", Nil, Nil, zero, List(
      CtorEntry("T", Nil, Nil), CtorEntry("F", Nil, Nil))))
    // Previously this registered D with a proof flag for a field
    // normalizing to Bit. The second transport then checked as False.
    assertEquals(TypeChecker.checkInductive(pre,declaration).left.toOption.map(_.code), Some("K014"))
    val safe = declaration.copy(constructors = declaration.constructors.init :+
      CtorEntry("D",List(Binder("b",bit)),Nil,List(true)))
    val env = extend(pre,safe)
    assert(env.inductives("I").constructors.forall(_.fieldIsProp == List(false)))
    assert(TypeChecker.checkDef(env,"absurd",empty,proof,isProperty=true).isLeft)
    assert(TypeChecker.checkDef(env,"loop",bit,loop).isLeft)
  }

  test("only a family signature is visible until its constructors are checked") {
    val family = IndEntry("Self", Nil, Nil, zero, List(CtorEntry("S", List(Binder("x", Ind("Self"))),Nil)))
    val pending = base.withFamilySignatures(List(family))
    assertEquals(TypeChecker.infer(pending,ctx,Ind("Self")), Right(USort(zero)))
    assert(TypeChecker.infer(pending,ctx,Ctor("Self","S")).isLeft)
    val local = ctx.push("x", Ind("Self"))
    val emptyMatch = Match("Self", Nil, Lam("_", Ind("Self"), Ind("False")), Var(0), Nil)
    assertEquals(TypeChecker.infer(pending,local,emptyMatch).left.toOption.map(_.code), Some("K014"))
    assert(TypeChecker.infer(extend(base,family),ctx,Ctor("Self","S")).isRight)
  }
}
