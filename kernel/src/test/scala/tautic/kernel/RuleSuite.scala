package tautic.kernel

import tautic.kernel.Recorded.{NbE, TypeChecker}
import munit.FunSuite

/**
 * One question for each rule that no other test and no single change of a real definition depends on.
 * The Rust kernel answers them too.
 */
class RuleSuite extends FunSuite {
  import Term.*
  private val data = Sort.Type(0)
  private val number = Ind("N")

  private def ctor(name: String, fields: Term*)(indices: Term*): CtorEntry =
    CtorEntry(name, fields.toList.map(Binder("x", _)), indices.toList)
  private def declare(env: KernelEnv, sort: Sort, name: String, params: List[Term], indices: List[Term], ctors: CtorEntry*): Either[KernelError, KernelEnv] =
    TypeChecker.checkInductive(env, IndEntry(name, params.map(Binder("p", _)), indices.map(Binder("i", _)), sort, ctors.toList))
  private def code[A](answer: Either[KernelError, A]): Option[String] = answer.left.toOption.map(_.code)

  private val numbers = declare(KernelEnv.empty, data, "N", Nil, Nil, ctor("Zero")(), ctor("Succ", number)()).toOption.get
  private val base = declare(numbers, Sort.Prop, "False", Nil, Nil).toOption.get

  test("a branch binds exactly the fields of its constructor") {
    def matching(bound: Int) = Match("N", Nil, Lam("n", number, number), Ctor("N", "Zero"),
      List(MatchBranch("Zero", Nil, Ctor("N", "Zero")), MatchBranch("Succ", List.fill(bound)("m"), Ctor("N", "Zero"))))
    assertEquals(code(TypeChecker.infer(base, LocalCtx.empty, matching(1))), None)
    assertEquals(code(TypeChecker.infer(base, LocalCtx.empty, matching(0))), Some("K028"))
    assertEquals(code(TypeChecker.infer(base, LocalCtx.empty, matching(2))), Some("K028"))
  }

  test("a type occurs neither in its own arguments nor in the index of a result") {
    val nested = ctor("Mk", App(Ind("D"), App(Ind("D"), Var(0))))()
    assertEquals(code(declare(base, data, "D", List(USort(data)), Nil, nested)), Some("K006"))
    assertEquals(code(declare(base, data, "D", Nil, List(USort(data)), ctor("Mk")(App(Ind("D"), ZType)))), Some("K006"))
    assertEquals(code(declare(base, data, "D", Nil, List(USort(data)), ctor("Mk")(ZType))), None)
  }

  test("functions that decrease on different arguments are different") {
    val ty = Pi("a", number, Pi("b", number, number))
    def first(decreasing: Int) = Fix("f", decreasing, ty, Lam("a", number, Lam("b", number, Var(1))))
    val equality = IndEntry("Eq", List(Binder("A", USort(data)), Binder("x", Var(0))), List(Binder("y", Var(1))), Sort.Prop,
      List(ctor("Refl")(Var(0))))
    val env = TypeChecker.checkInductive(base, equality).toOption.get
    def same(a: Term, b: Term) = TypeChecker.check(env, LocalCtx.empty, apps(Ctor("Eq", "Refl"), List(ty, a)), apps(Ind("Eq"), List(ty, a, b)))
    assertEquals(code(same(first(0), first(0))), None)
    assertEquals(code(same(first(0), first(1))), Some("K011"))
  }

  test("recursion goes through a container of data but not through one of proofs") {
    def recursion(sort: Sort, result: Term) = {
      val wrap = declare(base, sort, "Wrap", List(USort(sort)), Nil, ctor("Mk", Var(0))()).toOption.get
      val inner = App(Ind("Wrap"), Ind("D"))
      val env = declare(wrap, sort, "D", Nil, Nil, ctor("In", inner)()).toOption.get
      val unwrap = Match("Wrap", List(Ind("D")), Lam("w", inner, result), Var(0), List(MatchBranch("Mk", List("d"), App(Var(3), Var(0)))))
      val body = Lam("d", Ind("D"), Match("D", Nil, Lam("d", Ind("D"), result), Var(0), List(MatchBranch("In", List("w"), unwrap))))
      code(TypeChecker.infer(env, LocalCtx.empty, Fix("f", 0, Pi("d", Ind("D"), result), body)))
    }
    assertEquals(recursion(data, number), None)
    assertEquals(recursion(Sort.Prop, Ind("False")), Some("K020"))
  }

  // The Rust kernel has its own numbers and strings, so what it computes is compared at their edges.
  test("primitive operations compute a result for all literals") {
    val texts = List("", "a", "aba", "ab", " +12\t", "-7", "--7", "\u00a05", "\ud83d\ude00b", "\u00e9\r\n", "9" * 30).map(StrLit(_))
    val numbers = (List[BigInt](0, 1, -1, 2, -7, 97, 0x1f600, 0xd800, 0x110000) ++
      List(BigInt(Long.MinValue), BigInt(Long.MaxValue), BigInt(2).pow(64), -BigInt(10).pow(30))).map(ZLit(_))
    def literal(op: Term) = NbE.normalize(KernelEnv.empty, LocalCtx.empty, op) match {
      case ZLit(_) | StrLit(_) | Ctor("Bool", "True" | "False") => ()
      case other => fail(s"$op gives $other")
    }
    def all(types: List[Term]): List[List[Term]] = types match {
      case Nil => List(Nil)
      case ty :: rest => for (first <- if (ty == ZType) numbers else texts; more <- all(rest)) yield first :: more
    }
    for (op <- ZPrimOp.values) all(List.fill(op.arity)(ZType)).foreach(args => literal(ZOp(op, args)))
    for (op <- StrPrimOp.values) all(op.paramTypes).foreach(args => literal(StrOp(op, args)))
  }
}
