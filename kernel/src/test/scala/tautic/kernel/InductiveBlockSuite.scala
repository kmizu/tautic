package tautic.kernel

import tautic.kernel.Recorded.{NbE, TypeChecker}
import Term.*

/** Types that are declared together, or nested in types declared before. */
class InductiveBlockSuite extends munit.FunSuite {
  private val zero = Sort.Type(0)
  private val typeParam = List(Binder("A", USort(zero)))
  private def ctor(name: String, fields: Term*) =
    CtorEntry(name, fields.toList.zipWithIndex.map((t, i) => Binder(s"x$i", t)), Nil)
  private def data(name: String, ctors: CtorEntry*) = IndEntry(name, Nil, Nil, zero, ctors.toList)
  private def poly(name: String, ctors: CtorEntry*) = IndEntry(name, typeParam, Nil, zero, ctors.toList)
  private def add(env: KernelEnv, block: IndEntry*) =
    TypeChecker.checkInductives(env, block.toList).fold(e => fail(e.toString), identity)
  private def code(env: KernelEnv, block: IndEntry*) =
    TypeChecker.checkInductives(env, block.toList).left.toOption.map(_.code)
  private def list(t: Term) = App(Ind("List"), t)
  private def rose(t: Term) = App(Ind("Rose"), t)

  private val base = List(
    IndEntry("False", Nil, Nil, Sort.Prop, Nil),
    data("Nat", ctor("Zero"), ctor("Succ", Ind("Nat"))),
    poly("List", ctor("Nil"), ctor("Cons", Var(0), list(Var(1)))),
    poly("Neg", ctor("Mk", Pi("_", Var(0), Ind("Nat")))),
    IndEntry("At", typeParam, List(Binder("i", Var(0))), zero, Nil),
    IndEntry("Vec", typeParam, List(Binder("n", Ind("Nat"))), zero, List(
      CtorEntry("Nil", Nil, List(Ctor("Nat", "Zero"))),
      CtorEntry("Cons", List(Binder("n", Ind("Nat")), Binder("head", Var(1)), Binder("tail", apps(Ind("Vec"), List(Var(2), Var(1))))),
        List(App(Ctor("Nat", "Succ"), Var(2)))))),
    IndEntry("Holds", typeParam, Nil, Sort.Prop, List(ctor("Mk", Var(0))))
  ).foldLeft(KernelEnv.empty)(add(_, _))
  private val roses = add(base, poly("Rose", ctor("Node", Var(0), list(rose(Var(1))))))

  test("containers of a nested type are recorded") {
    assertEquals(roses.inductives("Rose").containers, Set("List"))
    assertEquals(add(base, data("T", ctor("C", list(list(Ind("T")))))).inductives("T").containers, Set("List"))
    // A nested type is a container itself.
    assertEquals(add(roses, data("T", ctor("C", rose(Ind("T"))))).inductives("T").containers, Set("Rose", "List"))
    // The length of a vector may be another field. Its element type may not.
    add(base, data("T", ctor("C", Ind("Nat"), apps(Ind("Vec"), List(Ind("T"), Var(0))))))
    add(base, data("T", ctor("C", Pi("_", Ind("Nat"), list(Ind("T"))))))
  }

  test("nested occurrences that are not strictly positive are rejected") {
    val bad = List[Term](
      App(Ind("Neg"), Ind("T")),
      list(App(Ind("Neg"), Ind("T"))),
      list(Pi("_", Ind("T"), Ind("Nat"))),
      Pi("_", list(Ind("T")), Ind("Nat")),
      App(Ind("Neg"), Pi("_", Ind("T"), Ind("Nat"))),
      Pi("x", Ind("T"), App(App(Ind("At"), Ind("T")), Var(0))),
      App(Ind("Holds"), Ind("T"))
    )
    for (field <- bad) assertEquals(code(base, data("T", ctor("C", field))), Some("K006"), field.toString)
    // `P(n)` depends on the field `n`.
    val local = CtorEntry("C", List(Binder("P", Ind("Nat")), Binder("x",
      list(Match("Nat", Nil, Lam("_", Ind("Nat"), USort(zero)), Var(0),
        List(MatchBranch("Zero", Nil, Ind("T")), MatchBranch("Succ", List("p"), Ind("Nat"))))))), Nil)
    assertEquals(code(base, data("T", local)), Some("K006"))
    // Nested through a definition.
    val not = TypeChecker.checkDef(base, "Not", Pi("_", USort(zero), USort(zero)),
      Lam("X", USort(zero), Pi("_", Var(0), Ind("Nat")))).fold(e => fail(e.toString), identity)
    assertEquals(code(not, data("T", ctor("C", list(App(Const("Not"), Ind("T")))))), Some("K006"))
  }

  test("a container whose parameter keeps growing is rejected") {
    val growing = add(base, poly("Grow", ctor("Nil"), ctor("Cons", Var(0), App(Ind("Grow"), list(Var(1))))))
    assertEquals(code(growing, data("T", ctor("C", App(Ind("Grow"), Ind("T"))))), Some("K006"))
  }

  private val even = data("Tree", ctor("Leaf"), ctor("Node", Ind("Forest")))
  private val odd = data("Forest", ctor("Empty"), ctor("More", Ind("Tree"), Ind("Forest")))

  test("types declared together see each other") {
    val env = add(base, even, odd)
    assertEquals(env.inductives("Tree").family, Set("Tree", "Forest"))
    assertEquals(env.inductives("Forest").family, Set("Tree", "Forest"))
    assertEquals(code(base, even), Some("K014"))
  }

  test("a block of types is rejected as a whole") {
    assertEquals(code(base), Some("K037"))
    assertEquals(code(base, even, even), Some("K001"))
    assertEquals(code(base, data("X"), data("Nat")), Some("K001"))
    assertEquals(code(base, data("X"), poly("Y")), Some("K037"))
    assertEquals(code(base, data("X"), data("Y").copy(sort = Sort.Prop)), Some("K037"))
    // Negative only through the other type.
    assertEquals(code(base, data("X", ctor("C", Pi("_", Ind("Y"), Ind("Nat")))), data("Y", ctor("D", Ind("X")))), Some("K006"))
    // A signature cannot mention a type of the block.
    assertEquals(code(base, data("X"), data("Y").copy(indices = List(Binder("i", Ind("X"))))), Some("K014"))
    // Constructors are not visible inside the block.
    val early = CtorEntry("C", List(Binder("x", apps(Ind("At"), List(Ind("X"), Ctor("X", "Mk"))))), Nil)
    assert(TypeChecker.checkInductives(base, List(data("X", ctor("Mk")), data("Y", early))).isLeft)
  }

  test("flags supplied by the caller are ignored") {
    val forged = data("X", ctor("C")).copy(isSubsingleton = true, block = List("Nat"), containers = Set("List"))
    val entry = add(base, forged).inductives("X")
    assertEquals((entry.isSubsingleton, entry.family, entry.containers), (false, Set("X"), Set.empty[String]))
  }

  test("proofs of nested and mutual propositions are eliminated only into propositions") {
    val prop = IndEntry("P", Nil, Nil, Sort.Prop, List(ctor("Mk", Ind("Q"))))
    val other = IndEntry("Q", Nil, Nil, Sort.Prop, List(ctor("Mk", Ind("P"))))
    val env = add(base, prop, other)
    assert(!env.inductives("P").isSubsingleton)
    val elim = Lam("p", Ind("P"), Match("P", Nil, Lam("_", Ind("P"), Ind("Nat")), Var(0),
      List(MatchBranch("Mk", List("q"), Ctor("Nat", "Zero")))))
    assertEquals(TypeChecker.infer(env, LocalCtx.empty, elim).left.toOption.map(_.code), Some("K025"))
  }

  // size(t) = match t { Node(_, ts) => sizes(ts) }, sizes(ts) = match ts { Cons(t, rest) => ... }
  private val roseNat = rose(Ind("Nat"))
  private def matchRose(scrutinee: Term, body: Term) =
    Match("Rose", List(Ind("Nat")), Lam("_", roseNat, Ind("Nat")), scrutinee, List(MatchBranch("Node", List("v", "ts"), body)))
  private def matchList(element: Term, scrutinee: Term, body: Term) =
    Match("List", List(element), Lam("_", list(element), Ind("Nat")), scrutinee,
      List(MatchBranch("Nil", Nil, Ctor("Nat", "Zero")), MatchBranch("Cons", List("h", "rest"), body)))
  // Inside a branch with two fields: size = 4, sizes = 3, argument = 2.
  private def sizes(inRose: Term, inList: Term) = MutualFix(List(
    MutualFixDef("size", 0, Pi("_", roseNat, Ind("Nat")), Lam("t", roseNat, matchRose(Var(0), inRose))),
    MutualFixDef("sizes", 0, Pi("_", list(roseNat), Ind("Nat")), Lam("ts", list(roseNat), matchList(roseNat, Var(0), inList)))), 0)
  private def accepted(env: KernelEnv, t: Term) = TypeChecker.infer(env, LocalCtx.empty, t) match {
    case Right(_) => true
    case Left(e)  => assertEquals(e.code, "K020", e.message); false
  }

  test("recursion goes through a container and back") {
    val size = sizes(App(Var(3), Var(0)), App(Ctor("Nat", "Succ"), App(Var(4), Var(1))))
    assert(accepted(roses, size))
    assert(accepted(roses, sizes(App(Var(3), Var(0)), App(Var(3), Var(0)))))
    val leaf = apps(Ctor("Rose", "Node"), List(Ind("Nat"), Ctor("Nat", "Zero"), App(Ctor("List", "Nil"), roseNat)))
    val tree = apps(Ctor("Rose", "Node"), List(Ind("Nat"), Ctor("Nat", "Zero"),
      apps(Ctor("List", "Cons"), List(roseNat, leaf, App(Ctor("List", "Nil"), roseNat)))))
    assertEquals(NbE.normalize(roses, LocalCtx.empty, App(size, tree)), App(Ctor("Nat", "Succ"), Ctor("Nat", "Zero")))
  }

  test("a call that does not go down is rejected") {
    val nil = App(Ctor("List", "Nil"), roseNat)
    assert(!accepted(roses, sizes(App(Var(4), Var(2)), Ctor("Nat", "Zero"))))
    assert(!accepted(roses, sizes(App(Var(3), Var(0)), App(Var(3), Var(2)))))
    assert(!accepted(roses, sizes(App(Var(3), apps(Ctor("List", "Cons"), List(roseNat, Var(2), nil))), App(Var(4), Var(1)))))
  }

  // f(C(c)) = f(match c { C(_) => c }), for data and for propositions
  test("a match returns a child only for data") {
    def through(sort: Sort) = {
      val env = add(base, IndEntry("W", Nil, Nil, sort, List(ctor("C", Ind("W")))))
      def onW(target: Term, scrutinee: Term, body: Term) =
        Match("W", Nil, Lam("_", Ind("W"), target), scrutinee, List(MatchBranch("C", List("c"), body)))
      val target = if (sort == Sort.Prop) Ind("False") else Ind("Nat")
      accepted(env, Fix("f", 0, Pi("_", Ind("W"), target),
        Lam("w", Ind("W"), onW(target, Var(0), App(Var(2), onW(Ind("W"), Var(0), Var(1)))))))
    }
    assert(through(zero))
    assert(!through(Sort.Prop))
  }

  test("unrelated types do not form a group") {
    val lists = add(base, poly("Opt", ctor("None"), ctor("Some", Var(0))))
    val opt = App(Ind("Opt"), Ind("Nat"))
    val defs = MutualFix(List(
      MutualFixDef("f", 0, Pi("_", opt, Ind("Nat")), Lam("x", opt, Ctor("Nat", "Zero"))),
      MutualFixDef("g", 0, Pi("_", list(Ind("Nat")), Ind("Nat")), Lam("x", list(Ind("Nat")), Ctor("Nat", "Zero")))), 0)
    assert(!accepted(lists, defs))
    // The element of a plain list is not a child of the list.
    val nested = list(Ind("Nat"))
    val f = Fix("f", 0, Pi("_", list(nested), Ind("Nat")), Lam("x", list(nested), matchList(nested, Var(0), App(Var(3), Var(0)))))
    assert(accepted(base, f))
    val wrong = Fix("f", 0, Pi("_", nested, Ind("Nat")), Lam("x", nested, matchList(Ind("Nat"), Var(0), App(Var(3), Var(2)))))
    assert(!accepted(base, wrong))
  }

  test("mutual types share recursion") {
    val env = add(base, even, odd)
    def m(ind: String, s: Term, bs: MatchBranch*) = Match(ind, Nil, Lam("_", Ind(ind), Ind("Nat")), s, bs.toList)
    val z = Ctor("Nat", "Zero")
    def defs(back: Term) = MutualFix(List(
      MutualFixDef("t", 0, Pi("_", Ind("Tree"), Ind("Nat")),
        Lam("x", Ind("Tree"), m("Tree", Var(0), MatchBranch("Leaf", Nil, z), MatchBranch("Node", List("f"), App(Var(2), Var(0)))))),
      MutualFixDef("f", 0, Pi("_", Ind("Forest"), Ind("Nat")),
        Lam("x", Ind("Forest"), m("Forest", Var(0), MatchBranch("Empty", Nil, z), MatchBranch("More", List("t", "r"), back))))), 0)
    assert(accepted(env, defs(App(Var(4), Var(1)))))
    assert(accepted(env, defs(App(Var(3), Var(0)))))
    assert(!accepted(env, defs(App(Var(3), Var(2)))))
  }
}
