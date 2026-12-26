package tautic.kernel

import java.nio.file.{Files, Path}
import scala.jdk.CollectionConverters.*

/** Replay independently generated Lean decisions through actual kernel entry points.
  * Deliberately outside the kernel artifact. See verification/lean/Replay.lean.
  */
object LeanReplay {
  import Term.*
  private val empty = LocalCtx.empty
  private val u = Sort.Type(0)
  private val bot = Ind("False")
  private val x = Var(0)
  private def sort(s: String) = if (s == "P") Sort.Prop else Sort.Type(s.toInt)
  private def code(s: Sort) = s match {
    case Sort.Prop => "P"
    case Sort.Type(i) => i.toString
  }
  private def ctor(n: String, fs: Term*) = CtorEntry(n, fs.toList.map(Binder("_", _)), Nil)
  private def extend(e: KernelEnv, d: IndEntry) =
    TypeChecker.checkInductive(e, d).fold(err => sys.error(err.toString), identity)
  private def simple(e: KernelEnv, n: String, s: Sort, cs: List[CtorEntry]) =
    extend(e, IndEntry(n, Nil, Nil, s, cs))
  private val base = simple(KernelEnv.empty, "False", Sort.Prop, Nil)
  private val refl = CtorEntry("Refl", Nil, List(x))
  private def equality(cs: List[CtorEntry]) =
    IndEntry("Eq", List(Binder("A", USort(u)), Binder("x", x)), List(Binder("y", Var(1))), Sort.Prop, cs)
  private val boolC = List(ctor("True"), ctor("False"))
  private val arith = simple(extend(base, equality(List(refl))), "Bool", u, boolC)
  private val a = List(Binder("A", USort(u)))
  private val containers = List(
    IndEntry("Tree", a, Nil, u, List(ctor("Leaf"), ctor("Node", x, App(Ind("Tree"), Var(1)), App(Ind("Tree"), Var(2))))),
    IndEntry("Neg", a, Nil, u, List(ctor("C", Pi("_", x, ZType)))),
    IndEntry("At", a, List(Binder("i", x)), u, Nil)
  ).foldLeft(base)(extend)
  private def eqT(t: Term, l: Term, r: Term) = apps(Ind("Eq"), List(t, l, r))
  private def le(l: Term, r: Term) =
    eqT(Ind("Bool"), ZOp(ZPrimOp.Le, List(l, r)), Ctor("Bool", "True"))

  private def linear(eq: Boolean, w: BigInt, b: BigInt, a: BigInt, k: Int, second: Boolean): Boolean = {
    val ctx = empty.push("x", ZType).push("h", if (eq) eqT(ZType, x, ZLit(b)) else le(x, ZLit(b)))
    val goal = eqT(ZType, Var(1), ZLit(a))
    val target = List(le(Var(1), ZLit(a)), goal, Pi("_", goal, bot), bot)(k)
    val cert = ZFarkas(target, List(ZFarkasTerm(x, w)), Option.when(second)(ZFarkasTerm(x, -w)).toList)
    TypeChecker.check(arith, ctx, cert, target).isRight
  }

  private val conjunction = extend(arith, IndEntry("And",
    List(Binder("A", USort(Sort.Prop)), Binder("B", USort(Sort.Prop))), Nil, Sort.Prop, List(ctor("Intro", Var(1), Var(1)))))

  private def product(s: BigInt, t: BigInt, w: BigInt, u: BigInt, c: BigInt): Boolean = {
    def times(a: Term, b: Term) = ZOp(ZPrimOp.Mul, List(a, b))
    val bounds = apps(Ind("And"), List(le(times(ZLit(s), Var(1)), ZLit(0)), le(times(ZLit(t), Var(0)), ZLit(0))))
    val goal = le(times(ZLit(u), times(Var(1), Var(2))), ZLit(c))
    TypeChecker.check(conjunction, empty.push("x", ZType).push("y", ZType).push("h", bounds),
      ZFarkas(goal, List(ZFarkasTerm(Var(0), w))), goal).isRight
  }

  private val props = {
    val p = simple(simple(base, "P", Sort.Prop, Nil), "Q", Sort.Prop, Nil)
    val ps = List(Binder("A", USort(Sort.Prop)), Binder("B", USort(Sort.Prop)))
    val both = extend(p, IndEntry("And", ps, Nil, Sort.Prop, List(ctor("Intro", Var(1), Var(1)))))
    extend(both, IndEntry("Or", ps, Nil, Sort.Prop, List(ctor("L", Var(1)), ctor("R", x))))
  }
  private def logic(i: Int, j: Int, k: Int, l: Int) = {
    val fs = List(bot, Ind("P"), Ind("Q"), Pi("_", Ind("P"), bot))
    val a = fs(i)
    val b = fs(j)
    val ab = List(a, b)
    val ba = ab.reverse
    val and = apps(Ind("And"), ab)
    val or = apps(Ind("Or"), ab)
    val swapped = apps(Ind("Or"), ba)
    val swappedAnd = apps(Ind("And"), ba)
    def lam(t: Term, body: Term) = Lam("_", t, body)
    def cases(t: Term, left: Term, right: Term) =
      lam(or, Match("Or", ab, lam(or, t), x, List(
        MatchBranch("L", List("_"), left), MatchBranch("R", List("_"), right))))
    val body = List(
      lam(a, x), lam(a, Var(1)), lam(a, Let("_", b, x, x)), lam(a, App(lam(b, x), x)),
      lam(a, Match("False", Nil, lam(bot, b), x, Nil)),
      lam(and, Match("And", ab, lam(and, swappedAnd), x, List(
        MatchBranch("Intro", List("a","b"), apps(Ctor("And","Intro"), ba ++ List(x, Var(1))))))),
      cases(swapped, apps(Ctor("Or","R"), ba :+ x), apps(Ctor("Or","L"), ba :+ x)),
      cases(a, x, x)
    )(k)
    val goal = List(bot, Pi("_", a, b), Pi("_", and, swappedAnd), Pi("_", or, swapped), Pi("_", or, a))(l)
    val accepted = TypeChecker.checkDef(props, "proof", goal, body, isProperty = true).isRight
    if (accepted) {
      val normal = NbE.normalize(props, empty, body)
      require(TypeChecker.check(props, empty, normal, goal).isRight, s"NbE lost the type of $body")
      require(Term.alphaEq(normal, NbE.normalize(props, empty, normal)), s"Non-idempotent NbE for $body")
    }
    accepted
  }

  private def coverage(n: Int, m: Int, variant: Int) = {
    def fields(i: Int) = List.fill(i % 2)(ZType)
    val env = simple(base, "D", u, List.tabulate(n)(i => ctor(i.toString, fields(i)*)))
    val bs = List.tabulate(m)(i => MatchBranch(i.toString, fields(i).map(_ => "_"), ZLit(0)))
    val variants = List(bs, bs.reverse, bs.map(b => b.copy(fieldNames = List.fill(1-b.arity)("_"))),
      bs.map(_.copy(ctorName = "0")))
    val t = Match("D", Nil, Lam("_", Ind("D"), ZType), x, variants(variant))
    TypeChecker.infer(env, empty.push("d", Ind("D")), t).isRight
  }

  private def elim(n: Int, f: Int): Boolean = {
    val idx = if (f == 1) List(Binder("i", ZType)) else Nil
    val field = if (f == 0) bot else ZType
    val cs = List.tabulate(n)(i => CtorEntry(i.toString, List(Binder("v", field)), idx.map(_ => x)))
    val env = extend(base, IndEntry("D", Nil, idx, Sort.Prop, cs))
    val scrut = apps(Ind("D"), idx.map(_ => ZLit(0)))
    val mot = Term.lams(idx, Lam("_", apps(Ind("D"), idx.map(_ => x)), ZType))
    val t = Match("D", Nil, mot, x, cs.map(c => MatchBranch(c.name, List("v"), ZLit(0))))
    TypeChecker.infer(env, empty.push("h", scrut), t).isRight
  }

  private def fix(path: Int, index: Int): Boolean = {
    val nat = Ind("N")
    val env = simple(base, "N", u, List(ctor("O"), ctor("S", nat)))
    val typ = (0 to index).foldLeft[Term](nat)((t,_) => Pi("_", nat, t))
    def either(a: Term, b: Term) = Match("N", Nil, Lam("_", nat, nat), x, List(
      MatchBranch("O", Nil, a), MatchBranch("S", List("q"), b)))
    // In the successor branch: predecessor #0, root #1, self #(2+index).
    val call = App(Var(2+index), List(Var(1), x, x, Ctor("N","O"),
      either(x, Var(1)), either(x, Var(2)), either(x, Ctor("N","O")))(path))
    val branch = if (path == 2) Let("p", nat, x, App(Var(3+index), x)) else call
    val m = Match("N", Nil, Lam("_", nat, nat), x, List(
      MatchBranch("O", Nil, Ctor("N","O")), MatchBranch("S", List("p"), branch)))
    val body = (0 to index).foldLeft[Term](m)((t,_) => Lam("_", nat, t))
    Termination.checkFix(env, empty, "test", index, typ, body).isRight
  }

  // A genuinely dependent motive: the proof returned by the branch must
  // have Eq[BigInt, index](index), with the index chosen from the fields.
  private def indexed(n: Int, i: Int): BigInt = {
    val fs = List.tabulate(n)(j => Binder(s"v$j", ZType))
    val d = IndEntry("Indexed", List(Binder("A", USort(u))), List(Binder("idx", ZType)), u,
      List(CtorEntry("mk", fs, List(Var(i)))))
    val env = extend(arith, d)
    val values = List.tabulate(n)(j => ZLit(j))
    val scrut = apps(Ctor("Indexed", "mk"), ZType :: values)
    val motive = Lam("i", ZType, Lam("s", apps(Ind("Indexed"), List(ZType, x)), eqT(ZType, Var(1), Var(1))))
    val body = apps(Ctor("Eq", "Refl"), List(ZType, Var(i)))
    val term = Match("Indexed", List(ZType), motive, scrut, List(MatchBranch("mk", fs.map(_.name), body)))
    val ty = TypeChecker.infer(env, empty, term).fold(e => sys.error(e.toString), identity)
    val result = NbE.normalize(env, empty, term)
    require(TypeChecker.check(env, empty, result, ty).isRight)
    result match {
      case App(App(Ctor("Eq", "Refl"), ZType), ZLit(k)) => k
      case other => sys.error(s"unexpected iota result: $other")
    }
  }

  private def evaluate(row: List[String]): String = (row match {
    case List("succ", a) =>
      TypeChecker.infer(base, empty, USort(sort(a))) match {
        case Right(USort(s)) => code(s)
        case Left(KernelError("K002", _)) => "reject"
        case other => sys.error(other.toString)
      }
    case List("leq", a, b) => NbE.isSubtype(base, 0, Value.VSort(sort(a)), Value.VSort(sort(b)))
    case List("pi", a, b) => code(sort(a).piSort(sort(b)))
    case List("field", a, b) =>
      val field = sort(b) match {
        case Sort.Prop => bot
        case Sort.Type(0) => ZType
        case Sort.Type(i) => USort(Sort.Type(i-1))
      }
      val d = IndEntry("D", Nil, Nil, sort(a), List(ctor("C", field)))
      TypeChecker.checkInductive(base, d).isRight
    case List("match", n, m, v) => coverage(n.toInt, m.toInt, v.toInt)
    case List("elim", n, f) => elim(n.toInt, f.toInt)
    case List("positive", m, k) =>
      val d = Ind("D")
      // Tree: a nested container. Neg: its parameter is to the left of an arrow. At: its index has the type D.
      val leaf = List[Term](ZType, App(Ind("F"), d), d, App(d, d), App(Ind("Tree"), d), App(Ind("Neg"), d),
        apps(Ind("At"), List(d, ZLit(0))))(k.toInt)
      val t = (0 until 6).foldLeft(leaf)((t,i) => Pi("_", if ((m.toInt & (1 << i)) != 0) d else ZType, t))
      val block = List(IndEntry("D", Nil, Nil, u, List(ctor("C", t))))
      Positivity.checkBlock(containers.withFamilySignatures(block), block).isRight
    case List("fix", p, i) => fix(p.toInt, i.toInt)
    case List("iota", n, i) => indexed(n.toInt, i.toInt)
    case List("inst", i, k, d) =>
      Term.substAtDepth(Var(i.toInt), List.tabulate(k.toInt)(j => Var(j*10)), d.toInt) match {
        case Var(j) => j
        case other => sys.error(other.toString)
      }
    case List("bool", k, s) =>
      val cs = List(Nil, boolC.take(1), boolC.drop(1), boolC, boolC.reverse,
        List(ctor("True"), ctor("False", bot)), boolC :+ ctor("Extra"))(k.toInt)
      val env = simple(base, "Bool", sort(s), cs)
      TypeChecker.infer(env, empty, ZOp(ZPrimOp.Eq, List(ZLit(0), ZLit(0)))).isRight
    case List("eq", k) =>
      val cs = List(Nil, List(refl), List(CtorEntry("Any", List(Binder("_", Var(1))), List(x))),
        List(refl, refl.copy(name = "Other")))(k.toInt)
      val env = extend(base, equality(cs))
      TypeChecker.infer(env, empty, ZFarkas(eqT(ZType, ZLit(0), ZLit(0)), Nil)).isRight
    case List("linear", e, w, b, a, k, second) => linear(e.toBoolean, BigInt(w), BigInt(b), BigInt(a), k.toInt, second.toBoolean)
    case List("cmp", factor, c, op, expected) =>
      val a = ZOp(ZPrimOp.Neg, List(ZOp(ZPrimOp.Add,
        List(ZOp(ZPrimOp.Mul, List(x, ZLit(BigInt(factor)))), ZLit(1)))))
      val b = ZOp(ZPrimOp.Sub, List(ZOp(ZPrimOp.Mul, List(ZLit(-BigInt(factor)), x)), ZLit(BigInt(c))))
      val test = ZOp(List(ZPrimOp.Le, ZPrimOp.Lt, ZPrimOp.Eq)(op.toInt), List(a,b))
      val target = eqT(Ind("Bool"), test, Ctor("Bool", if (expected.toBoolean) "True" else "False"))
      TypeChecker.check(arith, empty.push("x", ZType), ZFarkas(target, Nil), target).isRight
    case List("prod", s, t, w, u, c) => product(BigInt(s), BigInt(t), BigInt(w), BigInt(u), BigInt(c))
    case List("logic", i, j, k, l) => logic(i.toInt,j.toInt,k.toInt,l.toInt)
    case _ => sys.error("Unknown Lean vector: " + row)
  }).toString

  def main(args: Array[String]): Unit = {
    val rows = Files.readAllLines(Path.of(args.head)).asScala.toVector
    require(rows.lastOption.contains("end"), "incomplete Lean vectors")
    val checks = rows.init.map(_.split(" ").toList)
    require(checks.size == 4734 && checks.map(_.init).distinct.size == checks.size)
    for (row <- checks) {
      val actual = evaluate(row.init)
      require(actual == row.last, s"Disagreement: Lean emitted '${row.mkString(" ")}', Scala gave $actual")
    }
    println(s"Lean/Scala: ${checks.size} matching decisions across ${checks.groupBy(_.head).size} families")
  }
}
