package tautic.tactic

import tautic.elab.Universes
import tautic.kernel.*

/**
 * A statement `forall (x0: T0, ...) => conclusion` that can be used for any `x`.
 * `binders(i)` is under the first `i` variables and `conclusion` under all of them. Everything is in normal form,
 * and `proof` applied to the arguments proves the instance. If the statement ends in a conjunction, there is a fact for
 * each side, and `sides` leads to it: both sides at each step, and whether it is the left one.
 */
private[tactic] final case class Fact(name: String, proof: Term, binders: List[Binder], conclusion: Term,
                                      sides: List[(Term, Term, Boolean)] = Nil) {
  def arity: Int = binders.length

  def proofFor(args: List[Term]): Term = sides.foldLeft(Term.apps(proof, args)) { case (whole, (p, q, isLeft)) =>
    val (a, b) = (Term.substMany(p, args), Term.substMany(q, args))
    if (isLeft) ZOmegaTactic.buildAndLeft(a, b, whole) else ZOmegaTactic.buildAndRight(a, b, whole)
  }

  def split: List[Fact] = Term.splitApps(conclusion) match {
    case (Term.Ind("And"), List(p, q)) =>
      copy(conclusion = p, sides = sides :+ (p, q, true)).split ++ copy(conclusion = q, sides = sides :+ (p, q, false)).split
    case _ => List(this)
  }

  def isConjunction: Boolean = Matching.headKey(conclusion) == "type And"
  /** The fact and, if it is a conjunction, a fact for each part. */
  def withParts: List[Fact] = if (isConjunction) this :: split else List(this)

  /** What the conclusion, or the left side of an equation, is about. */
  lazy val key: String = Matching.headKey(Matching.equation(conclusion).fold(conclusion)(_._3))
  /** The functions in the conclusion, without those that the arithmetic tactics know. */
  lazy val functions: Set[String] = Matching.calls(conclusion).map(Matching.headKey)
    .filterNot(k => Matching.arithmetic(k.takeWhile(_ != '/')) || k.startsWith("int ")).toSet

  /** The variables that a match has to give. The others are conditions, which are proved, or follow from types. */
  lazy val open: Set[Int] = {
    val used = binders.zipWithIndex.flatMap((b, i) => Matching.free(b.ty, i)).toSet
    binders.indices.filter(i => used(i) || Matching.free(conclusion, arity).contains(i)).toSet
  }

  /** The variables that follow from the types of `known`. */
  def byType(known: Set[Int]): Set[Int] = known.flatMap(i => Matching.free(binders(i).ty, i))

  /** Whether to use an equation from right to left, or `None` if rewriting with it might not end. */
  lazy val orientation: Option[Boolean] = Matching.equation(conclusion).flatMap { case (_, _, a, b) =>
    def constructor(t: Term) = Term.splitApps(t)._1 match { case _: Term.Ctor | _: Term.ZLit | _: Term.StrLit => true; case _ => false }
    def usable(from: Term, to: Term) = {
      val isVariable = from match { case Term.Var(_) => true; case _ => false }
      val bound = Matching.free(from, arity)
      !isVariable && !constructor(from) && open.subsetOf(bound ++ byType(bound)) &&
        // The variables of the fact are ordinary ones in `to`, so the pattern has to be about terms that mention them.
        { val again = Term.shift(from, arity, arity); !Matching.calls(to).exists(c => Matching(again, c, arity).nonEmpty) }
    }
    if (usable(a, b)) Some(false) else if (constructor(a) && usable(b, a)) Some(true) else None
  }

  /** The calls that a goal must have for the fact to be of use. A match with one of them gives all open variables. */
  lazy val patterns: List[Term] =
    if (arity == 0 || open.isEmpty) Nil
    else {
      def covers(t: Term) = { val bound = Matching.free(t, arity); open.subsetOf(bound ++ byType(bound)) }
      Matching.equation(conclusion) match {
        case Some((_, ty, a, b)) if !Matching.isComparison(a) =>
          List(a, b).filter(t => Matching.isPattern(t) && covers(t)).take(1)
        case _ =>
          val inside = Matching.calls(conclusion).filter(t => Matching.isPattern(t) && covers(t))
          inside.filterNot(t => inside.exists(s => !(s eq t) && Matching.calls(t).drop(1).exists(Term.alphaEq(_, s)))).take(2)
      }
    }
}

/** First-order matching of normal forms, up to the names of bound variables. */
private[tactic] object Matching {
  type Found = Map[Int, Term]

  /** The variables of a fact that occur in `t`, which is under `n` of them. The first variable is 0. */
  def free(t: Term, n: Int): Set[Int] = {
    val out = Set.newBuilder[Int]
    def go(t: Term, k: Int): Unit = t match {
      case Term.Var(i) => if (i >= k && i < k + n) out += n - 1 - (i - k)
      case other => children(other)((c, bound) => go(c, k + bound))
    }
    go(t, 0)
    out.result()
  }

  /** Visit the parts of a term with the number of variables that each part is under. */
  def children(t: Term)(f: (Term, Int) => Unit): Unit = t match {
    case Term.App(g, a) => f(g, 0); f(a, 0)
    case Term.Pi(_, d, c) => f(d, 0); f(c, 1)
    case Term.Lam(_, d, b) => f(d, 0); f(b, 1)
    case Term.Let(_, ty, v, b) => f(ty, 0); f(v, 0); f(b, 1)
    case Term.Match(_, ps, m, s, brs) => ps.foreach(f(_, 0)); f(m, 0); f(s, 0); brs.foreach(b => f(b.body, b.arity))
    case Term.Fix(_, _, ty, b) => f(ty, 0); f(b, 1)
    case Term.MutualFix(ds, _) => ds.foreach { d => f(d.ty, 0); f(d.body, ds.length) }
    case Term.ZOp(_, as) => as.foreach(f(_, 0))
    case Term.StrOp(_, as) => as.foreach(f(_, 0))
    case Term.ZFarkas(t, w1, w2) => f(t, 0); (w1 ++ w2).foreach(w => f(w.hypProof, 0))
    case _ => ()
  }

  /** `t` without the `k` innermost variables, if it does not mention them. */
  private def lower(t: Term, k: Int): Option[Term] =
    if (k == 0) Some(t) else Option.when((0 until k).forall(!Term.freeVarOccurs(t, _)))(Term.shift(t, -k))

  /** Extend `found` so that `pattern`, under the `n` variables of a fact, becomes `target`. */
  def apply(pattern: Term, target: Term, n: Int, found: Found = Map.empty): Option[Found] = {
    var now = found
    def all(ps: List[Term], ts: List[Term], k: Int) = ps.length == ts.length && ps.corresponds(ts)(go(_, _, k))
    def go(p: Term, t: Term, k: Int): Boolean = (p, t) match {
      case (Term.Var(i), _) if i >= k && i < k + n =>
        val x = n - 1 - (i - k)
        lower(t, k).exists { value =>
          now.get(x) match {
            case Some(known) => Term.alphaEq(known, value)
            case None => now = now.updated(x, value); true
          }
        }
      case (Term.Var(i), Term.Var(j)) => j == (if (i < k) i else i - n)
      case (Term.App(f, a), Term.App(g, b)) => go(f, g, k) && go(a, b, k)
      case (Term.Const(a), Term.Const(b)) => a == b
      case (Term.Ind(a), Term.Ind(b)) => a == b
      case (Term.Ctor(a, c), Term.Ctor(b, d)) => a == b && c == d
      case (Term.USort(a), Term.USort(b)) => a == b
      case (Term.ZType, Term.ZType) | (Term.StrType, Term.StrType) => true
      case (Term.ZLit(a), Term.ZLit(b)) => a == b
      case (Term.StrLit(a), Term.StrLit(b)) => a == b
      case (Term.ZOp(o, as), Term.ZOp(q, bs)) => o == q && all(as, bs, k)
      case (Term.StrOp(o, as), Term.StrOp(q, bs)) => o == q && all(as, bs, k)
      case (Term.Pi(_, d, c), Term.Pi(_, e, f)) => go(d, e, k) && go(c, f, k + 1)
      case (Term.Lam(_, d, c), Term.Lam(_, e, f)) => go(d, e, k) && go(c, f, k + 1)
      case (Term.Fix(a, r, ty, b), Term.Fix(c, s, uy, d)) => a == c && r == s && go(ty, uy, k) && go(b, d, k + 1)
      case (Term.Match(i, ps, m, s, brs), Term.Match(j, qs, w, u, crs)) =>
        i == j && all(ps, qs, k) && go(s, u, k) && go(m, w, k) && brs.length == crs.length &&
          brs.corresponds(crs)((b, c) => b.ctorName == c.ctorName && b.arity == c.arity && go(b.body, c.body, k + b.arity))
      case (Term.MutualFix(ds, i), Term.MutualFix(es, j)) =>
        i == j && ds.length == es.length && ds.corresponds(es)((d, e) =>
          d.name == e.name && d.recArgIdx == e.recArgIdx && go(d.ty, e.ty, k) && go(d.body, e.body, k + ds.length))
      case _ => false
    }
    Option.when(go(pattern, target, 0))(now)
  }

  /** What a pattern and a term must share before it is worth comparing them. */
  def headKey(t: Term): String = Term.splitApps(t) match {
    case (Term.Const(n), as) => s"$n/${as.length}"
    case (Term.Fix(n, _, _, _), as) => s"$n/${as.length}"
    case (Term.MutualFix(ds, i), as) => s"${ds(i).name}/${as.length}"
    case (Term.Match(i, _, _, _, _), as) => s"match $i/${as.length}"
    case (Term.ZOp(op, _), _) => s"int $op"
    case (Term.StrOp(op, _), _) => s"str $op"
    case (Term.Ctor(i, c), as) => s"$i.$c/${as.length}"
    case (Term.Ind(i), _) => s"type $i"
    case (Term.Var(_), _) => "variable"
    case _ => "other"
  }

  /** The calls in `t` that are not under a variable, outermost first. Code of functions and of branches is left out. */
  def calls(t: Term): List[Term] = {
    val table = new TermTable
    val seen = scala.collection.mutable.HashSet.empty[Int]
    val out = List.newBuilder[Term]
    def go(t: Term): Unit = t match {
      case Term.App(_, _) =>
        val (head, args) = Term.splitApps(t)
        head match {
          case Term.Ind(_) | Term.Ctor(_, _) => ()
          case _ => if (seen.add(table.number(t))) out += t
        }
        go(head)
        args.foreach(go)
      case Term.ZOp(_, as) => if (seen.add(table.number(t))) out += t; as.foreach(go)
      case Term.StrOp(_, as) => if (seen.add(table.number(t))) out += t; as.foreach(go)
      case Term.Match(_, _, _, s, _) => if (seen.add(table.number(t))) out += t; go(s)
      case _ => ()
    }
    go(t)
    out.result()
  }

  /** Functions that the arithmetic tactics know. A fact about them alone would match almost everything. */
  val arithmetic = Set("add", "mul", "sub", "ble", "blt", "beq", "notBool", "andBool", "orBool")

  def isPattern(t: Term): Boolean = Term.splitApps(t) match {
    case (Term.Const(c), as) => as.nonEmpty && !arithmetic(c)
    case (Term.Fix(c, _, _, _), _) => !arithmetic(c)
    case (Term.MutualFix(_, _), _) | (Term.StrOp(_, _), _) | (Term.Match(_, _, _, _, _), _) => true
    case _ => false
  }

  def isComparison(t: Term): Boolean = Term.splitApps(t) match {
    case (Term.ZOp(op, _), Nil) => op.returnsBool
    case (Term.Const("ble" | "blt" | "beq") | Term.Fix("ble" | "blt" | "beq", _, _, _), List(_, _)) => true
    case (Term.Match("BigUInt", _, _, _, _), Nil) => true
    case _ => false
  }

  def equation(t: Term): Option[(String, Term, Term, Term)] = Term.splitApps(t) match {
    case (Term.Ind(eq), List(ty, a, b)) if Universes.base(eq) == "Eq" => Some((eq, ty, a, b))
    case _ => None
  }
}
