package tautic.tactic

import scala.annotation.tailrec
import scala.collection.mutable
import scala.util.boundary
import scala.util.boundary.break
import tautic.elab.ElabEnv
import tautic.kernel.*
import tautic.util.{Diagnostic, Span}

/**
 * The decision procedure behind `cc`: what follows from the equations among the hypotheses alone.
 *
 * Every part of the goal and of the equations gets a number. Classes of equal parts are merged until nothing changes:
 * for the hypotheses, for calls whose arguments are equal, and for the fields of equal constructors. Two different
 * constructors in a class are a contradiction. Each merge remembers its reason, and a proof is only built at the end,
 * from the reasons on the way between two terms. The kernel checks that proof.
 */
object CongruenceClosure {

  def solve(env: ElabEnv, state: ProofState, span: Span): Either[Diagnostic, (ElabEnv, ProofState)] = {
    val goal = state.openGoals.head
    solveGoal(env.kernelEnv, goal.localCtx, goal.targetType) match {
      case Some(proof) =>
        Right((env, state.replaceHead(Nil, _ => proof, state.nextGoalId)))
      case None =>
        Left(
          Diagnostic(
            Diagnostic.Severity.Error,
            "T075",
            s"'cc' could not close goal via congruence closure:\n${goal.formatHuman(env.kernelEnv)}",
            span
          )
        )
    }
  }

  /** Direct kernel-level entry point reusable from ProofSearch and suggest. */
  def solveGoal(kernelEnv: KernelEnv, localCtx: LocalCtx, targetType: Term): Option[Term] = boundary {
    val normTarget = NbE.normalize(kernelEnv, localCtx, targetType)

    // Handle `Not(P)` (`P => False`) by introducing `P` into context!
    normTarget match {
      case Term.Pi(name, dom, Term.Ind("False")) =>
        val freshName = if (name == "_" || name.isEmpty) s"_cc${localCtx.depth}" else name
        val innerCtx = localCtx.push(freshName, dom)
        break(solveGoal(kernelEnv, innerCtx, Term.Ind("False")).map(body => Term.Lam(freshName, dom, body)))
      case _ => ()
    }

    val hyps = localCtx.entries.indices.toList.flatMap(i =>
      localCtx.lookupType(i).map(ty => (Term.Var(i), NbE.normalize(kernelEnv, localCtx, ty))))
    solveNormal(kernelEnv, localCtx, hyps, normTarget)
  }

  /** The same for a goal and hypotheses (each with its proof) that are in normal form already. */
  def solveNormal(kernelEnv: KernelEnv, localCtx: LocalCtx, hyps: List[(Term, Term)], normTarget: Term): Option[Term] = {
    val classes = new Classes(kernelEnv, localCtx)
    hyps.foreach(classes.hypothesis(_, _))
    val (head, args) = Term.splitApps(normTarget)
    val sides = (head, args) match {
      case (Term.Ind("Eq"), List(_, a, b)) => Some((classes.add(a), classes.add(b)))
      case _ => None
    }
    classes.close()

    classes.contradiction.map(mkAbsurd(normTarget, _)).orElse {
      if (head == Term.Ind("True")) Some(Term.Ctor("True", "Intro"))
      else sides.filter(classes.same(_, _)).flatMap(classes.proof(_, _))
    }
  }

  private def mkAbsurd(targetType: Term, falseProof: Term): Term =
    Term.Match("False", Nil, Term.Lam("_f", Term.Ind("False"), Term.shift(targetType, 1)), falseProof, Nil)

  private def mkRefl(eqType: Term, t: Term): Term =
    Term.apps(Term.Ctor("Eq", "Refl"), List(eqType, t))

  /** From `proof: a === b` and `base: claim(a)`, a proof of `claim(b)`. `claim` is given terms under two more variables. */
  private def transport(ty: Term, a: Term, proof: Term, base: Term)(claim: Term => Term): Term = {
    val isEqual = Term.apps(Term.Ind("Eq"), List(Term.shift(ty, 1), Term.shift(a, 1), Term.Var(0)))
    Term.Match("Eq", List(ty, a), Term.Lam("_y", ty, Term.Lam("_q", isEqual, claim(Term.Var(1)))), proof, List(MatchBranch("Refl", Nil, base)))
  }

  private def equal2(ty: Term, a: Term, b: Term): Term = Term.apps(Term.Ind("Eq"), List(Term.shift(ty, 2), a, b))

  private def mkSym(ty: Term, a: Term, proof: Term): Term =
    transport(ty, a, proof, mkRefl(ty, a))(y => equal2(ty, y, Term.shift(a, 2)))

  private def mkTrans(ty: Term, a: Term, b: Term, first: Term, second: Term): Term =
    transport(ty, b, second, first)(y => equal2(ty, Term.shift(a, 2), y))

  private enum Reason {
    case Given(proof: Term)
    case SameParts
    /** The field at `index` of two equal values of the same constructor. */
    case Field(left: Int, right: Int, constructor: CtorEntry, index: Int)
  }

  private final class Classes(kernelEnv: KernelEnv, localCtx: LocalCtx) {
    private val table = new TermTable
    private val added = mutable.LinkedHashSet.empty[Int]
    private val root = mutable.HashMap.empty[Int, Int]
    private val members = mutable.HashMap.empty[Int, List[Int]]
    /** The terms with a part in a class. */
    private val users = mutable.HashMap.empty[Int, List[Int]]
    private val calls = mutable.HashMap.empty[TermTable.Node, Int]
    private val constructors = mutable.HashMap.empty[Int, Int]
    /** Why a term is equal to the next one on the way to the oldest term of its class. */
    private val next = mutable.HashMap.empty[Int, (Int, Reason, Boolean)]
    private val waiting = mutable.Queue.empty[(Int, Int, Reason)]
    private val types = mutable.HashMap.empty[Int, Option[Term]]
    var contradiction: Option[Term] = None

    private def norm(t: Term): Term = NbE.normalize(kernelEnv, localCtx, t)

    private def typeOf(n: Int): Option[Term] =
      types.getOrElseUpdate(n, TypeChecker.infer(kernelEnv, localCtx, table.term(n)).toOption.map(norm))

    /** The parts of a term that can be replaced by equal ones. */
    private def openParts(t: Term): List[Int] = t match {
      case Term.App(_, _) => List(0, 1)
      case Term.ZOp(_, as) => as.indices.toList
      case Term.StrOp(_, as) => as.indices.toList
      case Term.Match(_, ps, _, _, _) => List(ps.length + 1)
      case _ => Nil
    }

    private def withPart(t: Term, i: Int, part: Term): Term = t match {
      case Term.App(f, a) => if (i == 0) Term.App(part, a) else Term.App(f, part)
      case Term.ZOp(op, as) => Term.ZOp(op, as.updated(i, part))
      case Term.StrOp(op, as) => Term.StrOp(op, as.updated(i, part))
      case m: Term.Match => m.copy(scrutinee = part)
      case _ => t
    }

    private def signature(n: Int): TermTable.Node = {
      val node = table.node(n)
      val open = openParts(table.term(n)).toSet
      node.copy(parts = node.parts.zipWithIndex.map((p, i) => if (open(i)) root(p) else p))
    }

    /** Add a term in normal form and the parts of it that matter. */
    def add(t: Term): Int = {
      val n = table.number(t)
      if (added.add(n)) {
        root(n) = n
        members(n) = List(n)
        val parts = TermTable.parts(t)
        val open = openParts(t).map(i => add(parts(i)))
        open.distinct.foreach(p => users(root(p)) = n :: users.getOrElse(root(p), Nil))
        if (open.nonEmpty) register(n)
        constructorOf(t).foreach(_ => constructors(n) = n)
      }
      n
    }

    private def register(n: Int): Unit = {
      val key = signature(n)
      calls.get(key) match {
        case Some(m) if root(m) != root(n) => if (canReplaceParts(m, n)) waiting.enqueue((m, n, Reason.SameParts))
        case Some(_) => ()
        case None => calls(key) = n
      }
    }

    /** Whether the type stays the same when the parts of `a` become those of `b`. */
    private def canReplaceParts(a: Int, b: Int): Boolean = {
      val (ps, qs) = (table.node(a).parts, table.node(b).parts)
      def differs(i: Int) = ps(i) != qs(i)
      (table.term(a) match {
        case Term.App(_, _) => !differs(1) || typeOf(ps(0)).exists { case Term.Pi(_, _, c) => !Term.freeVarOccurs(c, 0); case _ => false }
        case Term.Match(_, _, Term.Lam(_, _, ty), _, _) => !Term.freeVarOccurs(ty, 0)
        case Term.Match(_, _, _, _, _) => false
        case _ => true
      }) && typeOf(a).exists(!_.isInstanceOf[Term.USort])
    }

    /** The constructor of a complete value. */
    private def constructorOf(t: Term): Option[(IndEntry, CtorEntry, List[Term])] = Term.splitApps(t) match {
      case (Term.Ctor(ind, name), args) =>
        for (i <- kernelEnv.inductives.get(ind) if i.numIndices == 0 && i.sort != Sort.Prop; c <- i.ctor(name) if args.length == i.numParams + c.arity)
          yield (i, c, args.drop(i.numParams))
      case _ => None
    }

    def hypothesis(proof: Term, ty: Term): Unit = Term.splitApps(ty) match {
      case (Term.Ind("False"), Nil) => contradiction = Some(proof)
      case (Term.Ind("And"), List(p, q)) =>
        hypothesis(ZOmegaTactic.buildAndLeft(p, q, proof), p)
        hypothesis(ZOmegaTactic.buildAndRight(p, q, proof), q)
      case (Term.Ind("Eq"), List(_, a, b)) => waiting.enqueue((add(a), add(b), Reason.Given(proof)))
      case _ => ()
    }

    def close(): Unit = while (waiting.nonEmpty && contradiction.isEmpty) {
      val (a, b, reason) = waiting.dequeue()
      if (root(a) != root(b)) merge(a, b, reason)
    }

    private def merge(a: Int, b: Int, reason: Reason): Unit = {
      val (small, large, from, to, forward) =
        if (members(root(a)).length <= members(root(b)).length) (root(a), root(b), a, b, true) else (root(b), root(a), b, a, false)
      reverseWay(from)
      next(from) = (to, reason, forward)
      val moved = members.remove(small).get
      moved.foreach(root(_) = large)
      members(large) = moved ++ members(large)
      val affected = users.remove(small).getOrElse(Nil)
      users(large) = affected ++ users.getOrElse(large, Nil)
      (constructors.get(small), constructors.get(large)) match {
        case (Some(c), Some(d)) => sameConstructor(c, d)
        case (Some(c), None) => constructors(large) = c
        case _ => ()
      }
      if (contradiction.isEmpty) affected.foreach(register)
    }

    /** Make `n` the term that all ways in its class lead to. */
    private def reverseWay(n: Int): Unit = {
      @tailrec def go(at: Int, before: Option[(Int, Reason, Boolean)]): Unit = {
        val after = next.get(at)
        before match { case Some(step) => next(at) = step; case None => next.remove(at) }
        after match {
          case Some((to, reason, forward)) => go(to, Some((at, reason, !forward)))
          case None => ()
        }
      }
      go(n, None)
    }

    private def sameConstructor(a: Int, b: Int): Unit =
      for ((ind, c, xs) <- constructorOf(table.term(a)); (_, d, ys) <- constructorOf(table.term(b)))
        if (c.name != d.name) contradiction = proof(a, b).flatMap(disjoint(ind, c, a, _))
        else for (((x, y), i) <- xs.zip(ys).zipWithIndex if !(0 until i).exists(Term.freeVarOccurs(c.fields(i).ty, _)))
          waiting.enqueue((add(x), add(y), Reason.Field(a, b, c, i)))

    // ---------------------------------------------------------------- proofs

    def same(a: Int, b: Int): Boolean = root(a) == root(b)

    /** A proof of `a === b` for two terms of a class. */
    def proof(a: Int, b: Int): Option[Term] = typeOf(a).flatMap { ty =>
      def way(n: Int): List[Int] = n :: next.get(n).fold(Nil)(s => way(s._1))
      val fromB = way(b)
      val shared = fromB.toSet
      val up = way(a).takeWhile(!shared(_))
      val top = up.lastOption.fold(a)(next(_)._1)
      val down = fromB.takeWhile(_ != top).reverse
      val steps = up.map(n => (n, next(n)._1, next(n)._2, next(n)._3)) ++ down.map(n => (next(n)._1, n, next(n)._2, !next(n)._3))
      steps.foldLeft(Option(Option.empty[Term])) { case (before, (x, y, reason, forward)) =>
        for (so <- before; p <- if (forward) step(ty, x, y, reason) else step(ty, y, x, reason).map(mkSym(ty, table.term(y), _)))
          yield Some(so.fold(p)(mkTrans(ty, table.term(a), table.term(x), _, p)))
      }.map(_.getOrElse(mkRefl(ty, table.term(a))))
    }

    private def step(ty: Term, a: Int, b: Int, reason: Reason): Option[Term] = reason match {
      case Reason.Given(proof) => Some(proof)
      case Reason.SameParts =>
        val (whole, target) = (table.term(a), table.term(b))
        val (ps, qs) = (table.node(a).parts, table.node(b).parts)
        openParts(whole).filter(i => ps(i) != qs(i)).reverse.foldLeft(Option((whole, mkRefl(ty, whole)))) { (before, i) =>
          for ((now, base) <- before; partType <- typeOf(ps(i)); p <- proof(ps(i), qs(i))) yield {
            val now2 = Term.shift(now, 2)
            (withPart(now, i, TermTable.parts(target)(i)),
              transport(partType, table.term(ps(i)), p, base)(y => equal2(ty, Term.shift(whole, 2), withPart(now2, i, y))))
          }
        }.map(_._2)
      case Reason.Field(left, right, c, i) =>
        for (whole <- typeOf(left); p <- proof(left, right)) yield {
          val x = table.term(a)
          val (Term.Ind(name), params) = Term.splitApps(whole): @unchecked
          val ind = kernelEnv.inductives(name)
          def field(t: Term, by: Int) = Term.Match(name, params.map(Term.shift(_, by)), Term.Lam("_v", Term.shift(whole, by), Term.shift(ty, by + 1)), t,
            ind.constructors.map(d => MatchBranch(d.name, d.fields.map(_.name),
              if (d.name == c.name) Term.Var(c.arity - 1 - i) else Term.shift(x, by + d.arity))))
          transport(whole, table.term(left), p, mkRefl(ty, x))(y => equal2(ty, Term.shift(x, 2), field(y, 2)))
        }
    }

    private def disjoint(ind: IndEntry, c: CtorEntry, a: Int, isEqual: Term): Option[Term] = typeOf(a).map { ty =>
      val params = Term.splitApps(ty)._2
      transport(ty, table.term(a), isEqual, Term.Ctor("True", "Intro"))(y =>
        Term.Match(ind.name, params.map(Term.shift(_, 2)), Term.Lam("_d", Term.shift(ty, 2), Term.USort(Sort.Prop)), y,
          ind.constructors.map(d => MatchBranch(d.name, d.fields.map(_.name), Term.Ind(if (d.name == c.name) "True" else "False")))))
    }
  }
}
