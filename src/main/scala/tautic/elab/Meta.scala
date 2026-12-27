package tautic.elab

import scala.annotation.tailrec
import scala.collection.mutable
import scala.util.boundary
import scala.util.boundary.break
import tautic.kernel.*
import tautic.tactic.Holes

final case class MetaEntry(
  id: Int,
  creationDepth: Int,
  expectedType: Term,
  nameHint: Option[String],
  var solution: Option[Term] = None
)

/**
 * Metavariable store and pattern/first-order unification solver for the Elaborator.
 *
 * Metavariables are represented transiently as `Term.Const("$meta_<id>")` during elaboration,
 * and MUST be completely zonked (eliminated) before terms are passed to the Trusted Kernel.
 */
final class MetaContext(positions: Option[tautic.util.Positions] = None, val holesAreGoals: Boolean = false) {
  private var nextId: Int = 0
  private val entries: mutable.Map[Int, MetaEntry] = mutable.LinkedHashMap.empty
  /** Metavariables in the order they were solved, newest first, so a failed attempt can be undone. */
  private var trail: List[Int] = Nil

  def freshMeta(creationDepth: Int, expectedType: Term, nameHint: Option[String] = None): Term = {
    val id = nextId
    nextId += 1
    entries(id) = MetaEntry(id, creationDepth, expectedType, nameHint)
    Term.Const(MetaContext.metaName(id))
  }

  /** Expressions that are read already, by the name that stands for them in a call that is made from them. */
  private val ready: mutable.Map[String, (Term, Term)] = mutable.Map.empty

  private[elab] def elaborated(term: Term, ty: Term, span: tautic.util.Span): tautic.syntax.SurfaceExpr = {
    val name = s"$$read_${ready.size}"
    ready(name) = (term, ty)
    tautic.syntax.SurfaceExpr.VarExpr(name, span)
  }

  private[elab] def readAlready(expr: tautic.syntax.SurfaceExpr): Option[(Term, Term)] = expr match {
    case tautic.syntax.SurfaceExpr.VarExpr(name, _) if name.startsWith("$read_") => ready.get(name)
    case _ => None
  }

  private var goals: List[(Int, LocalCtx)] = Nil

  /** The holes that the `refine` tactic turns into goals, in source order, with their contexts. */
  def goalHoles: List[(Int, LocalCtx)] = goals.reverse

  def freshGoal(localCtx: LocalCtx, expectedType: Term, name: Option[String]): Term = {
    goals = (nextId, localCtx) :: goals
    freshMeta(localCtx.depth, expectedType, name)
  }

  /** Omitted `using` arguments that have no value yet, newest first, with their contexts. */
  private[elab] var wanted: List[(Int, LocalCtx)] = Nil
  /** The innermost expression that left each of them out. */
  private[elab] val wantedAt: mutable.Map[Int, tautic.util.Span] = mutable.Map.empty

  /** Like `attempt`, but a failure also forgets the metavariables that `run` created. */
  private[elab] def trial[A](accept: A => Boolean)(run: => A): A = {
    val first = nextId
    val waiting = wanted
    val result = attempt(accept)(run)
    if (!accept(result)) {
      (first until nextId).foreach(entries.remove)
      wanted = waiting
    }
    result
  }

  def isSolved(id: Int): Boolean =
    entries.get(id).exists(_.solution.isDefined)

  /** An equation that cannot be solved yet, because it depends on a metavariable that has no solution. */
  private final case class Postponed(depth: Int, left: Term, right: Term, allowSubtyping: Boolean, reason: String)
  private var postponed: List[Postponed] = Nil
  private var unifying = false

  /** Run `attempt` and undo every solution and postponed equation it added unless `accept` holds for its result. */
  def attempt[A](accept: A => Boolean)(run: => A): A = {
    val mark = trail
    val waiting = postponed
    val result = run
    if (!accept(result)) {
      while (trail ne mark) {
        entries(trail.head).solution = None
        lifted.remove(trail.head).foreach(entries.remove)
        trail = trail.tail
      }
      postponed = waiting
    }
    result
  }

  /** The metavariables that took the place of others, by the number of the one that they replace. */
  private val lifted: mutable.Map[Int, Int] = mutable.Map.empty

  /** Replaces the open metavariables in `term` that belong to an inner scope by new ones that belong to `depth`.
    * A term for an outer scope cannot mention them otherwise, and nothing could solve them from there. */
  private def lift(term: Term, depth: Int): Term = {
    val inner = Term.referencedConsts(term).flatMap(metaOf).filter(m => m.solution.isEmpty && m.creationDepth > depth)
    val kept = if (inner.isEmpty) Set.empty[Int] else (wanted ++ goals).map(_._1).toSet
    for (m <- inner if !kept(m.id)) {
      val left = m.creationDepth - depth
      val ty = zonk(m.expectedType, m.creationDepth)
      if (!(0 until left).exists(Term.freeVarOccurs(ty, _))) {
        val outer = freshMeta(depth, Term.shift(ty, -left, left), m.nameHint)
        lifted(m.id) = nextId - 1
        solve(m, outer)
      }
    }
    if (inner.isEmpty) term else zonk(term, depth)
  }

  private def solve(entry: MetaEntry, solution: Term): Unit = {
    entry.solution = Some(solution)
    trail = entry.id :: trail
  }

  def unsolvedEntries: List[MetaEntry] =
    entries.values.filter(_.solution.isEmpty).toList

  def getEntry(id: Int): Option[MetaEntry] = entries.get(id)

  /** Replace all solved metavariables in `term` (at `currentDepth`) with their solutions. */
  def zonk(term: Term, currentDepth: Int): Term = {
    val result = zonkNode(term, currentDepth)
    positions.foreach(_.copy(term, result))
    result
  }

  private def zonkNode(term: Term, currentDepth: Int): Term = term match {
    case Term.Const(name) =>
      MetaContext.parseMetaId(name) match {
        case Some(id) =>
          entries.get(id).flatMap(_.solution) match {
            case Some(sol) =>
              val shiftDelta = currentDepth - entries(id).creationDepth
              val shifted = if (shiftDelta >= 0) Term.shift(sol, shiftDelta) else sol
              zonk(shifted, currentDepth)
            case None => term
          }
        case None => term
      }
    case Term.USort(_) | Term.Var(_) | Term.Ind(_) | Term.Ctor(_, _) | Term.ZType | Term.ZLit(_) | Term.StrType | Term.StrLit(_) => term
    case Term.ZOp(op, args) =>
      Term.ZOp(op, args.map(zonk(_, currentDepth)))
    case Term.StrOp(op, args) =>
      Term.StrOp(op, args.map(zonk(_, currentDepth)))
    case Term.ZFarkas(target, w1, w2) =>
      Term.ZFarkas(
        zonk(target, currentDepth),
        w1.map(w => w.copy(hypProof = zonk(w.hypProof, currentDepth))),
        w2.map(w => w.copy(hypProof = zonk(w.hypProof, currentDepth)))
      )
    case Term.Pi(n, dom, cod) =>
      Term.Pi(n, zonk(dom, currentDepth), zonk(cod, currentDepth + 1))
    case Term.Lam(n, dom, body) =>
      Term.Lam(n, zonk(dom, currentDepth), zonk(body, currentDepth + 1))
    case Term.App(fn, arg) =>
      Term.App(zonk(fn, currentDepth), zonk(arg, currentDepth))
    case Term.Let(n, ty, value, body) =>
      Term.Let(n, zonk(ty, currentDepth), zonk(value, currentDepth), zonk(body, currentDepth + 1))
    case Term.Match(ind, params, motive, scrut, branches) =>
      Term.Match(
        ind,
        params.map(zonk(_, currentDepth)),
        zonk(motive, currentDepth),
        zonk(scrut, currentDepth),
        branches.map(br => br.copy(body = zonk(br.body, currentDepth + br.arity)))
      )
    case Term.Fix(n, recIdx, ty, body) =>
      Term.Fix(n, recIdx, zonk(ty, currentDepth), zonk(body, currentDepth + 1))
    case Term.MutualFix(defs, sel) =>
      val k = defs.length
      Term.MutualFix(
        defs.map(d => d.copy(ty = zonk(d.ty, currentDepth), body = zonk(d.body, currentDepth + k))),
        sel
      )
  }

  /**
   * Unify two terms in `(kernelEnv, localCtx)`, solving metavariables when possible.
   * When `allowSubtyping` is true, allows cumulative `Type(i) <= Type(j)`.
   * A failed unification leaves every metavariable as it was.
   *
   * A solution must make both sides equal. The search for it follows these rules, in this order:
   *
   *  1. Two applications of the same name first unify their arguments, without unfolding the name.
   *     This finds `?a + ?b` for `x + y`, although other solutions may exist.
   *  2. Otherwise both sides are evaluated and compared from the outside in, left to right.
   *  3. `?m` is solved with the other side, unless that mentions `?m` or a variable out of its scope.
   *  4. `?m(x1, ..., xn)` with distinct variables is solved with a function that abstracts every
   *     occurrence of the variables in the other side.
   *  5. Any other equation whose head is a metavariable waits until the rest is solved, and is then
   *     tried again. In rule 1 the rest is the other arguments, and otherwise the whole unification.
   *     If equations still wait when no solution was added, the guess of rule 1 is undone and rule 2
   *     follows, or the unification fails.
   */
  def unify(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    leftRaw: Term,
    rightRaw: Term,
    allowSubtyping: Boolean = false
  ): Either[String, Unit] =
    attempt[Either[String, Unit]](_.isRight) {
      if (unifying) unifyTerms(kernelEnv, localCtx, leftRaw, rightRaw, allowSubtyping)
      else {
        unifying = true
        try unifyTerms(kernelEnv, localCtx, leftRaw, rightRaw, allowSubtyping).flatMap(_ => solvePostponed(kernelEnv))
        finally unifying = false
      }
    }

  @tailrec private def solvePostponed(kernelEnv: KernelEnv): Either[String, Unit] = postponed match {
    case Nil => Right(())
    case waiting =>
      val before = trail
      postponed = Nil
      val result = waiting.reverse.foldLeft[Either[String, Unit]](Right(())) { (done, eq) =>
        done.flatMap(_ => unifyQuoted(kernelEnv, eq.depth, zonk(eq.left, eq.depth), zonk(eq.right, eq.depth), eq.allowSubtyping, new NbE.Fuel()))
      }
      if (result.isLeft) result
      else if (postponed.nonEmpty && (trail eq before)) Left(postponed.last.reason)
      else solvePostponed(kernelEnv)
  }

  private def unifyTerms(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    leftRaw: Term,
    rightRaw: Term,
    allowSubtyping: Boolean
  ): Either[String, Unit] = {
    val depth = localCtx.depth
    val leftZonked = zonk(leftRaw, depth)
    val rightZonked = zonk(rightRaw, depth)

    // Fast syntactic / same-head check BEFORE normalizing (preserves folded transparent definitions like Lt, blt, ble, length!)
    if (leftZonked == rightZonked) return Right(())

    val (lHead, lArgs) = Term.splitApps(leftZonked)
    val (rHead, rArgs) = Term.splitApps(rightZonked)
    def sameFoldedHead(a: Term, b: Term): Boolean = (a, b) match {
      case _ if a == b => true
      case (Term.Const(n), fx: Term.Fix) if fx.name == n =>
        kernelEnv.defs.get(n).exists(_.transparent) && {
          val f = new NbE.Fuel()
          val ev = NbE.buildEvalEnv(kernelEnv, localCtx, f)
          NbE.areConvertible(kernelEnv, depth, NbE.evaluate(kernelEnv, ev, a, f), NbE.evaluate(kernelEnv, ev, b, f), f)
        }
      case (fx: Term.Fix, Term.Const(n)) if fx.name == n =>
        kernelEnv.defs.get(n).exists(_.transparent) && {
          val f = new NbE.Fuel()
          val ev = NbE.buildEvalEnv(kernelEnv, localCtx, f)
          NbE.areConvertible(kernelEnv, depth, NbE.evaluate(kernelEnv, ev, a, f), NbE.evaluate(kernelEnv, ev, b, f), f)
        }
      case (Term.Const(n), mf: Term.MutualFix) if mf.selectedIndex >= 0 && mf.selectedIndex < mf.defs.length && mf.defs(mf.selectedIndex).name == n =>
        kernelEnv.defs.get(n).exists(_.transparent) && {
          val f = new NbE.Fuel()
          val ev = NbE.buildEvalEnv(kernelEnv, localCtx, f)
          NbE.areConvertible(kernelEnv, depth, NbE.evaluate(kernelEnv, ev, a, f), NbE.evaluate(kernelEnv, ev, b, f), f)
        }
      case (mf: Term.MutualFix, Term.Const(n)) if mf.selectedIndex >= 0 && mf.selectedIndex < mf.defs.length && mf.defs(mf.selectedIndex).name == n =>
        kernelEnv.defs.get(n).exists(_.transparent) && {
          val f = new NbE.Fuel()
          val ev = NbE.buildEvalEnv(kernelEnv, localCtx, f)
          NbE.areConvertible(kernelEnv, depth, NbE.evaluate(kernelEnv, ev, a, f), NbE.evaluate(kernelEnv, ev, b, f), f)
        }
      case _ => false
    }
    if (lArgs.nonEmpty && lArgs.length == rArgs.length && sameFoldedHead(lHead, rHead)) {
      val waitingBefore = postponed
      val allMatched = attempt[Boolean](identity)(boundary {
        for ((la, ra) <- lArgs.zip(rArgs)) {
          unify(kernelEnv, localCtx, la, ra, allowSubtyping = false) match {
            case Right(()) => ()
            case Left(_)   => break(false)
          }
        }
        // An argument that waits may be solved by a later one, as the type of an equality is by its sides.
        // Prefer unfolding to a guess that is not settled yet.
        (postponed eq waitingBefore) || {
          postponed = postponed.dropRight(waitingBefore.length)
          val settled = solvePostponed(kernelEnv).isRight
          postponed = waitingBefore
          settled
        }
      })
      if (allMatched) return Right(())
    }

    val fuel = new NbE.Fuel()
    val evalEnv = NbE.buildEvalEnv(kernelEnv, localCtx, fuel)
    val leftVal = NbE.evaluate(kernelEnv, evalEnv, leftZonked, fuel)
    val rightVal = NbE.evaluate(kernelEnv, evalEnv, rightZonked, fuel)

    unifyValues(kernelEnv, depth, leftVal, rightVal, allowSubtyping, fuel)
  }

  private def unifyValues(
    kernelEnv: KernelEnv,
    depth: Int,
    left: Value,
    right: Value,
    allowSubtyping: Boolean,
    fuel: NbE.Fuel
  ): Either[String, Unit] = {
    // Check if either side is a bare unsolved metavariable
    (left, right) match {
      case (Value.VNeutral(NeutralHead.NConst(metaName), Nil), other) if MetaContext.isMeta(metaName) =>
        val id = MetaContext.parseMetaId(metaName).get
        entries.get(id).flatMap(_.solution) match {
          case Some(_) =>
            // Already solved in meantime; re-check via quoted
            val qLeft = zonk(Term.Const(metaName), depth)
            val qRight = zonk(NbE.quote(kernelEnv, depth, other, fuel), depth)
            unifyQuoted(kernelEnv, depth, qLeft, qRight, allowSubtyping, fuel)
          case None =>
            solveMeta(id, depth, NbE.quote(kernelEnv, depth, other, fuel))
        }

      case (other, Value.VNeutral(NeutralHead.NConst(metaName), Nil)) if MetaContext.isMeta(metaName) =>
        val id = MetaContext.parseMetaId(metaName).get
        entries.get(id).flatMap(_.solution) match {
          case Some(_) =>
            val qLeft = zonk(NbE.quote(kernelEnv, depth, other, fuel), depth)
            val qRight = zonk(Term.Const(metaName), depth)
            unifyQuoted(kernelEnv, depth, qLeft, qRight, allowSubtyping, fuel)
          case None =>
            solveMeta(id, depth, NbE.quote(kernelEnv, depth, other, fuel))
        }

      case (Value.VNeutral(NeutralHead.NConst(name), _), _) if isSolvedMeta(name) =>
        unifyQuoted(kernelEnv, depth, zonk(NbE.quote(kernelEnv, depth, left, fuel), depth), zonk(NbE.quote(kernelEnv, depth, right, fuel), depth), allowSubtyping, fuel)
      case (_, Value.VNeutral(NeutralHead.NConst(name), _)) if isSolvedMeta(name) =>
        unifyQuoted(kernelEnv, depth, zonk(NbE.quote(kernelEnv, depth, left, fuel), depth), zonk(NbE.quote(kernelEnv, depth, right, fuel), depth), allowSubtyping, fuel)

      case (Value.VNeutral(NeutralHead.NConst(name), spine), other) if isOpenMeta(name) && !hasHead(other, name) =>
        solveApplied(kernelEnv, depth, name, spine, left, other, left, right, allowSubtyping, fuel)
      case (other, Value.VNeutral(NeutralHead.NConst(name), spine)) if isOpenMeta(name) && !hasHead(other, name) =>
        solveApplied(kernelEnv, depth, name, spine, right, other, left, right, allowSubtyping, fuel)

      case (Value.VSort(s1), Value.VSort(s2)) =>
        if (s1 == s2 || (allowSubtyping && s1.leq(s2))) Right(())
        else Left(s"Sort mismatch: $s1 vs $s2")

      case (Value.VZType, Value.VZType) => Right(())

      case (Value.VZLit(v1), Value.VZLit(v2)) =>
        if (v1 == v2) Right(()) else Left(s"Integer literal mismatch: ${v1}z vs ${v2}z")

      case (Value.VStrType, Value.VStrType) => Right(())

      case (Value.VStrLit(s1), Value.VStrLit(s2)) =>
        if (s1 == s2) Right(()) else Left(s"""String literal mismatch: "$s1" vs "$s2"""")

      case (Value.VPi(_, dom1, cod1), Value.VPi(_, dom2, cod2)) =>
        for {
          _ <- unifyValues(kernelEnv, depth, dom1, dom2, allowSubtyping = false, fuel)
          freshVar = Value.VNeutral(NeutralHead.NVar(depth), Nil)
          _ <- unifyValues(
            kernelEnv,
            depth + 1,
            NbE.applyClosure(kernelEnv, cod1, freshVar, fuel),
            NbE.applyClosure(kernelEnv, cod2, freshVar, fuel),
            allowSubtyping = allowSubtyping,
            fuel
          )
        } yield ()

      case (Value.VLam(_, _, body1), Value.VLam(_, _, body2)) =>
        val freshVar = Value.VNeutral(NeutralHead.NVar(depth), Nil)
        unifyValues(
          kernelEnv,
          depth + 1,
          NbE.applyClosure(kernelEnv, body1, freshVar, fuel),
          NbE.applyClosure(kernelEnv, body2, freshVar, fuel),
          allowSubtyping = false,
          fuel
        )

      case (Value.VLam(_, _, body1), other) =>
        val freshVar = Value.VNeutral(NeutralHead.NVar(depth), Nil)
        unifyValues(
          kernelEnv,
          depth + 1,
          NbE.applyClosure(kernelEnv, body1, freshVar, fuel),
          NbE.applyValue(kernelEnv, other, freshVar, fuel),
          allowSubtyping = false,
          fuel
        )

      case (other, Value.VLam(_, _, body2)) =>
        val freshVar = Value.VNeutral(NeutralHead.NVar(depth), Nil)
        unifyValues(
          kernelEnv,
          depth + 1,
          NbE.applyValue(kernelEnv, other, freshVar, fuel),
          NbE.applyClosure(kernelEnv, body2, freshVar, fuel),
          allowSubtyping = false,
          fuel
        )

      case (Value.VInd(n1, args1), Value.VInd(n2, args2)) if n1 == n2 && args1.length == args2.length =>
        unifyValueLists(kernelEnv, depth, args1, args2, fuel)

      case (Value.VCtor(i1, c1, args1), Value.VCtor(i2, c2, args2))
          if i1 == i2 && c1 == c2 && args1.length == args2.length =>
        if (kernelEnv.inductives.get(i1).exists(_.sort == Sort.Prop)) Right(())
        else unifyValueLists(kernelEnv, depth, args1, args2, fuel)

      case (Value.VNeutral(h1, sp1), Value.VNeutral(h2, sp2))
          if sp1.length == sp2.length && sameHead(kernelEnv, depth, h1, h2, fuel) =>
        unifySpines(kernelEnv, depth, sp1, sp2, fuel) match {
          case Right(()) => Right(())
          case Left(innerErr) =>
            if (NbE.areConvertible(kernelEnv, depth, left, right, fuel)) Right(())
            else Left(s"Neutral spine mismatch: $innerErr")
        }

      case _ =>
        if (
          if (allowSubtyping) NbE.isSubtype(kernelEnv, depth, left, right, fuel)
          else NbE.areConvertible(kernelEnv, depth, left, right, fuel)
        ) Right(())
        else {
          val q1 = NbE.quote(kernelEnv, depth, left, fuel)
          val q2 = NbE.quote(kernelEnv, depth, right, fuel)
          Left(s"Cannot unify '${Pretty.show(q1)}' with '${Pretty.show(q2)}'")
        }
    }
  }

  private def metaOf(name: String): Option[MetaEntry] = MetaContext.parseMetaId(name).flatMap(entries.get)
  private def isSolvedMeta(name: String): Boolean = metaOf(name).exists(_.solution.isDefined)
  private def isOpenMeta(name: String): Boolean = metaOf(name).exists(_.solution.isEmpty)
  private def hasHead(value: Value, name: String): Boolean = value match {
    case Value.VNeutral(NeutralHead.NConst(other), _) => other == name
    case _                                            => false
  }

  /** Unify `?m(arguments)` with `other`. `left` and `right` are the same two values in their original order. */
  private def solveApplied(
    kernelEnv: KernelEnv,
    depth: Int,
    name: String,
    spine: List[Eliminator],
    applied: Value,
    other: Value,
    left: Value,
    right: Value,
    allowSubtyping: Boolean,
    fuel: NbE.Fuel
  ): Either[String, Unit] = {
    val entry = metaOf(name).get
    val levels = spine.collect { case Eliminator.EApp(Value.VNeutral(NeutralHead.NVar(level), Nil)) => level }
    val rhs = zonk(NbE.quote(kernelEnv, depth, other, fuel), depth)
    val solution =
      if (levels.length != spine.length || levels.distinct.length != levels.length) None
      else abstractVariables(kernelEnv, entry, levels, rhs, depth)
    solution match {
      case Some(term) =>
        solve(entry, term)
        Right(())
      case None =>
        def show(v: Value) = Pretty.show(zonk(NbE.quote(kernelEnv, depth, v, fuel), depth))
        val reason = s"Cannot determine a function for '${show(applied)}' from '${show(other)}'"
        postponed = Postponed(depth, NbE.quote(kernelEnv, depth, left, fuel), NbE.quote(kernelEnv, depth, right, fuel), allowSubtyping, reason) :: postponed
        Right(())
    }
  }

  /** The function that gives `rhs` when it is applied to the variables at `levels`, in the scope of `entry`. */
  private def abstractVariables(kernelEnv: KernelEnv, entry: MetaEntry, levels: List[Int], rhs: Term, depth: Int): Option[Term] = {
    val scope = entry.creationDepth
    val count = levels.length
    val free = Term.referencedConsts(rhs).flatMap(metaOf)
    var inScope = !free.exists(m => m.id == entry.id || m.creationDepth > scope)
    val body = Holes.rewrite(rhs, 0) {
      case (Term.Var(i), inner) if i >= inner =>
        val level = depth - 1 - (i - inner)
        val position = levels.indexOf(level)
        if (position >= 0) Some(Term.Var(inner + count - 1 - position))
        else {
          if (level >= scope) inScope = false
          Some(Term.Var(inner + count + scope - 1 - level))
        }
      case _ => None
    }
    // The type of the metavariable gives the types of the parameters.
    def parameters(ty: Term, at: Int, left: Int): Option[List[(String, Term)]] =
      if (left == 0) Some(Nil)
      else {
        val variables = (0 until at).toList.reverse.map(level => Value.VNeutral(NeutralHead.NVar(level), Nil))
        val fuel = new NbE.Fuel()
        NbE.quote(kernelEnv, at, NbE.evaluate(kernelEnv, variables, zonk(ty, at), fuel), fuel) match {
          case Term.Pi(name, domain, codomain) => parameters(codomain, at + 1, left - 1).map((name, domain) :: _)
          case _                               => None
        }
      }
    if (!inScope) None
    else parameters(entry.expectedType, scope, count).map(_.foldRight(body) { case ((name, domain), inner) =>
      inner match {
        case Term.App(f, Term.Var(0)) if !Term.freeVarOccurs(f, 0) => Term.shift(f, -1)
        case _                                                     => Term.Lam(if (name == "_") "x" else name, domain, inner)
      }
    })
  }

  private def unifyQuoted(
    kernelEnv: KernelEnv,
    depth: Int,
    left: Term,
    right: Term,
    allowSubtyping: Boolean,
    fuel: NbE.Fuel
  ): Either[String, Unit] = {
    val evalEnv = (0 until depth).toList.reverse.map(lvl => Value.VNeutral(NeutralHead.NVar(lvl), Nil))
    val v1 = NbE.evaluate(kernelEnv, evalEnv, left, fuel)
    val v2 = NbE.evaluate(kernelEnv, evalEnv, right, fuel)
    unifyValues(kernelEnv, depth, v1, v2, allowSubtyping, fuel)
  }

  private def sameHead(
    kernelEnv: KernelEnv,
    depth: Int,
    h1: NeutralHead,
    h2: NeutralHead,
    fuel: NbE.Fuel
  ): Boolean = (h1, h2) match {
    case (NeutralHead.NVar(a), NeutralHead.NVar(b))     => a == b
    case (NeutralHead.NConst(a), NeutralHead.NConst(b)) => a == b
    case (NeutralHead.NFix(_, i1, _, _), NeutralHead.NFix(_, i2, _, _)) =>
      i1 == i2 && NbE.areConvertible(kernelEnv, depth, Value.VNeutral(h1, Nil), Value.VNeutral(h2, Nil), fuel)
    case (NeutralHead.NMutualFix(_, s1), NeutralHead.NMutualFix(_, s2)) =>
      s1 == s2 && NbE.areConvertible(kernelEnv, depth, Value.VNeutral(h1, Nil), Value.VNeutral(h2, Nil), fuel)
    case _ => false
  }

  private def unifyValueLists(
    kernelEnv: KernelEnv,
    depth: Int,
    lefts: List[Value],
    rights: List[Value],
    fuel: NbE.Fuel
  ): Either[String, Unit] = boundary {
    for ((l, r) <- lefts.zip(rights)) {
      unifyValues(kernelEnv, depth, l, r, allowSubtyping = false, fuel) match {
        case Left(err) => break(Left(err))
        case Right(()) => ()
      }
    }
    Right(())
  }

  private def unifySpines(
    kernelEnv: KernelEnv,
    depth: Int,
    sp1: List[Eliminator],
    sp2: List[Eliminator],
    fuel: NbE.Fuel
  ): Either[String, Unit] = boundary {
    for ((e1, e2) <- sp1.zip(sp2)) {
      (e1, e2) match {
        case (Eliminator.EApp(a1), Eliminator.EApp(a2)) =>
          unifyValues(kernelEnv, depth, a1, a2, allowSubtyping = false, fuel) match {
            case Left(err) => break(Left(err))
            case Right(()) => ()
          }
        case _ =>
          break(Left("Cannot unify match eliminators"))
      }
    }
    Right(())
  }

  private def solveMeta(id: Int, currentDepth: Int, rhsRaw: Term): Either[String, Unit] = {
    val rhs = zonk(rhsRaw, currentDepth)
    val metaName = MetaContext.metaName(id)
    if (rhs == Term.Const(metaName)) return Right(())
    if (Term.referencedConsts(rhs).contains(metaName)) {
      return Left(s"Occurs check failed for metavariable ?$id in '${Pretty.show(rhs)}'")
    }
    entries.get(id) match {
      // A term can still name a metavariable of an earlier step, which this store cannot solve.
      case None => Left(s"Metavariable ?$id belongs to an earlier step")
      case Some(entry) =>
        val delta = currentDepth - entry.creationDepth
        if (delta < 0) Left(s"Metavariable ?$id escaped its scope")
        else if ((0 until delta).exists(i => Term.freeVarOccurs(rhs, i))) {
          // The solution must not reference local variables bound inside `delta` (indices 0 .. delta - 1)
          Left(s"Scope escape: cannot solve ?$id with term '${Pretty.show(rhs)}' referencing inner binders")
        } else {
          solve(entry, lift(if (delta > 0) Term.shift(rhs, -delta, delta) else rhs, entry.creationDepth))
          Right(())
        }
    }
  }
}

object MetaContext {
  private val Prefix = "$meta_"

  def metaName(id: Int): String = s"$Prefix$id"

  def isMeta(name: String): Boolean = name.startsWith(Prefix)

  private[elab] def metaId(meta: Term): Int = meta match {
    case Term.Const(name) => parseMetaId(name).get
    case _ => throw new IllegalArgumentException("not a metavariable")
  }

  def mentionsMeta(term: Term): Boolean = Term.referencedConsts(term).exists(isMeta)

  def parseMetaId(name: String): Option[Int] =
    if (name.startsWith(Prefix)) name.substring(Prefix.length).toIntOption
    else None
}
