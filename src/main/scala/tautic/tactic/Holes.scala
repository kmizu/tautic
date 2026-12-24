package tautic.tactic

import tautic.kernel.*

/**
 * Terms with holes: the data behind a partial proof.
 *
 * A hole stands for the proof of an open goal. It is written as a constant applied to every
 * variable of the goal's context, outermost first, so that shifting and substitution on the
 * surrounding term also reach the context in which the hole will be filled. Holes never reach
 * the kernel: `ProofState.buildProofTerm` fills them all first.
 */
object Holes {
  /** The hole for goal `id`, used where the context has the `depth` variables of the goal. */
  def hole(id: Int, depth: Int, name: String = ""): Term =
    Term.apps(Term.Const(s"?$name#$id/$depth"), (depth - 1 to 0 by -1).toList.map(Term.Var(_)))

  private def parse(name: String): Option[(Int, Int)] =
    if (!name.startsWith("?")) None
    else name.drop(name.lastIndexOf('#') + 1).split('/') match {
      case Array(id, depth) => id.toIntOption.zip(depth.toIntOption)
      case _                => None
    }

  /** The goals whose holes occur in a term. */
  def ids(term: Term): Set[Int] = Term.referencedConsts(term).flatMap(parse(_).map(_._1))

  /** Replace every hole that `solution` answers. An answer is stated in the context of its goal. */
  def fill(term: Term)(solution: Int => Option[Term]): Term =
    replace(term) { (id, args) => solution(id).map(instantiate(_, args)) }

  /** Replace holes, given their goal and the terms for the goal's context, outermost first. */
  def replace(term: Term)(f: (Int, List[Term]) => Option[Term]): Term =
    rewrite(term, 0) { (t, _) =>
      Term.splitApps(t) match {
        case (Term.Const(name), args) =>
          for {
            (id, depth) <- parse(name)
            (own, extra) = args.splitAt(depth)
            filled <- f(id, own)
          } yield Term.apps(filled, extra.map(replace(_)(f)))
        case _ => None
      }
    }

  /** Put `args`, outermost first, in place of the variables of a term. */
  private def instantiate(term: Term, args: List[Term]): Term = {
    val shift = args.lastOption match {
      case Some(Term.Var(k)) => k
      case _                 => 0
    }
    val depth = args.length
    val isShift = args.zipWithIndex.forall { case (arg, i) => arg == Term.Var(depth - 1 - i + shift) }
    if (isShift) Term.shift(term, shift)
    else {
      val byIndex = args.reverse.toVector
      rewrite(term, 0) {
        case (Term.Var(i), inner) if i >= inner => Some(Term.shift(byIndex(i - inner), inner))
        case _                                  => None
      }
    }
  }

  /**
   * Replace the outermost subterms that `f` answers, given the number of binders around them.
   * Parts without a replacement keep their identity.
   */
  def rewrite(term: Term, depth: Int)(f: (Term, Int) => Option[Term]): Term = {
    def go(t: Term, d: Int): Term = f(t, d).getOrElse {
      val result = t match {
        case Term.USort(_) | Term.Var(_) | Term.Const(_) | Term.Ind(_) | Term.Ctor(_, _) | Term.ZType |
            Term.ZLit(_) | Term.StrType | Term.StrLit(_) => t
        case Term.ZOp(op, args)      => Term.ZOp(op, args.map(go(_, d)))
        case Term.StrOp(op, args)    => Term.StrOp(op, args.map(go(_, d)))
        case Term.ZFarkas(p, w1, w2) =>
          def witness(w: ZFarkasTerm) = w.copy(hypProof = go(w.hypProof, d))
          Term.ZFarkas(go(p, d), w1.map(witness), w2.map(witness))
        case Term.Pi(n, dom, cod)  => Term.Pi(n, go(dom, d), go(cod, d + 1))
        case Term.Lam(n, dom, b)   => Term.Lam(n, go(dom, d), go(b, d + 1))
        case Term.App(fn, arg)     => Term.App(go(fn, d), go(arg, d))
        case Term.Let(n, ty, v, b) => Term.Let(n, go(ty, d), go(v, d), go(b, d + 1))
        case Term.Match(ind, params, motive, scrutinee, branches) =>
          Term.Match(ind, params.map(go(_, d)), go(motive, d), go(scrutinee, d),
            branches.map(b => b.copy(body = go(b.body, d + b.arity))))
        case Term.Fix(n, arg, ty, b)    => Term.Fix(n, arg, go(ty, d), go(b, d + 1))
        case Term.MutualFix(defs, main) =>
          Term.MutualFix(defs.map(m => m.copy(ty = go(m.ty, d), body = go(m.body, d + defs.length))), main)
      }
      if (result == t) t else result
    }
    go(term, depth)
  }

  /**
   * State a hole's type as a closed constant, so that the kernel can check a partial proof.
   * Variables with a value become `let`, since the statement may rely on the value.
   */
  private[tactic] def closedType(goal: ProofGoal): Term =
    goal.localCtx.entries.foldLeft(goal.targetType) { (body, entry) =>
      entry.value match {
        case Some(value) => Term.Let(entry.name, entry.ty, value, body)
        case None        => Term.Pi(entry.name, entry.ty, body)
      }
    }
}
