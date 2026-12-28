package tautic.elab

import tautic.kernel.*
import tautic.syntax.LocalNames
import tautic.util.{Diagnostic, Span}

/**
 * Finds the arguments that `using` parameters leave out.
 *
 * Only a value in scope counts: a parameter or a `val` of the wanted type, the innermost one first, or a field of
 * one, so that a `Group` provides its `Monoid`. A `given` of a file is never searched for, so what a call means
 * does not depend on the imports. The result is an ordinary term, which the kernel checks like one that is written down.
 */
private[tautic] object Instances {
  private val maxDepth = 12

  /** The trait that a type is an instance of. */
  def traitOf(env: ElabEnv, ty: Term): Option[String] = Term.splitApps(ty)._1 match {
    case Term.Ind(name) if env.traits(name) => Some(name)
    case _ => None
  }

  /** The value of type `goal` for a tactic: one in scope, or else the only `given` of exactly this type. */
  def summon(env: ElabEnv, ctx: LocalCtx, goal: Term): Option[Term] = {
    val metas = new MetaContext()
    local(env, metas, ctx, goal).orElse(named(env, metas, ctx, goal) match {
      case List(one) => Some(Term.Const(one))
      case _ => None
    })
  }

  /** Remember that `expr`, which has just been read, left arguments out. */
  def locate(metas: MetaContext, span: Span): Unit =
    metas.wanted.iterator.map(_._1).takeWhile(!metas.wantedAt.contains(_)).foreach(metas.wantedAt(_) = span)

  /** Solve each omitted argument whose type is known by now. */
  def solveKnown(env: ElabEnv, metas: MetaContext): Unit =
    if (metas.wanted.nonEmpty) {
      metas.wanted = metas.wanted.filterNot { (id, ctx) =>
        metas.isSolved(id) || known(metas, id, ctx).flatMap(local(env, metas, ctx, _))
          .exists(term => metas.unify(env.kernelEnv, ctx, Term.Const(MetaContext.metaName(id)), term).isRight)
      }
    }

  /** Solve the rest at the end of a declaration, or say which argument is missing. */
  def solveAll(env: ElabEnv, metas: MetaContext, span: Span): Either[Diagnostic, Unit] = {
    var before = -1
    while (metas.wanted.nonEmpty && metas.wanted.size != before) {
      before = metas.wanted.size
      solveKnown(env, metas)
    }
    metas.wanted.reverse.iterator.map { (id, ctx) =>
      val at = metas.wantedAt.getOrElse(id, span)
      def show(t: Term) = Term.splitApps(metas.zonk(t, ctx.depth)) match {
        case (head, Nil) => Pretty.show(head, ctx.names)
        case (head, args) => s"${Pretty.show(head, ctx.names)}[${args.map(Pretty.show(_, ctx.names)).mkString(", ")}]"
      }
      known(metas, id, ctx).map { goal =>
        val advice = named(env, metas, ctx, goal) match {
          case Nil => s"Pass one as in f(using value)(x), or add a parameter '(using name: ${show(goal)})'"
          case names => s"Write 'f(using ${LocalNames.readable(names.min)})(x)' to choose ${names.map(n => s"'${LocalNames.readable(n)}'").sorted.mkString(" or ")}"
        }
        Diagnostic(Diagnostic.Severity.Error, "E122", s"No value of type '${show(goal)}' is in scope", at, hint = Some(advice))
      }
    }.collectFirst { case Some(d) => d }.toLeft(())
  }

  /** The type of an omitted argument. An unsolved type argument could match any value, so it has to wait. */
  private def known(metas: MetaContext, id: Int, ctx: LocalCtx): Option[Term] =
    Some(metas.zonk(metas.getEntry(id).get.expectedType, ctx.depth)).filterNot(MetaContext.mentionsMeta)

  /** The `given`s without parameters that have the type `goal`. */
  private def named(env: ElabEnv, metas: MetaContext, ctx: LocalCtx, goal: Term): List[String] =
    env.givens.filter { g =>
      val ty = env.kernelEnv.defs(g).ty
      traitOf(env, ty).nonEmpty && traitOf(env, ty) == traitOf(env, goal) &&
        metas.trial[Boolean](_ => false)(metas.unify(env.kernelEnv, ctx, ty, goal).isRight)
    }

  private def local(env: ElabEnv, metas: MetaContext, ctx: LocalCtx, goal: Term): Option[Term] =
    (0 until ctx.depth).iterator.flatMap { i =>
      val ty = metas.zonk(ctx.lookupType(i).get, ctx.depth)
      traitOf(env, ty).iterator.flatMap(_ => parts(env, ctx, Term.Var(i), ty, 0))
    }.collectFirst { case (term, ty) if !MetaContext.mentionsMeta(ty) &&
        metas.attempt[Boolean](identity)(metas.unify(env.kernelEnv, ctx, ty, goal).isRight) => term }

  /** A value of a trait and, after it, the values of traits in its fields. */
  private def parts(env: ElabEnv, ctx: LocalCtx, term: Term, ty: Term, depth: Int): Iterator[(Term, Term)] = {
    val inner = Term.splitApps(ty) match {
      case (Term.Ind(name), params) if env.traits(name) && depth < maxDepth =>
        env.recordFields(name).iterator.flatMap(f => Records.project(env, term, name, params, f))
          .filter((_, t) => traitOf(env, t).nonEmpty).flatMap((p, t) => parts(env, ctx, p, t, depth + 1))
      case _ => Iterator.empty
    }
    Iterator.single((term, ty)) ++ inner
  }
}

private[tautic] object Records {
  /** `value.field` and its type, for a value of the record `name` with these type arguments. */
  def project(env: ElabEnv, value: Term, name: String, params: List[Term], field: String): Option[(Term, Term)] = {
    val fields = env.recordFields.getOrElse(name, Nil)
    val index = fields.indexOf(field)
    Option.when(index >= 0) {
      val ind = env.kernelEnv.inductives(name)
      val ctor = ind.constructors.head
      // A field type can refer to earlier fields, so the motive reads them from the value that it abstracts.
      def read(i: Int, of: Term, args: List[Term]): Term = Term.Match(name, args,
        Term.Lam("_s", Term.apps(Term.Ind(name), args), typeOf(i, Term.Var(0), args.map(Term.shift(_, 1)))), of,
        List(MatchBranch(ctor.name, fields, Term.Var(fields.length - 1 - i))))
      def typeOf(i: Int, of: Term, args: List[Term]): Term = {
        val ty = ind.instantiateFields(ctor, args)(i).ty
        Term.substMany(ty, List.tabulate(i)(k => if (Term.freeVarOccurs(ty, i - 1 - k)) read(k, of, args) else Term.StrType))
      }
      (read(index, value, params), typeOf(index, value, params))
    }
  }
}
