package tautic.elab

import tautic.kernel.*
import tautic.util.{Diagnostic, Span}

/**
 * Finds the arguments that `using` parameters leave out.
 *
 * The result is an ordinary term, which the kernel checks like one that is written down.
 * A value in scope wins over a `given`, and the innermost one wins. A field of a value in scope
 * counts too, so that a `Group` provides its `Monoid`. Two matching `given`s are an error.
 */
private[tautic] object Instances {
  private val maxDepth = 12

  private enum Found {
    case One(term: Term)
    case Missing(goal: Term)
    case Several(goal: Term, names: List[String])
    case Unknown
  }

  /** The trait that a type is an instance of. */
  def traitOf(env: ElabEnv, ty: Term): Option[String] = Term.splitApps(ty)._1 match {
    case Term.Ind(name) if env.traits(name) => Some(name)
    case _ => None
  }

  /** The value that a `using` parameter of type `goal` gets in `ctx`. */
  def summon(env: ElabEnv, ctx: LocalCtx, goal: Term): Option[Term] =
    find(env, new MetaContext(), ctx, goal, 0) match {
      case Found.One(term) => Some(term)
      case _ => None
    }

  /** Remember that `expr`, which has just been read, left arguments out. */
  def locate(metas: MetaContext, span: Span): Unit =
    metas.wanted.iterator.map(_._1).takeWhile(!metas.wantedAt.contains(_)).foreach(metas.wantedAt(_) = span)

  /** Solve each omitted argument whose type is known by now. */
  def solveKnown(env: ElabEnv, metas: MetaContext): Unit =
    if (metas.wanted.nonEmpty) {
      metas.wanted = metas.wanted.filterNot { (id, ctx) =>
        metas.isSolved(id) || (find(env, metas, ctx, goalOf(metas, id, ctx), 0) match {
          case Found.One(term) => assign(env, metas, ctx, id, term)
          case _ => false
        })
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
      find(env, metas, ctx, goalOf(metas, id, ctx), 0) match {
        case Found.Missing(goal) => Some(Diagnostic(Diagnostic.Severity.Error, "E122", s"No given value of type '${show(goal)}'", at,
          hint = Some(s"Declare 'given name: ${show(goal)}', or add a parameter '(using name: ${show(goal)})'")))
        case Found.Several(goal, names) => Some(Diagnostic(Diagnostic.Severity.Error, "E123",
          s"Several given values have type '${show(goal)}': ${names.mkString(", ")}", at,
          hint = Some(s"Write the one to use in brackets after the type arguments, as in f[A, ${names.head}](x)")))
        case _ => None
      }
    }.collectFirst { case Some(d) => d }.toLeft(())
  }

  private def goalOf(metas: MetaContext, id: Int, ctx: LocalCtx): Term =
    metas.zonk(metas.getEntry(id).get.expectedType, ctx.depth)

  private def assign(env: ElabEnv, metas: MetaContext, ctx: LocalCtx, id: Int, term: Term): Boolean =
    metas.unify(env.kernelEnv, ctx, Term.Const(MetaContext.metaName(id)), term).isRight

  private def find(env: ElabEnv, metas: MetaContext, ctx: LocalCtx, goal: Term, depth: Int): Found =
    // An unsolved type argument could match any instance, so wait until it is known.
    if (MetaContext.mentionsMeta(goal)) Found.Unknown
    else if (depth > maxDepth) Found.Missing(goal)
    else local(env, metas, ctx, goal).map(Found.One(_)).getOrElse {
      val tries = env.givens.filter(g => traitOf(env, result(env.kernelEnv.defs(g).ty)) == traitOf(env, goal))
        .map(g => g -> global(env, metas, ctx, g, goal, depth))
      tries.collect { case (g, one: Found.One) => g -> one } match {
        case List((_, one)) => one
        case Nil => tries.collectFirst { case (_, Found.Missing(inner)) if inner != goal => Found.Missing(inner) }.getOrElse(Found.Missing(goal))
        case many => Found.Several(goal, many.map(_._1).sorted)
      }
    }

  private def result(ty: Term): Term = ty match {
    case Term.Pi(_, _, cod) => result(cod)
    case _ => ty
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

  private def global(env: ElabEnv, metas: MetaContext, ctx: LocalCtx, name: String, goal: Term, depth: Int): Found =
    metas.trial[Found](_.isInstanceOf[Found.One]) {
      var term: Term = Term.Const(name)
      var ty = env.kernelEnv.defs(name).ty
      val needs = List.newBuilder[(Term, Term)]
      for (_ <- 0 until env.implicitParamCounts.getOrElse(name, 0)) ty match {
        case Term.Pi(param, dom, cod) =>
          val meta = metas.freshMeta(ctx.depth, dom, Some(param))
          if (traitOf(env, dom).nonEmpty) needs += meta -> dom
          term = Term.App(term, meta)
          ty = Term.subst(cod, 0, meta)
        case _ => ()
      }
      if (metas.unify(env.kernelEnv, ctx, ty, goal).isLeft) Found.Missing(goal)
      else needs.result().foldLeft[Found](Found.One(term)) {
        case (Found.One(t), (meta, need)) => find(env, metas, ctx, metas.zonk(need, ctx.depth), depth + 1) match {
          case Found.One(inner) if metas.unify(env.kernelEnv, ctx, meta, inner).isRight => Found.One(t)
          case Found.One(_) => Found.Missing(goal)
          case other => other
        }
        case (failed, _) => failed
      } match {
        case Found.One(t) => Found.One(metas.zonk(t, ctx.depth))
        case other => other
      }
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
