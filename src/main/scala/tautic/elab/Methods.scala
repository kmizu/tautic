package tautic.elab

import tautic.kernel.*
import tautic.platform.Path
import tautic.syntax.*
import tautic.util.{Diagnostic, Span}

/** A function that `value.name(…)` calls for values of one type. `receiver` is the place of the value among the arguments.
  * A project can replace a method of the standard library.
  */
private[tautic] final case class Method(function: String, receiver: Int, standard: Boolean)

/**
 * Functions with the same short name for different types: `@method(map) def mapOption…`.
 *
 * `option.map(f)` calls `mapOption(f, option)`. `do` and `yield` use the methods `bind` and `pure`, so that one
 * file can have blocks over several types. A function that is called `map` itself and takes the type first goes before a method.
 */
private[tautic] object Methods {
  type Table = Map[(String, String), Method]

  /** The name of the type, without its arguments. */
  private def head(ty: Term): Option[String] = Term.splitApps(ty)._1 match {
    case Term.Ind(name) => Some(Universes.base(name))
    case Term.ZType => Some("BigInt")
    case Term.StrType => Some("String")
    case _ => None
  }

  /** The name of a type in this context, looking through definitions. */
  def typeName(env: ElabEnv, metaCtx: MetaContext, localCtx: LocalCtx, ty: Term): Option[String] = {
    val known = metaCtx.zonk(ty, localCtx.depth)
    head(known).orElse(head(NbE.normalize(env.kernelEnv, localCtx, known)))
  }

  private def explicit(env: ElabEnv, function: String): Option[(List[Term], Term)] =
    env.kernelEnv.lookupConstType(function).map { ty =>
      def split(t: Term, params: List[Term]): (List[Term], Term) = t match {
        case Term.Pi(_, domain, codomain) => split(codomain, domain :: params)
        case result => (params.reverse, result)
      }
      val (params, result) = split(ty, Nil)
      (params.drop(env.implicitParamCounts.getOrElse(function, 0)), result)
    }

  /** The method that an operator calls if the type on its left has it. */
  def ofOperator(op: String): Option[String] = op match {
    case "+" => Some("plus")
    case "-" => Some("minus")
    case "*" => Some("times")
    case "/" => Some("div")
    case "%" => Some("mod")
    case _ => None
  }

  /** The name of the type that a method returns. */
  def resultType(env: ElabEnv, ty: String, method: String): Option[String] =
    env.methods.get((ty, method)).flatMap(m => explicit(env, m.function)).flatMap((_, result) => head(result))

  /** Adds the methods that the annotations of a checked declaration name. */
  def register(env: ElabEnv, decl: TopDecl): Either[Diagnostic, ElabEnv] = {
    val functions = decl match {
      case d: TopDecl.DefDecl => List(d)
      case d: TopDecl.MutualDecl => d.declarations
      case _ => Nil
    }
    val start: Either[Diagnostic, ElabEnv] = Right(env)
    functions.flatMap(d => d.annotations.filter(_.name == "method").map(d -> _)).foldLeft(start) { case (done, (d, note)) =>
      def wrong(message: String) = Left(Diagnostic(Diagnostic.Severity.Error, "E078", message, note.span,
        hint = Some("Write '@method(name)' when the first parameter is the value before the dot, or '@method(name, parameter)'")))
      done.flatMap { current =>
        val names = note.args.collect { case SurfaceExpr.VarExpr(name, _) => LocalNames.written(name) }
        val (params, result) = explicit(current, d.name).getOrElse((Nil, Term.USort(Sort.Prop)))
        val place = names.drop(1).headOption.fold(0)(p => d.valueParams.indexWhere(_.name == p))
        if (names.length != note.args.length || names.isEmpty || names.length > 2) wrong("'@method' takes the name of the method")
        else if (place < 0) wrong(s"'${LocalNames.readable(d.name)}' has no parameter '${names(1)}'")
        else {
          // `pure` has no value to start from. The type that it makes selects it.
          val subject = if (names.head == "pure") Some(result) else params.lift(place)
          subject.flatMap(head) match {
            case None => wrong(s"A method belongs to a type such as an enum or a case class, and this ${if (names.head == "pure") "result" else "parameter"} has none")
            case Some(ty) => current.methods.get((ty, names.head)) match {
              case Some(other) if other.function != d.name && other.standard == standard(env, note.span) =>
                wrong(s"'${LocalNames.readable(ty)}' already has the method '${names.head}': ${LocalNames.readable(other.function)}")
              case _ => Right(current.copy(methods = current.methods + ((ty, names.head) -> Method(d.name, place, standard(env, note.span)))))
            }
          }
        }
      }
    }
  }

  private def standard(env: ElabEnv, at: Span): Boolean =
    env.importedFrom.get("Prelude").exists(_.getParent == Path.of(at.file).toAbsolutePath.normalize().getParent)

  def named(env: ElabEnv, name: String): Boolean = env.methods.keysIterator.exists(_._2 == name)

  /** The method of a type, unless a visible function of that name already starts with this type. */
  def find(env: ElabEnv, ty: String, name: String): Option[Method] =
    env.methods.get((ty, name)).filterNot(_ => ofFunction(env, name).contains(ty))

  private def ofFunction(env: ElabEnv, name: String): Option[String] =
    explicit(env, env.names.global(name)).flatMap((params, result) => if (name == "pure") Some(result) else params.headOption).flatMap(head)

  def call(method: Method, receiver: SurfaceExpr, args: List[SurfaceExpr], at: Span, span: Span): SurfaceExpr = {
    val (before, after) = args.splitAt(method.receiver)
    SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(method.function, at), before ++ (receiver :: after), span)
  }

  /** The value before the dot, elaborated once, and the method for its type. */
  def select(env: ElabEnv, metaCtx: MetaContext, localCtx: LocalCtx, receiver: SurfaceExpr, name: String): Option[(Method, SurfaceExpr, ElabEnv)] =
    if (!named(env, name)) None
    else metaCtx.trial[Option[(Method, SurfaceExpr, ElabEnv)]](_.nonEmpty) {
      for {
        (term, ty, next) <- Elaborator.inferExpr(env, metaCtx, localCtx, receiver).toOption
        owner <- typeName(next, metaCtx, localCtx, ty)
        if !next.recordFields.get(owner).exists(_.contains(name))
        method <- find(next, owner, name)
      } yield (method, metaCtx.elaborated(term, ty, receiver.span), next)
    }

  /** `bind(action, next)` and `pure(value)`, which `do` and `yield` stand for, by the type of the block. */
  def ofBlock(env: ElabEnv, metaCtx: MetaContext, localCtx: LocalCtx, name: String, args: List[SurfaceExpr],
      expected: Option[Term], at: Span, span: Span): Option[(SurfaceExpr, ElabEnv)] =
    if (!named(env, name)) None
    else expected.flatMap(typeName(env, metaCtx, localCtx, _)) match {
      case Some(ty) => find(env, ty, name).map(m => (if (name == "pure") SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(m.function, at), args, span)
        else call(m, args.head, args.tail, at, span), env))
      case None if name == "bind" =>
        select(env, metaCtx, localCtx, args.head, name).map((m, action, next) => (call(m, action, args.tail, at, span), next))
      case None => None
    }
}
