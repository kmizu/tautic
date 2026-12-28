package tautic.elab

import java.util.IdentityHashMap
import scala.collection.mutable
import scala.util.boundary
import scala.util.boundary.break
import tautic.kernel.*
import tautic.tactic.Holes
import tautic.util.{Diagnostic, Span}

/**
 * The universe levels of the names in one declaration.
 *
 * A declaration is written for `Type`. A use in a larger universe refers to a copy, such as `List^1`, in which every
 * universe is one higher. The kernel checks the copy like any other declaration.
 *
 * Elaboration starts with level 0 everywhere. When it fails, the arguments that did not fit tell which names need a
 * higher level, and the declaration is elaborated again. Levels only grow, so the result has the lowest ones.
 */
private[tautic] final class Universes(val levels: Map[Universes.Place, Int]) {
  import Universes.*

  private final case class Argument(place: Place, metas: MetaContext, kernelEnv: KernelEnv, ctx: LocalCtx, term: Term, expected: Term)

  private var arguments: List[Argument] = Nil
  private val places = new IdentityHashMap[Term, Place]()
  private val tooHigh = new IdentityHashMap[Diagnostic, Int]()
  private val requests = mutable.Map.empty[Place, Int]

  /** Remember where `head`, the name itself without arguments, was written. */
  def written(head: Term, name: String, span: Span): Unit = places.put(head, place(name, span))

  /** `function` was given `term` for a parameter of type `expected`. */
  def argument(function: Term, metas: MetaContext, kernelEnv: KernelEnv, ctx: LocalCtx, term: Term, expected: Term): Unit =
    if (endsInType(expected))
      for (at <- Option(places.get(Term.splitApps(function)._1)))
        arguments = Argument(at, metas, kernelEnv, ctx, term, expected) :: arguments

  /** `term` has the type `found` where `expected` was needed. */
  def mismatch(error: Diagnostic, term: Term, expected: Term, found: Term): Unit = {
    val difference = gap(expected, found)
    if (difference < 0) request(term, -difference)
    else if (difference > 0) tooHigh.put(error, difference)
  }

  /** `error` was found in an argument of `function`. */
  def argumentFailed(error: Diagnostic, function: Term): Unit =
    if (tooHigh.containsKey(error)) request(function, tooHigh.remove(error))

  private def request(term: Term, difference: Int): Unit =
    Option(places.get(Term.splitApps(term)._1)).foreach(raise(_, difference))

  private def raise(at: Place, difference: Int): Unit =
    requests(at) = math.max(requests.getOrElse(at, 0), difference)

  /** The levels for the next attempt, if a higher level can help. */
  def next: Option[Map[Place, Int]] = {
    for (a <- arguments) {
      val term = a.metas.zonk(a.term, a.ctx.depth)
      val ctx = LocalCtx(a.ctx.entries.tails.toList.init.map(rest => rest.head.copy(ty = a.metas.zonk(rest.head.ty, rest.length - 1),
        value = rest.head.value.map(a.metas.zonk(_, rest.length - 1)))))
      if (!MetaContext.mentionsMeta(term))
        TypeChecker.infer(a.kernelEnv, ctx, term).foreach { found =>
          val difference = gap(NbE.normalize(a.kernelEnv, ctx, a.metas.zonk(a.expected, a.ctx.depth)), NbE.normalize(a.kernelEnv, ctx, found))
          if (difference > 0) raise(a.place, difference)
        }
    }
    val higher = requests.foldLeft(levels) { case (all, (at, difference)) => all.updated(at, all.getOrElse(at, 0) + difference) }
    Option.when(requests.nonEmpty && higher.values.forall(_ <= highest))(higher)
  }
}

private[tautic] object Universes {
  /** The offset where a name is used, and the name without a level. */
  type Place = (Int, String)

  val highest = 8

  def place(name: String, span: Span): Place = (span.start.offset, base(name))

  /** `List` for `List^1`. */
  def base(name: String): String = name.lastIndexOf('^') match {
    case -1 => name
    case at if name.drop(at + 1).toIntOption.isDefined => name.take(at)
    case _  => name
  }

  def level(name: String): Int = if (base(name) == name) 0 else name.drop(base(name).length + 1).toInt

  def isCopy(name: String): Boolean = base(name) != name

  def at(name: String, by: Int): String = level(name) + by match {
    case 0 => base(name)
    case n => s"${base(name)}^$n"
  }

  /** Whether a parameter of this type is a type, or a function to types. */
  def endsInType(term: Term): Boolean = term match {
    case Term.USort(Sort.Type(_)) => true
    case Term.Pi(_, _, result)    => endsInType(result)
    case _                        => false
  }

  /** The name of the equality for values of the type `ty`, and the environment that holds it. */
  def equality(env: ElabEnv, ctx: LocalCtx, ty: Term): (String, ElabEnv) =
    TypeChecker.inferSort(env.kernelEnv, ctx, ty) match {
      case Right(Sort.Type(level)) if level > 0 && env.kernelEnv.contains("Eq") =>
        copy(env, "Eq", level).fold(_ => ("Eq", env), (at("Eq", level), _))
      case _ => ("Eq", env)
    }

  /** How much higher the universes of `found` are, at the first place where the two terms differ in this. */
  def gap(expected: Term, found: Term): Int = (expected, found) match {
    case (Term.USort(Sort.Type(i)), Term.USort(Sort.Type(j)))    => j - i
    case (Term.Ind(a), Term.Ind(b)) if base(a) == base(b)         => level(b) - level(a)
    case (Term.Const(a), Term.Const(b)) if base(a) == base(b)     => level(b) - level(a)
    case (Term.Ctor(a, _), Term.Ctor(b, _)) if base(a) == base(b) => level(b) - level(a)
    case (Term.App(f, x), Term.App(g, y))                         => first(gap(f, g), gap(x, y))
    case (Term.Pi(_, a, b), Term.Pi(_, c, d))                     => first(gap(a, c), gap(b, d))
    case (Term.Lam(_, a, b), Term.Lam(_, c, d))                   => first(gap(a, c), gap(b, d))
    case _                                                        => 0
  }

  private def first(a: Int, b: => Int): Int = if (a != 0) a else b

  /** Elaborate with the lowest universe levels that work. */
  def search(env: ElabEnv)(elaborate: ElabEnv => Either[Diagnostic, ElabEnv]): Either[Diagnostic, ElabEnv] = {
    val forgetAttempt = env.proofTrace.fold(() => ())(_.mark())
    def attempt(levels: Map[Place, Int]): Either[Diagnostic, ElabEnv] = {
      val universes = new Universes(levels)
      val copies = withGivens(levels.foldLeft(env) { case (all, ((_, name), by)) => copy(all, name, by).getOrElse(all) })
      elaborate(copies.copy(universes = Some(universes))) match {
        case Right(done) => Right(done.copy(universes = env.universes))
        case Left(error) => universes.next match {
          case None => Left(explain(error))
          case Some(higher) =>
            higher.iterator.map { case ((_, name), by) => copy(copies, name, by) }.collectFirst { case Left(reason) => reason } match {
              case Some(reason) => Left(error.copy(hint = Some(reason)))
              case None =>
                forgetAttempt()
                attempt(higher)
            }
        }
      }
    }
    attempt(Map.empty)
  }

  /** Say what a name such as `List^1` in the message is. */
  private def explain(error: Diagnostic): Diagnostic = {
    val shown = (error.message :: error.expected.toList ::: error.found.toList).mkString(" ")
    raw"(\w+)\^\d+".r.findFirstMatchIn(shown).fold(error) { m =>
      val note = s"'${m.matched}' is '${m.group(1)}' for types in a larger universe, and the two do not mix"
      error.copy(hint = Some(error.hint.fold(note)(h => s"$h. $note")))
    }
  }

  /** Add the copies of the givens that a copy of a trait needs, so that `Monoid^1[List^1[Type]]` finds the one for lists. */
  private def withGivens(env: ElabEnv): ElabEnv = {
    def traitOf(name: String): Option[String] = {
      def result(t: Term): Term = t match {
        case Term.Pi(_, _, to) => result(to)
        case _                 => t
      }
      Instances.traitOf(env, result(env.kernelEnv.defs(name).ty))
    }
    val wanted = for (t <- env.traits.toList.sorted if isCopy(t); g <- env.givens if !isCopy(g) && traitOf(g).contains(base(t))) yield (g, level(t))
    wanted.foldLeft(env) { case (all, (name, by)) =>
      val target = at(name, by)
      if (all.kernelEnv.contains(target)) all
      else copy(all, name, by).toOption.filter(next => next.kernelEnv.defs(target).ty != all.kernelEnv.defs(name).ty)
        .fold(all)(next => next.copy(givens = target :: next.givens))
    }
  }

  /** Add the copy of `name` that is `by` universes higher, with everything it needs. */
  def copy(env: ElabEnv, name: String, by: Int): Either[String, ElabEnv] = {
    val target = at(name, by)
    val kernelEnv = env.kernelEnv
    if (by == 0 || kernelEnv.contains(target)) Right(env)
    else if (kernelEnv.axioms.contains(name)) Left(s"'$name' is an axiom, which holds only in the universe where it was declared")
    else kernelEnv.inductives.get(name).map(copyTypes(env, _, by))
      .orElse(kernelEnv.defs.get(name).map(copyDef(env, _, by)))
      .getOrElse(Left(s"Unknown name '$name'"))
  }

  // Leaving a level as it is gives terms that fit the rest of the program best. When a name is used both with a type
  // that was raised and with one that was not, only raising every use can work.
  private def either(copy: Boolean => Either[String, ElabEnv]): Either[String, ElabEnv] =
    copy(false).left.flatMap(reason => copy(true).left.map(_ => reason))

  private def copyTypes(env: ElabEnv, ind: IndEntry, by: Int): Either[String, ElabEnv] = either { everywhere =>
    val block = if (ind.block.isEmpty) List(ind) else ind.block.map(env.kernelEnv.inductives)
    val raising = new Raising(env, by, block.map(_.name).toSet, everywhere)
    val copies = block.map { d =>
      val params = raising.binders(d.params, Nil)
      val inParams = d.params.zip(params).foldLeft(List.empty[Boolean]) { case (scope, (a, b)) => (a != b) :: scope }
      IndEntry(at(d.name, by), params, raising.binders(d.indices, inParams), raising.sort(d.sort), d.constructors.map { c =>
        val fields = raising.binders(c.fields, inParams)
        val inFields = c.fields.zip(fields).foldLeft(inParams) { case (scope, (a, b)) => (a != b) :: scope }
        CtorEntry(c.name, fields, c.resultIndices.map(raising.term(_, inFields)))
      })
    }
    for {
      ready <- raising.result
      checked <- TypeChecker.checkInductives(ready.kernelEnv, copies).left.map(_.message)
    } yield block.foldLeft(ready.copy(kernelEnv = checked)) { (next, d) =>
      d.constructors.foldLeft(describe(next, d.name, at(d.name, by)))((e, c) => describe(e, s"${d.name}.${c.name}", s"${at(d.name, by)}.${c.name}"))
    }
  }

  private def copyDef(env: ElabEnv, entry: DefEntry, by: Int): Either[String, ElabEnv] = either { everywhere =>
    if (entry.isRecalled) throw ProofMemory.ProofNeeded
    val raising = new Raising(env, by, Set(entry.name), everywhere)
    val target = at(entry.name, by)
    val ty = raising.term(entry.ty, Nil)
    val body = raising.term(entry.body, Nil)
    for {
      ready <- raising.result
      // The proof of an `ensures` unfolds its function, also one that hides its body from everything else.
      hidden = env.contractPostconditions.collectFirst { case (function, properties) if properties.contains(entry.name) => at(function, by) }
        .flatMap(copy => ready.kernelEnv.defs.get(copy).orElse(ready.kernelEnv.defs.get(copy.stripSuffix(at("", by)))))
      open = hidden.fold(ready.kernelEnv)(f => withDef(ready.kernelEnv, f.copy(transparent = true, groundOnly = false)))
      checked <- TypeChecker.checkDef(open, target, ty, body, transparent = entry.transparent,
        isProperty = entry.isProperty, isPartial = entry.isPartial, groundOnly = entry.groundOnly).left.map(_.message)
    } yield describe(ready.copy(kernelEnv = hidden.fold(checked)(withDef(checked, _))), entry.name, target)
  }

  private def withDef(env: KernelEnv, entry: DefEntry): KernelEnv = env.copy(defs = env.defs.updated(entry.name, entry))

  /** What the elaborator knows about a name holds for its copy too. */
  private def describe(env: ElabEnv, name: String, target: String): ElabEnv = {
    def also[A](map: Map[String, A]): Map[String, A] = map ++ map.get(name).map(target -> _)
    def alsoIn(set: Set[String]): Set[String] = if (set(name)) set + target else set
    env.copy(implicitParamCounts = also(env.implicitParamCounts), recordFields = also(env.recordFields), traits = alsoIn(env.traits),
      noExtractNames = alsoIn(env.noExtractNames), contractPreconditions = also(env.contractPreconditions),
      contractPostconditions = also(env.contractPostconditions), ownership = also(env.ownership), consuming = also(env.consuming))
  }

  /**
   * Raises the universes in the terms of one declaration. A name whose type arguments all stay as they were keeps its
   * level: `Eq[BigUInt]` is the same type in every copy. `scope` tells for each variable whether its type was raised.
   */
  private final class Raising(start: ElabEnv, by: Int, own: Set[String], everywhere: Boolean) {
    private var env = start
    private var failure: Option[String] = None

    def result: Either[String, ElabEnv] = failure.toLeft(env)

    def sort(s: Sort): Sort = s match {
      case Sort.Prop    => Sort.Prop
      case Sort.Type(i) => Sort.Type(i + by)
    }

    def binders(list: List[Binder], scope: List[Boolean]): List[Binder] =
      list.foldLeft((List.empty[Binder], scope)) { case ((done, inner), b) =>
        val ty = term(b.ty, inner)
        (Binder(b.name, ty) :: done, (ty != b.ty) :: inner)
      }._1.reverse

    def term(t: Term, scope: List[Boolean]): Term = t match {
      case Term.USort(s) => Term.USort(sort(s))
      case Term.App(_, _) | Term.Const(_) | Term.Ind(_) | Term.Ctor(_, _) =>
        val (head, args) = Term.splitApps(t)
        val raised = args.map(term(_, scope))
        val newHead = head match {
          case Term.Const(name)   => Term.Const(refer(name, args, raised, scope))
          case Term.Ind(name)     => Term.Ind(refer(name, args, raised, scope))
          case Term.Ctor(name, c) => Term.Ctor(refer(name, args, raised, scope, parametersOnly = true), c)
          // An unfolded function, as in the terms that tactics build.
          case Term.Fix(_, _, ty, _) if stays(positions(ty), args, raised, scope) && !changed(head, head, scope) => head
          case Term.MutualFix(defs, selected)
              if stays(positions(defs(selected).ty), args, raised, scope) && !changed(head, head, scope) => head
          case other => term(other, scope)
        }
        Term.apps(newHead, raised)
      case Term.Pi(n, a, b) =>
        val domain = term(a, scope)
        Term.Pi(n, domain, term(b, (domain != a) :: scope))
      case Term.Lam(n, a, b) =>
        val domain = term(a, scope)
        Term.Lam(n, domain, term(b, (domain != a) :: scope))
      case Term.Let(n, ty, value, body) =>
        val newTy = term(ty, scope)
        Term.Let(n, newTy, term(value, scope), term(body, (newTy != ty) :: scope))
      case Term.Match(ind, params, motive, scrutinee, branches) =>
        val raised = params.map(term(_, scope))
        val name = refer(ind, params, raised, scope, parametersOnly = true)
        val entry = start.kernelEnv.inductives(ind)
        Term.Match(name, raised, term(motive, scope), term(scrutinee, scope), branches.map { b =>
          val fields = entry.ctor(b.ctorName).fold(Nil)(_.fields)
          // A field is raised if its type mentions something raised. Its own type parameters are those of the match.
          val outer = entry.params.zip(params.zip(raised)).foldLeft(List.empty[Boolean]) { case (s, (_, (old, now))) => changed(old, now, scope) :: s }
          val inner = fields.foldLeft((outer, scope)) { case ((s, all), f) =>
            val flag = endsInType(f.ty) && name != ind || changed(f.ty, f.ty, s)
            (flag :: s, flag :: all)
          }._2
          b.copy(body = term(b.body, inner))
        })
      case Term.Fix(n, i, ty, body) =>
        val newTy = term(ty, scope)
        Term.Fix(n, i, newTy, term(body, (newTy != ty) :: scope))
      case Term.MutualFix(defs, selected) =>
        val types = defs.map(d => term(d.ty, scope))
        val inner = defs.zip(types).foldLeft(scope) { case (s, (d, ty)) => (d.ty != ty) :: s }
        Term.MutualFix(defs.zip(types).map((d, ty) => d.copy(ty = ty, body = term(d.body, inner))), selected)
      case Term.ZOp(op, args)   => Term.ZOp(op, args.map(term(_, scope)))
      case Term.StrOp(op, args) => Term.StrOp(op, args.map(term(_, scope)))
      case Term.ZFarkas(target, low, high) =>
        Term.ZFarkas(term(target, scope), low.map(w => w.copy(hypProof = term(w.hypProof, scope))),
          high.map(w => w.copy(hypProof = term(w.hypProof, scope))))
      case Term.Var(_) | Term.ZType | Term.ZLit(_) | Term.StrType | Term.StrLit(_) => t
    }

    private def changed(old: Term, now: Term, scope: List[Boolean]): Boolean =
      old != now || scope.zipWithIndex.exists((raised, i) => raised && Term.freeVarOccurs(old, i))

    private def refer(name: String, args: List[Term], raised: List[Term], scope: List[Boolean], parametersOnly: Boolean = false): String =
      if (own(name)) at(name, by)
      else {
        val inductive = env.kernelEnv.inductives.get(name)
        val types = inductive.map(d => if (parametersOnly) Term.pis(d.params, Term.USort(d.sort)) else d.fullType)
          .orElse(env.kernelEnv.lookupConstType(name)).fold(Nil)(positions)
        if (stays(types, args, raised, scope)) name
        else {
          copy(env, name, by) match {
            case Right(next)  => env = next
            case Left(reason) => failure = failure.orElse(Some(reason))
          }
          at(name, by)
        }
      }

    /** Whether the type arguments at these positions are all given and none was raised. */
    private def stays(types: List[Int], args: List[Term], raised: List[Term], scope: List[Boolean]): Boolean =
      types.isEmpty || !everywhere && types.forall(i => i < args.length && !changed(args(i), raised(i), scope))

    /** The positions of the type arguments of a function with this type. */
    private def positions(ty: Term): List[Int] = {
      def walk(t: Term, i: Int): List[Int] = t match {
        case Term.Pi(_, a, b) => if (endsInType(a)) i :: walk(b, i + 1) else walk(b, i + 1)
        case _                => Nil
      }
      walk(ty, 0)
    }
  }
}
