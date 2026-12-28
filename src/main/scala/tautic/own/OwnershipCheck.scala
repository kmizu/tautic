package tautic.own

import scala.collection.immutable.VectorMap
import scala.collection.mutable
import tautic.extract.*
import tautic.extract.ExtractedExpr.*
import tautic.extract.ExtractedType.*
import tautic.util.{Positions, Span}

/** How a function receives an argument. */
enum Passing(val word: String) {
  case Copy extends Passing("copy")
  case Borrow extends Passing("borrow")
  case Own extends Passing("own")
  case Once extends Passing("once")
  /** A function that is kept, and then called at most once. */
  case OwnOnce extends Passing("own once")
}

final case class Signature(name: String, params: List[(String, Passing)])

final case class OwnershipError(definition: String, variable: String, at: Option[Span], message: String, hint: Option[String])

/** Checks that run-time code can free every value at a statically known point.
  *
  * The input has no proofs or types left, so using a value in a `property` never counts.
  * A parameter is borrowed unless the body returns it, stores it or passes it to an owner.
  * Borrowed values cannot be returned or stored, which makes lifetimes unnecessary.
  * The result has no influence on whether a proof is accepted.
  *
  * All facts about signatures only ever change in one direction, so repeating the pass over
  * every definition reaches a fixed point. Errors are collected in the last pass.
  *
  * `contracts` has the way of passing that the source prescribes for a parameter of a
  * definition. Callers rely on it, and the body may not need more.
  */
final class OwnershipCheck(module: ExtractedModule, fileOf: String => String = _ => "",
                           positions: Option[Positions] = None, contracts: Map[(String, String), Passing] = Map.empty,
                           val exported: String => Boolean = _ => true) {
  import OwnershipCheck.*

  private val data = module.dataDecls.map(d => d.name -> d).toMap
  private val defs = module.defDecls.map(d => d.name -> d).toMap

  /** What callers may assume about a function stored in one place: a parameter, a
    * constructor field or a result. If it is `signed`, the signature alone says so. */
  private final class FnUse(val file: Option[String], var many: Boolean, val lends: Array[Boolean], val fixed: Boolean = false,
                            val once: Boolean = false, val signed: Boolean = false)
  /** The convention for functions that pass through generic code. */
  private def generic(arity: Int): FnUse = FnUse(None, true, Array.fill(arity)(false))

  private def contract(definition: String, parameter: String): Option[Passing] =
    contracts.get((definition, parameter)).orElse(contracts.get((definition.stripSuffix("_wf"), parameter)))

  private val owned = mutable.Set.empty[(String, Int)]
  for (d <- module.defDecls; ((n, t), i) <- d.valueParams.zipWithIndex if contract(d.name, n).exists(w => w == Passing.Own || w == Passing.OwnOnce) && !isCopy(t))
    owned += ((d.name, i))
  private val escaping = mutable.Set.empty[Key]
  private var changed = false
  private val errors = mutable.LinkedHashMap.empty[(String, String, String), OwnershipError]

  private def raise(update: => Unit): Unit = { update; changed = true }

  private def arity(t: ExtractedType): Int = t match {
    case TFun(_, r) => 1 + arity(r)
    case _ => 0
  }
  private def result(t: ExtractedType): ExtractedType = t match {
    case TFun(_, r) => result(r)
    case other => other
  }

  def isCopy(t: ExtractedType, seen: Set[ExtractedType] = Set.empty): Boolean = t match {
    case TUnit | TZ => true
    case TString | TVar(_) | TAny | TFun(_, _) => false
    case ind @ TInd(name, args) => !seen(ind) && !Shared(name) && data.get(name).exists { d =>
      val subst = d.typeParams.zip(args).toMap
      d.constructors.forall(_.fields.forall(f => isCopy(substitute(f._2, subst), seen + ind)))
    }
  }

  private def fnUse(file: String, t: ExtractedType, many: Boolean): FnUse = {
    // A callback with a copyable result cannot keep its arguments, so it borrows them. One
    // that turns any `A` into a fixed type, as `A => String` does, has no use for keeping them.
    val copy = isCopy(result(t))
    val known = generics(result(t)).isEmpty
    def params(t: ExtractedType): List[Boolean] = t match {
      case TFun(a, r) => (copy || known && a.isInstanceOf[TVar]) :: params(r)
      case _ => Nil
    }
    FnUse(Some(file), many, params(t).toArray)
  }

  private val paramUses: Map[(String, Int), FnUse] = (for {
    d <- module.defDecls
    ((n, t), i) <- d.valueParams.zipWithIndex if arity(t) > 0
  } yield {
    val written = contract(d.name, n)
    val once = written.exists(w => w == Passing.Once || w == Passing.OwnOnce)
    val use = fnUse(fileOf(d.name), t, many = written.nonEmpty && !once)
    // With a written word, callers depend on the signature alone.
    (d.name, i) -> (if (written.isEmpty) use else FnUse(use.file, use.many, use.lends, once = once, signed = true))
  }).toMap

  // The continuation of an effect tree returns the tree itself and runs at most once.
  private val fieldUses: Map[(String, String, Int), FnUse] = (for {
    d <- module.dataDecls
    c <- d.constructors
    ((_, t), i) <- c.fields.zipWithIndex if arity(t) > 0
  } yield {
    val continuation = result(t) match { case TInd(d.name, _) => true; case _ => false }
    (d.name, c.name, i) -> 
      // The runtime also calls these functions, so they always receive owned arguments.
      FnUse(Some(fileOf(d.name)), !continuation, Array.fill(arity(t))(false), fixed = true)
  }).toMap

  private val resultUses: Map[String, FnUse] =
    module.defDecls.filter(d => arity(d.returnType) > 0).map { d =>
      val use = fnUse(fileOf(d.name), d.returnType, many = false)
      d.name -> (if (!exported(d.name)) use else FnUse(use.file, use.many, use.lends, signed = true))
    }.toMap

  /** The parameters of each definition with the way they are passed. */
  lazy val signatures: List[Signature] = {
    run
    module.defDecls.map { d =>
      Signature(d.name, d.valueParams.zipWithIndex.map { case ((n, t), i) =>
        n -> (if (isCopy(t)) Passing.Copy
          else if (paramUses.get((d.name, i)).exists(!_.many)) (if (owned((d.name, i))) Passing.OwnOnce else Passing.Once)
          else if (owned((d.name, i))) Passing.Own
          else Passing.Borrow)
      })
    }
  }

  lazy val run: List[OwnershipError] = {
    while ({
      changed = false
      errors.clear()
      lastCalls.clear()
      lowered = module.defDecls.map(d => new Body(d).check())
      changed
    }) ()
    errors.values.toList
  }

  private var lowered: List[OwnedDef] = Nil

  /** Whether the borrow `c` in [[code]] uses up the only call of a function. */
  def spends(c: Code): Boolean = {
    run
    lastCalls.contains(c)
  }
  private val lastCalls = java.util.Collections.newSetFromMap(java.util.IdentityHashMap[Code, java.lang.Boolean]())

  /** The program with explicit moves, or the errors. */
  lazy val code: Either[List[OwnershipError], List[OwnedDef]] = if (run.isEmpty) Right(lowered) else Left(run)

  private enum Origin {
    /** A value that this code owns. */
    case Local
    case Param(index: Int)
    /** An argument lent to a closure. */
    case Lent
  }

  /** The variable or temporary value that a place belongs to. `holds` are the places that a
    * named closure refers to while it is alive. */
  private final class Root(val name: String, val origin: Origin, val closure: Option[Key] = None, val holds: List[Place] = Nil)

  /** A variable or a field inside it, so that different fields can be moved separately. */
  private final case class Place(root: Root, path: List[(String, Int)], shared: Boolean) {
    def field(ctor: String, i: Int, inShared: Boolean): Place = Place(root, path :+ (ctor, i), shared || inShared)
    def contains(other: Place): Boolean = (root eq other.root) && other.path.startsWith(path)
    def overlaps(other: Place): Boolean = contains(other) || other.contains(this)
  }

  /** A name for one or more places. A `match` can return a different place from each branch. */
  private final class Binding(val name: String, val ty: ExtractedType, val places: List[Place], val use: Option[FnUse]) {
    val copy: Boolean = isCopy(ty)
    val cell: Var = Var(name, ty)
  }
  private def fresh(name: String, ty: ExtractedType, origin: Origin, use: Option[FnUse], closure: Option[Key] = None,
                    holds: List[Place] = Nil): Binding =
    Binding(name, ty, List(Place(Root(name, origin, closure, holds), Nil, shared = false)), use)

  private enum Why {
    case Value(by: String)
    case Argument(by: String, use: FnUse, index: Int)
    case Called(by: String, use: FnUse)
    /** A function value that is kept took the variable with it. */
    case Captured(by: String)
    def by: String
    /** A `clone` inside the function comes too late, because the function already owns the original. */
    def advice(otherwise: String): String = this match {
      case Captured(x) => s"Write 'val copy = $x.clone' before the inner function that uses '$x', and use 'copy' inside it"
      case _ => otherwise
    }
  }

  /** `places` are the variables that a borrowed result refers to, and `copies` the copyable ones. */
  private final case class Result(ty: ExtractedType, code: Code, places: List[(EVar, Binding)] = Nil, use: Option[FnUse] = None,
                                  copies: List[Binding] = Nil)

  private final class Body(d: ExtractedDefDecl) {
    private type Env = Map[String, Binding]
    // None: this point cannot be reached. The map keeps its order, so that each run gives the same messages.
    private var moved: Option[Map[Place, Why]] = Some(VectorMap.empty)
    private val file = fileOf(d.name)
    /** The innermost expression with a position around the one being checked. */
    private var current: Option[Span] = None

    def check(): OwnedDef = {
      val params = d.valueParams.zipWithIndex.map { case ((n, t), i) => fresh(n, t, Origin.Param(i), paramUses.get((d.name, i))) }
      val body =
        if (d.name == CloneName) Code.Clone(Code.Use(params.head.cell, How.Borrow))
        else expr(d.body, params.map(b => b.name -> b).toMap, move = true, resultUses.get(d.name)).code
      OwnedDef(d.name, params.zipWithIndex.map((b, i) => (b.cell, owned((d.name, i)))), d.returnType, body)
    }

    private def error(variable: String, at: Option[EVar], message: String, hint: String): Unit =
      errors.getOrElseUpdate((d.name, variable, message),
        OwnershipError(d.name, variable, at.flatMap(v => positions.flatMap(_(v))).orElse(current), message, Some(hint)))

    private def canRaise(use: FnUse): Boolean = !use.signed && use.file.contains(file)

    private def makeMany(use: FnUse, name: String, at: Option[EVar]): Unit =
      if (!use.many) {
        if (use.once) error(name, at, s"'$name' is declared 'once', but it can be called more than once here",
          "Remove 'once', or restructure the code to need one call")
        else if (canRaise(use)) raise(use.many = true)
        else error(name, at, s"'$name' can be called only once", "Call it on a single path, or restructure the code to need one call")
      }

    private def lend(use: FnUse, i: Int): Boolean =
      i < use.lends.length && (use.lends(i) || !use.fixed && canRaise(use) && { raise(use.lends(i) = true); true })

    /** Copyable values stay usable after the value around them is gone. */
    private def detach(copies: List[Binding]): Unit =
      for (b <- copies if b.places.exists(p => moved.exists(_.keysIterator.exists(_.contains(p))))) b.cell.detached = true

    private def find(p: Place, whole: Boolean): Option[Why] =
      moved.flatMap(_.collectFirst { case (q, why) if q.contains(p) || whole && p.contains(q) => why })
        .orElse(p.root.holds.iterator.flatMap(find(_, true)).nextOption())

    /** Whether `b` still has its value. A `match` needs the constructor but not every field. */
    private def usable(v: EVar, b: Binding, whole: Boolean = true): Boolean = {
      b.places.iterator.flatMap(find(_, whole)).nextOption() match {
        case None => true
        case Some(Why.Argument(_, use, i)) if lend(use, i) => false
        case Some(Why.Called(_, use)) =>
          makeMany(use, b.name, Some(v))
          false
        case Some(why) =>
          // `byFields` names the field `a` of `t` as `t.a`.
          val what = if (why.by == b.name || b.name.endsWith(s".${why.by}")) s"'${b.name}' is used after it was moved"
            else s"'${b.name}' is used after '${why.by}', which shares data with it, was moved"
          error(b.name, Some(v), what, why.advice(s"Write '${why.by}.clone' where it is moved, or use '${b.name}' before that point"))
          false
      }
    }

    private def markMoved(places: List[Place], why: Why): Unit = moved = moved.map(_ ++ places.map(_ -> why))

    private def take(v: EVar, b: Binding, why: Why): Unit = {
      for (p <- b.places) {
        if (p.shared) error(b.name, Some(v), s"'${b.name}' is shared and cannot be moved out",
          s"Write '${b.name}.clone' to take a copy")
        p.root.origin match {
          case Origin.Param(i) => if (!owned((d.name, i))) contract(d.name, p.root.name) match {
            case Some(way @ (Passing.Borrow | Passing.Once)) =>
              val word = way.word
              error(b.name, Some(v), if (b.name == p.root.name) s"'${b.name}' is declared '$word' and cannot be kept"
                else s"'${b.name}' is a part of '${p.root.name}', which is declared '$word' and cannot be kept",
                s"Write '${b.name}.clone' to keep a copy, or declare '${p.root.name}' as 'own'")
            case _ => raise(owned += ((d.name, i)))
          }
          case Origin.Lent =>
            error(b.name, Some(v), s"'${b.name}' is only lent to this function and cannot be kept",
              s"Write '${b.name}.clone' to keep a copy")
          case Origin.Local => ()
        }
        p.root.closure.foreach(k => if (!escaping(k)) raise(escaping += k))
      }
      markMoved(b.places, why)
    }

    private def variable(v: EVar, b: Binding, move: Boolean, why: String => Why = Why.Value(_), whole: Boolean = true): Result = {
      val ok = b.copy || usable(v, b, whole)
      if (move && ok && !b.copy) take(v, b, why(b.name))
      if (b.copy) {
        detach(List(b))
        Result(b.ty, Code.Use(b.cell, How.Copy), Nil, b.use, List(b))
      } else Result(b.ty, Code.Use(b.cell, if (move) How.Move else How.Borrow), if (move) Nil else List(v -> b), b.use)
    }

    /** The values lent to a call must still be there when the call starts. */
    private def held(places: List[(EVar, Binding)], copies: List[Binding]): Unit = {
      places.foreach((v, b) => usable(v, b))
      detach(copies)
    }

    /** Operands are only read, after all of them were computed. */
    private def operands(args: List[ExtractedExpr], env: Env): List[(Code, Int)] = {
      val rs = inOrder(args).map((a, i) => expr(a, env, move = false) -> i)
      held(rs.flatMap(_._1.places), rs.flatMap(_._1.copies))
      rs.map((r, i) => r.code -> i)
    }

    /** Every promise that the destination needs must hold for the function that arrives. */
    private def flows(from: FnUse, to: FnUse, name: String, at: Option[EVar]): Unit = {
      if (to.many) makeMany(from, name, at)
      for (i <- to.lends.indices if to.lends(i) && i < from.lends.length && !from.lends(i))
        if (!lend(from, i))
          error(name, at, s"'$name' keeps its argument, but here the argument is only lent",
            "Wrap it in a closure that clones the argument")
    }

    /** Evaluates `e` as an owned value (`move`) or as a value that is only read. `to`
      * describes the place that receives a function. Without `whole`, parts of the value may
      * have moved, because the caller only looks at its constructor. */
    private def expr(e: ExtractedExpr, env: Env, move: Boolean, to: Option[FnUse] = None,
                     why: String => Why = Why.Value(_), whole: Boolean = true): Result = {
      val outer = current
      current = positions.flatMap(_(e)).orElse(outer)
      val r = node(e, env, move, to, why, whole)
      for (table <- positions; span <- current) table.record(r.code, span)
      current = outer
      r
    }

    private def node(e: ExtractedExpr, env: Env, move: Boolean, to: Option[FnUse], why: String => Why, whole: Boolean): Result = e match {
      case EUnit => Result(TUnit, Code.Literal(e))
      case EZLit(_) => Result(TZ, Code.Literal(e))
      case EStrLit(_) => Result(TString, Code.Literal(e))
      case EZOp(op, args) =>
        val code = Code.Integer(op, operands(args, env))
        Result(if (op.returnsBool) TInd("Bool", Nil) else TZ, code)
      case EStrOp(op, args) =>
        val code = Code.Text(op, operands(args, env))
        import tautic.kernel.StrPrimOp as S
        Result(op match {
          case S.Len | S.ToZ | S.IndexOf | S.CodeAt => TZ
          case S.Eq | S.Contains | S.IsZ | S.StartsWith => TInd("Bool", Nil)
          case _ => TString
        }, code)
      case EUnreachable(reason) =>
        moved = None
        Result(TAny, Code.Fail(reason))

      case v @ EVar(n) => env.get(n) match {
        case Some(b) =>
          val r = variable(v, b, move, why, whole)
          for (from <- b.use; dest <- to if arity(b.ty) > 0) flows(from, dest, n, Some(v))
          r
        case None => constant(n, Nil, Nil, env, to)
      }
      case EConst(n, targs) => constant(n, targs, Nil, env, to)

      case ECtor(ind, ctor, targs, args) =>
        val fields = data.get(ind).toList.flatMap(_.constructors.find(_.name == ctor)).flatMap(_.fields)
        val code = for ((a, i) <- inOrder(args)) yield {
          val use = fieldUses.get((ind, ctor, i)).orElse(Option.when(fields.lift(i).forall(f => arity(f._2) == 0))(generic(8)))
          expr(a, env, move = true, use).code -> i
        }
        Result(TInd(ind, targs), Code.Construct(ind, ctor, code))

      case lam: ELam => (if (move) byFields(lam, env) else None) match {
        case Some(apart) => expr(apart, env, move, to, why)
        case None => closure(lam, env, move, to.getOrElse(generic(8)))._1
      }

      case app: EApp => call(app, env, to)

      case ELet(n, value, body) =>
        val (binding, code, alias) = value match {
          case lam: ELam =>
            val key = Key(lam)
            val use = letUses.getOrElseUpdate(key, fnUse(file, lamType(lam), many = false))
            val (r, captured) = closure(lam, env, escaping(key), use)
            (fresh(n, r.ty, Origin.Local, Some(use), Some(key), if (escaping(key)) Nil else captured.flatMap(_._2.places)),
              r.code, !escaping(key))
          case _ =>
            // Naming a value moves it only if the new name is moved later.
            val r = read(value, env)
            if (r.places.isEmpty) (fresh(n, r.ty, Origin.Local, r.use), r.code, false)
            else (Binding(n, r.ty, r.places.flatMap(_._2.places), r.use), r.code, true)
        }
        val r = expr(body, env.updated(n, binding), move, to, why, whole)
        r.copy(code = Code.Let(binding.cell, code, alias, r.code))

      case EMatch(ind, scrutinee, branches) =>
        val s = scrutinee match {
          case v @ EVar(n) if env.contains(n) =>
            val b = env(n)
            // After an error the fields count as present, so that one mistake is reported once.
            if (b.copy) detach(List(b))
            Result(b.ty, Code.Use(b.cell, if (b.copy) How.Copy else How.Borrow),
              if (b.copy || usable(v, b, whole = false)) List(v -> b) else Nil, b.use)
          case _ => read(scrutinee, env, whole = false)
        }
        val decl = data.get(ind)
        val subst = (decl, s.ty) match {
          case (Some(dd), TInd(_, args)) => dd.typeParams.zip(args).toMap
          case _ => Map.empty
        }
        val before = moved
        val parents = if (s.places.nonEmpty) s.places.flatMap(_._2.places)
          else List(Place(Root("", Origin.Local), Nil, shared = false))
        val results = branches.map { case (ctor, names, body) =>
          moved = before
          val fields = decl.toList.flatMap(_.constructors.find(_.name == ctor)).flatMap(_.fields)
          val bound = names.zipWithIndex.collect { case (n, i) if n != "_" =>
            val t = fields.lift(i).fold(TAny)(f => substitute(f._2, subst))
            n -> Binding(n, t, parents.map(_.field(ctor, i, Shared(ind))), fieldUses.get((ind, ctor, i)).orElse(Option.when(arity(t) > 0)(generic(arity(t)))))
          }
          val r = expr(body, env ++ bound, move, to, why, whole)
          (r, moved, (ctor, names.map(n => bound.find(_._1 == n).map(_._2.cell)), r.code))
        }
        moved = results.map(_._2).foldLeft(Option.empty[Map[Place, Why]]) {
          case (Some(a), Some(b)) => Some(a ++ b)
          case (a, b) => a.orElse(b)
        }
        val reached = results.collect { case (r, Some(_), _) => r }
        Result(reached.map(_.ty).find(_ != TAny).getOrElse(TAny), Code.Match(ind, s.code, results.map(_._3)),
          results.flatMap(_._1.places), reached.flatMap(_.use).headOption, results.flatMap(_._1.copies))
    }

    /** Reads a value. If one branch consumes what another branch would only lend, the result
      * has to be an owned value in both. */
    private def read(e: ExtractedExpr, env: Env, whole: Boolean = true): Result = {
      val before = moved
      val r = expr(e, env, move = false, whole = whole)
      def gone(p: Place) = moved.exists(_.keysIterator.exists(q => q.overlaps(p) && !before.exists(_.contains(q))))
      if (!r.places.exists(_._2.places.exists(gone))) r
      else {
        moved = before
        expr(e, env, move = true)
      }
    }

    private def lamType(e: ExtractedExpr): ExtractedType = e match {
      case ELam(_, t, b) => TFun(t, lamType(b))
      case _ => TAny
    }

    /** A function that is kept takes the variables that it names. If a part of one has moved, but the function
      * only uses other fields, it takes these instead: `x => f(o.b)` becomes
      * `o match { case Mk(_, b) => (x => f(b)) }`. */
    private def byFields(lam: ELam, env: Env): Option[ExtractedExpr] =
      free(lam, Set.empty).map(_.name).distinct.find { n =>
        env.get(n).exists(b => !b.copy && oneShape(b.ty) && b.places.exists(find(_, true).nonEmpty) && b.places.forall(find(_, false).isEmpty)) &&
          takenApart(lam, n)
      }.map { n =>
        splits.getOrElseUpdate((Key(lam), n), {
          val TInd(ind, _) = env(n).ty: @unchecked
          val ctor = data(ind).constructors.head
          val body = withFields(lam, n, i => s"$n.${ctor.fields(i)._1}", positions)
          val used = free(body, Set.empty).map(_.name).toSet
          EMatch(ind, EVar(n), List((ctor.name, ctor.fields.map(f => s"$n.${f._1}").map(f => if (used(f)) f else "_"), body)))
        })
      }

    private def oneShape(t: ExtractedType): Boolean = t match {
      case TInd(ind, _) => data.get(ind).exists(_.constructors.size == 1)
      case _ => false
    }

    /** `use` tells how often the closure runs and whether its arguments are lent. */
    private def closure(lam: ELam, env: Env, escapes: Boolean, use: FnUse): (Result, List[(EVar, Binding)]) = {
      def params(e: ExtractedExpr, left: Int): (List[(String, ExtractedType)], ExtractedExpr) = e match {
        case ELam(n, t, b) if left > 0 => val (ps, body) = params(b, left - 1); ((n, t) :: ps, body)
        case _ => (Nil, e)
      }
      val (ps, body) = params(lam, math.max(1, use.lends.length))
      val inner = env ++ ps.zipWithIndex.map { case ((n, t), i) =>
        val origin = if (use.lends.lift(i).contains(true)) Origin.Lent else Origin.Local
        n -> fresh(n, t, origin, Option.when(arity(t) > 0)(generic(arity(t))))
      }
      val before = moved
      val r = expr(body, inner, move = true, Option.when(body.isInstanceOf[ELam])(generic(8)))
      val outer = env.values.flatMap(_.places.map(_.root)).toSet
      val gone = moved.getOrElse(Map.empty).filter((p, _) => outer(p.root) && !before.exists(_.contains(p)))
      moved = before
      val (copies, captured) = free(lam, Set.empty).flatMap(v => env.get(v.name).map(v -> _)).distinctBy(_._2).partition(_._2.copy)
      detach(copies.map(_._2))
      def taken(b: Binding) = gone.filter((p, _) => b.places.exists(_.overlaps(p)))
      for ((v, b) <- captured) {
        if (use.many) taken(b).values.foreach {
          case Why.Called(_, u) => makeMany(u, b.name, Some(v))
          case Why.Argument(_, u, i) if lend(u, i) => ()
          case why => error(why.by, Some(v), s"'${why.by}' is moved out of a function that can run more than once",
            why.advice(s"Write '${why.by}.clone' inside the function"))
        }
        if (escapes) variable(v, b, move = true, Why.Captured(_))
        else if (taken(b).isEmpty) variable(v, b, move = false)
        else if (b.places.forall(p => !moved.exists(_.keysIterator.exists(_.overlaps(p)))) || usable(v, b)) moved = moved.map(_ ++ taken(b))
      }
      val ty = ps.foldRight(r.ty)((p, t) => TFun(p._2, t))
      val places = if (escapes) Nil else captured.filter((_, b) => taken(b).isEmpty)
      // A closure that takes only a field of a variable reaches it through a borrow.
      def how(b: Binding) = if (escapes || b.places.exists(p => gone.keysIterator.exists(_.contains(p)))) How.Move else How.Borrow
      val code = Code.Closure(ps.map(p => (inner(p._1).cell, inner(p._1).places.head.root.origin == Origin.Lent)),
        copies.map(_._2.cell -> How.Copy) ++ captured.map((_, b) => b.cell -> how(b)), r.code, escapes)
      (Result(ty, code, places, Some(use)), places)
    }

    private def call(app: EApp, env: Env, to: Option[FnUse]): Result = {
      def spine(e: ExtractedExpr, args: List[ExtractedExpr]): (ExtractedExpr, List[ExtractedExpr]) = e match {
        case EApp(f, a) => spine(f, a :: args)
        case _ => (e, args)
      }
      spine(app, Nil) match {
        case (EConst(CloneName, _), List(x)) =>
          val r = expr(x, env, move = false)
          // A copy of a function runs as often as the original.
          Result(r.ty, Code.Clone(r.code), Nil, r.use)
        case (EConst(n, targs), args) => constant(n, targs, args, env, to)
        case (EVar(n), args) if !env.contains(n) => constant(n, Nil, args, env, to)
        // `x |> (y => e)` names `x` without moving it.
        case (ELam(n, _, body), x :: rest) if !rest.exists(free(_, Set.empty).exists(_.name == n)) =>
          expr(ELet(n, x, rest.foldLeft(body)(EApp(_, _))), env, move = true, to)
        case (f, args) => apply(f, args, env)
      }
    }

    /** Calls a function value. */
    private def apply(f: ExtractedExpr, args: List[ExtractedExpr], env: Env): Result = f match {
      case lam: ELam =>
        // The name of a parameter also occurs in a later argument.
        val use = letUses.getOrElseUpdate(Key(lam), FnUse(Some(file), false, Array.fill(args.length)(false)))
        val (fn, places) = closure(lam, env, escapes = false, use)
        Result(peel(fn.ty, args.length), Code.Apply(fn.code, arguments(args, use, env, places)))
      case _ =>
        val fn = expr(f, env, move = false)
        val use = fn.use.getOrElse(generic(args.length))
        val code = Code.Apply(fn.code, arguments(args, use, env, fn.places))
        for ((v, b) <- fn.places) if (!use.many) {
          // The caller keeps a parameter that is only called, even if it can run just once.
          val whole = b.places.forall(p => p.path.isEmpty && (p.root.closure.nonEmpty || p.root.origin.isInstanceOf[Origin.Param]))
          // A function inside a value that stays with the caller must survive the call.
          val stays = b.places.exists(p => p.root.origin match {
            case Origin.Param(_) => contract(d.name, p.root.name).contains(Passing.Borrow)
            case Origin.Lent     => true
            case Origin.Local    => false
          })
          if (!whole && stays) makeMany(use, b.name, Some(v))
          else {
            if (whole) markMoved(b.places, Why.Called(b.name, use)) else take(v, b, Why.Called(b.name, use))
            lastCalls.add(fn.code)
          }
        }
        Result(peel(fn.ty, args.length), code)
    }

    private def arguments(args: List[ExtractedExpr], use: FnUse, env: Env, function: List[(EVar, Binding)]): List[(Code, Int, Boolean)] = {
      val rs = inOrder(args).map { (a, i) =>
        val borrow = use.lends.lift(i).contains(true)
        (expr(a, env, move = !borrow, Some(generic(8)), Why.Argument(_, use, i)), i, borrow)
      }
      held(function ++ rs.flatMap(_._1.places), rs.filter(_._3).flatMap(_._1.copies))
      rs.map((r, i, borrow) => (r.code, i, borrow))
    }

    private def peel(t: ExtractedType, n: Int): ExtractedType = t match {
      case TFun(_, r) if n > 0 => peel(r, n - 1)
      case _ if n > 0 => TAny
      case _ => t
    }

    /** Calls or mentions a definition. Missing arguments make a closure that keeps the others. */
    private def constant(n: String, targs: List[ExtractedType], args: List[ExtractedExpr], env: Env, to: Option[FnUse]): Result =
      defs.get(n) match {
        case None =>
          args.foreach(expr(_, env, move = true, Some(generic(8))))
          Result(TAny, Code.Fail(s"'$n' has no run-time definition"))
        case Some(callee) =>
          val subst = callee.typeParams.zip(targs).toMap
          val (direct, extra) = args.splitAt(callee.valueParams.length)
          val partial = direct.length < callee.valueParams.length
          val calls = List.newBuilder[(EVar, Binding, FnUse, Code)]
          val results = inOrder(direct).map { (a, i) =>
            val own = owned((n, i))
            if (partial && own && to.exists(_.many) && !isCopy(substitute(callee.valueParams(i)._2, subst)))
              error(n, None, s"'$n' keeps its argument, but the function built here can run more than once",
                s"Keep a clone of the argument inside '$n', or write a closure that clones it")
            val use = paramUses.get((n, i))
            val r = expr(a, env, move = own || partial, use.orElse(Some(generic(8))))
            // Lending a function to a callee that calls it uses up its one call.
            for (dest <- use; (v, b) <- r.places; from <- b.use if !dest.many && !from.many) calls += ((v, b, from, r.code))
            (r, i, own)
          }
          val places = results.flatMap(_._1.places)
          if (partial) {
            val rest = callee.valueParams.drop(direct.length)
            for (dest <- to; i <- rest.indices if dest.lends.lift(i).contains(true) && owned((n, direct.length + i)) &&
                 !isCopy(substitute(rest(i)._2, subst)))
              error(n, None, s"'$n' keeps its argument, but here the argument is only lent",
                "Write a closure that clones the argument")
            Result(rest.foldRight(substitute(callee.returnType, subst))((p, t) => TFun(substitute(p._2, subst), t)),
              Code.Partial(n, results.map(r => (r._1.code, r._2))), Nil, to)
          } else {
            held(places, results.filterNot(_._3).flatMap(_._1.copies))
            for ((v, b, from, code) <- calls.result()) if (usable(v, b)) {
              markMoved(b.places, Why.Called(b.name, from))
              lastCalls.add(code)
            }
            val rest = extra.zipWithIndex.map((a, i) => (expr(a, env, move = true, Some(generic(8))).code, i, false))
            val direct = Code.Call(n, results.map((r, i, own) => (r.code, i, own)))
            val code = if (rest.isEmpty) direct else Code.Apply(direct, rest)
            val ty = peel(substitute(callee.returnType, subst), extra.length)
            val use = if (extra.isEmpty) resultUses.get(n) else None
            for (from <- use; dest <- to if arity(ty) > 0) if (dest.many) makeManyResult(from, n)
            Result(ty, code, Nil, use.orElse(Option.when(arity(ty) > 0)(generic(arity(ty)))))
          }
      }

    private def makeManyResult(use: FnUse, n: String): Unit = if (!use.many) {
      if (canRaise(use)) raise(use.many = true)
      else error(n, None, s"The function that '$n' returns can be called only once", "Call it on a single path")
    }
  }

  private val letUses = mutable.Map.empty[Key, FnUse]
  /** Repeated passes have to see the same nodes. */
  private val splits = mutable.Map.empty[(Key, String), ExtractedExpr]
}

object OwnershipCheck {
  /** `clone` is the identity in proofs. Native code copies the value. */
  val CloneName = "clone"
  /** Reference-counted types. Their contents can be read but not moved out. */
  private val Shared = Set("Rc")

  /** Identity of a node in the immutable tree. */
  private final class Key(val node: ExtractedExpr) {
    override def hashCode: Int = System.identityHashCode(node)
    override def equals(other: Any): Boolean = other match {
      case k: Key => k.node eq node
      case _ => false
    }
  }

  private def generics(t: ExtractedType): Set[String] = t match {
    case TVar(n) => Set(n)
    case TInd(_, args) => args.flatMap(generics).toSet
    case TFun(a, b) => generics(a) ++ generics(b)
    case TAny => Set("")
    case _ => Set.empty
  }

  private def substitute(t: ExtractedType, by: Map[String, ExtractedType]): ExtractedType = t match {
    case TVar(n) => by.getOrElse(n, t)
    case TInd(n, args) => TInd(n, args.map(substitute(_, by)))
    case TFun(a, b) => TFun(substitute(a, by), substitute(b, by))
    case _ => t
  }

  /** Arguments in evaluation order. Expressions have no effects, so native code may run
    * `length(xs)` in `f(xs, length(xs))` before it hands over `xs`. Arguments that only read
    * come first. Fields come before whole variables for the same reason. */
  private[own] def inOrder(args: List[ExtractedExpr]): List[(ExtractedExpr, Int)] = {
    def rank(e: ExtractedExpr): Int = e match {
      case EVar(_) => 3
      case EMatch(_, s, List((_, _, EVar(_)))) => math.min(rank(s), 2)
      case _ => if (reads(e)) 0 else 1
    }
    args.zipWithIndex.sortBy((a, _) => rank(a))
  }

  /** Whether every variable in `e` is only an operand or the source of a clone. */
  private def reads(e: ExtractedExpr): Boolean = e match {
    case EVar(_) | ELam(_, _, _) | ELet(_, _, _) | EMatch(_, _, _) => false
    case EApp(EConst(CloneName, _), EVar(_)) => true
    case EApp(f, a) => reads(f) && reads(a)
    case ECtor(_, _, _, args) => args.forall(reads)
    case EZOp(_, args) => args.forall(a => a.isInstanceOf[EVar] || reads(a))
    case EStrOp(_, args) => args.forall(a => a.isInstanceOf[EVar] || reads(a))
    case _ => true
  }

  /** Whether `e` uses the variable `n` only to read its fields. */
  private def takenApart(e: ExtractedExpr, n: String): Boolean = e match {
    case EVar(m) => m != n
    case EMatch(_, EVar(`n`), List((_, names, body))) => names.contains(n) || takenApart(body, n)
    case EMatch(_, s, bs) => takenApart(s, n) && bs.forall(b => b._2.contains(n) || takenApart(b._3, n))
    case ELam(m, _, b) => m == n || takenApart(b, n)
    case ELet(m, v, b) => takenApart(v, n) && (m == n || takenApart(b, n))
    case EApp(f, a) => takenApart(f, n) && takenApart(a, n)
    case ECtor(_, _, _, args) => args.forall(takenApart(_, n))
    case EZOp(_, args) => args.forall(takenApart(_, n))
    case EStrOp(_, args) => args.forall(takenApart(_, n))
    case _ => true
  }

  /** Replaces each `match` on `n` by its body, in which the fields have the names that `field` gives. */
  private def withFields(e: ExtractedExpr, n: String, field: Int => String, positions: Option[Positions]): ExtractedExpr = {
    def go(e: ExtractedExpr, names: Map[String, String]): ExtractedExpr = {
      def without(bound: Iterable[String]) = names -- bound
      val r = e match {
        case EVar(m) => names.get(m).fold(e)(EVar(_))
        // Below a binder with the name `n`, it stands for something else.
        case EMatch(_, EVar(`n`), List((_, bound, body))) if !names.contains(n) =>
          go(body, without(bound) ++ bound.zipWithIndex.collect { case (m, i) if m != "_" => m -> field(i) })
        case EMatch(ind, s, bs) => EMatch(ind, go(s, names), bs.map(b => (b._1, b._2, go(b._3, without(b._2) ++ hidden(b._2)))))
        case ELam(m, t, b) => ELam(m, t, go(b, without(List(m)) ++ hidden(List(m))))
        case ELet(m, v, b) => ELet(m, go(v, names), go(b, without(List(m)) ++ hidden(List(m))))
        case EApp(f, a) => EApp(go(f, names), go(a, names))
        case ECtor(ind, ctor, targs, args) => ECtor(ind, ctor, targs, args.map(go(_, names)))
        case EZOp(op, args) => EZOp(op, args.map(go(_, names)))
        case EStrOp(op, args) => EStrOp(op, args.map(go(_, names)))
        case _ => e
      }
      positions.foreach(_.copy(e, r))
      r
    }
    def hidden(bound: List[String]): Map[String, String] = if (bound.contains(n)) Map(n -> n) else Map.empty
    go(e, Map.empty)
  }

  private def free(e: ExtractedExpr, bound: Set[String]): List[EVar] = e match {
    case v: EVar => if (bound(v.name)) Nil else List(v)
    case EZOp(_, args) => args.flatMap(free(_, bound))
    case EStrOp(_, args) => args.flatMap(free(_, bound))
    case ECtor(_, _, _, args) => args.flatMap(free(_, bound))
    case ELam(n, _, b) => free(b, bound + n)
    case EApp(f, a) => free(f, bound) ++ free(a, bound)
    case ELet(n, v, b) => free(v, bound) ++ free(b, bound + n)
    case EMatch(_, s, bs) => free(s, bound) ++ bs.flatMap(b => free(b._3, bound ++ b._2))
    case _ => Nil
  }
}
