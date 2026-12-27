package tautic.own

import scala.util.control.NoStackTrace
import tautic.extract.ExtractedExpr.*
import tautic.extract.ExtractedModule
import tautic.extract.ExtractedType
import tautic.extract.ExtractedType.*

/** Checks the output of [[OwnershipCheck]] again. That check infers, and this one only follows the moves
  * that are written in the code. [[https://github.com/kmizu/tautic/blob/main/verification/lean/Tautic/OwnedHeap.lean
  * OwnedHeap.lean]] proves that the code accepted here frees each block once and uses none of them later.
  *
  * The language is that of OwnedCode.lean. Variables count binders from the inside. */
object Recheck {
  enum Arg {
    case Word(n: Int)
    case Copy(x: Int)
    case Move(x: Int)
    case Lend(x: Int)
    def gives: Boolean = this match { case Lend(_) => false; case _ => true }
  }

  enum Exp {
    case Word(n: Int)
    case Copy(x: Int)
    case Move(x: Int)
    case Clone(x: Int)
    case Op(k: Int, xs: List[Int])
    case Con(c: Int, args: List[Arg])
    case Own(e: Exp, b: Exp)
    case Alias(x: Int, b: Exp)
    case Cases(x: Int, branches: List[(Int, Exp)])
    case Call(f: Int, args: List[Arg])
    case Fail
  }
  import Exp.*

  /** A root and the fields that lead from it to a value. */
  type Place = (Int, List[Int])

  /** `gamma` has the place of each variable, and `own` says which roots the code may move. */
  final case class Ctx(own: Vector[Boolean], gamma: List[Place]) {
    def fields(p: Place, n: Int): Ctx = copy(gamma = List.tabulate(n)(k => (p._1, p._2 :+ k)) ++ gamma)
  }

  private def present(m: List[Place], p: Place) = m.forall(q => !(q._1 == p._1 && p._2.startsWith(q._2)))
  private def intact(m: List[Place], p: Place) =
    m.forall(q => !(q._1 == p._1 && (p._2.startsWith(q._2) || q._2.startsWith(p._2))))

  /** The places that `e` may have moved, together with `m`. None if `e` breaks a rule.
    * `sig` has a flag for each parameter that a function owns. */
  def check(sig: Vector[List[Boolean]], c: Ctx, m: List[Place], e: Exp): Option[List[Place]] = {
    def read(x: Int) = c.gamma.lift(x).exists(present(m, _))
    def lend(m: List[Place], x: Int) = c.gamma.lift(x).exists(intact(m, _))
    def move(m: List[Place], x: Int) =
      c.gamma.lift(x).filter(p => c.own.lift(p._1).contains(true) && intact(m, p)).map(_ :: m)
    def arguments(as: List[Arg]) = as.foldLeft(Option(m)) {
      case (Some(m), Arg.Copy(x)) => Option.when(c.gamma.lift(x).exists(present(m, _)))(m)
      case (Some(m), Arg.Move(x)) => move(m, x)
      case (m, _) => m
    }
    e match {
      case Word(_) | Fail => Some(m)
      case Copy(x) => Option.when(read(x))(m)
      case Move(x) => move(m, x)
      case Clone(x) => Option.when(lend(m, x))(m)
      case Op(_, xs) => Option.when(xs.forall(read))(m)
      case Con(_, as) => if (as.forall(_.gives)) arguments(as) else None
      case Own(v, b) =>
        val root = c.own.length
        for (m <- check(sig, c, m, v); m <- check(sig, Ctx(c.own :+ true, (root, Nil) :: c.gamma), m, b)) yield m.filter(_._1 < root)
      case Alias(x, b) => c.gamma.lift(x).flatMap(p => check(sig, c.copy(gamma = p :: c.gamma), m, b))
      case Cases(x, bs) => c.gamma.lift(x).filter(present(m, _)).flatMap { p =>
        bs.foldRight(Option(m)) { case ((n, b), rest) =>
          for (a <- check(sig, c.fields(p, n), m, b); r <- rest) yield (a ++ r).distinct
        }
      }
      case Call(f, as) => arguments(as).filter { m =>
        sig.lift(f).contains(as.map(_.gives)) && as.forall { case Arg.Lend(x) => lend(m, x); case _ => true }
      }
    }
  }

  /** A definition in the language of the check. */
  final case class Checked(name: String, owned: List[Boolean], body: Exp) {
    def accepted(sig: Vector[List[Boolean]]): Boolean =
      check(sig, Ctx(owned.toVector, List.tabulate(owned.length)((_, Nil))), Nil, body).isDefined
  }

  /** The definitions that the language covers, the flags of all functions, and the names of the other definitions. */
  final case class Result(defs: List[Checked], sig: Vector[List[Boolean]], outside: List[String]) {
    def rejected: List[String] = defs.filterNot(_.accepted(sig)).map(_.name)
  }

  /** Function values and reference counts have no counterpart. */
  private object Outside extends Exception with NoStackTrace

  def apply(module: ExtractedModule, defs: List[OwnedDef]): Result = {
    val t = Translation(module, defs)
    val done = defs.map(d => d.name -> t.definition(d))
    Result(done.flatMap(_._2), t.sig, done.collect { case (n, None) => n })
  }

  private final class Translation(module: ExtractedModule, defs: List[OwnedDef]) {
    private val index = defs.map(_.name).zipWithIndex.toMap
    private val constructors = module.dataDecls.map(d => d.name -> d.constructors).toMap
    // The operations on strings are functions that only read. One follows the definitions for each number of arguments.
    private val Readers = 5
    val sig: Vector[List[Boolean]] = defs.map(_.params.map(_._2)).toVector ++ Vector.tabulate(Readers)(List.fill(_)(false))

    private type Env = Map[Var, Int]

    def definition(d: OwnedDef): Option[Checked] =
      try Some(Checked(d.name, d.params.map(_._2),
        value(d.body, d.params.map(_._1).zipWithIndex.map((v, i) => v -> (d.params.length - 1 - i)).toMap, d.params.length)))
      catch { case Outside => None }

    private def isWord(t: ExtractedType): Boolean = t match {
      case TUnit | TZ => true
      case TInd("Nat", _) => true
      case TInd(n, _) => constructors.get(n).exists(_.forall(_.fields.isEmpty))
      case _ => false
    }

    /** An argument with the level of its variable, which stays the same under more binders. */
    private enum Ready {
      case Word(n: Int)
      case At(level: Int, to: Int => Arg)
      def arg(depth: Int): Arg = this match {
        case Word(n) => Arg.Word(n)
        case At(level, to) => to(depth - 1 - level)
      }
    }

    private def word(e: tautic.extract.ExtractedExpr): Option[Int] = e match {
      case EUnit => Some(0)
      case EZLit(_) => Some(0)
      case _ => None
    }

    /** `e` returns a value that whoever asked for it owns. `depth` counts the variables around it. */
    private def value(code: Code, env: Env, depth: Int): Exp = {
      def at(v: Var) = depth - 1 - env(v)
      code match {
        // Only ownership matters, so every number is 0.
        case Code.Literal(e) => word(e).fold(Con(0, Nil))(Word(_))
        case Code.Fail(_) => Fail
        case Code.Use(v, How.Move) => Move(at(v))
        case Code.Use(v, How.Copy) => if (isWord(v.ty)) Copy(at(v)) else Clone(at(v))
        case Code.Use(_, How.Borrow) => throw Outside
        case Code.Clone(c) => place(c, env, depth)((level, depth) => Clone(depth - 1 - level))
        case Code.Integer(_, args) => arguments(args.map((a, i) => (a, i, false)), env, depth) { (as, _) =>
          Op(0, as.collect { case Arg.Lend(x) => x })
        }
        case Code.Text(op, args) =>
          import tautic.kernel.StrPrimOp as S
          arguments(args.map((a, i) => (a, i, false)), env, depth) { (as, _) =>
            val read = Call(defs.length + as.length, as)
            op match {
              case S.Len | S.ToZ | S.IndexOf | S.CodeAt | S.Eq | S.Contains | S.IsZ | S.StartsWith => Own(read, Word(0))
              case _ => read
            }
          }
        case Code.Construct(ind, ctor, args) =>
          if (ind == "Rc") throw Outside
          val c = constructors(ind).indexWhere(_.name == ctor)
          if (args.isEmpty) Word(c) else arguments(args.map((a, i) => (a, i, true)), env, depth)((as, _) => Con(c, as))
        case Code.Call(name, args) => arguments(args, env, depth)((as, _) => Call(index(name), as))
        case Code.Let(v, x, alias, body) => bind(v, x, alias, env, depth)(value(body, _, _))
        case Code.Match(ind, s, branches) => cases(ind, s, branches, env, depth)(value)
        case Code.Closure(_, _, _, _) | Code.Partial(_, _) | Code.Apply(_, _) => throw Outside
      }
    }

    private def bind(v: Var, x: Code, alias: Boolean, env: Env, depth: Int)(body: (Env, Int) => Exp): Exp =
      if (!alias) Own(value(x, env, depth), body(env.updated(v, depth), depth + 1))
      else place(x, env, depth) { (level, depth) =>
        if (v.detached) Own(Clone(depth - 1 - level), body(env.updated(v, depth), depth + 1))
        else body(env.updated(v, level), depth)
      }

    private def cases(ind: String, s: Code, branches: List[(String, List[Option[Var]], Code)], env: Env, depth: Int)
                     (body: (Code, Env, Int) => Exp): Exp = {
      if (ind == "Rc") throw Outside
      place(s, env, depth) { (level, outer) =>
        val byName = branches.map(b => b._1 -> b).toMap
        Cases(outer - 1 - level, constructors(ind).map { c =>
          byName.get(c.name).fold((c.fields.length, Fail)) { case (_, vars, code) =>
            val n = vars.length
            val inner = env ++ vars.zipWithIndex.collect { case (Some(v), i) => v -> (outer + n - 1 - i) }
            // A field that is used after the value around it was moved is copied first.
            def copied(vs: List[Var], env: Env, depth: Int): Exp = vs match {
              case v :: rest => Own(Clone(depth - 1 - env(v)), copied(rest, env.updated(v, depth), depth + 1))
              case Nil => body(code, env, depth)
            }
            (n, copied(vars.flatten.filter(_.detached), inner, outer + n))
          }
        })
      }
    }

    /** Runs `k` with the level of a variable for the value of `code`, which stays where it is if it has a place. */
    private def place(code: Code, env: Env, depth: Int)(k: (Int, Int) => Exp): Exp = code match {
      case Code.Use(v, How.Borrow | How.Copy) => k(env(v), depth)
      case Code.Let(v, x, alias, body) => bind(v, x, alias, env, depth)(place(body, _, _)(k))
      case Code.Match(ind, s, branches) => cases(ind, s, branches, env, depth)(place(_, _, _)(k))
      case Code.Fail(_) => Fail
      case _ => Own(value(code, env, depth), k(depth, depth + 1))
    }

    /** Evaluates arguments in order. Those with a flag are given away, and the others are lent. */
    private def arguments(args: List[(Code, Int, Boolean)], env: Env, depth: Int)(k: (List[Arg], Int) => Exp): Exp = {
      def go(rest: List[(Code, Int, Boolean)], done: List[(Int, Ready)], depth: Int): Exp = rest match {
        case Nil => k(done.sortBy(_._1).map(_._2.arg(depth)), depth)
        case (a, i, false) :: rest => place(a, env, depth)((level, depth) => go(rest, (i, Ready.At(level, Arg.Lend(_))) :: done, depth))
        case (a, i, true) :: rest => a match {
          case Code.Literal(e) if word(e).isDefined => go(rest, (i, Ready.Word(0)) :: done, depth)
          case Code.Use(v, How.Move) => go(rest, (i, Ready.At(env(v), Arg.Move(_))) :: done, depth)
          case Code.Use(v, How.Copy) if isWord(v.ty) => go(rest, (i, Ready.At(env(v), Arg.Copy(_))) :: done, depth)
          case _ => Own(value(a, env, depth), go(rest, (i, Ready.At(depth, Arg.Move(_))) :: done, depth + 1))
        }
      }
      go(args, Nil, depth)
    }
  }
}
