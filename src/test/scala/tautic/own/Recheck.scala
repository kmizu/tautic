package tautic.own

import scala.collection.immutable.BitSet
import scala.collection.mutable
import scala.util.control.NoStackTrace
import tautic.extract.ExtractedExpr.*
import tautic.extract.ExtractedModule
import tautic.extract.ExtractedType
import tautic.extract.ExtractedType.*

/** Checks the output of [[OwnershipCheck]] again. That check infers, and this one only follows the moves
  * that are written in the code. [[https://github.com/tautic-lang/tautic/blob/main/verification/lean/Tautic/OwnedHeap.lean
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
    /** Constructors have different numbers in the whole program. */
    case Con(c: Int, args: List[Arg])
    case Own(e: Exp, b: Exp)
    case Alias(x: Int, b: Exp)
    case Free(x: Int, b: Exp)
    /** The branches are for the constructors from `first` on. */
    case Cases(x: Int, first: Int, branches: List[(Int, Exp)])
    case Call(f: Int, args: List[Arg])
    case Fail
    /** The code gets here only if it borrows a function that runs once and calls it. */
    case Lost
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
      case Word(_) | Fail | Lost => Some(m)
      case Copy(x) => Option.when(read(x))(m)
      case Move(x) => move(m, x)
      case Clone(x) => Option.when(lend(m, x))(m)
      case Op(_, xs) => Option.when(xs.forall(read))(m)
      case Con(_, as) => if (as.forall(_.gives)) arguments(as) else None
      case Own(v, b) =>
        val root = c.own.length
        for (m <- check(sig, c, m, v); m <- check(sig, Ctx(c.own :+ true, (root, Nil) :: c.gamma), m, b)) yield m.filter(_._1 < root)
      case Alias(x, b) => c.gamma.lift(x).flatMap(p => check(sig, c.copy(gamma = p :: c.gamma), m, b))
      case Free(x, b) => c.gamma.lift(x).filter(p => c.own.lift(p._1).contains(true) && p._2.isEmpty).flatMap(p => check(sig, c, p :: m, b))
      case Cases(x, _, bs) => c.gamma.lift(x).filter(present(m, _)).flatMap { p =>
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

  /** The definitions that the language covers, the flags of all functions, and the names of the other definitions.
    * `once` counts the function values that run once, and `unknown` those with code that is not covered. */
  final case class Result(defs: List[Checked], sig: Vector[List[Boolean]], outside: List[String], once: Int, unknown: Int,
                          index: Map[String, Int], firstFunction: Int) {
    def rejected: List[String] = {
      val sets = flow(this)
      defs.filterNot { d =>
        val f = index(d.name)
        d.accepted(sig) && sets.check(d.owned.indices.toList.map(i => sets.params.getOrElse((f, i), BitSet.empty)), d.body)
          .exists(_.subsetOf(sets.results.getOrElse(f, BitSet.empty)))
      }.map(_.name)
    }
  }

  /** Which functions a value can be. Each parameter, each result and each field of a constructor has a set with the
    * constructors of these functions. Only functions that keep something count. A function inside of a value belongs
    * to its field. */
  final case class Flow(first: Int, params: Map[(Int, Int), BitSet], results: Map[Int, BitSet], fields: Map[(Int, Int), BitSet]) {
    /** The functions that the result of `e` can be, if the variables can be those in `vars`.
      * None if a set is too small, or if `e` can get to [[Exp.Lost]]. */
    def check(vars: List[BitSet], e: Exp): Option[BitSet] = {
      def fit(as: List[Arg], sets: Int => BitSet) = as.zipWithIndex.forall {
        case (Arg.Move(x), i) => vars.lift(x).exists(_.subsetOf(sets(i)))
        case (Arg.Lend(x), i) => vars.lift(x).exists(_.subsetOf(sets(i)))
        case _ => true
      }
      e match {
        case Word(_) | Copy(_) | Op(_, _) | Fail => Some(BitSet.empty)
        case Move(x) => vars.lift(x)
        case Clone(x) => vars.lift(x)
        case Con(c, as) => Option.when(fit(as, i => fields.getOrElse((c, i), BitSet.empty)))(if (c >= first) BitSet(c) else BitSet.empty)
        case Own(v, b) => check(vars, v).flatMap(s => check(s :: vars, b))
        case Alias(x, b) => vars.lift(x).flatMap(s => check(s :: vars, b))
        case Free(_, b) => check(vars, b)
        case Cases(x, from, bs) => vars.lift(x).flatMap(s => bs.zipWithIndex.foldRight(Option(BitSet.empty)) { case (((n, b), k), rest) =>
          if (skips(s, from + k, n)) rest
          else for (a <- check(inside(from + k, n) ++ vars, b); r <- rest) yield a ++ r
        })
        case Call(f, as) => Option.when(fit(as, i => params.getOrElse((f, i), BitSet.empty)))(results.getOrElse(f, BitSet.empty))
        case Lost => None
      }
    }
    def skips(s: BitSet, c: Int, n: Int): Boolean = c >= first && n > 0 && !s(c)
    def inside(c: Int, n: Int): List[BitSet] = List.tabulate(n)(i => fields.getOrElse((c, i), BitSet.empty))
  }

  /** The smallest sets for a program. */
  def flow(r: Result): Flow = {
    val params, fields = mutable.HashMap.empty[(Int, Int), BitSet]
    val results = mutable.HashMap.empty[Int, BitSet]
    var changed = true
    def add[K](table: mutable.Map[K, BitSet], k: K, s: BitSet): Unit = {
      val old = table.getOrElse(k, BitSet.empty)
      if (!s.subsetOf(old)) { table(k) = old | s; changed = true }
    }
    def of(e: Exp, vars: List[BitSet]): BitSet = {
      def pass(as: List[Arg])(to: (Int, BitSet) => Unit) = as.zipWithIndex.foreach {
        case (Arg.Move(x), i) => to(i, vars(x))
        case (Arg.Lend(x), i) => to(i, vars(x))
        case _ =>
      }
      e match {
        case Move(x) => vars(x)
        case Clone(x) => vars(x)
        case Con(c, as) => pass(as)((i, s) => add(fields, (c, i), s)); if (c >= r.firstFunction) BitSet(c) else BitSet.empty
        case Own(v, b) => of(b, of(v, vars) :: vars)
        case Alias(x, b) => of(b, vars(x) :: vars)
        case Free(_, b) => of(b, vars)
        case Cases(x, from, bs) => bs.zipWithIndex.foldLeft(BitSet.empty) { case (s, ((n, b), k)) =>
          if (from + k >= r.firstFunction && n > 0 && !vars(x)(from + k)) s
          else s | of(b, List.tabulate(n)(i => fields.getOrElse((from + k, i), BitSet.empty)) ++ vars)
        }
        case Call(f, as) => pass(as)((i, s) => add(params, (f, i), s)); results.getOrElse(f, BitSet.empty)
        case _ => BitSet.empty
      }
    }
    while (changed) {
      changed = false
      for (d <- r.defs) {
        val f = r.index(d.name)
        add(results, f, of(d.body, d.owned.indices.toList.map(i => params.getOrElse((f, i), BitSet.empty))))
      }
    }
    Flow(r.firstFunction, params.toMap, results.toMap, fields.toMap)
  }

  /** The same definitions, which free variables before their last call instead of after it, as LLVM output does:
    *
    *   - The arguments that the call owns move out of their variables first.
    *   - A value that the caller owns and lends to the call alone goes to a copy of the callee that frees it.
    *   - Then the caller frees everything that it does not lend. */
  def early(r: Result): Result = {
    val sig = mutable.ArrayBuffer.from(r.sig)
    val sources = r.defs.map(d => r.index(d.name) -> d).toMap
    val variants = mutable.LinkedHashMap.empty[(Int, Set[Int]), Int]
    def generated(d: Checked) = d.name.startsWith("call ")
    def variant(f: Int, handed: Set[Int]): Int =
      if (handed.isEmpty) f
      else variants.getOrElseUpdate((f, handed), {
        sig += r.sig(f).zipWithIndex.map((own, i) => own || handed(i))
        sig.length - 1
      })
    def separate(a: Place, b: Place) = a._1 != b._1 || !a._2.startsWith(b._2) && !b._2.startsWith(a._2)

    def last(c: Ctx, m: List[Place], f: Int, as: List[Arg]): Exp = {
      val lent = as.zipWithIndex.collect { case (Arg.Lend(x), i) => i -> c.gamma(x) }
      val handed =
        if (!sources.get(f).exists(!generated(_))) Set.empty[Int]
        else lent.collect { case (i, p) if c.own(p._1) && lent.forall((j, q) => i == j || separate(p, q)) => i }.toSet
      val needed = lent.collect { case (i, p) if !handed(i) => p._1 }.toSet
      val moved = m ++ as.collect { case Arg.Move(x) => c.gamma(x) } ++ lent.collect { case (i, p) if handed(i) => p }
      val done = c.own.indices.toList.filter(s => c.own(s) && !needed(s) && !moved.contains((s, Nil)))
      if (done.isEmpty && handed.isEmpty) Call(f, as)
      else {
        val first = as.zipWithIndex.collect {
          case (Arg.Copy(x), i) => i -> Copy(x)
          case (Arg.Move(x), i) => i -> Move(x)
          case (Arg.Lend(x), i) if handed(i) => i -> Move(x)
        }
        val n = first.length
        val place = first.map(_._1).zipWithIndex.toMap
        val passed = as.zipWithIndex.map {
          case (_, i) if place.contains(i) => Arg.Move(n - 1 - place(i))
          case (Arg.Lend(x), _) => Arg.Lend(x + n)
          case (a, _) => a
        }
        val call = done.foldRight[Exp](Call(variant(f, handed), passed))((s, b) => Free(c.gamma.indexOf((s, Nil)) + n, b))
        first.zipWithIndex.foldRight(call) { case (((_, e), k), b) =>
          Own(e match { case Copy(x) => Copy(x + k); case Move(x) => Move(x + k); case e => e }, b)
        }
      }
    }
    def tail(c: Ctx, m: List[Place], e: Exp): Exp = e match {
      case Own(v, b) => check(r.sig, c, m, v).fold(e)(m =>
        Own(v, tail(Ctx(c.own :+ true, (c.own.length, Nil) :: c.gamma), m, b)))
      case Alias(x, b) => Alias(x, tail(c.copy(gamma = c.gamma(x) :: c.gamma), m, b))
      case Cases(x, first, bs) => Cases(x, first, bs.map((n, b) => n -> tail(c.fields(c.gamma(x), n), m, b)))
      case Call(f, as) => last(c, m, f, as)
      case _ => e
    }
    def whole(d: Checked, owned: List[Boolean], name: String) =
      Checked(name, owned, if (generated(d)) d.body else tail(Ctx(owned.toVector, List.tabulate(owned.length)((_, Nil))), Nil, d.body))

    val defs = r.defs.map(d => whole(d, d.owned, d.name))
    val copies = mutable.ListBuffer.empty[Checked]
    // The code of a copy can need more copies.
    while (copies.length < variants.size) {
      val ((f, handed), at) = variants.toList(copies.length)
      copies += whole(sources(f), sig(at), s"${sources(f).name} with ${handed.toList.sorted.mkString(" ")}")
    }
    Result(defs ++ copies, sig.toVector, r.outside, r.once, r.unknown, r.index ++ copies.map(_.name).zip(variants.values), r.firstFunction)
  }

  /** Reference counts have no counterpart, nor do some uses of functions that hold borrowed values. */
  private object Outside extends Exception with NoStackTrace

  def apply(module: ExtractedModule, defs: List[OwnedDef], ownership: OwnershipCheck): Result =
    Translation(module, defs, ownership).result

  /** Function values become constructors that hold what the function keeps, and a call of an unknown function goes to
    * a definition with one branch for each function in the program:
    *
    *   - A function that can run many times is lent to its call, and its code reads what the function keeps.
    *   - A function that moves what it keeps runs once. The call owns it, as the last call of [[OwnershipCheck.spends]].
    *     The model frees the rest of the function in the call, where LLVM output leaves that to the caller.
    *
    * If the call lends a function that runs once, the branch is `Lost`, and [[Flow]] shows that it does not happen.
    *
    * A constructor cannot hold a borrowed value. So a function that does is no value here: whoever would get the function
    * gets what it keeps instead, in a copy of the definition that calls the code of the function directly. */
  private final class Translation(module: ExtractedModule, defs: List[OwnedDef], ownership: OwnershipCheck) {
    private val byName = defs.map(d => d.name -> d).toMap
    private val constructors = module.dataDecls.map(d => d.name -> d.constructors).toMap
    private val once: Set[(String, Int)] = (for {
      s <- ownership.signatures; ((_, way), i) <- s.params.zipWithIndex if way == Passing.Once
    } yield (s.name, i)).toSet
    // The operations on strings are functions that only read. One follows the definitions for each number of arguments.
    private val Readers = 5

    /** The number of the first constructor of each type. Functions follow. */
    private val first: Map[String, Int] = module.dataDecls.map(_.name).zip(module.dataDecls.scanLeft(0)(_ + _.constructors.length)).toMap
    private val firstFunction = module.dataDecls.map(_.constructors.length).sum

    private val index = mutable.Map.from(defs.map(_.name).zipWithIndex)
    private val signatures = mutable.ArrayBuffer.from(
      defs.map(d => d.params.zipWithIndex.map { case ((_, own), i) => own || once((d.name, i)) }) ++ List.tabulate(Readers)(List.fill(_)(false)))
    private def declare(name: String, owned: List[Boolean]): Int = index.getOrElseUpdate(name, {
      signatures += owned
      signatures.length - 1
    })

    /** A function that holds borrowed values: its code, and what it keeps, which can be another such function.
      * `made` has the code of values that are computed only to be kept. */
    private final case class Known(code: Code.Closure, kept: List[Kept], made: Map[Var, Code] = Map.empty) {
      /** The variables with the values that it keeps, and whether the last call of the function may move them. */
      def values: List[(Var, Boolean)] = kept.flatMap {
        case Kept.Value(v, moves) => List(v -> moves)
        case Kept.Function(f) => f.values
      }
      /** The same function in a definition that gets the values as parameters. */
      def fresh: Known = Known(code, kept.map {
        case Kept.Value(v, moves) => Kept.Value(Var(v.name, v.ty), moves)
        case Kept.Function(f) => Kept.Function(f.fresh)
      })
      def lent: Known = copy(kept = kept.map {
        case Kept.Value(v, _) => Kept.Value(v, false)
        case Kept.Function(f) => Kept.Function(f.lent)
      })
      /** Tells apart functions that need different definitions. */
      def shape: List[AnyRef] = code :: kept.collect { case Kept.Function(f) => f.shape }
      def nesting: Int = 1 + kept.collect { case Kept.Function(f) => f.nesting }.maxOption.getOrElse(0)
    }
    private enum Kept {
      case Value(variable: Var, moves: Boolean)
      case Function(known: Known)
    }

    /** The levels of the variables, and the variables that stand for a known function. */
    private final case class Env(levels: Map[Var, Int], known: Map[Var, Known] = Map.empty) {
      def apply(v: Var): Int = levels.getOrElse(v, throw Outside)
      def updated(v: Var, level: Int): Env = copy(levels = levels.updated(v, level))
      def ++(more: Iterable[(Var, Int)]): Env = copy(levels = levels ++ more)
    }

    lazy val result: Result = {
      val done = defs.map(d => d -> attempt(Checked(d.name, signatures(index(d.name)),
        value(d.body, parameters(d.params.map(_._1)), d.params.length))))
      val generated = functions()
      Result(done.flatMap(_._2) ++ direct.toList.flatMap(_._2) ++ generated, signatures.toVector,
        done.collect { case (d, None) => d.name } ++ direct.collect { case (name, None) => name },
        found.count(_.runsOnce), found.count(_.definition.isEmpty), index.toMap, firstFunction)
    }
    private def attempt[A](a: => A): Option[A] = try Some(a) catch { case Outside => None }
    private def parameters(vs: List[Var]): Env = Env(vs.zipWithIndex.map((v, i) => v -> (vs.length - 1 - i)).toMap)

    /** The definitions for known functions. A definition is declared before its body is translated, as it can be recursive. */
    private val direct = mutable.LinkedHashMap.empty[String, Option[Checked]]
    private val directNames = mutable.Map.empty[AnyRef, String]
    private def directly(key: AnyRef, name: String, owned: List[Boolean])(body: => Exp): Int = {
      val unique = directNames.getOrElseUpdate(key, s"$name, copy ${directNames.size}")
      val at = declare(unique, owned)
      if (!direct.contains(unique)) {
        direct(unique) = None
        direct(unique) = attempt(Checked(unique, owned, body))
      }
      at
    }

    private def known(c: Code, env: Env): Option[Known] = c match {
      case f @ Code.Closure(_, captures, _, _)
          if captures.exists((v, how) => env.known.contains(v) || how == How.Borrow && !isWord(v.ty)) =>
        val function = Known(f, captures.map((v, how) => env.known.get(v) match {
          case Some(inner) => Kept.Function(if (how == How.Move) inner else inner.lent)
          case None => Kept.Value(v, how == How.Move)
        }))
        // A recursive definition can wrap a function again in each call.
        if (function.nesting > 8) throw Outside
        Some(function)
      case Code.Let(v, x, false, body) => known(body, env).map(f => f.copy(made = f.made.updated(v, x)))
      case Code.Use(v, _) => env.known.get(v)
      case _ => None
    }
    /** What a call passes in place of the function. `owns` says whether the callee may call it for the last time. */
    private def passes(f: Known, owns: Boolean): List[(Code, Boolean)] =
      f.values.map((v, moves) => (f.made.getOrElse(v, Code.Use(v, if (moves) How.Move else How.Borrow)), moves && owns))

    /** Calls a definition that gets known functions. */
    private def specialized(name: String, args: List[(Code, Int, Boolean)], env: Env, depth: Int): Exp = {
      val functions = args.flatMap((a, i, owns) => known(a, env).map(f => i -> (if (owns) f else f.lent, passes(f, owns)))).toMap
      val d = byName(name)
      val starts = d.params.indices.map(i => functions.get(i).fold(1)(_._2.length)).scanLeft(0)(_ + _)
      val flags = signatures(index(name))
      val owned = d.params.indices.toList.flatMap(i => functions.get(i).fold(List(flags(i)))(_._2.map(_._2)))
      val at = directly((name, functions.toList.sortBy(_._1).map { case (i, (f, _)) => (i, f.shape) }, owned), name, owned) {
        val params = d.params.zipWithIndex.map { case ((v, _), i) => v -> functions.get(i).map(_._1.fresh) }
        val vars = params.flatMap((v, f) => f.fold(List(v))(_.values.map(_._1)))
        value(d.body, parameters(vars).copy(known = params.collect { case (v, Some(f)) => v -> f }.toMap), vars.length)
      }
      val passed = args.flatMap { case (a, i, owns) =>
        functions.get(i).fold(List((a, starts(i), owns)))(_._2.zipWithIndex.map { case ((k, own), j) => (k, starts(i) + j, own) })
      }
      arguments(passed, env, depth)((as, _) => Call(at, as))
    }

    /** Calls the code of a known function. */
    private def enter(f: Known, owns: Boolean, args: List[(Code, Int, Boolean)], env: Env, depth: Int): Exp = {
      val Code.Closure(params, captures, body, _) = f.code
      if (args.length != params.length) throw Outside
      val kept = passes(f, owns)
      val owned = kept.map(_._2) ++ params.map(!_._2)
      val at = directly((f.shape, owned), "function", owned) {
        val inner = captures.map(_._1).zip((if (owns) f else f.lent).kept).map {
          case (v, Kept.Value(_, _)) => v -> None
          case (v, Kept.Function(g)) => v -> Some(g.fresh)
        }
        val vars = inner.flatMap((v, g) => g.fold(List(v))(_.values.map(_._1))) ++ params.map(_._1)
        value(body, parameters(vars).copy(known = inner.collect { case (v, Some(g)) => v -> g }.toMap), vars.length)
      }
      arguments(kept.zipWithIndex.map { case ((k, own), i) => (k, i, own) } ++
        args.map((a, i, lent) => (a, kept.length + i, !lent)), env, depth)((as, _) => Call(at, as))
    }

    private def isWord(t: ExtractedType): Boolean = t match {
      case TUnit | TZ => true
      case TInd("BigUInt", _) => true
      case TInd(n, _) => constructors.get(n).exists(_.forall(_.fields.isEmpty))
      case _ => false
    }

    /** A function in the source or a definition with some of its arguments. `lends` has a flag for each argument to come. */
    private final class Function(val name: String, val keeps: Int, val lends: List[Boolean], code: Boolean => Exp) {
      private def owned(once: Boolean) = List.fill(keeps)(once) ++ lends.map(!_)
      private def checked(once: Boolean) = attempt(Checked(name, owned(once), code(once)))
      /** None for code that the language does not cover. */
      lazy val definition: Option[Checked] = checked(once = false).filter(_.accepted(signatures.toVector)).orElse(checked(once = true))
      lazy val runsOnce: Boolean = definition.exists(_.owned.take(keeps).contains(true))
      lazy val number: Int = declare(name, definition.get.owned)
    }
    private val sources = mutable.LinkedHashMap.empty[AnyRef, Int]
    private val found = mutable.ArrayBuffer.empty[Function]
    private def label(key: AnyRef)(f: => Function): Int = sources.getOrElseUpdate(key, { found += f; found.length - 1 })

    /** A call of an unknown function. It owns the function if `once`, and the flags say which arguments it owns. */
    private final case class Dispatch(once: Boolean, gives: List[Boolean])
    private val dispatches = mutable.LinkedHashMap.empty[Dispatch, Int]
    private def dispatch(d: Dispatch): Int = dispatches.getOrElseUpdate(d, {
      // A function can return another one that takes the rest of the arguments.
      for (n <- 1 until d.gives.length) dispatch(Dispatch(true, d.gives.drop(n)))
      declare(s"call ${if (d.once) "once" else "many"} ${d.gives.map(g => if (g) "own" else "lend").mkString(" ")}", d.once :: d.gives)
    })

    private def functions(): List[Checked] = {
      // The code of a function can contain others.
      var i = 0
      while (i < found.length) { found(i).definition; i += 1 }
      for (f <- found if f.definition.nonEmpty) f.number
      val base = found.toList
      // A function that has only some of its arguments: which one, and how many.
      val partial = base.indices.toList.flatMap(l => (1 until base(l).lends.length).map(l -> _))
      val calls = dispatches.toList.map { case (d, at) =>
        val n = d.gives.length
        val depth = n + 1
        val arguments = d.gives.zipWithIndex.map((g, i) => (n - 1 - i, g))
        /** Continues with a function that has `had` arguments and what it keeps at `kept`. */
        def go(l: Int, kept: List[Int], had: List[Int], depth: Int, whole: Int => Arg): Exp = {
          val f = base(l)
          val left = f.lends.length - had.length
          if (f.definition.isEmpty) Fail
          else if (f.runsOnce && !d.once) Lost
          else if (n < left) {
            // The new value owns the function and all arguments so far.
            val all = had.map(_ -> d.once) ++ arguments
            owning(all, List.fill(all.length)(true), depth) { (as, depth) =>
              val partialAt = firstFunction + base.length + partial.indexOf(l -> all.length)
              if (d.once) Con(partialAt, whole(depth) :: as) else whole(depth) match {
                case Arg.Lend(x) => Own(Clone(x), Con(partialAt, Arg.Move(0) :: as.map(under)))
                case a => Con(partialAt, a :: as)
              }
            }
          } else {
            val (now, later) = arguments.splitAt(left)
            owning(kept.map(_ -> d.once) ++ had.map(_ -> d.once) ++ now, f.definition.get.owned, depth) { (as, depth) =>
              val call = Call(f.number, as)
              if (later.isEmpty) call
              else Own(call, owning((depth, true) :: later, true :: later.map(_._2), depth + 1)((as, _) =>
                Call(dispatch(Dispatch(true, later.map(_._2))), as)))
            }
          }
        }
        def fields(count: Int, depth: Int) = List.tabulate(count)(i => depth + count - 1 - i)
        val full = base.indices.toList.map { l =>
          val k = base(l).keeps
          (k, go(l, fields(k, depth), Nil, depth + k, depth => if (d.once) Arg.Move(depth - 1 - n) else Arg.Lend(depth - 1 - n)))
        }
        val some = partial.map { (l, had) =>
          val function :: first = fields(had + 1, depth): @unchecked
          val inner = depth + had + 1
          val k = base(l).keeps
          (had + 1, if (base(l).runsOnce && !d.once) Lost else Cases(inner - 1 - function, firstFunction, base.indices.toList.map(m =>
            if (m != l) (base(m).keeps, Fail)
            else (k, go(l, fields(k, inner), first, inner + k, depth => if (d.once) Arg.Move(depth - 1 - function) else Arg.Lend(depth - 1 - function))))))
        }
        Checked(index.collectFirst { case (name, `at`) => name }.get, d.once :: d.gives, Cases(depth - 1 - n, firstFunction, full ++ some))
      }
      base.flatMap(_.definition) ++ calls
    }
    private def under(a: Arg): Arg = a match {
      case Arg.Word(n) => Arg.Word(n)
      case Arg.Copy(x) => Arg.Copy(x + 1)
      case Arg.Move(x) => Arg.Move(x + 1)
      case Arg.Lend(x) => Arg.Lend(x + 1)
    }

    /** Passes variables, given by their levels and whether they may be moved, to parameters with the flags `owned`. */
    private def owning(vs: List[(Int, Boolean)], owned: List[Boolean], depth: Int)(k: (List[Arg], Int) => Exp): Exp = {
      def go(rest: List[((Int, Boolean), Boolean)], done: List[Int => Arg], depth: Int): Exp = rest match {
        case Nil => k(done.reverse.map(_(depth)), depth)
        case ((v, _), false) :: rest => go(rest, (d => Arg.Lend(d - 1 - v)) :: done, depth)
        case ((v, true), true) :: rest => go(rest, (d => Arg.Move(d - 1 - v)) :: done, depth)
        case ((v, false), true) :: rest => Own(Clone(depth - 1 - v), go(rest, (d => Arg.Move(d - 1 - depth)) :: done, depth + 1))
      }
      go(vs.zip(owned), Nil, depth)
    }

    /** A function operand and whether the call owns it. */
    private def operand(c: Code): (Code, Boolean) = c match {
      case Code.Use(v, _) => if (ownership.spends(c)) (Code.Use(v, How.Move), true) else (c, false)
      case Code.Let(_, _, _, _) | Code.Match(_, _, _) => (c, false)
      case _ => (c, true)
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
              case S.Len | S.ToZ | S.IndexOf | S.CodeAt | S.Eq | S.Contains | S.IsZ | S.StartsWith => Own(read, Op(0, Nil))
              case _ => read
            }
          }
        case Code.Construct(ind, ctor, args) =>
          if (ind == "Rc") throw Outside
          val c = first(ind) + constructors(ind).indexWhere(_.name == ctor)
          construct(c, args.map((a, i) => (a, i, true)), env, depth)
        case Code.Call(name, args) =>
          // A function that is called once goes to the callee, and a copy stands in for one that the caller keeps.
          val passed = args.map {
            case (a, i, false) if once((name, i)) =>
              val (f, owns) = operand(a)
              (if (owns) f else Code.Clone(f), i, true)
            case other => other
          }
          if (passed.exists((a, _, _) => known(a, env).nonEmpty)) specialized(name, passed, env, depth)
          else arguments(passed, env, depth)((as, _) => Call(index(name), as))
        case Code.Let(v, x, alias, body) => bind(v, x, alias, env, depth)(value(body, _, _))
        case Code.Match(ind, s, branches) => cases(ind, s, branches, env, depth)(value)
        case Code.Closure(params, captures, body, _) =>
          if (captures.exists((v, how) => how == How.Borrow && !isWord(v.ty))) throw Outside
          val l = label(code) {
            val vars = captures.map(_._1) ++ params.map(_._1)
            Function(s"function ${found.length}", captures.length, params.map(_._2), _ => value(body, parameters(vars), vars.length))
          }
          construct(firstFunction + l, captures.zipWithIndex.map { case ((v, how), i) => (Code.Use(v, if (how == How.Move) how else How.Copy), i, true) }, env, depth)
        case Code.Partial(name, args) =>
          val callee = byName(name)
          val flags = signatures(index(name))
          val l = label(code) {
            val (kept, rest) = callee.params.zip(flags).splitAt(args.length)
            Function(s"function ${found.length}", args.length, rest.map((_, own) => !own), once => {
              val n = callee.params.length
              owning(List.tabulate(n)(i => (n - 1 - i, once || i >= args.length)), flags, n)((as, _) => Call(index(name), as))
            })
          }
          construct(firstFunction + l, args.map((a, i) => (a, i, true)), env, depth)
        case Code.Apply(f, args) =>
          val (function, owns) = operand(f)
          known(function, env).fold(arguments((function, -1, owns) :: args.map((a, i, lent) => (a, i, !lent)), env, depth) { (as, _) =>
            Call(dispatch(Dispatch(owns, args.sortBy(_._2).map(!_._3))), as)
          })(enter(_, owns, args, env, depth))
      }
    }

    private def construct(c: Int, args: List[(Code, Int, Boolean)], env: Env, depth: Int): Exp =
      if (args.isEmpty) Word(c) else arguments(args, env, depth)((as, _) => Con(c, as))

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
        // A number is a word, and so is its predecessor. The model says nothing about their values.
        if (ind == "BigUInt") Own(Op(0, List(outer - 1 - level)), Cases(0, first(ind), constructors(ind).map { c =>
          byName.get(c.name).fold((0, Fail)) {
            case (_, List(v), code) => (0, Own(Op(0, List(outer - level)), body(code, v.fold(env)(env.updated(_, outer + 1)), outer + 2)))
            case (_, _, code) => (0, body(code, env, outer + 1))
          }
        }))
        else Cases(outer - 1 - level, first(ind), constructors(ind).map { c =>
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
