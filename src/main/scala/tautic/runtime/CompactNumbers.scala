package tautic.runtime

import scala.collection.mutable
import tautic.elab.ElabEnv
import tautic.kernel.*

/** Evaluates programs with an integer inside each `BigUInt`, so that numbers can be large.
  *
  * A proof sees `Succ(Succ(Zero))`. Here the same number is `Succ` with the integer 2 in its field, and
  * a `match` puts the integer 1 back into a number for `case Succ(n)`. This rewrites a checked program
  * just before it runs. The kernel checks only the program as it was written, and never sees the result. */
object CompactNumbers {
  private val Name = "BigUInt"

  /** The functions of the library that need no recursion with this representation. A program can have
    * its own functions with these names, which stay as they are. */
  def operations(env: ElabEnv): Set[String] =
    if (!env.fromLibrary(Name)) Set.empty
    else Operations.keySet -- (if (env.fromLibrary("WellFounded")) Nil else List("divBigUInt", "modBigUInt"))

  /** The value of `term` for `#eval`, as text can show it. */
  def evaluate(env: ElabEnv, term: Term, maxSteps: Int = 50_000): Either[String, Term] = {
    val unfolded = env.kernelEnv.copy(defs = env.kernelEnv.defs.map((n, d) => n -> (if (d.isPartial) d.copy(transparent = true) else d)))
    val lowering = new Lowering(unfolded, operations(env))
    val compact = lowering.term(term)
    val program = lowering.program(compact)
    val fuel = new NbE.Fuel(maxSteps, Natives)
    try Right(NbE.quote(program, 0, NbE.evaluate(program, Nil, compact, fuel), fuel))
    catch {
      case e: FuelExceededException => Left(s"Evaluation step limit exceeded ($maxSteps steps): ${e.message}")
      case _: StackOverflowError => Left("Evaluation recursion depth limit exceeded (possible non-terminating partial function)")
    }
  }

  /** The environment in which `root` can run together with [[Natives]]. Definitions that `root` does not reach stay as they are. */
  def program(env: KernelEnv, root: String, operations: Set[String]): KernelEnv =
    new Lowering(env, operations).program(Term.Const(root))

  /** The number for an integer. Below 0 it is 0. */
  def value(n: BigInt): Value = Value.VCtor(Name, if (n.signum > 0) "Succ" else "Zero", List(Value.VZLit(n.max(0))))

  // ---- Functions that read and make numbers ----

  private val Plus = "BigUInt.plus"
  private val Before = "BigUInt.before"

  private def number(n: BigInt): Term = Term.App(Term.Ctor(Name, if (n > 0) "Succ" else "Zero"), Term.ZLit(n.max(0)))
  private def bool(b: Boolean): Value = Value.VCtor("Bool", if (b) "True" else "False", Nil)

  private def native(compute: (BigInt, BigInt) => Value): List[Value] => Option[Value] = {
    case List(Value.VCtor(Name, _, List(Value.VZLit(a))), Value.VCtor(Name, _, List(Value.VZLit(b)))) => Some(compute(a, b))
    case _ => None
  }

  private val Operations: NbE.Natives = Map(
    "add" -> native((a, b) => value(a + b)), "mul" -> native((a, b) => value(a * b)), "sub" -> native((a, b) => value(a - b)),
    "divBigUInt" -> native((a, b) => value(if (b == 0) 0 else a / b)), "modBigUInt" -> native((a, b) => value(if (b == 0) 0 else a % b)),
    "beq" -> native((a, b) => bool(a == b)), "ble" -> native((a, b) => bool(a <= b)), "blt" -> native((a, b) => bool(a < b)),
    "bigUIntToBigInt" -> { case List(Value.VCtor(Name, _, List(n))) => Some(n) case _ => None },
    "bigIntToBigUInt" -> { case List(Value.VZLit(n)) => Some(value(n)) case _ => None })

  /** What the evaluator computes for the definitions of a [[program]]. */
  val Natives: NbE.Natives = Operations.map((name, f) => compact(name) -> f) ++ Map[String, List[Value] => Option[Value]](
    Plus -> { case List(Value.VCtor(Name, _, List(Value.VZLit(n))), Value.VZLit(k)) => Some(value(n + k)) case _ => None },
    Before -> { case List(Value.VZLit(n)) => Some(value(n - 1)) case _ => None })

  // A name that no program has, so that a native never stands for another function called `add`.
  private def compact(name: String): String = s"$Name.$name"

  private def computed(name: String, arity: Int): (String, DefEntry) =
    name -> DefEntry(name, Term.USort(Sort.Prop), Term.Const(name), transparent = true, isProperty = false, axiomsUsed = Set.empty,
      groundOnly = true, paramArity = arity)
  private val Computed: Map[String, DefEntry] =
    Operations.keys.map(n => computed(compact(n), if (n.startsWith("big")) 1 else 2)).toMap + computed(Plus, 2) + computed(Before, 1)

  private def plus(n: Term, k: BigInt): Term = Term.apps(Term.Const(Plus), List(n, Term.ZLit(k)))

  private final class Lowering(env: KernelEnv, operations: Set[String]) {
    /** Another type with this name has other constructors, and stays as it is. */
    private val active = env.inductives.get(Name).exists(i =>
      i.params.isEmpty && i.constructors.map(c => c.name -> c.fields.map(_.ty)) == List("Zero" -> Nil, "Succ" -> List(Term.Ind(Name))))

    def program(root: Term): KernelEnv = if (!active) env else {
      val done = mutable.Map.empty[String, DefEntry]
      val waiting = mutable.Queue.empty[String]
      def reach(t: Term): Unit = constants(t, n => if (!done.contains(n)) env.defs.get(n).filter(!_.isProperty).foreach { d =>
        done(n) = d
        waiting += n
      })
      reach(root)
      while (waiting.nonEmpty) {
        val d = env.defs(waiting.dequeue())
        val body = term(d.body)
        done(d.name) = d.copy(body = body)
        reach(body)
      }
      env.copy(defs = env.defs ++ done ++ Computed)
    }

    def term(t: Term): Term = if (!active) t else t match {
      case Term.Const(name) if operations(name) => Term.Const(compact(name))
      case Term.Ctor(Name, "Zero") => number(0)
      case Term.Ctor(Name, "Succ") => Term.Lam("n", Term.Ind(Name), plus(Term.Var(0), 1))
      case Term.App(Term.Ctor(Name, "Succ"), _) =>
        // A literal is a long chain of `Succ`.
        var count = BigInt(0)
        var rest = t
        while (rest match { case Term.App(Term.Ctor(Name, "Succ"), n) => rest = n; true; case _ => false }) count += 1
        rest match {
          case Term.Ctor(Name, "Zero") => number(count)
          case _ => plus(term(rest), count)
        }
      case Pretty.LargeNumber(n) if operations.nonEmpty => number(n)
      case Term.Match(Name, _, _, scrutinee, branches) =>
        // The field has the integer. The branch for `Succ` expects the number before.
        Term.Match(Name, Nil, Term.USort(Sort.Prop), term(scrutinee), branches.map { b =>
          val body = term(b.body)
          MatchBranch(b.ctorName, List("n"),
            if (b.fieldNames.isEmpty) Term.shift(body, 1)
            else Term.Let(b.fieldNames.head, Term.Ind(Name), Term.App(Term.Const(Before), Term.Var(0)), Term.shift(body, 1, 1)))
        })
      case Term.App(f, a) => Term.App(term(f), term(a))
      case Term.Lam(n, d, b) => Term.Lam(n, term(d), term(b))
      case Term.Pi(n, d, c) => Term.Pi(n, term(d), term(c))
      case Term.Let(n, ty, v, b) => Term.Let(n, term(ty), term(v), term(b))
      case Term.Match(ind, params, motive, s, branches) =>
        Term.Match(ind, params.map(term), term(motive), term(s), branches.map(b => b.copy(body = term(b.body))))
      case Term.Fix(n, i, ty, b) => Term.Fix(n, i, term(ty), term(b))
      case Term.MutualFix(defs, i) => Term.MutualFix(defs.map(d => d.copy(ty = term(d.ty), body = term(d.body))), i)
      case Term.ZOp(op, args) => Term.ZOp(op, args.map(term))
      case Term.StrOp(op, args) => Term.StrOp(op, args.map(term))
      case Term.ZFarkas(p, ws, more) =>
        Term.ZFarkas(term(p), ws.map(w => w.copy(hypProof = term(w.hypProof))), more.map(w => w.copy(hypProof = term(w.hypProof))))
      case Term.USort(_) | Term.Var(_) | Term.Const(_) | Term.Ind(_) | Term.Ctor(_, _) | Term.ZType | Term.ZLit(_) | Term.StrType | Term.StrLit(_) => t
    }
  }

  private def constants(t: Term, found: String => Unit): Unit = t match {
    case Term.Const(n) => found(n)
    case Term.App(f, a) => constants(f, found); constants(a, found)
    case Term.Lam(_, d, b) => constants(d, found); constants(b, found)
    case Term.Pi(_, d, c) => constants(d, found); constants(c, found)
    case Term.Let(_, ty, v, b) => constants(ty, found); constants(v, found); constants(b, found)
    case Term.Match(_, params, motive, s, branches) =>
      params.foreach(constants(_, found)); constants(motive, found); constants(s, found); branches.foreach(b => constants(b.body, found))
    case Term.Fix(_, _, ty, b) => constants(ty, found); constants(b, found)
    case Term.MutualFix(defs, _) => defs.foreach { d => constants(d.ty, found); constants(d.body, found) }
    case Term.ZOp(_, args) => args.foreach(constants(_, found))
    case Term.StrOp(_, args) => args.foreach(constants(_, found))
    case Term.ZFarkas(p, ws, more) => constants(p, found); (ws ++ more).foreach(w => constants(w.hypProof, found))
    case Term.USort(_) | Term.Var(_) | Term.Ind(_) | Term.Ctor(_, _) | Term.ZType | Term.ZLit(_) | Term.StrType | Term.StrLit(_) => ()
  }
}
