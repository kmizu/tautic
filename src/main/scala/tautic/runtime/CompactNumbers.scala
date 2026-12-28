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
  private val Number = Term.Ind(Name)

  /** The functions of the library that need no recursion with this representation. A program can have
    * its own functions with these names, which stay as they are. */
  def operations(env: ElabEnv): Set[String] =
    if (!FastDefinitions.fromLibrary(env, Name)) Set.empty
    else Operations.keySet -- (if (FastDefinitions.fromLibrary(env, "WellFounded")) Nil else List("divBigUInt", "modBigUInt"))

  /** The value of `term` for `#eval`, as text can show it. */
  def evaluate(env: ElabEnv, term: Term): Either[String, Term] = {
    val lowering = new Lowering(env.kernelEnv, operations(env))
    val compact = lowering.term(term)
    NbE.normalizeAllowPartial(lowering.program(compact), LocalCtx.empty, compact)
  }

  /** The environment in which `root` can run. Definitions that `root` does not reach stay as they are. */
  def program(env: KernelEnv, root: String, operations: Set[String]): KernelEnv =
    new Lowering(env, operations).program(Term.Const(root))

  def value(n: BigInt): Value = Value.VCtor(Name, if (n == 0) "Zero" else "Succ", List(Value.VZLit(n)))

  // ---- Terms that read and make numbers ----

  private val nothing = Term.USort(Sort.Prop) // Motives have no effect on evaluation.
  private def made(ctor: String, n: Term): Term = Term.App(Term.Ctor(Name, ctor), n)
  private def shift(t: Term): Term = Term.shift(t, 1)
  private def choose(condition: Term, yes: Term, no: Term): Term =
    Term.Match("Bool", Nil, nothing, condition, List(MatchBranch("True", Nil, yes), MatchBranch("False", Nil, no)))

  /** The number for an integer. Below 0 it is 0. */
  private def number(n: Term): Term = n match {
    case Term.ZLit(v) => made(if (v <= 0) "Zero" else "Succ", Term.ZLit(v.max(0)))
    case _ => Term.Let("n", Term.ZType, n, choose(Term.ZOp(ZPrimOp.Le, List(Term.Var(0), Term.ZLit(0))),
      made("Zero", Term.ZLit(0)), made("Succ", Term.Var(0))))
  }
  private def integer(n: Term): Term =
    Term.Match(Name, Nil, nothing, n, List("Zero", "Succ").map(MatchBranch(_, List("n"), Term.Var(0))))

  private def binary(result: Term => Term)(op: ZPrimOp): Term =
    Term.Lam("a", Number, Term.Lam("b", Number, result(Term.ZOp(op, List(integer(Term.Var(1)), integer(Term.Var(0)))))))

  private val Operations: Map[String, Term] = Map(
    "add" -> binary(number)(ZPrimOp.Add), "mul" -> binary(number)(ZPrimOp.Mul), "sub" -> binary(number)(ZPrimOp.Sub),
    "divBigUInt" -> binary(number)(ZPrimOp.Div), "modBigUInt" -> binary(number)(ZPrimOp.Rem),
    "beq" -> binary(identity)(ZPrimOp.Eq), "ble" -> binary(identity)(ZPrimOp.Le), "blt" -> binary(identity)(ZPrimOp.Lt),
    "bigUIntToBigInt" -> Term.Lam("n", Number, integer(Term.Var(0))),
    "bigIntToBigUInt" -> Term.Lam("n", Term.ZType, number(Term.Var(0))))

  private final class Lowering(env: KernelEnv, operations: Set[String]) {
    /** Another type with this name has other constructors, and stays as it is. */
    private val active = env.inductives.get(Name).exists(i =>
      i.params.isEmpty && i.constructors.map(c => c.name -> c.fields.map(_.ty)) == List("Zero" -> Nil, "Succ" -> List(Number)))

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
        val body = Operations.get(d.name).filter(_ => operations(d.name)).getOrElse(term(d.body))
        done(d.name) = d.copy(body = body)
        reach(body)
      }
      env.copy(defs = env.defs ++ done)
    }

    def term(t: Term): Term = if (!active) t else t match {
      case Term.Ctor(Name, "Zero") => number(Term.ZLit(0))
      case Term.Ctor(Name, "Succ") => Term.Lam("n", Number, number(Term.ZOp(ZPrimOp.Add, List(integer(Term.Var(0)), Term.ZLit(1)))))
      case Term.App(Term.Ctor(Name, "Succ"), _) =>
        // A literal is a long chain of `Succ`.
        var count = BigInt(0)
        var rest = t
        while (rest match { case Term.App(Term.Ctor(Name, "Succ"), n) => rest = n; true; case _ => false }) count += 1
        rest match {
          case Term.Ctor(Name, "Zero") => number(Term.ZLit(count))
          case _ => number(Term.ZOp(ZPrimOp.Add, List(integer(term(rest)), Term.ZLit(count))))
        }
      case Pretty.LargeNumber(n) if operations.nonEmpty => number(Term.ZLit(n))
      case Term.Match(Name, _, _, scrutinee, branches) =>
        // The field has the integer. The branch for `Succ` expects the number before.
        Term.Match(Name, Nil, nothing, term(scrutinee), branches.map { b =>
          val body = term(b.body)
          MatchBranch(b.ctorName, List("n"),
            if (b.fieldNames.isEmpty) shift(body)
            else Term.Let(b.fieldNames.head, Number, number(Term.ZOp(ZPrimOp.Sub, List(Term.Var(0), Term.ZLit(1)))), Term.shift(body, 1, 1)))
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
