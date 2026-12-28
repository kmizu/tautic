package tautic.tactic

import scala.collection.mutable
import tautic.elab.{ElabEnv, Instances, Records}
import tautic.kernel.*

/**
 * Proves equations that hold in every commutative ring.
 *
 * It writes both sides as a `RingFormula` over the terms that it does not understand, and `byRing` in
 * `stdlib/Ring.taut` turns a computation on these formulas into the proof.
 */
private[tactic] object RingTactic {
  private val traitName = "CommRing"

  /** Whether `Ring.taut` is imported. */
  def isAvailable(env: ElabEnv): Boolean = env.traits(traitName) && env.kernelEnv.contains("byRing")

  /** The value of `CommRing[ty]` that a `using` parameter would get here. */
  def ringOf(env: ElabEnv, ctx: LocalCtx, ty: Term): Option[Term] =
    Instances.summon(env, ctx, Term.App(Term.Ind(traitName), ty))

  def prove(env: ElabEnv, ctx: LocalCtx, target: Term, ring: Term, ty: Term, left: Term, right: Term): Option[Term] = {
    val reader = new Reader(env, ctx, ring, ty)
    val formulas = List(left, right).map(reader.read(_))
    val same = Term.apps(Term.Ctor("Eq", "Refl"), List(Term.Ind("Bool"), Term.Ctor("Bool", "True")))
    val proof = Term.apps(Term.Const("byRing"), List(ty, ring, reader.atoms) ++ formulas :+ same)
    Option.when(TypeChecker.check(env.kernelEnv, ctx, proof, target).isRight)(proof)
  }

  private final class Reader(env: ElabEnv, ctx: LocalCtx, ring: Term, ty: Term) {
    private val found = mutable.ArrayBuffer.empty[Term]
    private def member(name: String): Term = Records.project(env, ring, traitName, List(ty), name).get._1
    private val constants = List("RingZero" -> member("zero"), "RingOne" -> member("one"))
    private val negate = member("negate")
    private val binary = List("RingPlus" -> member("plus"), "RingTimes" -> member("times"))

    private def same(a: Term, b: Term): Boolean = a == b || {
      val fuel = new NbE.Fuel()
      val values = NbE.buildEvalEnv(env.kernelEnv, ctx, fuel)
      NbE.areConvertible(env.kernelEnv, ctx.depth, NbE.evaluate(env.kernelEnv, values, a, fuel), NbE.evaluate(env.kernelEnv, values, b, fuel), fuel)
    }

    private def formula(name: String, args: Term*): Term = Term.apps(Term.Ctor("RingFormula", name), args.toList)

    def read(term: Term): Term =
      // A definition may hide an operation.
      Iterator.iterate(Option(term))(_.flatMap(unfold)).takeWhile(_.nonEmpty).flatten.flatMap(operation).nextOption().getOrElse {
        val known = found.indexWhere(same(_, term))
        if (known < 0) found += term
        formula("RingAtom", ArithTactic.bigUIntLit(if (known < 0) found.size - 1 else known))
      }

    /** Replace the function that `term` calls by its body, or read a field of a record that is written out. */
    private def unfold(term: Term): Option[Term] = Term.splitApps(term) match {
      case (Term.Const(name), args) =>
        env.kernelEnv.defs.get(name).filter(_.transparent).map(d => args.foldLeft(d.body) {
          case (Term.Lam(_, _, body), arg) => Term.subst(body, 0, arg)
          case (function, arg) => Term.App(function, arg)
        })
      case (Term.Match(ind, params, motive, record, branches), args) =>
        val written = Iterator.iterate(Option(record))(_.flatMap(unfold)).takeWhile(_.nonEmpty).flatten.map(Term.splitApps).collectFirst {
          case (Term.Ctor(_, name), values) if values.size >= params.size => (name, values.drop(params.size))
        }
        for { (name, fields) <- written; branch <- branches.find(b => b.ctorName == name && b.arity == fields.size) }
          yield Term.apps(Term.substMany(branch.body, fields), args)
      case _ => None
    }

    private def operation(term: Term): Option[Term] =
      constants.collectFirst { case (name, value) if same(term, value) => formula(name) }.orElse(term match {
        case Term.App(Term.App(f, a), b) =>
          binary.collectFirst { case (name, op) if same(f, op) => formula(name, read(a), read(b)) }.orElse(negated(term))
        case _ => negated(term)
      })

    private def negated(term: Term): Option[Term] = term match {
      case Term.App(f, a) if same(f, negate) => Some(formula("RingNegate", read(a)))
      case _ => None
    }

    def atoms: Term = found.foldRight(Term.App(Term.Ctor("List", "Nil"), ty)) { (atom, rest) =>
      Term.apps(Term.Ctor("List", "Cons"), List(ty, atom, rest))
    }
  }
}
