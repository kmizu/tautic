package tautic.kernel

import scala.util.boundary
import scala.util.boundary.break

/**
 * Minimal, self-contained Trusted Kernel verifier for Farkas integer certificates (`Term.ZFarkas`).
 *
 * Both sides of a comparison are read as polynomials, and a certificate combines them linearly.
 * `verification/lean/Tautic/KernelLinear.lean` proves that reading a term this way keeps its value.
 *
 * Soundness guarantee:
 * - Every hypothesis proof in `witnesses` is independently type-checked by `TypeChecker`.
 * - Every inequality witness (`L <= R`) MUST have a non-negative `BigInt` multiplier (`weight >= 0`).
 * - A witness may also prove two inequalities `P and Q`. It then stands for the product of `P` and `Q`.
 * - Exact `BigInt` linear combination proves `sum <= 0`, which soundly implies:
 *     * `False` when `sum` is a positive constant `c > 0` (`c <= 0` contradiction);
 *     * `target <= 0` when `sum.coeffs == target.coeffs && sum.constVal >= target.constVal`;
 *     * `A != B` when `sum` proves `A < B` (`A - B + 1 <= 0`) or `B < A` (`B - A + 1 <= 0`);
 *     * `A == B` when `witnesses` proves `A <= B` and `auxWitnesses` proves `B <= A`.
 * - Zero axioms, zero external SMT solver in the TCB!
 */
object ZFarkasVerifier {

  /** A product of terms: how often each term occurs in it. It is never empty. */
  type Monomial = Map[Term, Int]

  /** A product with more terms than this is not multiplied out, and the certificate is rejected. */
  private val maxTerms = 4096

  final case class LinExpr(constVal: BigInt, coeffs: Map[Monomial, BigInt]) {
    def isZeroCoeffs: Boolean = coeffs.isEmpty

    def unary_- : LinExpr =
      LinExpr(-constVal, coeffs.view.mapValues(-_).toMap)

    def +(other: LinExpr): LinExpr = {
      val merged = scala.collection.mutable.Map.from(coeffs)
      for ((k, v) <- other.coeffs) {
        val next = merged.getOrElse(k, BigInt(0)) + v
        if (next == 0) merged.remove(k) else merged.update(k, next)
      }
      LinExpr(constVal + other.constVal, merged.toMap)
    }

    def -(other: LinExpr): LinExpr = this + (-other)

    def scale(factor: BigInt): LinExpr =
      if (factor == 0) LinExpr.Zero
      else LinExpr(constVal * factor, coeffs.view.mapValues(_ * factor).toMap)

    /** The product, unless it is too large. */
    def *(other: LinExpr): Option[LinExpr] =
      Option.when(coeffs.size.toLong * other.coeffs.size <= maxTerms) {
        val products = for ((a, x) <- coeffs.iterator; (b, y) <- other.coeffs.iterator)
          yield LinExpr(BigInt(0), Map(b.foldLeft(a) { case (all, (t, n)) => all.updated(t, all.getOrElse(t, 0) + n) } -> x * y))
        products.foldLeft(scale(other.constVal) + LinExpr(BigInt(0), other.coeffs).scale(constVal))(_ + _)
      }
  }

  object LinExpr {
    val Zero: LinExpr = LinExpr(BigInt(0), Map.empty)
    def const(v: BigInt): LinExpr = LinExpr(v, Map.empty)
    def atom(t: Term): LinExpr = LinExpr(BigInt(0), Map(Map(stripNames(t) -> 1) -> BigInt(1)))
  }

  private enum LinConstraint {
    case LeZero(expr: LinExpr) // expr <= 0 (requires weight >= 0)
    case EqZero(expr: LinExpr) // expr == 0 (any BigInt weight)
  }

  private enum TargetKind {
    case TFalse
    case TLeZero(expr: LinExpr)
    case TNeq(lhs: LinExpr, rhs: LinExpr)
    case TEq(lhs: LinExpr, rhs: LinExpr)
  }

  /** Strip display binder names so structural Map equality is exact alpha-equivalence. */
  private def stripNames(term: Term): Term = term match {
    case Term.USort(_) | Term.Var(_) | Term.Const(_) | Term.Ind(_) | Term.Ctor(_, _) | Term.ZType | Term.ZLit(_) | Term.StrType | Term.StrLit(_) =>
      term
    case Term.Pi(_, d, c)        => Term.Pi("_", stripNames(d), stripNames(c))
    case Term.Lam(_, d, b)       => Term.Lam("_", stripNames(d), stripNames(b))
    case Term.App(f, a)          => Term.App(stripNames(f), stripNames(a))
    case Term.Let(_, t, v, b)    => Term.Let("_", stripNames(t), stripNames(v), stripNames(b))
    case Term.ZOp(op, args)      => Term.ZOp(op, args.map(stripNames))
    case Term.StrOp(op, args)    => Term.StrOp(op, args.map(stripNames))
    case Term.Match(i, ps, m, s, brs) =>
      Term.Match(
        i,
        ps.map(stripNames),
        stripNames(m),
        stripNames(s),
        brs.map(br => MatchBranch(br.ctorName, br.fieldNames.map(_ => "_"), stripNames(br.body)))
      )
    case Term.Fix(_, r, t, b) =>
      Term.Fix("_", r, stripNames(t), stripNames(b))
    case Term.MutualFix(defs, sel) =>
      Term.MutualFix(defs.map(d => MutualFixDef("_", d.recArgIdx, stripNames(d.ty), stripNames(d.body))), sel)
    case Term.ZFarkas(t, w1, w2) =>
      Term.ZFarkas(
        stripNames(t),
        w1.map(w => ZFarkasTerm(stripNames(w.hypProof), w.weight)),
        w2.map(w => ZFarkasTerm(stripNames(w.hypProof), w.weight))
      )
  }

  /** `term` as a polynomial. There is none if multiplying it out gives too many terms. */
  def linearize(term: Term): Option[LinExpr] = term match {
    case Term.ZLit(c)                      => Some(LinExpr.const(c))
    case Term.ZOp(ZPrimOp.Neg, List(a))    => linearize(a).map(-_)
    case Term.ZOp(ZPrimOp.Add, List(a, b)) => both(a, b).map(_ + _)
    case Term.ZOp(ZPrimOp.Sub, List(a, b)) => both(a, b).map(_ - _)
    case Term.ZOp(ZPrimOp.Mul, List(a, b)) => both(a, b).flatMap(_ * _)
    case other                             => Some(LinExpr.atom(other))
  }

  private def both(a: Term, b: Term): Option[(LinExpr, LinExpr)] =
    for (x <- linearize(a); y <- linearize(b)) yield (x, y)

  /** A comparison `op(a, b)` that is true or false, as an expression that is at most zero. */
  def bound(op: ZPrimOp, a: Term, b: Term, expected: Boolean): Option[LinExpr] =
    both(a, b).flatMap { (x, y) =>
      (op, expected) match {
        case (ZPrimOp.Le, true)  => Some(x - y)
        case (ZPrimOp.Le, false) => Some(y - x + LinExpr.const(1))
        case (ZPrimOp.Lt, true)  => Some(x - y + LinExpr.const(1))
        case (ZPrimOp.Lt, false) => Some(y - x)
        case _                   => None
      }
    }

  private val TrueCtor: Term = Term.Ctor("Bool", "True")
  private val FalseCtor: Term = Term.Ctor("Bool", "False")

  private def parseBoolOpEq(expr: Term, boolLit: Term): Option[(ZPrimOp, Term, Term, Boolean)] = {
    if (boolLit != TrueCtor && boolLit != FalseCtor) return None
    val expectTrue = boolLit == TrueCtor
    expr match {
      case Term.ZOp(op, List(a, b)) if op.returnsBool => Some((op, a, b, expectTrue))
      case _                                          => None
    }
  }

  private def classifyHypothesis(kernelEnv: KernelEnv, localCtx: LocalCtx, rawTy: Term): Option[LinConstraint] = {
    val norm = NbE.normalize(kernelEnv, localCtx, rawTy)
    Term.splitApps(norm) match {
      case (Term.Ind("And"), List(left, right)) if kernelEnv.primitiveAnd =>
        // Two expressions that are at most zero have a product that is at least zero.
        (classifyComparison(kernelEnv, localCtx, left), classifyComparison(kernelEnv, localCtx, right)) match {
          case (Some(LinConstraint.LeZero(x)), Some(LinConstraint.LeZero(y))) => (x * y).map(p => LinConstraint.LeZero(-p))
          case _ => None
        }
      case _ => classifyComparison(kernelEnv, localCtx, norm)
    }
  }

  private def classifyComparison(kernelEnv: KernelEnv, localCtx: LocalCtx, norm: Term): Option[LinConstraint] =
    Term.splitApps(norm) match {
      case (Term.Ind("Eq"), List(ty, left, right)) =>
        val eqTy = NbE.normalize(kernelEnv, localCtx, ty)
        if (eqTy == Term.ZType) both(left, right).map((x, y) => LinConstraint.EqZero(x - y))
        else if (eqTy == Term.Ind("Bool"))
          parseBoolOpEq(left, right).orElse(parseBoolOpEq(right, left)).flatMap {
            case (ZPrimOp.Eq, a, b, true) => both(a, b).map((x, y) => LinConstraint.EqZero(x - y))
            case (op, a, b, expected)     => bound(op, a, b, expected).map(LinConstraint.LeZero(_))
          }
        else None
      case _ => None
    }

  private def classifyTarget(kernelEnv: KernelEnv, localCtx: LocalCtx, rawTarget: Term): Option[TargetKind] = {
    val norm = NbE.normalize(kernelEnv, localCtx, rawTarget)
    norm match {
      case Term.Ind("False") => Some(TargetKind.TFalse)
      case Term.Pi(_, dom, Term.Ind("False")) =>
        // `Not(Eq[BigInt, A](B))` after unfolding `Not`
        Term.splitApps(NbE.normalize(kernelEnv, localCtx, dom)) match {
          case (Term.Ind("Eq"), List(ty, a, b)) if NbE.normalize(kernelEnv, localCtx, ty) == Term.ZType =>
            both(a, b).map(TargetKind.TNeq(_, _))
          case _ => None
        }
      case _ =>
        Term.splitApps(norm) match {
          case (Term.Ind("Eq"), List(ty, left, right)) =>
            val eqTy = NbE.normalize(kernelEnv, localCtx, ty)
            if (eqTy == Term.ZType) both(left, right).map(TargetKind.TEq(_, _))
            else if (eqTy == Term.Ind("Bool"))
              parseBoolOpEq(left, right).orElse(parseBoolOpEq(right, left)).flatMap {
                case (ZPrimOp.Eq, a, b, true)  => both(a, b).map(TargetKind.TEq(_, _))
                case (ZPrimOp.Eq, a, b, false) => both(a, b).map(TargetKind.TNeq(_, _))
                case (op, a, b, expected)      => bound(op, a, b, expected).map(TargetKind.TLeZero(_))
              }
            else None
          case _ => None
        }
    }
  }

  private def evaluateCombination(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    witnesses: List[ZFarkasTerm]
  ): Either[KernelError, LinExpr] = boundary {
    var acc = LinExpr.Zero
    for (w <- witnesses) {
      val hypTy = TypeChecker.infer(kernelEnv, localCtx, w.hypProof) match {
        case Left(err) => break(Left(err))
        case Right(ty) => ty
      }
      classifyHypothesis(kernelEnv, localCtx, hypTy) match {
        case Some(LinConstraint.LeZero(expr)) =>
          if (w.weight < 0) {
            break(Left(KernelError("K035", s"Invalid ZFarkas certificate: negative weight ${w.weight} on inequality hypothesis")))
          }
          acc = acc + expr.scale(w.weight)
        case Some(LinConstraint.EqZero(expr)) =>
          acc = acc + expr.scale(w.weight)
        case None =>
          break(
            Left(
              KernelError(
                "K035",
                s"Invalid ZFarkas certificate: witness does not have a BigInt constraint type: '${Pretty.show(hypTy, localCtx.names)}'"
              )
            )
          )
      }
    }
    Right(acc)
  }

  private def impliesLeZero(sum: LinExpr, target: LinExpr): Boolean =
    LeanPolicy.linearImplication(sum.isZeroCoeffs, sum.constVal > 0,
      sum.coeffs == target.coeffs, sum.constVal >= target.constVal)

  def verify(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    targetProp: Term,
    witnesses: List[ZFarkasTerm],
    auxWitnesses: List[ZFarkasTerm]
  ): Either[KernelError, Unit] = {
    if (!kernelEnv.primitiveEq)
      return Left(KernelError("K035", "ZFarkas requires Eq[A: Type, x: A](y: A) with only Refl: Eq[A, x](x)"))
    for {
      sort <- TypeChecker.inferSort(kernelEnv, localCtx, targetProp)
      _ <-
        if (sort == Sort.Prop) Right(())
        else Left(KernelError("K035", s"ZFarkas target must live in Prop, found $sort"))
      targetKind <- classifyTarget(kernelEnv, localCtx, targetProp) match {
        case Some(tk) => Right(tk)
        case None =>
          Left(
            KernelError(
              "K035",
              s"ZFarkas target is not a recognized BigInt proposition: '${Pretty.show(targetProp, localCtx.names)}'"
            )
          )
      }
      // NbE visits both lists. No unchecked (possibly open) subterm may
      // survive registration just because the goal needs only one direction.
      _ <- targetKind match {
        case TargetKind.TEq(_, _) => Right(())
        case _ if auxWitnesses.isEmpty => Right(())
        case _ => Left(KernelError("K035", "Only equality accepts a second ZFarkas witness list"))
      }
      sum1 <- evaluateCombination(kernelEnv, localCtx, witnesses)
      ok <- targetKind match {
        case TargetKind.TFalse =>
          if (sum1.isZeroCoeffs && sum1.constVal > 0) Right(())
          else Left(KernelError("K035", s"ZFarkas certificate does not derive a contradiction (sum = $sum1)"))

        case TargetKind.TLeZero(tExpr) =>
          if (impliesLeZero(sum1, tExpr)) Right(())
          else Left(KernelError("K035", s"ZFarkas certificate mismatch: sum $sum1 does not imply $tExpr <= 0"))

        case TargetKind.TNeq(lhs, rhs) =>
          val ltTarget = lhs - rhs + LinExpr.const(1)
          val gtTarget = rhs - lhs + LinExpr.const(1)
          if (impliesLeZero(sum1, ltTarget) || impliesLeZero(sum1, gtTarget)) Right(())
          else Left(KernelError("K035", s"ZFarkas certificate does not imply inequality ($lhs != $rhs)"))

        case TargetKind.TEq(lhs, rhs) =>
          evaluateCombination(kernelEnv, localCtx, auxWitnesses).flatMap { sum2 =>
            val leTarget = lhs - rhs
            val geTarget = rhs - lhs
            if (impliesLeZero(sum1, leTarget) && impliesLeZero(sum2, geTarget)) Right(())
            else Left(KernelError("K035", s"ZFarkas certificate does not imply equality ($lhs == $rhs)"))
          }
      }
    } yield ok
  }
}
