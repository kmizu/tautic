package tautic.kernel

import scala.util.boundary
import scala.util.boundary.break

/**
 * Minimal, self-contained Trusted Kernel verifier for Farkas linear integer certificates (`Term.ZFarkas`).
 *
 * Soundness guarantee:
 * - Every hypothesis proof in `witnesses` is independently type-checked by `TypeChecker`.
 * - Every inequality witness (`L <= R`) MUST have a non-negative `BigInt` multiplier (`weight >= 0`).
 * - Exact `BigInt` linear combination proves `sum <= 0`, which soundly implies:
 *     * `False` when `sum` is a positive constant `c > 0` (`c <= 0` contradiction);
 *     * `target <= 0` when `sum.coeffs == target.coeffs && sum.constVal >= target.constVal`;
 *     * `A != B` when `sum` proves `A < B` (`A - B + 1 <= 0`) or `B < A` (`B - A + 1 <= 0`);
 *     * `A == B` when `witnesses` proves `A <= B` and `auxWitnesses` proves `B <= A`.
 * - Zero axioms, zero external SMT solver in the TCB!
 */
object ZFarkasVerifier {

  final case class LinExpr(constVal: BigInt, coeffs: Map[Term, BigInt]) {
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
  }

  object LinExpr {
    val Zero: LinExpr = LinExpr(BigInt(0), Map.empty)
    def const(v: BigInt): LinExpr = LinExpr(v, Map.empty)
    def atom(t: Term): LinExpr = LinExpr(BigInt(0), Map(stripNames(t) -> BigInt(1)))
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

  def linearize(term: Term): LinExpr = term match {
    case Term.ZLit(c)                       => LinExpr.const(c)
    case Term.ZOp(ZPrimOp.Neg, List(a))     => -linearize(a)
    case Term.ZOp(ZPrimOp.Add, List(a, b))  => linearize(a) + linearize(b)
    case Term.ZOp(ZPrimOp.Sub, List(a, b))  => linearize(a) - linearize(b)
    case Term.ZOp(ZPrimOp.Mul, List(Term.ZLit(c), b)) => linearize(b).scale(c)
    case Term.ZOp(ZPrimOp.Mul, List(a, Term.ZLit(c))) => linearize(a).scale(c)
    case other                              => LinExpr.atom(other)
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
    val (head, args) = Term.splitApps(norm)
    head match {
      case Term.Ind("Eq") if args.length == 3 =>
        val eqTy = NbE.normalize(kernelEnv, localCtx, args(0))
        if (eqTy == Term.ZType) {
          Some(LinConstraint.EqZero(linearize(args(1)) - linearize(args(2))))
        } else if (eqTy == Term.Ind("Bool")) {
          parseBoolOpEq(args(1), args(2)).orElse(parseBoolOpEq(args(2), args(1))).flatMap {
            case (ZPrimOp.Le, a, b, true)  => Some(LinConstraint.LeZero(linearize(a) - linearize(b)))
            case (ZPrimOp.Le, a, b, false) => Some(LinConstraint.LeZero(linearize(b) - linearize(a) + LinExpr.const(1)))
            case (ZPrimOp.Lt, a, b, true)  => Some(LinConstraint.LeZero(linearize(a) - linearize(b) + LinExpr.const(1)))
            case (ZPrimOp.Lt, a, b, false) => Some(LinConstraint.LeZero(linearize(b) - linearize(a)))
            case (ZPrimOp.Eq, a, b, true)  => Some(LinConstraint.EqZero(linearize(a) - linearize(b)))
            case _                         => None
          }
        } else None
      case _ => None
    }
  }

  private def classifyTarget(kernelEnv: KernelEnv, localCtx: LocalCtx, rawTarget: Term): Option[TargetKind] = {
    val norm = NbE.normalize(kernelEnv, localCtx, rawTarget)
    norm match {
      case Term.Ind("False") => Some(TargetKind.TFalse)
      case Term.Pi(_, dom, Term.Ind("False")) =>
        // `Not(Eq[BigInt, A](B))` after unfolding `Not`
        val (h, as) = Term.splitApps(NbE.normalize(kernelEnv, localCtx, dom))
        h match {
          case Term.Ind("Eq") if as.length == 3 && NbE.normalize(kernelEnv, localCtx, as(0)) == Term.ZType =>
            Some(TargetKind.TNeq(linearize(as(1)), linearize(as(2))))
          case _ => None
        }
      case _ =>
        val (head, args) = Term.splitApps(norm)
        head match {
          case Term.Ind("Eq") if args.length == 3 =>
            val eqTy = NbE.normalize(kernelEnv, localCtx, args(0))
            if (eqTy == Term.ZType) {
              Some(TargetKind.TEq(linearize(args(1)), linearize(args(2))))
            } else if (eqTy == Term.Ind("Bool")) {
              parseBoolOpEq(args(1), args(2)).orElse(parseBoolOpEq(args(2), args(1))).map {
                case (ZPrimOp.Le, a, b, true)  => TargetKind.TLeZero(linearize(a) - linearize(b))
                case (ZPrimOp.Le, a, b, false) => TargetKind.TLeZero(linearize(b) - linearize(a) + LinExpr.const(1))
                case (ZPrimOp.Lt, a, b, true)  => TargetKind.TLeZero(linearize(a) - linearize(b) + LinExpr.const(1))
                case (ZPrimOp.Lt, a, b, false) => TargetKind.TLeZero(linearize(b) - linearize(a))
                case (ZPrimOp.Eq, a, b, true)  => TargetKind.TEq(linearize(a), linearize(b))
                case (ZPrimOp.Eq, a, b, false) => TargetKind.TNeq(linearize(a), linearize(b))
                case _                         => TargetKind.TFalse // unreachable for returnsBool
              }
            } else None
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
                s"Invalid ZFarkas certificate: witness does not have a linear BigInt constraint type: '${Pretty.show(hypTy, localCtx.names)}'"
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
              s"ZFarkas target is not a recognized linear BigInt proposition: '${Pretty.show(targetProp, localCtx.names)}'"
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
