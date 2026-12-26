package tautic.tactic

import scala.util.boundary
import scala.util.boundary.break
import tautic.kernel.*
import tautic.kernel.ZFarkasVerifier.LinExpr

/**
 * Proof-producing linear integer arithmetic solver for primitive `BigInt` (and `Int32`/`Int64`/`UInt32`/`UInt64`).
 *
 * Uses Fourier-Motzkin elimination over `BigInt` while tracking exact Farkas multipliers,
 * emitting a `Term.ZFarkas` certificate that is independently verified by `ZFarkasVerifier`
 * in the Trusted Kernel (zero axioms, zero untrusted SMT!).
 */
object ZOmegaTactic {

  private final case class BaseConstraint(
    proof: Term,
    expr: LinExpr, // expr <= 0 (or == 0 if isEq)
    isEq: Boolean,
    prop: Term // what `proof` proves
  )

  private final case class FmRow(
    expr: LinExpr,
    weights: Map[Int, BigInt] // baseIdx -> BigInt multiplier (-1 = negated target)
  ) {
    def scale(k: BigInt): FmRow =
      FmRow(expr.scale(k), weights.view.mapValues(_ * k).filter(_._2 != 0).toMap)

    def +(other: FmRow): FmRow = {
      val merged = scala.collection.mutable.Map.from(weights)
      for ((idx, wt) <- other.weights) {
        val next = merged.getOrElse(idx, BigInt(0)) + wt
        if (next == 0) merged.remove(idx) else merged.update(idx, next)
      }
      FmRow(expr + other.expr, merged.toMap)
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

  private[tactic] def buildAndLeft(p: Term, q: Term, proof: Term): Term = {
    val motive = Term.Lam("_a", Term.apps(Term.Ind("And"), List(p, q)), Term.shift(p, 1))
    Term.Match("And", List(p, q), motive, proof, List(MatchBranch("Intro", List("_l", "_r"), Term.Var(1))))
  }

  private[tactic] def buildAndRight(p: Term, q: Term, proof: Term): Term = {
    val motive = Term.Lam("_a", Term.apps(Term.Ind("And"), List(p, q)), Term.shift(q, 1))
    Term.Match("And", List(p, q), motive, proof, List(MatchBranch("Intro", List("_l", "_r"), Term.Var(0))))
  }

  private def extractConstraintsFromHyp(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    proof: Term,
    rawTy: Term,
    out: scala.collection.mutable.ListBuffer[BaseConstraint],
    depth: Int = 0
  ): Unit = {
    if (depth > 6) return
    val norm = NbE.normalize(kernelEnv, localCtx, rawTy)
    val (head, args) = Term.splitApps(norm)
    head match {
      case Term.Ind("And") if args.length == 2 =>
        extractConstraintsFromHyp(kernelEnv, localCtx, buildAndLeft(args(0), args(1), proof), args(0), out, depth + 1)
        extractConstraintsFromHyp(kernelEnv, localCtx, buildAndRight(args(0), args(1), proof), args(1), out, depth + 1)

      case Term.Ind("Subset") if args.length == 2 =>
        // Unpack `s : Subset[BigInt, P]` -> `s.proof : P(s.value)`!
        val dom = NbE.normalize(kernelEnv, localCtx, args(0))
        if (dom == Term.ZType) {
          val valMotive = Term.Lam("_s", norm, Term.ZType)
          val valTerm = Term.Match("Subset", args, valMotive, proof, List(MatchBranch("Mk", List("_v", "_p"), Term.Var(1))))
          val pfTy = NbE.normalize(kernelEnv, localCtx, Term.App(args(1), valTerm))
          val pfMotive = Term.Lam(
            "_s",
            norm,
            Term.App(
              Term.shift(args(1), 1),
              Term.Match("Subset", args.map(Term.shift(_, 1)), Term.Lam("_s2", Term.shift(norm, 1), Term.ZType), Term.Var(0), List(MatchBranch("Mk", List("_v", "_p"), Term.Var(1))))
            )
          )
          val pfTerm = Term.Match("Subset", args, pfMotive, proof, List(MatchBranch("Mk", List("_v", "_p"), Term.Var(0))))
          extractConstraintsFromHyp(kernelEnv, localCtx, pfTerm, pfTy, out, depth + 1)
        }

      case Term.Ind(indName) if args.isEmpty && Set("Int32", "Int64", "UInt32", "UInt64").contains(indName) =>
        // Automatically extract the built-in range invariant from any `x : Int32 / Int64 / UInt32 / UInt64`!
        kernelEnv.inductives.get(indName).foreach { indEntry =>
          indEntry.ctor("Mk").foreach { mkCtor =>
            if (mkCtor.fields.length == 2) {
              val valMotive = Term.Lam("_m", Term.Ind(indName), Term.ZType)
              val valTerm = Term.Match(indName, Nil, valMotive, proof, List(MatchBranch("Mk", List("_v", "_r"), Term.Var(1))))
              val inRangePred = mkCtor.fields(1).ty // mentions Var(0) = value field!
              val pfTy = NbE.normalize(kernelEnv, localCtx, Term.subst(inRangePred, 0, valTerm))
              val valTermUnder = Term.Match(indName, Nil, Term.Lam("_m2", Term.Ind(indName), Term.ZType), Term.Var(0), List(MatchBranch("Mk", List("_v", "_r"), Term.Var(1))))
              val pfMotive = Term.Lam("_m", Term.Ind(indName), Term.subst(Term.shift(inRangePred, 1, 1), 0, valTermUnder))
              val pfTerm = Term.Match(indName, Nil, pfMotive, proof, List(MatchBranch("Mk", List("_v", "_r"), Term.Var(0))))
              extractConstraintsFromHyp(kernelEnv, localCtx, pfTerm, pfTy, out, depth + 1)
            }
          }
        }

      case Term.Ind("Eq") if args.length == 3 =>
        val eqTy = NbE.normalize(kernelEnv, localCtx, args(0))
        if (eqTy == Term.ZType) difference(args(1), args(2)).foreach(out += BaseConstraint(proof, _, isEq = true, norm))
        else if (eqTy == Term.Ind("Bool")) {
          parseBoolOpEq(args(1), args(2)).orElse(parseBoolOpEq(args(2), args(1))).foreach {
            case (ZPrimOp.Eq, a, b, true) => difference(a, b).foreach(out += BaseConstraint(proof, _, isEq = true, norm))
            case (op, a, b, expected) => ZFarkasVerifier.bound(op, a, b, expected).foreach(out += BaseConstraint(proof, _, isEq = false, norm))
          }
        }

      case _ => ()
    }
  }

  private def collectBaseConstraints(kernelEnv: KernelEnv, localCtx: LocalCtx): Vector[BaseConstraint] = {
    val buf = scala.collection.mutable.ListBuffer.empty[BaseConstraint]
    for (idx <- localCtx.entries.indices) {
      localCtx.lookupType(idx).foreach { ty =>
        extractConstraintsFromHyp(kernelEnv, localCtx, Term.Var(idx), ty, buf)
      }
    }
    buf.toVector
  }

  private def isProduct(monomial: ZFarkasVerifier.Monomial): Boolean = monomial.values.sum > 1

  /** The products of two inequalities that share a product of variables with the problem. */
  private def products(bases: Vector[BaseConstraint], target: Option[LinExpr]): Vector[BaseConstraint] = {
    val wanted = (target ++ bases.map(_.expr)).flatMap(_.coeffs.keys).filter(isProduct).toSet
    val bounds = bases.filter(b => !b.isEq && !b.expr.isZeroCoeffs).distinctBy(_.expr)
    if (wanted.isEmpty || bounds.length > 16) Vector.empty
    else
      for {
        (a, i) <- bounds.zipWithIndex
        b <- bounds.drop(i)
        product <- a.expr * b.expr
        if product.coeffs.keys.exists(wanted)
      } yield {
        val both = List(a.prop, b.prop)
        BaseConstraint(Term.apps(Term.Ctor("And", "Intro"), both ++ List(a.proof, b.proof)), -product, isEq = false,
          Term.apps(Term.Ind("And"), both))
      }
  }

  private def findFarkasWitnesses(bases: Vector[BaseConstraint], target: Option[LinExpr]): Option[List[ZFarkasTerm]] =
    combine(bases, target).orElse {
      val more = products(bases, target)
      if (more.isEmpty) None else combine(bases ++ more, target)
    }

  /**
   * Find non-negative Farkas multipliers on `bases` (any sign for `isEq`) proving `target <= 0`
   * (or pure contradiction if `targetOpt` is None).
   */
  private def combine(
    bases: Vector[BaseConstraint],
    targetOpt: Option[LinExpr]
  ): Option[List[ZFarkasTerm]] = boundary {
    // Fast path 0: target is already a non-positive constant (e.g. `10 <= 2147483647` -> `-2147483637 <= 0`)!
    targetOpt.foreach { t =>
      if (t.isZeroCoeffs && t.constVal <= 0) break(Some(Nil))
    }

    // Build initial Fourier-Motzkin rows:
    // Each `LeZero` gives 1 row; each `EqZero` gives 2 rows (+expr <= 0 with +1, -expr <= 0 with -1).
    val rows = scala.collection.mutable.ListBuffer.empty[FmRow]
    for ((b, i) <- bases.zipWithIndex) {
      if (b.expr.isZeroCoeffs && b.expr.constVal > 0) {
        break(Some(List(ZFarkasTerm(b.proof, BigInt(1)))))
      }
      rows += FmRow(b.expr, Map(i -> BigInt(1)))
      if (b.isEq) {
        if (b.expr.isZeroCoeffs && b.expr.constVal < 0) {
          break(Some(List(ZFarkasTerm(b.proof, BigInt(-1)))))
        }
        rows += FmRow(-b.expr, Map(i -> BigInt(-1)))
      }
    }

    // Add negated target: `(-target) + 1 <= 0` with marker index -1
    targetOpt.foreach { t =>
      rows += FmRow((-t) + LinExpr.const(1), Map(-1 -> BigInt(1)))
    }

    def checkForWitness(currentRows: Iterable[FmRow]): Option[List[ZFarkasTerm]] = boundary {
      for (r <- currentRows) {
        if (r.expr.isZeroCoeffs && r.expr.constVal > 0) {
          val targetWeight = r.weights.getOrElse(-1, BigInt(0))
          if (targetWeight == 0) {
            val ws = r.weights.collect { case (idx, wt) if idx >= 0 && wt != 0 => ZFarkasTerm(bases(idx).proof, wt) }.toList
            break(Some(ws))
          } else if (targetWeight == 1) {
            // `(-target + 1) + sumH = c > 0` => `sumH = target + (c - 1)` with `c - 1 >= 0`!
            val ws = r.weights.collect { case (idx, wt) if idx >= 0 && wt != 0 => ZFarkasTerm(bases(idx).proof, wt) }.toList
            break(Some(ws))
          } else if (targetWeight > 1) {
            // Check exact divisibility by `targetWeight` so integer multipliers remain exact!
            val baseEntries = r.weights.filter { case (idx, wt) => idx >= 0 && wt != 0 }
            if (baseEntries.values.forall(_ % targetWeight == 0)) {
              val ws = baseEntries.map { case (idx, wt) => ZFarkasTerm(bases(idx).proof, wt / targetWeight) }.toList
              break(Some(ws))
            }
          }
        }
      }
      None
    }

    var active = rows.toVector
    checkForWitness(active).foreach(w => break(Some(w)))

    // Eliminate variables one by one via Fourier-Motzkin (bounded to stay fast)
    var steps = 0
    while (steps < 24 && active.length <= 200) {
      steps += 1
      val allVars = active.flatMap(_.expr.coeffs.keys).distinct
      if (allVars.isEmpty) break(None)

      // Pick variable minimizing (#pos * #neg)
      val chosenVar = allVars.minBy { v =>
        val pos = active.count(_.expr.coeffs.getOrElse(v, BigInt(0)) > 0)
        val neg = active.count(_.expr.coeffs.getOrElse(v, BigInt(0)) < 0)
        pos * neg
      }

      val posRows = active.filter(_.expr.coeffs.getOrElse(chosenVar, BigInt(0)) > 0)
      val negRows = active.filter(_.expr.coeffs.getOrElse(chosenVar, BigInt(0)) < 0)
      val zeroRows = active.filterNot(_.expr.coeffs.contains(chosenVar))

      val nextBuf = scala.collection.mutable.ListBuffer.from(zeroRows)
      for (p <- posRows; n <- negRows if nextBuf.length <= 240) {
        val cp = p.expr.coeffs(chosenVar)       // > 0
        val cn = -n.expr.coeffs(chosenVar)      // > 0
        val g = cp.gcd(cn)
        val combined = p.scale(cn / g) + n.scale(cp / g)
        // Quick check on combined row!
        if (combined.expr.isZeroCoeffs && combined.expr.constVal > 0) {
          checkForWitness(List(combined)).foreach(w => break(Some(w)))
        }
        nextBuf += combined
      }
      active = nextBuf.toVector
      checkForWitness(active).foreach(w => break(Some(w)))
    }
    None
  }

  private def difference(a: Term, b: Term): Option[LinExpr] =
    for (x <- ZFarkasVerifier.linearize(a); y <- ZFarkasVerifier.linearize(b)) yield x - y

  private def same(bases: Vector[BaseConstraint], a: Term, b: Term): Option[(List[ZFarkasTerm], List[ZFarkasTerm])] =
    for {
      d <- difference(a, b)
      w1 <- findFarkasWitnesses(bases, Some(d))
      w2 <- findFarkasWitnesses(bases, Some(-d))
    } yield (w1, w2)

  private def different(bases: Vector[BaseConstraint], a: Term, b: Term): Option[List[ZFarkasTerm]] =
    difference(a, b).flatMap { d =>
      findFarkasWitnesses(bases, Some(d + LinExpr.const(1))).orElse(findFarkasWitnesses(bases, Some(-d + LinExpr.const(1))))
    }

  /** Whether `targetType` compares integers. */
  def isAboutIntegers(kernelEnv: KernelEnv, localCtx: LocalCtx, targetType: Term): Boolean =
    Term.splitApps(NbE.normalize(kernelEnv, localCtx, targetType)) match {
      case (Term.Ind("Eq"), List(ty, a, b)) =>
        NbE.normalize(kernelEnv, localCtx, ty) == Term.ZType || parseBoolOpEq(a, b).orElse(parseBoolOpEq(b, a)).nonEmpty
      case _ => false
    }

  /** Entry point called from `OmegaTactic` and `Tactics.tryAutoProve`. */
  def solveGoal(kernelEnv: KernelEnv, localCtx: LocalCtx, targetType: Term): Option[Term] = {
    val norm = NbE.normalize(kernelEnv, localCtx, targetType)
    val (head, args) = Term.splitApps(norm)

    // Automatically split `And(P, Q)` goals (such as `InInt32(x) = (MIN <= x) /\ (x <= MAX)`!)
    if (head == Term.Ind("And") && args.length == 2) {
      for {
        p1 <- solveGoal(kernelEnv, localCtx, args(0))
        p2 <- solveGoal(kernelEnv, localCtx, args(1))
      } yield Term.apps(Term.Ctor("And", "Intro"), List(args(0), args(1), p1, p2))
    } else {
      val bases = collectBaseConstraints(kernelEnv, localCtx)
      val candidateOpt: Option[Term] = norm match {
        case Term.Ind("False") =>
          findFarkasWitnesses(bases, None).map(ws => Term.ZFarkas(targetType, ws))

        case Term.Pi(_, dom, Term.Ind("False")) =>
          val (h, as) = Term.splitApps(NbE.normalize(kernelEnv, localCtx, dom))
          h match {
            case Term.Ind("Eq") if as.length == 3 && NbE.normalize(kernelEnv, localCtx, as(0)) == Term.ZType =>
              different(bases, as(1), as(2)).map(ws => Term.ZFarkas(targetType, ws))
            case _ => None
          }

        case _ =>
          head match {
            case Term.Ind("Eq") if args.length == 3 =>
              val eqTy = NbE.normalize(kernelEnv, localCtx, args(0))
              if (eqTy == Term.ZType) same(bases, args(1), args(2)).map((w1, w2) => Term.ZFarkas(targetType, w1, w2))
              else if (eqTy == Term.Ind("Bool")) {
                parseBoolOpEq(args(1), args(2)).orElse(parseBoolOpEq(args(2), args(1))).flatMap {
                  case (ZPrimOp.Eq, a, b, true)  => same(bases, a, b).map((w1, w2) => Term.ZFarkas(targetType, w1, w2))
                  case (ZPrimOp.Eq, a, b, false) => different(bases, a, b).map(ws => Term.ZFarkas(targetType, ws))
                  case (op, a, b, expected) =>
                    ZFarkasVerifier.bound(op, a, b, expected).flatMap(t => findFarkasWitnesses(bases, Some(t)))
                      .map(ws => Term.ZFarkas(targetType, ws))
                }
              } else None
            case _ => None
          }
      }

      // Double-check candidate with the Trusted Kernel before returning!
      candidateOpt.filter(pf => TypeChecker.check(kernelEnv, localCtx, pf, targetType).isRight)
    }
  }
}
