package tautic.ai

import scala.collection.mutable
import scala.util.boundary
import scala.util.boundary.break
import tautic.elab.ElabEnv
import tautic.kernel.*
import tautic.tactic.Tactics
import tautic.util.{Json, Span}

final case class Counterexample(
  bindings: List[(String, String)],
  evaluatedGoal: String,
  failedClause: Option[String]
) {
  def formatHuman: String = {
    val bindStr =
      if (bindings.isEmpty) "  (closed proposition — no free variables)"
      else bindings.map { case (n, v) => s"  $n = $v" }.mkString("\n")
    val clauseStr = failedClause.map(c => s"\n  failed clause: $c").getOrElse("")
    s"$bindStr$clauseStr\n  evaluates to: $evaluatedGoal"
  }

  def toJson: Json = Json.obj(
    "status" -> Json.Str("REFUTED"),
    "bindings" -> Json.Arr(bindings.map { case (n, v) => Json.obj("name" -> Json.Str(n), "value" -> Json.Str(v)) }),
    "failedClause" -> failedClause.map(Json.Str(_)).getOrElse(Json.Null),
    "evaluatedGoal" -> Json.Str(evaluatedGoal)
  )
}

/**
 * Bounded concrete counterexample finder for Tautic properties and `ensures` contracts.
 *
 * Before an AI or human wastes turns trying to prove an impossible goal, `falsify` instantiates
 * universally quantified variables and local hypotheses with boundary-aware small concrete values
 * and evaluates the goal in the Trusted Kernel's NbE evaluator, reporting exact concrete witnesses
 * when any property or precondition-filtered invariant evaluates to False.
 */
object CounterexampleFinder {

  def falsify(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    targetType: Term,
    maxTests: Int = 256,
    timeoutMs: Long = 100L,
    maxSteps: Int = 40_000
  ): Option[Counterexample] = {
    val deadline = System.currentTimeMillis() + timeoutMs

    // 1. Collect all binders from `localCtx` (outer-to-inner) + leading Pis of `targetType`
    val outerCtxEntries = localCtx.entries.reverse // index 0 = outermost
    var allBinders = List.newBuilder[(String, Term)] // outer-to-inner
    for (e <- outerCtxEntries) allBinders += ((e.name, e.ty))

    var curGoal = targetType
    var peeled = true
    while (peeled) {
      curGoal match {
        case Term.Pi(n, dom, cod) =>
          allBinders += ((n, dom))
          curGoal = cod
        case _ =>
          peeled = false
      }
    }

    val binders = allBinders.result()
    val totalVars = binders.length
    val binderNames = binders.map(_._1)

    // Determine which binders are Prop hypotheses (preconditions) vs computational variables
    val isPropFlags = Array.ofDim[Boolean](totalVars)
    val depCtx = LocalCtx.empty
    var runCtx = LocalCtx.empty
    for (i <- 0 until totalVars) {
      val (bName, bTy) = binders(i)
      isPropFlags(i) = TypeChecker.inferSort(kernelEnv, runCtx, bTy).contains(Sort.Prop)
      runCtx = runCtx.push(bName, bTy)
    }

    // Collect boundary BigInt literals from target & context
    val zLits = mutable.LinkedHashSet.empty[BigInt]
    extractZLits(targetType, zLits)
    for ((_, ty) <- binders) extractZLits(ty, zLits)
    def near(c: BigInt) = List(c, c - 1, c + 1)
    // A claim is most often wrong next to a number that it names.
    val usual = List[BigInt](0, 1, -1, 2, -2, 5, 10).flatMap(near).distinct
    val named = zLits.toList.filterNot(usual.take(8).contains).take(3).flatMap(near)
    val zCandidates = (usual.take(3) ++ named ++ usual).distinct.take(18)

    // Pre-generate candidate lists for each non-Prop binder in outer-to-inner order
    val nonPropIndices = (0 until totalVars).filterNot(isPropFlags)
    val candidatesPerVar: Vector[Vector[Term]] =
      if (nonPropIndices.isEmpty) Vector.empty
      else {
        nonPropIndices.map { i =>
          val cands = generateValues(kernelEnv, binders(i)._2, zCandidates, depth = 0).take(12)
          if (cands.isEmpty) Vector.empty else cands.toVector
        }.toVector
      }

    if (candidatesPerVar.exists(_.isEmpty)) return None

    // Fast path: 0 computational variables
    if (nonPropIndices.isEmpty) {
      val fuel = new NbE.Fuel(maxSteps)
      try {
        val precondsOk = (0 until totalVars).filter(isPropFlags).forall { i =>
          val pVal = NbE.evaluate(kernelEnv, Nil, binders(i)._2, fuel)
          evalPropTruth(kernelEnv, pVal, fuel).contains(true)
        }
        if (precondsOk) {
          val goalVal = NbE.evaluate(kernelEnv, Nil, curGoal, fuel)
          if (evalPropTruth(kernelEnv, goalVal, fuel).contains(false)) {
            val failedClause = findFailedClause(kernelEnv, curGoal, Nil, fuel)
            return Some(Counterexample(Nil, Pretty.show(NbE.quote(kernelEnv, 0, goalVal, fuel)), failedClause))
          }
        }
      } catch {
        case _: Throwable => ()
      }
      return None
    }

    // Enumerate strided combinations (guarantees covering boundaries + diverse tuples within budget)
    val combos = enumerateCombinations(candidatesPerVar, maxTests)
    val elabForProofs = ElabEnv(kernelEnv = kernelEnv)

    // A proof of a condition is built only if a later part mentions it.
    val needed = (0 until totalVars).map { i =>
      isPropFlags(i) && ((i + 1 until totalVars).exists(j => Term.freeVarOccurs(binders(j)._2, j - i - 1)) ||
        Term.freeVarOccurs(curGoal, totalVars - i - 1))
    }

    boundary {
      for (combo <- combos) {
        if (System.currentTimeMillis() > deadline) break(None)
        val fuel = new NbE.Fuel(maxSteps)
        val hit: Option[Counterexample] =
          try {
            // Populate values array outer-to-inner; synthesize Prop hypothesis proofs on demand
            val vals = Array.ofDim[Value](totalVars)
            var nonPropPos = 0
            var validAssignment = true
            var envRev: List[Value] = Nil // de Bruijn: head = innermost

            var i = 0
            while (i < totalVars && validAssignment) {
              if (!isPropFlags(i)) {
                val candTerm = combo(nonPropPos)
                nonPropPos += 1
                val v = NbE.evaluate(kernelEnv, envRev, candTerm, fuel)
                vals(i) = v
                envRev = v :: envRev
              } else {
                val hypVal = NbE.evaluate(kernelEnv, envRev, binders(i)._2, fuel)
                evalPropTruth(kernelEnv, hypVal, fuel) match {
                  case Some(true) if !needed(i) =>
                    vals(i) = Value.VNeutral(NeutralHead.NVar(-1000 - i), Nil)
                    envRev = vals(i) :: envRev
                  case Some(true) =>
                    val hypTerm = NbE.quote(kernelEnv, 0, hypVal, fuel)
                    Tactics.tryAutoProve(elabForProofs, LocalCtx.empty, hypTerm, Span.synthetic) match {
                      case Right((pfTerm, _)) =>
                        val pfVal = NbE.evaluate(kernelEnv, Nil, pfTerm, fuel)
                        vals(i) = pfVal
                        envRev = pfVal :: envRev
                      case Left(_) =>
                        // Still allow dummy proof for Prop preconditions whose proof is irrelevant unless matched!
                        vals(i) = Value.VNeutral(NeutralHead.NVar(-1000 - i), Nil)
                        envRev = vals(i) :: envRev
                    }
                  case _ =>
                    validAssignment = false
                }
              }
              i += 1
            }

            if (validAssignment) {
              val goalVal = NbE.evaluate(kernelEnv, envRev, curGoal, fuel)
              if (evalPropTruth(kernelEnv, goalVal, fuel).contains(false)) {
                val bindings = nonPropIndices.zip(combo).map { case (idx, tm) =>
                  val name = binderNames(idx)
                  val prettyVal = Pretty.show(NbE.normalize(kernelEnv, LocalCtx.empty, tm))
                  (name, prettyVal)
                }.toList
                val failedClause = findFailedClause(kernelEnv, curGoal, envRev, fuel)
                val evalStr = Pretty.show(NbE.quote(kernelEnv, 0, goalVal, fuel))
                Some(Counterexample(bindings, evalStr, failedClause))
              } else None
            } else None
          } catch {
            case scala.util.control.NonFatal(_) => None
          }
        if (hit.isDefined) break(hit)
      }
      None
    }
  }

  private def enumerateCombinations(axes: Vector[Vector[Term]], limit: Int): List[Vector[Term]] = {
    val result = List.newBuilder[Vector[Term]]
    var count = 0
    // First always test axis defaults (0, 0, ..., 0) and single-axis sweeps, then mixed tuples
    val k = axes.length
    val defaults = axes.map(_.head)
    result += defaults
    count += 1
    for (axIdx <- 0 until k if count < limit) {
      for (vIdx <- 1 until axes(axIdx).length if count < limit) {
        result += defaults.updated(axIdx, axes(axIdx)(vIdx))
        count += 1
      }
    }
    // Pseudo-random / strided mixed combinations
    val totalProd = axes.foldLeft(1L)((acc, ax) => math.min(1000000L, acc * math.max(1, ax.length)))
    if (totalProd > 1L) {
      val rng = new scala.util.Random(42L)
      var tries = 0
      while (count < limit && tries < limit * 3) {
        tries += 1
        val pick = Vector.tabulate(k) { i =>
          val ax = axes(i)
          ax(rng.nextInt(ax.length))
        }
        result += pick
        count += 1
      }
    }
    result.result().distinct
  }

  private def extractZLits(term: Term, out: mutable.LinkedHashSet[BigInt]): Unit = term match {
    case Term.ZLit(v)          => out += v
    case Term.ZOp(_, args)     => args.foreach(extractZLits(_, out))
    case Term.StrOp(_, args)   => args.foreach(extractZLits(_, out))
    case Term.App(f, a)        => extractZLits(f, out); extractZLits(a, out)
    case Term.Pi(_, d, c)      => extractZLits(d, out); extractZLits(c, out)
    case Term.Lam(_, d, b)     => extractZLits(d, out); extractZLits(b, out)
    case Term.Let(_, ty, v, b) => extractZLits(ty, out); extractZLits(v, out); extractZLits(b, out)
    case Term.Match(_, ps, m, s, brs) =>
      ps.foreach(extractZLits(_, out)); extractZLits(m, out); extractZLits(s, out); brs.foreach(br => extractZLits(br.body, out))
    case Term.Fix(_, _, ty, b) => extractZLits(ty, out); extractZLits(b, out)
    case Term.MutualFix(ds, _) => ds.foreach { d => extractZLits(d.ty, out); extractZLits(d.body, out) }
    case Term.ZFarkas(t, _, _) => extractZLits(t, out)
    case _                     => ()
  }

  private def mkBigUIntLit(n: Int): Term =
    if (n <= 0) Term.Ctor("BigUInt", "Zero")
    else Term.App(Term.Ctor("BigUInt", "Succ"), mkBigUIntLit(n - 1))

  private def generateValues(
    kernelEnv: KernelEnv,
    rawTy: Term,
    zCands: List[BigInt],
    depth: Int
  ): List[Term] = {
    if (depth > 2) return Nil
    val ty = try NbE.normalize(kernelEnv, LocalCtx.empty, rawTy) catch { case _: Throwable => rawTy }
    val (head, args) = Term.splitApps(ty)
    head match {
      case Term.ZType =>
        zCands.map(Term.ZLit(_))
      case Term.StrType =>
        List("", "a", "0", "-1", "/api/x").map(Term.StrLit(_))
      case Term.Ind("BigUInt") if args.isEmpty =>
        List(0, 1, 2, 3).map(mkBigUIntLit)
      case Term.Ind("Bool") if args.isEmpty =>
        List(Term.Ctor("Bool", "True"), Term.Ctor("Bool", "False"))
      case Term.Ind("Unit") if args.isEmpty =>
        List(Term.Ctor("Unit", "Mk"))
      case Term.Ind(indName) =>
        kernelEnv.inductives.get(indName) match {
          case Some(ind) if ind.numIndices == 0 && ind.sort != Sort.Prop && args.length == ind.numParams =>
            val elabEnv = ElabEnv(kernelEnv = kernelEnv)
            val allBuilt = List.newBuilder[Term]
            // Seed with zero-arg defined constants of this exact type (e.g. `Vault_init : Vault`)!
            if (args.isEmpty) {
              // By name, so that the answer does not depend on the order in a hash map.
              val values = kernelEnv.defs.valuesIterator.filter(d => !d.isProperty && !d.isPartial && d.ty == Term.Ind(indName))
              values.map(_.name).toList.sorted.foreach(allBuilt += Term.Const(_))
            }
            val ctorsOrdered = ind.constructors.sortBy(_.arity)
            for (ctor <- ctorsOrdered) {
              if (ctor.arity == 0) {
                allBuilt += Term.apps(Term.Ctor(indName, ctor.name), args)
              } else if (depth < 2) {
                val instFields = ind.instantiateFields(ctor, args)
                val nonPropFieldIdx = ctor.fields.indices.filterNot(i => ctor.fieldIsProp.lift(i).contains(true))
                if (nonPropFieldIdx.nonEmpty) {
                  val fieldAxes = nonPropFieldIdx.map { fi =>
                    generateValues(kernelEnv, instFields(fi).ty, zCands, depth + 1).take(4).toVector
                  }.toVector
                  if (!fieldAxes.exists(_.isEmpty)) {
                    for (tuple <- enumerateCombinations(fieldAxes, 8)) {
                      // Reconstruct full constructor fields, proving any Prop invariant fields via tryAutoProve
                      var fullArgsReversed: List[Term] = Nil
                      var npPos = 0
                      var ok = true
                      for (fi <- ctor.fields.indices if ok) {
                        val isPropF = ctor.fieldIsProp.lift(fi).contains(true)
                        if (!isPropF) {
                          fullArgsReversed = tuple(npPos) :: fullArgsReversed
                          npPos += 1
                        } else {
                          val propTy = Term.substMany(instFields(fi).ty, fullArgsReversed.reverse.take(fi))
                          Tactics.tryAutoProve(elabEnv, LocalCtx.empty, propTy, Span.synthetic) match {
                            case Right((pf, _)) => fullArgsReversed = pf :: fullArgsReversed
                            case Left(_)        => ok = false
                          }
                        }
                      }
                      if (ok) {
                        allBuilt += Term.apps(Term.Ctor(indName, ctor.name), args ++ fullArgsReversed.reverse)
                      }
                    }
                  }
                } else if (ctor.fieldIsProp.forall(identity) && ctor.arity > 0) {
                  ()
                }
              }
            }
            allBuilt.result().take(12)
          case _ => Nil
        }
      case _ => Nil
    }
  }

  private def evalPropTruth(kernelEnv: KernelEnv, v: Value, fuel: NbE.Fuel): Option[Boolean] = v match {
    case Value.VInd("True", _)  => Some(true)
    case Value.VInd("False", _) => Some(false)
    case Value.VInd("Eq", List(_, lhs, rhs)) =>
      if (NbE.isGroundValue(lhs) && NbE.isGroundValue(rhs)) {
        val ql = NbE.quote(kernelEnv, 0, lhs, fuel)
        val qr = NbE.quote(kernelEnv, 0, rhs, fuel)
        Some(Term.alphaEq(ql, qr))
      } else None
    case Value.VInd("And", List(p, q)) =>
      (evalPropTruth(kernelEnv, p, fuel), evalPropTruth(kernelEnv, q, fuel)) match {
        case (Some(false), _) | (_, Some(false)) => Some(false)
        case (Some(true), Some(true))            => Some(true)
        case _                                   => None
      }
    case Value.VInd("Or", List(p, q)) =>
      (evalPropTruth(kernelEnv, p, fuel), evalPropTruth(kernelEnv, q, fuel)) match {
        case (Some(true), _) | (_, Some(true)) => Some(true)
        case (Some(false), Some(false))        => Some(false)
        case _                                 => None
      }
    case Value.VPi(_, dom, cod) if cod.bodyTerm == Term.Ind("False") =>
      evalPropTruth(kernelEnv, dom, fuel).map(!_)
    case _ => None
  }

  private def findFailedClause(kernelEnv: KernelEnv, term: Term, evalEnv: List[Value], fuel: NbE.Fuel): Option[String] = {
    val v = NbE.evaluate(kernelEnv, evalEnv, term, fuel)
    v match {
      case Value.VInd("And", List(p, q)) =>
        if (evalPropTruth(kernelEnv, p, fuel).contains(false)) {
          val pTerm = NbE.quote(kernelEnv, 0, p, fuel)
          findFailedClauseFromVal(kernelEnv, p, fuel).orElse(Some(AiDiagnostics.compactShow(pTerm, Nil, 180)))
        } else if (evalPropTruth(kernelEnv, q, fuel).contains(false)) {
          val qTerm = NbE.quote(kernelEnv, 0, q, fuel)
          findFailedClauseFromVal(kernelEnv, q, fuel).orElse(Some(AiDiagnostics.compactShow(qTerm, Nil, 180)))
        } else None
      case _ =>
        None
    }
  }

  private def findFailedClauseFromVal(kernelEnv: KernelEnv, v: Value, fuel: NbE.Fuel): Option[String] = v match {
    case Value.VInd("And", List(p, q)) =>
      if (evalPropTruth(kernelEnv, p, fuel).contains(false)) {
        findFailedClauseFromVal(kernelEnv, p, fuel).orElse(Some(AiDiagnostics.compactShow(NbE.quote(kernelEnv, 0, p, fuel), Nil, 180)))
      } else if (evalPropTruth(kernelEnv, q, fuel).contains(false)) {
        findFailedClauseFromVal(kernelEnv, q, fuel).orElse(Some(AiDiagnostics.compactShow(NbE.quote(kernelEnv, 0, q, fuel), Nil, 180)))
      } else None
    case _ => None
  }
}
