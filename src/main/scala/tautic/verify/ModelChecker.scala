package tautic.verify

import scala.collection.mutable
import tautic.elab.ElabEnv
import tautic.kernel.*
import tautic.runtime.{MachineMeta, MachineServer}
import tautic.util.Json

enum ModelCheckMode {
  case Safety
  case Reach(pred: Term)
  case Always(pred: Term)
}

final case class ModelCheckReport(
  machineName: String,
  mode: String,
  passed: Boolean,
  statesExplored: Int,
  transitionsExplored: Int,
  maxDepthReached: Int,
  absorbingStates: Int,
  witnessTrace: Option[List[String]],
  witnessState: Option[String],
  violationTrace: Option[List[String]],
  violationState: Option[String],
  summary: String
) {
  def formatHuman: String = {
    val sb = new StringBuilder()
    sb.append(s"[MODEL CHECK ${if (passed) "PASS" else "FAIL"}] machine=$machineName mode=$mode\n")
    sb.append(s"  states=$statesExplored transitions=$transitionsExplored maxDepth=$maxDepthReached absorbing=$absorbingStates\n")
    sb.append(s"  $summary")
    witnessTrace.foreach { tr =>
      sb.append(s"\n  shortest witness trace (${tr.length} steps): ${if (tr.isEmpty) "(init)" else tr.mkString(" -> ")}")
    }
    witnessState.foreach(st => sb.append(s"\n  reached state: $st"))
    violationTrace.foreach { tr =>
      sb.append(s"\n  shortest counterexample trace (${tr.length} steps): ${if (tr.isEmpty) "(init)" else tr.mkString(" -> ")}")
    }
    violationState.foreach(st => sb.append(s"\n  violating state: $st"))
    sb.toString
  }

  def toJson: Json = Json.obj(
    "machine" -> Json.Str(machineName),
    "mode" -> Json.Str(mode),
    "passed" -> Json.Bool(passed),
    "statesExplored" -> Json.Num(statesExplored),
    "transitionsExplored" -> Json.Num(transitionsExplored),
    "maxDepthReached" -> Json.Num(maxDepthReached),
    "absorbingStates" -> Json.Num(absorbingStates),
    "witnessTrace" -> witnessTrace.map(t => Json.Arr(t.map(Json.Str(_)))).getOrElse(Json.Null),
    "witnessState" -> witnessState.map(Json.Str(_)).getOrElse(Json.Null),
    "violationTrace" -> violationTrace.map(t => Json.Arr(t.map(Json.Str(_)))).getOrElse(Json.Null),
    "violationState" -> violationState.map(Json.Str(_)).getOrElse(Json.Null),
    "summary" -> Json.Str(summary)
  )
}

/**
 * Built-in explicit-state BFS bounded model checker for Tautic `machine` systems.
 *
 * Explores the reachable state graph from `<Machine>_init` across all actions and bounded
 * parameter domains, checking:
 *  - `Safety`: every reachable state satisfies `<Machine>_Inv`,
 *  - `Reach(P)`: finds the shortest concrete action trace reaching a state satisfying `P`,
 *  - `Always(P)`: verifies `P` holds across every reachable state (or emits the shortest counterexample trace).
 */
object ModelChecker {

  def checkMachine(
    env: ElabEnv,
    machineNameOpt: Option[String],
    mode: ModelCheckMode = ModelCheckMode.Safety,
    maxDepth: Int = 5,
    maxStates: Int = 200
  ): Either[String, ModelCheckReport] = {
    val machines = MachineServer.discoverMachines(env)
    val metaOpt = machineNameOpt match {
      case Some(n) => machines.find(_.name == n)
      case None    => machines.headOption
    }
    metaOpt match {
      case None =>
        val avail = if (machines.isEmpty) "(none)" else machines.map(_.name).mkString(", ")
        Left(s"No verified 'machine' found${machineNameOpt.map(n => s" named '$n'").getOrElse("")}. Available: $avail")
      case Some(meta) =>
        Right(runBfs(env.kernelEnv, meta, mode, maxDepth, maxStates))
    }
  }

  private def runBfs(
    kEnv: KernelEnv,
    meta: MachineMeta,
    mode: ModelCheckMode,
    maxDepth: Int,
    maxStates: Int
  ): ModelCheckReport = {
    val initFuel = new NbE.Fuel(200_000)
    val initState = NbE.evaluate(kEnv, Nil, Term.Const(s"${meta.name}_init"), initFuel)
    val invFn = NbE.evaluate(kEnv, Nil, Term.Const(s"${meta.name}_Inv"), initFuel)
    val predFnOpt: Option[Value] = mode match {
      case ModelCheckMode.Reach(p)  => Some(NbE.evaluate(kEnv, Nil, p, initFuel))
      case ModelCheckMode.Always(p) => Some(NbE.evaluate(kEnv, Nil, p, initFuel))
      case ModelCheckMode.Safety    => None
    }

    // Collect boundary Z literals from machine invariant + actions + predicate
    val zLits = mutable.LinkedHashSet[BigInt](0, 1, 10, 50, 100, 500, -1)
    kEnv.defs.get(s"${meta.name}_Inv").foreach(d => collectZLits(d.body, zLits))
    meta.actions.foreach(a => kEnv.defs.get(a.fnName).foreach(d => collectZLits(d.body, zLits)))
    mode match {
      case ModelCheckMode.Reach(p)  => collectZLits(p, zLits)
      case ModelCheckMode.Always(p) => collectZLits(p, zLits)
      case _                        => ()
    }
    val zDomain = zLits.toList.filter(_ >= -10000).distinct.take(7)

    def evalBoolOrProp(fnVal: Value, stVal: Value, fuel: NbE.Fuel): Option[Boolean] = {
      val applied = NbE.applyValue(kEnv, fnVal, stVal, fuel)
      evalTruth(kEnv, applied, fuel)
    }

    def stateString(v: Value, fuel: NbE.Fuel): String =
      Pretty.show(NbE.quote(kEnv, 0, v, fuel))

    val visited = mutable.HashSet.empty[String]
    val queue = mutable.Queue.empty[(Value, String, Int, List[String])]
    val initKey = stateString(initState, initFuel)
    visited += initKey
    queue.enqueue((initState, initKey, 0, Nil))

    var statesExplored = 0
    var transitionsExplored = 0
    var maxDepthReached = 0
    var absorbingStates = 0
    var safetyViolation: Option[(List[String], String)] = None
    var alwaysViolation: Option[(List[String], String)] = None
    var reachWitness: Option[(List[String], String)] = None

    // Precompute bounded action argument tuples
    val actionCalls: List[(String, Value, List[(String, List[Value])])] = meta.actions.map { act =>
      val fnVal = NbE.evaluate(kEnv, Nil, Term.Const(act.fnName), initFuel)
      val argTuples = generateArgTuples(kEnv, act.params, zDomain, limit = 8)
      (act.actionName, fnVal, argTuples)
    }

    val modeLabel = mode match {
      case ModelCheckMode.Safety    => "safety"
      case ModelCheckMode.Reach(_)  => "reach"
      case ModelCheckMode.Always(_) => "always"
    }

    while (queue.nonEmpty && statesExplored < maxStates && safetyViolation.isEmpty && alwaysViolation.isEmpty && reachWitness.isEmpty) {
      val (curSt, curKey, depth, trace) = queue.dequeue()
      statesExplored += 1
      if (depth > maxDepthReached) maxDepthReached = depth
      val fuel = new NbE.Fuel(120_000)

      // 1. Check invariant
      if (evalBoolOrProp(invFn, curSt, fuel).contains(false)) {
        safetyViolation = Some((trace, curKey))
      }

      // 2. Check mode predicate
      if (safetyViolation.isEmpty) {
        mode match {
          case ModelCheckMode.Reach(_) =>
            if (predFnOpt.exists(pf => evalBoolOrProp(pf, curSt, fuel).contains(true))) {
              reachWitness = Some((trace, curKey))
            }
          case ModelCheckMode.Always(_) =>
            if (predFnOpt.exists(pf => evalBoolOrProp(pf, curSt, fuel).contains(false))) {
              alwaysViolation = Some((trace, curKey))
            }
          case ModelCheckMode.Safety => ()
        }
      }

      // 3. Expand transitions if within depth budget and not terminated
      if (depth < maxDepth && safetyViolation.isEmpty && alwaysViolation.isEmpty && reachWitness.isEmpty) {
        var hadProgress = false
        for ((actName, fnVal, argTuples) <- actionCalls if visited.size < maxStates) {
          for ((argLabel, argVals) <- argTuples if visited.size < maxStates) {
            try {
              val stepFuel = new NbE.Fuel(80_000)
              val nextSt = (curSt :: argVals).foldLeft(fnVal)((acc, a) => NbE.applyValue(kEnv, acc, a, stepFuel))
              val nextKey = stateString(nextSt, stepFuel)
              transitionsExplored += 1
              if (nextKey != curKey) hadProgress = true
              if (!visited.contains(nextKey)) {
                visited += nextKey
                val label = if (argLabel.isEmpty) actName else s"$actName($argLabel)"
                queue.enqueue((nextSt, nextKey, depth + 1, trace :+ label))
              }
            } catch {
              case scala.util.control.NonFatal(_) => ()
            }
          }
        }
        if (!hadProgress) absorbingStates += 1
      }
    }

    mode match {
      case ModelCheckMode.Safety =>
        safetyViolation match {
          case Some((tr, st)) =>
            ModelCheckReport(meta.name, modeLabel, passed = false, statesExplored, transitionsExplored, maxDepthReached, absorbingStates, None, None, Some(tr), Some(st), s"Invariant '${meta.name}_Inv' violated.")
          case None =>
            ModelCheckReport(meta.name, modeLabel, passed = true, statesExplored, transitionsExplored, maxDepthReached, absorbingStates, None, None, None, None, s"All $statesExplored explored reachable states satisfy '${meta.name}_Inv'.")
        }

      case ModelCheckMode.Reach(_) =>
        reachWitness match {
          case Some((tr, st)) =>
            ModelCheckReport(meta.name, modeLabel, passed = true, statesExplored, transitionsExplored, maxDepthReached, absorbingStates, Some(tr), Some(st), None, None, s"Target state reached in ${tr.length} step(s).")
          case None =>
            ModelCheckReport(meta.name, modeLabel, passed = false, statesExplored, transitionsExplored, maxDepthReached, absorbingStates, None, None, None, None, s"Target state not reached within depth $maxDepth ($statesExplored states explored).")
        }

      case ModelCheckMode.Always(_) =>
        alwaysViolation.orElse(safetyViolation) match {
          case Some((tr, st)) =>
            ModelCheckReport(meta.name, modeLabel, passed = false, statesExplored, transitionsExplored, maxDepthReached, absorbingStates, None, None, Some(tr), Some(st), "Bounded 'always' property violated.")
          case None =>
            ModelCheckReport(meta.name, modeLabel, passed = true, statesExplored, transitionsExplored, maxDepthReached, absorbingStates, None, None, None, None, s"Property holds across all $statesExplored explored reachable states.")
        }
    }
  }

  private def collectZLits(term: Term, out: mutable.LinkedHashSet[BigInt]): Unit = term match {
    case Term.ZLit(v)          => out += v
    case Term.ZOp(_, args)     => args.foreach(collectZLits(_, out))
    case Term.StrOp(_, args)   => args.foreach(collectZLits(_, out))
    case Term.App(f, a)        => collectZLits(f, out); collectZLits(a, out)
    case Term.Pi(_, d, c)      => collectZLits(d, out); collectZLits(c, out)
    case Term.Lam(_, d, b)     => collectZLits(d, out); collectZLits(b, out)
    case Term.Let(_, ty, v, b) => collectZLits(ty, out); collectZLits(v, out); collectZLits(b, out)
    case Term.Match(_, ps, m, s, brs) =>
      ps.foreach(collectZLits(_, out)); collectZLits(m, out); collectZLits(s, out); brs.foreach(b => collectZLits(b.body, out))
    case Term.Fix(_, _, ty, b) => collectZLits(ty, out); collectZLits(b, out)
    case _                     => ()
  }

  private def generateArgTuples(
    kEnv: KernelEnv,
    params: List[(String, Term)],
    zDomain: List[BigInt],
    limit: Int
  ): List[(String, List[Value])] = {
    if (params.isEmpty) return List(("", Nil))
    val axes: List[List[(String, Value)]] = params.map { case (_, rawTy) =>
      val ty = NbE.normalize(kEnv, LocalCtx.empty, rawTy)
      ty match {
        case Term.ZType =>
          zDomain.map(n => (s"${n}z", Value.VZLit(n)))
        case Term.Ind("Bool") =>
          List(("true", Value.VCtor("Bool", "True", Nil)), ("false", Value.VCtor("Bool", "False", Nil)))
        case Term.StrType =>
          List(("\"a\"", Value.VStrLit("a")), ("\"\"", Value.VStrLit("")))
        case Term.Ind("Nat") =>
          List(
            ("0", Value.VCtor("Nat", "Zero", Nil)),
            ("1", Value.VCtor("Nat", "Succ", List(Value.VCtor("Nat", "Zero", Nil))))
          )
        case Term.Ind(indName) =>
          kEnv.inductives.get(indName).toList.flatMap(_.constructors.filter(_.arity == 0).map { c =>
            (s"$indName.${c.name}", Value.VCtor(indName, c.name, Nil))
          })
        case _ => Nil
      }
    }
    if (axes.exists(_.isEmpty)) return Nil
    // Cartesian product bounded by `limit`
    var acc: List[(List[String], List[Value])] = List((Nil, Nil))
    for (axis <- axes) {
      acc = for {
        (ls, vs) <- acc
        (l, v) <- axis
      } yield (ls :+ l, vs :+ v)
      acc = acc.take(limit)
    }
    acc.map { case (ls, vs) => (ls.mkString(", "), vs) }
  }

  private def evalTruth(kEnv: KernelEnv, v: Value, fuel: NbE.Fuel): Option[Boolean] = v match {
    case Value.VCtor("Bool", "True", Nil)  => Some(true)
    case Value.VCtor("Bool", "False", Nil) => Some(false)
    case Value.VInd("True", _)             => Some(true)
    case Value.VInd("False", _)            => Some(false)
    case Value.VInd("Eq", List(_, lhs, rhs)) =>
      if (NbE.isGroundValue(lhs) && NbE.isGroundValue(rhs)) {
        val ql = NbE.quote(kEnv, 0, lhs, fuel)
        val qr = NbE.quote(kEnv, 0, rhs, fuel)
        Some(Term.alphaEq(ql, qr))
      } else None
    case Value.VInd("And", List(p, q)) =>
      (evalTruth(kEnv, p, fuel), evalTruth(kEnv, q, fuel)) match {
        case (Some(false), _) | (_, Some(false)) => Some(false)
        case (Some(true), Some(true))            => Some(true)
        case _                                   => None
      }
    case Value.VInd("Or", List(p, q)) =>
      (evalTruth(kEnv, p, fuel), evalTruth(kEnv, q, fuel)) match {
        case (Some(true), _) | (_, Some(true)) => Some(true)
        case (Some(false), Some(false))        => Some(false)
        case _                                 => None
      }
    case Value.VPi(_, dom, cod) if cod.bodyTerm == Term.Ind("False") =>
      evalTruth(kEnv, dom, fuel).map(!_)
    case _ => None
  }
}
