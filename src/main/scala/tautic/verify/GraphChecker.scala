package tautic.verify

import scala.collection.mutable
import scala.util.control.NonFatal
import tautic.elab.ElabEnv
import tautic.kernel.*
import tautic.runtime.{MachineMeta, MachineDiscovery}
import tautic.util.Json

enum GraphCheckMode {
  case Safety
  case Reach(pred: Term)
  case Always(pred: Term)
  case Step(pred: Term)

  def predicate: Option[Term] = this match {
    case Safety       => None
    case Reach(pred)  => Some(pred)
    case Always(pred) => Some(pred)
    case Step(pred)   => Some(pred)
  }

  /** The same check with the predicate's name as the checked file means it. */
  private[verify] def in(env: ElabEnv): GraphCheckMode = {
    def global(t: Term) = t match { case Term.Const(n) => Term.Const(env.names.global(n)); case _ => t }
    this match {
      case Safety       => Safety
      case Reach(pred)  => Reach(global(pred))
      case Always(pred) => Always(global(pred))
      case Step(pred)   => Step(global(pred))
    }
  }
}

object GraphCheckMode {
  // CLI and RPC use a checked top-level definition. Directives also accept lambdas.
  def named(mode: String, predicate: Option[String]): Either[String, GraphCheckMode] =
    (mode, predicate.filter(_.nonEmpty)) match {
      case ("safety", None) => Right(Safety)
      case ("always", Some(name)) => Right(Always(Term.Const(name)))
      case ("reach", Some(name)) => Right(Reach(Term.Const(name)))
      case ("step", Some(name)) => Right(Step(Term.Const(name)))
      case _ => Left("Use safety without a predicate, or always/reach/step with a predicate name.")
    }
}

final case class GraphCheckReport(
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
  summary: String,
  status: String,
  depthLimit: Option[Int],
  coverage: String,
  stateLimit: Int,
  sampledActions: List[String],
  violationFrom: Option[String]
) {
  def formatHuman: String = {
    val sb = new StringBuilder()
    sb.append(s"[MODEL CHECK ${status.map(_.toUpper)}] machine=$machineName mode=$mode\n")
    sb.append(s"  states=$statesExplored transitions=$transitionsExplored maxDepth=$maxDepthReached absorbing=$absorbingStates\n")
    sb.append(s"  coverage=$coverage depthLimit=${depthLimit.fold("unbounded")(_.toString)} stateLimit=$stateLimit\n")
    if (sampledActions.nonEmpty) sb.append(s"  sampled arguments: ${sampledActions.mkString(", ")}\n")
    sb.append(s"  $summary")
    witnessTrace.foreach { tr =>
      sb.append(s"\n  witness trace (${tr.length} steps): ${if (tr.isEmpty) "(init)" else tr.mkString(" -> ")}")
    }
    witnessState.foreach(st => sb.append(s"\n  reached state: $st"))
    violationTrace.foreach { tr =>
      sb.append(s"\n  counterexample trace (${tr.length} steps): ${if (tr.isEmpty) "(init)" else tr.mkString(" -> ")}")
    }
    violationFrom.foreach(st => sb.append(s"\n  previous state: $st"))
    violationState.foreach(st => sb.append(s"\n  violating state: $st"))
    sb.toString
  }

  def toJson: Json = Json.obj(
    "machine" -> Json.Str(machineName),
    "mode" -> Json.Str(mode),
    "status" -> Json.Str(status),
    "coverage" -> Json.Str(coverage),
    "depthLimit" -> depthLimit.map(n => Json.Num(n)).getOrElse(Json.Null),
    "stateLimit" -> Json.Num(stateLimit),
    "sampledActions" -> Json.Arr(sampledActions.map(Json.Str(_))),
    "violationFrom" -> violationFrom.map(Json.Str(_)).getOrElse(Json.Null),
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
 *  - `Always(P)`: checks each visited state,
 *  - `Step(P)`: checks each edge, including edges to previously visited states.
 */
object GraphChecker {

  def checkMachine(
    env: ElabEnv,
    machineNameOpt: Option[String],
    mode: GraphCheckMode = GraphCheckMode.Safety,
    maxDepth: Int = 5,
    maxStates: Int = 200,
    exhaustive: Boolean = false
  ): Either[String, GraphCheckReport] = {
    if (maxDepth < 0 || maxStates <= 0) return Left("Expected depth >= 0 and maxStates > 0.")
    if (!exhaustive && maxDepth == 0 && mode.isInstanceOf[GraphCheckMode.Step])
      return Left("A step check requires positive depth.")
    val machines = MachineDiscovery.discoverMachines(env)
    val metaOpt = machineNameOpt match {
      case Some(n) => machines.find(_.name == env.names.global(n))
      case None    => machines.headOption
    }
    metaOpt match {
      case None =>
        val avail = if (machines.isEmpty) "(none)" else machines.map(_.name).mkString(", ")
        Left(s"No verified 'machine' found${machineNameOpt.map(n => s" named '$n'").getOrElse("")}. Available: $avail")
      case Some(meta) =>
        try {
          val named = mode.in(env)
          validatePredicate(env.kernelEnv, meta.name, named).map { _ =>
            runBfs(env.kernelEnv, meta, named, if (exhaustive) None else Some(maxDepth), maxStates)
          }
        } catch {
          case NonFatal(e) => Left(s"Model check could not evaluate '${meta.name}': ${e.getMessage}")
          case _: StackOverflowError => Left(s"Model check exceeded the evaluation stack for '${meta.name}'.")
        }
    }
  }

  private def validatePredicate(env: KernelEnv, name: String, mode: GraphCheckMode): Either[String, Unit] =
    mode.predicate match {
      case None => Right(())
      case Some(pred) =>
        val arity = if (mode.isInstanceOf[GraphCheckMode.Step]) 2 else 1
        val binders = List.fill(arity)(Binder("_", Term.Ind(name)))
        val valid = List(Term.Ind("Bool"), Term.USort(Sort.Prop)).exists { result =>
          TypeChecker.check(env, LocalCtx.empty, pred, Term.pis(binders, result)).isRight
        }
        if (valid && env.collectPartials(pred).isEmpty) Right(())
        else Left(s"Expected a total predicate of type ${s"$name => " * arity}Bool (or Prop).")
    }

  private def runBfs(
    kEnv: KernelEnv,
    meta: MachineMeta,
    mode: GraphCheckMode,
    depthLimit: Option[Int],
    maxStates: Int
  ): GraphCheckReport = {
    val initFuel = new NbE.Fuel(200_000)
    val initState = NbE.evaluate(kEnv, Nil, Term.Const(s"${meta.name}_init"), initFuel)
    val invFn = NbE.evaluate(kEnv, Nil, Term.Const(s"${meta.name}_Inv"), initFuel)
    val predicate = mode.predicate.map(NbE.evaluate(kEnv, Nil, _, initFuel))
    val modeLabel = mode.productPrefix.map(_.toLower)

    // Prefer actual program constants over fallback samples.
    val zLits = mutable.LinkedHashSet[BigInt](0, 1, -1)
    def collectDef(name: String): Unit = kEnv.defs.get(name).foreach(d => collectZLits(d.body, zLits))
    mode.predicate.foreach {
      case Term.Const(name) => collectDef(name)
      case pred => collectZLits(pred, zLits)
    }
    collectDef(s"${meta.name}_init")
    collectDef(s"${meta.name}_Inv")
    meta.actions.foreach(a => collectDef(a.fnName))
    zLits ++= List[BigInt](10, 50, 100, 500)
    val zDomain = zLits.iterator.take(16).toList

    val sampled = mutable.ListBuffer.empty[String]
    val actionCalls = meta.actions.map { act =>
      val (tuples, partial) = generateArgTuples(kEnv, act.params, zDomain, limit = 64)
      if (partial) sampled += act.actionName
      val fn = NbE.evaluate(kEnv, Nil, Term.Const(act.fnName), initFuel)
      (act.actionName, fn, tuples)
    }

    // An exhaustive request may never silently fall back to sampled inputs.
    val unsupported = depthLimit.isEmpty && sampled.nonEmpty
    var depthCut = false
    var states = 0
    var transitions = 0
    var depthReached = 0
    var absorbing = 0
    var incomplete: Option[String] = None
    var violation: Option[(List[String], Value, Option[Value], String)] = None
    var witness: Option[(List[String], Value)] = None

    def unknown(reason: String): Unit = if (incomplete.isEmpty) incomplete = Some(reason)
    def stopped = violation.nonEmpty || witness.nonEmpty
    def show(v: Value): String = Pretty.show(NbE.quote(kEnv, 0, v))
    def test(fn: Value, state: Value, fuel: NbE.Fuel): Option[Boolean] =
      evalTruth(kEnv, NbE.applyValue(kEnv, fn, state, fuel), fuel)

    // Ground constructor values have structural equality. Keep traces reversed so each
    // discovered state shares its parent's path, and pretty-print only diagnostics.
    val visited = mutable.HashSet.empty[Value]
    val queue = mutable.Queue.empty[(Value, Int, List[String])]
    if (unsupported) unknown(s"Cannot enumerate all arguments for: ${sampled.mkString(", ")}.")
    else if (!NbE.isGroundValue(initState)) unknown("Initial state did not reduce to ground data.")
    else {
      visited += initState
      queue.enqueue((initState, 0, Nil))
    }
    if (actionCalls.isEmpty || actionCalls.size != kEnv.inductives(s"${meta.name}_Action").constructors.size)
      unknown("Missing executable action.")
    actionCalls.foreach { case (name, _, tuples) =>
      if (tuples.isEmpty) unknown(s"No argument domain for action '$name'.")
    }

    while (queue.nonEmpty && !stopped) {
      val (current, depth, trace) = queue.dequeue()
      states += 1
      depthReached = math.max(depthReached, depth)
      val fuel = new NbE.Fuel(120_000)
      val invariant = test(invFn, current, fuel)
      invariant match {
        case Some(false) => violation = Some((trace, current, None, s"Invariant '${meta.name}_Inv' violated."))
        case None => unknown(s"Undecidable invariant at ${show(current)}.")
        case _ => ()
      }
      if (!stopped) mode match {
        case GraphCheckMode.Reach(_) | GraphCheckMode.Always(_) =>
          test(predicate.get, current, fuel) match {
            case None => unknown(s"Undecidable $modeLabel predicate at ${show(current)}.")
            case Some(true) if mode.isInstanceOf[GraphCheckMode.Reach] && invariant.contains(true) =>
              witness = Some((trace, current))
            case Some(false) if mode.isInstanceOf[GraphCheckMode.Always] =>
              violation = Some((trace, current, None, "'always' property violated."))
            case _ => ()
          }
        case _ => ()
      }

      if (!stopped && depthLimit.exists(depth >= _)) depthCut = true
      if (!stopped && !depthCut) {
        val edgePredicate = mode match {
          case GraphCheckMode.Step(_) => Some(NbE.applyValue(kEnv, predicate.get, current, fuel))
          case _ => None
        }
        var absorbingHere = actionCalls.nonEmpty
        for ((name, fn, tuples) <- actionCalls if !stopped) {
          if (tuples.isEmpty) absorbingHere = false
          for ((args, values) <- tuples if !stopped) {
            val label = if (args.isEmpty) name else s"$name($args)"
            val stepFuel = new NbE.Fuel(80_000)
            val next = (current :: values).foldLeft(fn)(NbE.applyValue(kEnv, _, _, stepFuel))
            transitions += 1
            if (next != current) absorbingHere = false
            if (!NbE.isGroundValue(next)) unknown(s"Action '$label' did not reduce to ground data.")
            else {
              // Edge predicates must also see self-loops and already visited destinations.
              edgePredicate.foreach { from =>
                test(from, next, stepFuel) match {
                  case Some(false) =>
                    depthReached = depth + 1
                    violation = Some((label :: trace, next, Some(current), "Step property violated."))
                  case None => unknown(s"Undecidable step predicate for '$label' from ${show(current)}.")
                  case _ => ()
                }
              }
              if (!stopped && !visited.contains(next)) {
                if (visited.size >= maxStates) unknown(s"State limit $maxStates omitted reachable states.")
                else {
                  visited += next
                  queue.enqueue((next, depth + 1, label :: trace))
                }
              }
            }
          }
        }
        if (absorbingHere && !stopped) absorbing += 1
      }
    }

    // A witness or counterexample can settle the query before the graph closes.
    val coverage =
      if (incomplete.nonEmpty || stopped) "partial"
      else if (sampled.nonEmpty) "sampled"
      else if (depthCut) "bounded"
      else "exhaustive"
    val (status, summary) =
      if (violation.nonEmpty) ("fail", violation.get._4)
      else if (depthLimit.isEmpty && incomplete.nonEmpty) ("inconclusive", incomplete.get)
      else if (witness.nonEmpty) ("pass", s"Target reached in $depthReached step(s).")
      else if (incomplete.nonEmpty) ("inconclusive", incomplete.get)
      else if (mode.isInstanceOf[GraphCheckMode.Reach]) {
        if (coverage == "exhaustive") ("fail", "Target unreachable in the complete reachable graph.")
        else ("fail", "Target not found within the checked bounds.")
      }
      else if (coverage == "exhaustive") ("pass", s"Explored all $states reachable states and $transitions transitions.")
      else ("pass", s"Checked $states states and $transitions transitions within the stated bounds.")

    GraphCheckReport(meta.name, modeLabel, status == "pass", states, transitions, depthReached, absorbing,
      witness.map(_._1.reverse), witness.map(w => show(w._2)),
      violation.map(_._1.reverse), violation.map(v => show(v._2)), summary, status,
      depthLimit, coverage, maxStates, sampled.toList, violation.flatMap(_._3).map(show))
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
  ): (List[(String, List[Value])], Boolean) = {
    var sampled = false
    val axes: List[List[(String, Value)]] = params.map { case (_, rawTy) =>
      val ty = NbE.normalize(kEnv, LocalCtx.empty, rawTy)
      ty match {
        case Term.ZType =>
          sampled = true
          zDomain.map(n => (s"${n}z", Value.VZLit(n)))
        case Term.Ind("Bool") if kEnv.inductives.get("Bool").exists(_.constructors.map(c => (c.name, c.arity)) == List("True" -> 0, "False" -> 0)) =>
          List(("true", Value.VCtor("Bool", "True", Nil)), ("false", Value.VCtor("Bool", "False", Nil)))
        case Term.StrType =>
          sampled = true
          List(("\"a\"", Value.VStrLit("a")), ("\"\"", Value.VStrLit("")))
        case Term.Ind("BigUInt") =>
          sampled = true
          List(
            ("0", Value.VCtor("BigUInt", "Zero", Nil)),
            ("1", Value.VCtor("BigUInt", "Succ", List(Value.VCtor("BigUInt", "Zero", Nil))))
          )
        case Term.Ind(indName) =>
          kEnv.inductives.get(indName).toList.flatMap { ind =>
            if (ind.numParams != 0 || ind.numIndices != 0 || ind.constructors.exists(_.arity != 0)) sampled = true
            ind.constructors.filter(_.arity == 0).map { c =>
              (s"$indName.${c.name}", Value.VCtor(indName, c.name, Nil))
            }
          }
        case _ => Nil
      }
    }
    if (axes.exists(_.isEmpty)) return (Nil, true)
    // Cartesian product bounded by `limit`
    var acc: List[(List[String], List[Value])] = List((Nil, Nil))
    for (axis <- axes) {
      if (acc.size.toLong * axis.size > limit) sampled = true
      acc = for {
        (ls, vs) <- acc
        (l, v) <- axis.take(limit)
      } yield (ls :+ l, vs :+ v)
      acc = acc.take(limit)
    }
    acc.map { case (ls, vs) => (ls.mkString(", "), vs) } -> sampled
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
