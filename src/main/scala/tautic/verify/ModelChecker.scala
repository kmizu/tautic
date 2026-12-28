package tautic.verify

import scala.collection.mutable
import scala.util.control.NonFatal
import tautic.elab.ElabEnv
import tautic.kernel.*
import tautic.runtime.{MachineActionMeta, MachineMeta, MachineDiscovery}
import tautic.util.Json

enum ModelCheckMode {
  case Safety
  case Reach(pred: Term)
  case Always(pred: Term)

  private[verify] def predicate: Option[Term] = this match {
    case Safety       => None
    case Reach(pred)  => Some(pred)
    case Always(pred) => Some(pred)
  }

  /** The same check with the predicate's name as the checked file means it. */
  private[verify] def in(env: ElabEnv): ModelCheckMode = {
    def global(t: Term) = t match { case Term.Const(n) => Term.Const(env.names.global(n)); case _ => t }
    this match {
      case Safety       => Safety
      case Reach(pred)  => Reach(global(pred))
      case Always(pred) => Always(global(pred))
    }
  }

  private[verify] def label: String = this match {
    case Safety    => "safety"
    case Reach(_)  => "reach"
    case Always(_) => "always"
  }
}

object ModelCheckMode {
  def fromPredicateName(mode: String, predicate: Option[String]): Either[String, ModelCheckMode] = {
    (mode, predicate) match {
      case ("safety", None)       => Right(Safety)
      case ("reach", Some(name))  => Right(Reach(Term.Const(name)))
      case ("always", Some(name)) => Right(Always(Term.Const(name)))
      case ("safety", Some(_))    => Left("Safety mode checks the machine invariant")
      case ("reach" | "always", None) => Left(s"$mode requires a predicate name")
      case _ => Left("Expected model check mode safety, reach, or always")
    }
  }
}

/** Explicit-state BFS over the argument domains and depth recorded in the report. */
object ModelChecker {
  private val BigUIntZero = Value.VCtor("BigUInt", "Zero", Nil)

  private case class ArgumentDomain(parameter: ModelCheckParameter, values: List[Value]) {
    def entries: List[(String, Value)] = parameter.values.zip(values)
  }

  private case class ActionSearch(
    action: MachineActionMeta,
    scope: ModelCheckAction,
    tuples: List[(ModelCheckStep, List[Value])]
  )

  private case class State(value: Value, term: Term) {
    def render: String = evaluating(Pretty.show(term)).getOrElse("<state display exceeds evaluation limits>")
  }
  private case class Visit(state: State, depth: Int, reversedTrace: List[ModelCheckStep])
  private case class Finding(status: ModelCheckStatus, visit: Visit, summary: String)

  def checkMachine(
    env: ElabEnv,
    machineNameOpt: Option[String],
    mode: ModelCheckMode = ModelCheckMode.Safety,
    maxDepth: Int = 5,
    maxStates: Int = 200,
    maxArgumentTuples: Int = 8
  ): Either[String, ModelCheckReport] = {
    if (maxDepth < 0) Left("Maximum depth must be non-negative")
    else if (maxStates <= 0) Left("Maximum states must be positive")
    else if (maxArgumentTuples <= 0) Left("Maximum argument tuples must be positive")
    else {
      for {
        meta <- findMachine(env, machineNameOpt)
        named = mode.in(env)
        _ <- named.predicate.fold[Either[String, Unit]](Right(()))(validatePredicate(env.kernelEnv, meta, _))
      } yield runBfs(env.kernelEnv, meta, named, maxDepth, maxStates, maxArgumentTuples)
    }
  }

  def replayTrace(
    env: ElabEnv,
    machineNameOpt: Option[String],
    steps: List[ModelCheckStep]
  ): Either[String, ModelCheckReplay] = {
    val kernel = env.kernelEnv
    for {
      meta <- findMachine(env, machineNameOpt)
      initial <- initialState(kernel, meta)
      last <- steps.zipWithIndex.foldLeft[Either[String, State]](Right(initial)) { case (previous, (step, index)) =>
        previous.flatMap { state =>
          val next = for {
            action <- meta.actions.find(_.actionName == step.action).toRight(s"Unknown action '${step.action}'")
            args <- decodeArguments(kernel, action, step.args)
            result <- transition(kernel, meta, state, action, args)
          } yield result
          next.left.map(message => s"Step ${index + 1}: $message")
        }
      }
    } yield ModelCheckReplay(meta.name, steps, last.render)
  }

  private def findMachine(env: ElabEnv, name: Option[String]): Either[String, MachineMeta] = {
    val machines = MachineDiscovery.discoverMachines(env)
    name.fold(machines.headOption)(requested => machines.find(_.name == env.names.global(requested))).toRight {
      val available = if (machines.isEmpty) "(none)" else machines.map(_.name).mkString(", ")
      s"No verified 'machine' found${name.fold("")(n => s" named '$n'")}. Available: $available"
    }
  }

  private def validatePredicate(kernel: KernelEnv, meta: MachineMeta, predicate: Term): Either[String, Unit] = {
    val expected = s"${meta.name} => Bool or ${meta.name} => Prop"
    evaluating {
      TypeChecker.infer(kernel, LocalCtx.empty, predicate).map(NbE.normalize(kernel, LocalCtx.empty, _))
    }.flatMap(_.left.map(err => s"Invalid predicate ($expected): ${err.message}")).flatMap {
      case Term.Pi(_, Term.Ind(name), Term.Ind("Bool") | Term.USort(Sort.Prop)) if name == meta.name => Right(())
      case actual => Left(s"Expected predicate of type $expected, got ${Pretty.show(actual)}")
    }
  }

  private def evaluating[A](body: => A): Either[String, A] = {
    try Right(body)
    catch {
      case _: StackOverflowError => Left("Evaluation recursion depth exceeded")
      case NonFatal(error) => Left(Option(error.getMessage).getOrElse(error.getClass.getSimpleName))
    }
  }

  private def quoteState(kernel: KernelEnv, meta: MachineMeta, value: Value, fuel: NbE.Fuel): State = value match {
    case Value.VCtor(name, _, _) if name == meta.name =>
      State(value, NbE.quote(kernel, 0, value, fuel))
    case _ => throw new IllegalStateException(s"Evaluation did not produce a ${meta.name} state constructor")
  }

  private def initialState(kernel: KernelEnv, meta: MachineMeta): Either[String, State] = evaluating {
    val fuel = new NbE.Fuel(200_000)
    val initial = NbE.evaluate(kernel, Nil, Term.Const(s"${meta.name}_init"), fuel)
    quoteState(kernel, meta, initial, fuel)
  }

  private def transition(
    kernel: KernelEnv,
    meta: MachineMeta,
    state: State,
    action: MachineActionMeta,
    arguments: List[Value]
  ): Either[String, State] = evaluating {
    val fuel = new NbE.Fuel(80_000)
    val function = NbE.evaluate(kernel, Nil, Term.Const(action.fnName), fuel)
    val next = (state.value :: arguments).foldLeft(function)(NbE.applyValue(kernel, _, _, fuel))
    quoteState(kernel, meta, next, fuel)
  }

  private def runBfs(
    kernel: KernelEnv,
    meta: MachineMeta,
    mode: ModelCheckMode,
    maxDepth: Int,
    maxStates: Int,
    maxArgumentTuples: Int
  ): ModelCheckReport = {
    val zDomain = integerSamples(kernel, meta, mode.predicate)
    val actions = meta.actions.map(planAction(kernel, _, zDomain, maxArgumentTuples))
    val availableCtors = meta.actions.map(_.ctorName).toSet
    val missingCtors = kernel.inductives(s"${meta.name}_Action").constructors.filterNot(c => availableCtors(c.name))
    val scope = ModelCheckScope(maxDepth, maxStates, maxArgumentTuples, actions.map(_.scope))
    val invariant = Term.Const(s"${meta.name}_Inv")
    val issues = mutable.LinkedHashMap.empty[String, ModelCheckIssue]
    val visited = mutable.HashSet.empty[Term]
    val queue = mutable.Queue.empty[Visit]
    var statesExplored = 0
    var transitionsExplored = 0
    var maxDepthReached = 0
    var absorbingStates = 0
    var atDepthLimit = false
    var checkedActionCoverage = false
    var finding: Option[Finding] = None

    def issue(kind: String, detail: => String): Unit = {
      val updated = issues.get(kind) match {
        case Some(previous) => previous.copy(count = previous.count + 1)
        case None => ModelCheckIssue(kind, 1, detail)
      }
      issues(kind) = updated
    }

    def truthAt(predicate: Term, subject: String, state: State): Option[Boolean] = {
      evaluating {
        val fuel = new NbE.Fuel(120_000)
        val function = NbE.evaluate(kernel, Nil, predicate, fuel)
        evalTruth(kernel, NbE.applyValue(kernel, function, state.value, fuel), fuel)
      } match {
        case Right(None) =>
          issue("predicate-undecidable", s"$subject at ${state.render}")
          None
        case Right(result) => result
        case Left(message) =>
          issue("predicate-evaluation-failed", s"$subject at ${state.render}: $message")
          None
      }
    }

    def checkState(visit: Visit): Option[Finding] = {
      val valid = truthAt(invariant, "Invariant", visit.state)
      if (valid.contains(false)) {
        Some(Finding(ModelCheckStatus.Counterexample, visit, s"Invariant '${meta.name}_Inv' violated."))
      } else {
        mode match {
          case ModelCheckMode.Always(predicate) if truthAt(predicate, "Always predicate", visit.state).contains(false) =>
            Some(Finding(ModelCheckStatus.Counterexample, visit, "Bounded 'always' property violated."))
          case ModelCheckMode.Reach(predicate) if truthAt(predicate, "Reach predicate", visit.state).contains(true) =>
            Some(Finding(ModelCheckStatus.Witness, visit, s"Target state reached in ${visit.depth} step(s)."))
          case _ => None
        }
      }
    }

    def checkActionCoverage(): Unit = {
      missingCtors.foreach(ctor => issue("unsupported-action", s"No transition found for ${ctor.name}"))
      actions.foreach { plan =>
        val action = plan.scope
        action.parameters.filter(_.kind == "unsupported").foreach { parameter =>
          issue("unsupported-domain", s"${action.action}.${parameter.name}: ${parameter.typeName}")
        }
        action.tuplesTotal.filter(_ > action.tuplesScheduled).foreach { total =>
          issue("argument-limit", s"${action.action}: scheduled ${action.tuplesScheduled} of $total argument tuples")
        }
      }
      checkedActionCoverage = true
    }

    def expand(visit: Visit): Unit = {
      if (!checkedActionCoverage) checkActionCoverage()
      var selfLoopsOnly = !issues.contains("unsupported-action") &&
        !issues.contains("unsupported-domain") && !issues.contains("argument-limit")
      for (plan <- actions; (step, args) <- plan.tuples) {
        transition(kernel, meta, visit.state, plan.action, args) match {
          case Left(message) =>
            selfLoopsOnly = false
            issue("transition-evaluation-failed", s"${step.render} at ${visit.state.render}: $message")
          case Right(next) =>
            transitionsExplored += 1
            if (next.term != visit.state.term) selfLoopsOnly = false
            if (!visited.contains(next.term)) {
              if (visited.size < maxStates) {
                visited += next.term
                queue.enqueue(Visit(next, visit.depth + 1, step :: visit.reversedTrace))
              } else {
                issue("state-limit", s"${step.render} from ${visit.state.render} reached an unqueued state at depth ${visit.depth + 1}")
              }
            }
        }
      }
      if (selfLoopsOnly) absorbingStates += 1
    }

    val initial = initialState(kernel, meta)
    initial match {
      case Left(message) => issue("initial-evaluation-failed", message)
      case Right(state) =>
        visited += state.term
        queue.enqueue(Visit(state, 0, Nil))
    }

    val hasSuccessorCalls = actions.exists(action => !action.scope.tuplesTotal.contains(BigInt(0))) || missingCtors.nonEmpty
    while (queue.nonEmpty && finding.isEmpty) {
      val visit = queue.dequeue()
      statesExplored += 1
      maxDepthReached = visit.depth
      finding = checkState(visit)
      if (finding.isEmpty) {
        if (visit.depth < maxDepth) expand(visit)
        else if (hasSuccessorCalls) atDepthLimit = true
      }
    }

    val (status, stopReason, summary) = finding match {
      case Some(result) => (result.status, result.status.label, result.summary)
      case None =>
        val stop =
          if (initial.isLeft) "evaluation-failed"
          else if (issues.contains("state-limit")) "state-limit"
          else if (atDepthLimit) "depth-limit"
          else "frontier-exhausted"
        if (issues.nonEmpty) {
          (ModelCheckStatus.Incomplete, stop, "The declared search scope was not fully checked.")
        } else if (mode.label == "reach") {
          (ModelCheckStatus.Unreachable, stop, "No witness in the declared argument domains and depth.")
        } else {
          (ModelCheckStatus.Checked, stop, "No violation in the declared argument domains and depth.")
        }
    }

    val witness = finding.filter(_.status == ModelCheckStatus.Witness)
    val violation = finding.filter(_.status == ModelCheckStatus.Counterexample)
    ModelCheckReport(
      meta.name, mode.label, mode.predicate.map(Pretty.show(_)), status, scope, stopReason, issues.values.toList,
      statesExplored, transitionsExplored, maxDepthReached, absorbingStates,
      witness.map(_.visit.reversedTrace.reverse), witness.map(_.visit.state.render),
      violation.map(_.visit.reversedTrace.reverse), violation.map(_.visit.state.render),
      summary
    )
  }

  private def planAction(
    kernel: KernelEnv,
    action: MachineActionMeta,
    zDomain: List[BigInt],
    limit: Int
  ): ActionSearch = {
    val domains = action.params.map { case (name, ty) => argumentDomain(kernel, name, ty, zDomain) }
    val total =
      if (domains.exists(_.parameter.kind == "unsupported")) None
      else Some(domains.map(d => BigInt(d.values.size)).product)
    val tuples = if (total.exists(_ > 0)) {
      // Limit prefixes to avoid materializing the Cartesian product.
      val prefixes = domains.foldLeft(List.empty[(String, Value)] :: Nil) { (prefixes, domain) =>
        val entries = domain.entries
        prefixes.iterator.flatMap(prefix => entries.iterator.map(_ :: prefix)).take(limit).toList
      }
      prefixes.map { reversed =>
        val (texts, values) = reversed.reverse.unzip
        ModelCheckStep(action.actionName, texts) -> values
      }
    } else Nil
    ActionSearch(action, ModelCheckAction(action.actionName, domains.map(_.parameter), tuples.size, total), tuples)
  }

  private def argumentDomain(kernel: KernelEnv, name: String, rawType: Term, zDomain: List[BigInt]): ArgumentDomain = {
    def domain(ty: Term, kind: String, entries: List[(String, Value)]): ArgumentDomain = {
      val (texts, values) = entries.unzip
      ArgumentDomain(ModelCheckParameter(name, Pretty.show(ty), kind, texts), values)
    }
    evaluating(NbE.normalize(kernel, LocalCtx.empty, rawType)) match {
      case Right(Term.ZType) =>
        domain(Term.ZType, "sampled", zDomain.map(n => s"${n}z" -> Value.VZLit(n)))
      case Right(Term.StrType) =>
        domain(Term.StrType, "sampled", List("a", "").map(s => Json.Str(s).compact -> Value.VStrLit(s)))
      case Right(ty @ Term.Ind("BigUInt")) =>
        domain(ty, "sampled", List("0" -> BigUIntZero, "1" -> Value.VCtor("BigUInt", "Succ", List(BigUIntZero))))
      case Right(ty @ Term.Ind(indName)) =>
        kernel.inductives.get(indName) match {
          case Some(ind) if ind.numParams == 0 && ind.numIndices == 0 && ind.constructors.forall(_.arity == 0) =>
            val entries = ind.constructors.map { ctor =>
              val value = Value.VCtor(indName, ctor.name, Nil)
              Pretty.show(Term.Ctor(indName, ctor.name)) -> value
            }
            domain(ty, "finite", entries)
          case _ => domain(ty, "unsupported", Nil)
        }
      case Right(ty) => domain(ty, "unsupported", Nil)
      case Left(_)   => domain(rawType, "unsupported", Nil)
    }
  }

  private def decodeArguments(
    kernel: KernelEnv,
    action: MachineActionMeta,
    arguments: List[String]
  ): Either[String, List[Value]] = {
    if (action.params.size != arguments.size) {
      Left(s"${action.actionName} expects ${action.params.size} arguments")
    } else {
      action.params.zip(arguments).foldLeft[Either[String, List[Value]]](Right(Nil)) {
        case (parsed, ((name, ty), text)) =>
          for {
            previous <- parsed
            normalized <- evaluating(NbE.normalize(kernel, LocalCtx.empty, ty))
            value <- normalized match {
              case Term.ZType =>
                if (text.endsWith("z")) {
                  evaluating(Value.VZLit(BigInt(text.dropRight(1)))).left.map(_ => s"Invalid BigInt argument '$text' for $name")
                } else Left(s"Invalid BigInt argument '$text' for $name")
              case Term.StrType =>
                Json.parse(text).flatMap(_.asString.map(Value.VStrLit(_)).toRight(s"Invalid String argument for $name"))
              case _ =>
                argumentDomain(kernel, name, normalized, Nil).entries.find(_._1 == text).map(_._2)
                  .toRight(s"Invalid or unsupported argument '$text' for $name")
            }
          } yield value :: previous
      }.map(_.reverse)
    }
  }

  private def integerSamples(kernel: KernelEnv, meta: MachineMeta, predicate: Option[Term]): List[BigInt] = {
    val literals = mutable.LinkedHashSet.empty[BigInt]
    val definitions = List(s"${meta.name}_Inv") ++ meta.actions.map(_.fnName) ++ List(s"${meta.name}_init")
    val query = predicate.map {
      case ref @ Term.Const(name) => kernel.defs.get(name).map(_.body).getOrElse(ref)
      case term => term
    }
    val terms = query.toList ++ definitions.flatMap(name => kernel.defs.get(name).map(_.body))
    terms.foreach(collectZLits(_, literals))
    val neighbors = literals.iterator.flatMap(n => Iterator(n - 1, n + 1))
    (Iterator[BigInt](0, 1, -1) ++ literals.iterator ++ neighbors ++ Iterator[BigInt](10, 50, 100, 500))
      .distinct.take(7).toList
  }

  private def collectZLits(term: Term, out: mutable.LinkedHashSet[BigInt]): Unit = term match {
    case Term.ZLit(v) => out += v
    case Term.ZOp(_, args) => args.foreach(collectZLits(_, out))
    case Term.StrOp(_, args) => args.foreach(collectZLits(_, out))
    case Term.App(f, a) =>
      collectZLits(f, out)
      collectZLits(a, out)
    case Term.Pi(_, domain, codomain) =>
      collectZLits(domain, out)
      collectZLits(codomain, out)
    case Term.Lam(_, domain, body) =>
      collectZLits(domain, out)
      collectZLits(body, out)
    case Term.Let(_, ty, value, body) =>
      collectZLits(ty, out)
      collectZLits(value, out)
      collectZLits(body, out)
    case Term.Match(_, params, motive, scrutinee, branches) =>
      params.foreach(collectZLits(_, out))
      collectZLits(motive, out)
      collectZLits(scrutinee, out)
      branches.foreach(b => collectZLits(b.body, out))
    case Term.Fix(_, _, ty, body) =>
      collectZLits(ty, out)
      collectZLits(body, out)
    case Term.MutualFix(defs, _) =>
      defs.foreach { definition =>
        collectZLits(definition.ty, out)
        collectZLits(definition.body, out)
      }
    case _ => ()
  }

  private def evalTruth(kernel: KernelEnv, value: Value, fuel: NbE.Fuel): Option[Boolean] = {
    fuel.consume()
    value match {
      case Value.VCtor("Bool", "True", Nil)  => Some(true)
      case Value.VCtor("Bool", "False", Nil) => Some(false)
      case Value.VInd("True", Nil)           => Some(true)
      case Value.VInd("False", Nil)          => Some(false)
      case Value.VInd("Eq", List(ty, lhs, rhs)) =>
        if (NbE.areConvertible(kernel, 0, lhs, rhs, fuel)) Some(true)
        else if (knownDistinct(kernel, ty, lhs, rhs, fuel)) Some(false)
        else None
      case Value.VInd("And", List(p, q)) =>
        evalTruth(kernel, p, fuel) match {
          case Some(false) => Some(false)
          case Some(true)  => evalTruth(kernel, q, fuel)
          case None        => evalTruth(kernel, q, fuel).filter(!_)
        }
      case Value.VInd("Or", List(p, q)) =>
        evalTruth(kernel, p, fuel) match {
          case Some(true)  => Some(true)
          case Some(false) => evalTruth(kernel, q, fuel)
          case None        => evalTruth(kernel, q, fuel).filter(identity)
        }
      case Value.VPi(_, dom, cod) if cod.bodyTerm == Term.Ind("False") =>
        evalTruth(kernel, dom, fuel).map(!_)
      case _ => None
    }
  }

  // Failed conversion is only evidence of inequality for data with known disjoint values.
  private def knownDistinct(kernel: KernelEnv, ty: Value, lhs: Value, rhs: Value, fuel: NbE.Fuel): Boolean = {
    fuel.consume()
    (ty, lhs, rhs) match {
      case (Value.VZType, Value.VZLit(a), Value.VZLit(b)) => a != b
      case (Value.VStrType, Value.VStrLit(a), Value.VStrLit(b)) => a != b
      case (Value.VInd(name, params), Value.VCtor(leftName, a, as), Value.VCtor(rightName, b, bs))
          if name == leftName && name == rightName =>
        kernel.inductives.get(name).exists { ind =>
          ind.sort != Sort.Prop && ind.numIndices == 0 && params.size == ind.numParams &&
          ind.ctor(a).zip(ind.ctor(b)).exists { case (leftCtor, rightCtor) =>
            as.size == ind.numParams + leftCtor.arity && bs.size == ind.numParams + rightCtor.arity && {
              if (a != b) true
              else {
                val leftFields = as.drop(ind.numParams)
                val rightFields = bs.drop(ind.numParams)
                leftCtor.fields.zip(leftFields.zip(rightFields)).zipWithIndex.exists { case ((field, (x, y)), index) =>
                  // A field whose type does not depend on earlier fields has ordinary injectivity.
                  leftCtor.fieldIsProp.lift(index).contains(false) &&
                  !(0 until index).exists(Term.freeVarOccurs(field.ty, _)) && {
                    val fieldEnv = leftFields.take(index).reverse ::: params.reverse
                    val fieldType = NbE.evaluate(kernel, fieldEnv, field.ty, fuel)
                    knownDistinct(kernel, fieldType, x, y, fuel)
                  }
                }
              }
            }
          }
        }
      case _ => false
    }
  }
}
