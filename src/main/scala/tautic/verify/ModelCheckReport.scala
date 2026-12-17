package tautic.verify

import tautic.util.Json

enum ModelCheckStatus(val label: String) {
  case Checked        extends ModelCheckStatus("checked")
  case Counterexample extends ModelCheckStatus("counterexample")
  case Witness        extends ModelCheckStatus("witness")
  case Unreachable    extends ModelCheckStatus("unreachable")
  case Incomplete     extends ModelCheckStatus("incomplete")
}

final case class ModelCheckStep(action: String, args: List[String]) {
  def render: String = if (args.isEmpty) action else s"$action(${args.mkString(", ")})"

  def toJson: Json = Json.obj("action" -> Json.Str(action), "args" -> Json.Arr(args.map(Json.Str(_))))
}

object ModelCheckStep {
  def fromJson(value: Json): Either[String, ModelCheckStep] = for {
    action <- value.field("action").flatMap(_.asString).filter(_.nonEmpty).toRight("Expected an action name")
    arguments <- value.field("args").flatMap(_.asArr).toRight("Expected an args array")
    args <- arguments.foldRight[Either[String, List[String]]](Right(Nil)) { (argument, rest) =>
      for {
        arg <- argument.asString.toRight("Each argument must be a string")
        tail <- rest
      } yield arg :: tail
    }
  } yield ModelCheckStep(action, args)

  def traceFromJson(value: Json): Either[String, List[ModelCheckStep]] =
    value.asArr.toRight("Expected an array of model check steps").flatMap { items =>
      items.zipWithIndex.foldLeft[Either[String, List[ModelCheckStep]]](Right(Nil)) {
        case (steps, (item, index)) =>
          for {
            previous <- steps
            step <- fromJson(item).left.map(message => s"Step ${index + 1}: $message")
          } yield step :: previous
      }.map(_.reverse)
    }
}

final case class ModelCheckParameter(name: String, typeName: String, kind: String, values: List[String]) {
  def toJson: Json = Json.obj(
    "name" -> Json.Str(name),
    "type" -> Json.Str(typeName),
    "kind" -> Json.Str(kind),
    "values" -> Json.Arr(values.map(Json.Str(_)))
  )
}

final case class ModelCheckAction(
  action: String,
  parameters: List[ModelCheckParameter],
  tuplesScheduled: Int,
  tuplesTotal: Option[BigInt]
) {
  def toJson: Json = Json.obj(
    "action" -> Json.Str(action),
    "parameters" -> Json.Arr(parameters.map(_.toJson)),
    "tuplesScheduled" -> Json.Num(tuplesScheduled),
    "tuplesTotal" -> tuplesTotal.fold(Json.Null) { total =>
      if (total.isValidInt) Json.Num(total.toInt) else Json.Str(total.toString)
    }
  )
}

final case class ModelCheckScope(maxDepth: Int, maxStates: Int, maxArgumentTuples: Int, actions: List[ModelCheckAction]) {
  def toJson: Json = Json.obj(
    "maxDepth" -> Json.Num(maxDepth),
    "maxStates" -> Json.Num(maxStates),
    "maxArgumentTuples" -> Json.Num(maxArgumentTuples),
    "actions" -> Json.Arr(actions.map(_.toJson))
  )
}

final case class ModelCheckIssue(kind: String, count: Int, firstDetail: String) {
  def toJson: Json = Json.obj(
    "kind" -> Json.Str(kind),
    "count" -> Json.Num(count),
    "firstDetail" -> Json.Str(firstDetail)
  )
}

final case class ModelCheckReport(
  machineName: String,
  mode: String,
  predicate: Option[String],
  status: ModelCheckStatus,
  scope: ModelCheckScope,
  stopReason: String,
  issues: List[ModelCheckIssue],
  statesExplored: Int,
  transitionsExplored: Int,
  maxDepthReached: Int,
  absorbingStates: Int,
  witnessSteps: Option[List[ModelCheckStep]],
  witnessState: Option[String],
  violationSteps: Option[List[ModelCheckStep]],
  violationState: Option[String],
  summary: String
) {
  def passed: Boolean = status == ModelCheckStatus.Checked || status == ModelCheckStatus.Witness
  def witnessTrace: Option[List[String]] = witnessSteps.map(_.map(_.render))
  def violationTrace: Option[List[String]] = violationSteps.map(_.map(_.render))
  def shortestTrace: Boolean = (witnessSteps.nonEmpty || violationSteps.nonEmpty) && issues.isEmpty

  def formatHuman: String = {
    val label = status match {
      case ModelCheckStatus.Incomplete => "INCOMPLETE"
      case ModelCheckStatus.Checked => "PASS"
      case ModelCheckStatus.Witness => "WITNESS"
      case ModelCheckStatus.Unreachable => "NO WITNESS"
      case ModelCheckStatus.Counterexample => "FAIL"
    }
    val sb = new StringBuilder()
    sb.append(s"[MODEL CHECK $label] machine=$machineName mode=$mode status=${status.label}\n")
    sb.append(s"  states=$statesExplored transitions=$transitionsExplored maxDepth=$maxDepthReached absorbing=$absorbingStates\n")
    sb.append(s"  scope: depth<=${scope.maxDepth}, maxStates=${scope.maxStates}, maxArgumentTuples=${scope.maxArgumentTuples}; stop=$stopReason\n")
    sb.append(s"  $summary")
    predicate.foreach(p => sb.append(s"\n  predicate: $p"))
    scope.actions.foreach { action =>
      val parameters = action.parameters.map { parameter =>
        s"${parameter.name}: ${parameter.typeName} ${parameter.kind} ${parameter.values.mkString("[", ", ", "]")}"
      }
      sb.append(s"\n  ${action.action}${parameters.mkString("(", ", ", ")")}: ${action.tuplesScheduled}/${action.tuplesTotal.fold("?")(_.toString)} argument tuples")
    }
    issues.foreach { issue =>
      sb.append(s"\n  ${issue.kind} (${issue.count}): ${issue.firstDetail}")
    }
    val shortest = if (shortestTrace) "shortest " else ""
    witnessTrace.foreach { tr =>
      sb.append(s"\n  ${shortest}witness trace (${tr.length} steps): ${if (tr.isEmpty) "(init)" else tr.mkString(" -> ")}")
    }
    witnessState.foreach(st => sb.append(s"\n  reached state: $st"))
    violationTrace.foreach { tr =>
      sb.append(s"\n  ${shortest}counterexample trace (${tr.length} steps): ${if (tr.isEmpty) "(init)" else tr.mkString(" -> ")}")
    }
    violationState.foreach(st => sb.append(s"\n  violating state: $st"))
    sb.toString
  }

  def toJson: Json = Json.obj(
    "machine" -> Json.Str(machineName),
    "mode" -> Json.Str(mode),
    "predicate" -> predicate.fold(Json.Null)(Json.Str(_)),
    "status" -> Json.Str(status.label),
    "passed" -> Json.Bool(passed),
    "scope" -> scope.toJson,
    "stopReason" -> Json.Str(stopReason),
    "issues" -> Json.Arr(issues.map(_.toJson)),
    "statesExplored" -> Json.Num(statesExplored),
    "transitionsExplored" -> Json.Num(transitionsExplored),
    "maxDepthReached" -> Json.Num(maxDepthReached),
    "absorbingStates" -> Json.Num(absorbingStates),
    "shortestTrace" -> Json.Bool(shortestTrace),
    "witnessTrace" -> witnessTrace.fold(Json.Null)(trace => Json.Arr(trace.map(Json.Str(_)))),
    "witnessSteps" -> witnessSteps.fold(Json.Null)(steps => Json.Arr(steps.map(_.toJson))),
    "witnessState" -> witnessState.fold(Json.Null)(Json.Str(_)),
    "violationTrace" -> violationTrace.fold(Json.Null)(trace => Json.Arr(trace.map(Json.Str(_)))),
    "violationSteps" -> violationSteps.fold(Json.Null)(steps => Json.Arr(steps.map(_.toJson))),
    "violationState" -> violationState.fold(Json.Null)(Json.Str(_)),
    "summary" -> Json.Str(summary)
  )
}

final case class ModelCheckReplay(machineName: String, steps: List[ModelCheckStep], state: String) {
  def formatHuman: String =
    s"[MODEL REPLAY] machine=$machineName steps=${steps.size}\n  state: $state"

  def toJson: Json = Json.obj(
    "machine" -> Json.Str(machineName),
    "steps" -> Json.Arr(steps.map(_.toJson)),
    "state" -> Json.Str(state)
  )
}
