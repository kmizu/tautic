package tautic.verify

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Paths}
import munit.FunSuite
import tautic.ai.ProofSession
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.Term
import tautic.util.Json

class ModelCheckerSuite extends FunSuite {
  private val searchPaths = List(Paths.get("."), Paths.get("stdlib"))
  private val machineName = Some("Counter")

  private def fixtureSource(body: String): String =
    s"object ModelCheckerFixture {\n  import Prelude.*\n  import BigUInt.*\n  import List.*\n$body\n}"

  private def elaborate(body: String): ElabEnv = {
    val source = fixtureSource(body)
    Elaborator.checkSource("ModelCheckerFixture.taut", source, ElabEnv(searchPaths = searchPaths))
      .fold(diagnostic => fail(diagnostic.formatHuman(Some(source))), identity)
  }

  private def field(json: Json, name: String): Json =
    json.field(name).getOrElse(fail(s"Missing '$name' in ${json.compact}"))

  private def items(json: Json, name: String): List[Json] =
    field(json, name).asArr.getOrElse(fail(s"Expected array '$name' in ${json.compact}"))

  private def issueCount(report: ModelCheckReport, kind: String): Int =
    items(report.toJson, "issues")
      .find(_.field("kind").contains(Json.Str(kind)))
      .map(issue => field(issue, "count").asInt.getOrElse(fail(s"Missing count in ${issue.compact}")))
      .getOrElse(0)

  test("an undecidable universal predicate does not pass even at the initial state") {
    val env = elaborate(
      """  machine Counter {
        |    state { n: BigInt = 0z }
        |    invariant { 0z <= n }
        |    action tick { state.copy(n = n + 1z) }
        |  }
        |  def allIntegersEqualState(s: Counter): Prop = { forall (x: BigInt) -> x === s.n }""".stripMargin
    )

    val predicate = Term.Const("allIntegersEqualState")
    for (mode <- List(ModelCheckMode.Always(predicate), ModelCheckMode.Reach(predicate))) {
      val report = ModelChecker.checkMachine(env, machineName, mode, maxDepth = 0).fold(fail(_), identity)
      assertEquals(report.status, ModelCheckStatus.Incomplete)
      assertEquals(report.statesExplored, 1)
      assert(!report.passed)
      assertEquals(field(report.toJson, "status"), Json.Str("incomplete"))
      assertEquals(issueCount(report, "predicate-undecidable"), 1)
    }
  }

  test("fuel exhaustion is reported in both predicate and transition evaluation") {
    val env = elaborate(
      """  def spend(n: BigUInt): Bool = { n match {
        |    case BigUInt.Zero => true
        |    case BigUInt.Succ(k) => if (spend(k)) spend(k) else false
        |  } }
        |  machine Counter {
        |    state {
        |      n: BigInt = 0z
        |      touched: Bool = true
        |    }
        |    invariant { 0z <= n }
        |    action expensive(run: Bool) {
        |      state.copy(touched = spend(if (run) 18 else 0))
        |    }
        |  }
        |  def expensivePredicate(s: Counter): Bool = { spend(18) }""".stripMargin
    )

    val mode = ModelCheckMode.Always(Term.Const("expensivePredicate"))
    val report = ModelChecker.checkMachine(env, machineName, mode, maxDepth = 0).fold(fail(_), identity)
    assertEquals(report.status, ModelCheckStatus.Incomplete)
    assertEquals(issueCount(report, "predicate-evaluation-failed"), 1)
    assertEquals(issueCount(report, "predicate-undecidable"), 0)

    val safety = ModelChecker.checkMachine(env, machineName, maxDepth = 1).fold(fail(_), identity)
    assertEquals(safety.status, ModelCheckStatus.Incomplete)
    assertEquals(issueCount(safety, "transition-evaluation-failed"), 1)
    assertEquals(safety.absorbingStates, 0)
  }

  test("direct model-check calls reject predicates with the wrong input or result type") {
    val env = elaborate(
      """  machine Counter {
        |    state { n: BigInt = 0z }
        |    invariant { 0z <= n }
        |    action stay { state }
        |  }
        |  def wrongInput(n: BigInt): Bool = { n == 0z }
        |  def wrongResult(s: Counter): BigInt = { s.n }""".stripMargin
    )

    for (name <- List("wrongInput", "wrongResult")) {
      val mode = ModelCheckMode.Always(Term.Const(name))
      ModelChecker.checkMachine(env, machineName, mode) match {
        case Left(message) => assert(message.toLowerCase(java.util.Locale.ROOT).contains("predicate"), message)
        case Right(report) => fail(s"Accepted invalid predicate $name: ${report.formatHuman}")
      }
    }
  }

  test("integer literals from a model are sampled and yield a replayable witness") {
    val env = elaborate(
      """  machine Counter {
        |    state { n: BigInt = 0z }
        |    invariant { 0z <= n }
        |    action setBoundary(value: BigInt) {
        |      if (value == 23z) state.copy(n = 23z)
        |      else if (500z < value) state.copy(n = value)
        |      else state
        |    }
        |  }
        |  def hasPositiveValue(s: Counter): Bool = { 0z < s.n }
        |  def hasWideValue(s: Counter): Bool = { s.n == 9223372036854775809z }""".stripMargin
    )

    val mode = ModelCheckMode.Reach(Term.Const("hasPositiveValue"))
    val report = ModelChecker.checkMachine(env, machineName, mode, maxDepth = 1).fold(fail(_), identity)
    assertEquals(report.status, ModelCheckStatus.Witness)
    assert(report.passed)
    assertEquals(field(report.toJson, "stopReason"), Json.Str("witness"))
    val action = items(field(report.toJson, "scope"), "actions").head
    assertEquals(field(action, "action"), Json.Str("setBoundary"))
    val parameter = items(action, "parameters").head
    assertEquals(field(parameter, "name"), Json.Str("value"))
    assertEquals(field(parameter, "type"), Json.Str("BigInt"))
    assertEquals(field(parameter, "kind"), Json.Str("sampled"))
    assert(items(parameter, "values").contains(Json.Str("23z")))

    val steps = report.witnessSteps.getOrElse(fail("Expected structured witness steps"))
    assertEquals(steps, List(ModelCheckStep("setBoundary", List("23z"))))
    val serializedSteps = ModelCheckStep.traceFromJson(field(report.toJson, "witnessSteps")).fold(fail(_), identity)
    assertEquals(serializedSteps, steps)
    val replay = ModelChecker.replayTrace(env, machineName, serializedSteps).fold(fail(_), identity)
    assertEquals(report.witnessState, Some(replay.state))
    assertEquals(field(replay.toJson, "state"), Json.Str(replay.state))

    val wideMode = ModelCheckMode.Reach(Term.Const("hasWideValue"))
    val wide = ModelChecker.checkMachine(env, machineName, wideMode, maxDepth = 1).fold(fail(_), identity)
    val wideSteps = ModelCheckStep.traceFromJson(field(wide.toJson, "witnessSteps")).fold(fail(_), identity)
    assertEquals(wideSteps, List(ModelCheckStep("setBoundary", List("9223372036854775809z"))))
    val wideReplay = ModelChecker.replayTrace(env, machineName, wideSteps).fold(fail(_), identity)
    assertEquals(wide.witnessState, Some(wideReplay.state))
  }

  test("a machine with unsupported parameters reports their omitted domain") {
    val env = elaborate(
      """  machine Counter {
        |    state { n: BigInt = 0z }
        |    invariant { 0z <= n }
        |    action ignore(values: List[BigInt]) { state }
        |  }""".stripMargin
    )

    val report = ModelChecker.checkMachine(env, machineName).fold(fail(_), identity)
    assertEquals(report.status, ModelCheckStatus.Incomplete)
    assertEquals(issueCount(report, "unsupported-domain"), 1)
    assertEquals(report.absorbingStates, 0)
    val action = items(field(report.toJson, "scope"), "actions").head
    assertEquals(field(action, "tuplesScheduled"), Json.Num(0))
    assertEquals(field(action, "tuplesTotal"), Json.Null)
    val parameter = items(action, "parameters").head
    assertEquals(field(parameter, "name"), Json.Str("values"))
    assertEquals(field(parameter, "kind"), Json.Str("unsupported"))
  }

  test("complete finite argument domains distinguish unreachable targets from tuple cutoffs") {
    val env = elaborate(
      """  machine Counter {
        |    state { n: BigInt = 0z }
        |    invariant { 0z <= n }
        |    action choose(allow: Bool, notify: Bool) {
        |      if (allow && notify) state.copy(n = 1z) else state
        |    }
        |  }
        |  def isTwo(s: Counter): Bool = { s.n == 2z }""".stripMargin
    )

    val mode = ModelCheckMode.Reach(Term.Const("isTwo"))
    val limited = ModelChecker.checkMachine(env, machineName, mode, maxArgumentTuples = 3).fold(fail(_), identity)
    assertEquals(limited.status, ModelCheckStatus.Incomplete)
    assertEquals(issueCount(limited, "argument-limit"), 1)
    val action = items(field(limited.toJson, "scope"), "actions").head
    assertEquals(field(action, "tuplesScheduled"), Json.Num(3))
    assertEquals(field(action, "tuplesTotal"), Json.Num(4))
    for (parameter <- items(action, "parameters")) {
      assertEquals(field(parameter, "kind"), Json.Str("finite"))
      assertEquals(items(parameter, "values").toSet, Set[Json](Json.Str("true"), Json.Str("false")))
    }

    val full = ModelChecker.checkMachine(env, machineName, mode, maxArgumentTuples = 4).fold(fail(_), identity)
    assertEquals(full.status, ModelCheckStatus.Unreachable)
    assert(!full.passed)
    assertEquals(field(full.toJson, "stopReason"), Json.Str("frontier-exhausted"))
    assertEquals(issueCount(full, "argument-limit"), 0)
  }

  test("depth is a declared scope and the state cap only truncates novel states") {
    val env = elaborate(
      """  machine Counter {
        |    state { n: BigInt = 0z }
        |    invariant { 0z <= n }
        |    action tick { state.copy(n = n + 1z) }
        |  }
        |  machine Stationary {
        |    state { n: BigInt = 0z }
        |    invariant { 0z <= n }
        |    action stay { state }
        |  }""".stripMargin
    )

    val initialOnly = ModelChecker.checkMachine(env, machineName, maxDepth = 0, maxStates = 1).fold(fail(_), identity)
    assertEquals(initialOnly.status, ModelCheckStatus.Checked)
    assertEquals(initialOnly.statesExplored, 1)
    assertEquals(initialOnly.transitionsExplored, 0)
    assertEquals(field(initialOnly.toJson, "stopReason"), Json.Str("depth-limit"))
    val scope = field(initialOnly.toJson, "scope")
    assertEquals(field(scope, "maxDepth"), Json.Num(0))
    assertEquals(field(scope, "maxStates"), Json.Num(1))

    val limited = ModelChecker.checkMachine(env, machineName, maxDepth = 1, maxStates = 1).fold(fail(_), identity)
    assertEquals(limited.status, ModelCheckStatus.Incomplete)
    assertEquals(issueCount(limited, "state-limit"), 1)
    assertEquals(limited.absorbingStates, 0)

    val stationary = ModelChecker.checkMachine(env, Some("Stationary"), maxDepth = 1, maxStates = 1).fold(fail(_), identity)
    assertEquals(stationary.status, ModelCheckStatus.Checked)
    assertEquals(stationary.transitionsExplored, 1)
    assertEquals(stationary.absorbingStates, 1)
    assertEquals(field(stationary.toJson, "stopReason"), Json.Str("frontier-exhausted"))
  }

  test("competing shortest traces choose the same canonical transition for witness and counterexample") {
    val env = elaborate(
      """  machine Counter {
        |    state { n: BigInt = 0z }
        |    invariant { 0z <= n }
        |    action accept(flag: Bool) { if (flag) state.copy(n = 1z) else state }
        |    action backup(flag: Bool) { if (flag) state.copy(n = 1z) else state }
        |  }
        |  def reached(s: Counter): Bool = { s.n == 1z }
        |  def unchanged(s: Counter): Prop = { s === Counter_init }""".stripMargin
    )

    val witness = ModelChecker.checkMachine(env, machineName, ModelCheckMode.Reach(Term.Const("reached"))).fold(fail(_), identity)
    val violation = ModelChecker.checkMachine(env, machineName, ModelCheckMode.Always(Term.Const("unchanged"))).fold(fail(_), identity)
    val steps = List(ModelCheckStep("accept", List("true")))
    assertEquals(witness.status, ModelCheckStatus.Witness)
    assertEquals(violation.status, ModelCheckStatus.Counterexample)
    assertEquals(witness.witnessSteps, Some(steps))
    assertEquals(violation.violationSteps, Some(steps))
    assert(violation.shortestTrace)
    val replay = ModelChecker.replayTrace(env, machineName, steps).fold(fail(_), identity)
    assertEquals(violation.violationState, Some(replay.state))
    assert(ModelChecker.replayTrace(env, machineName, List(ModelCheckStep("accept", List("23z")))).isLeft)
  }

  test("directives, RPC, and CLI expose the same structured model-check evidence") {
    val machine =
      """  machine Counter {
        |    state { n: BigInt = 0z }
        |    invariant { 0z <= n }
        |    action tick { state.copy(n = n + 1z) }
        |  }
        |  def reached(s: Counter): Bool = { s.n == 1z }""".stripMargin
    val successSource = fixtureSource(machine + "\n  #model_check reach(Counter, reached)")
    val incompleteSource = fixtureSource(machine + "\n  #model_check always(Counter, (s: Counter) => forall (x: BigInt) -> x === s.n)")

    Elaborator.checkSource("Incomplete.taut", incompleteSource, ElabEnv(searchPaths = searchPaths)) match {
      case Right(_) => fail("Expected the embedded model check to be incomplete")
      case Left(diagnostic) =>
        assertEquals(diagnostic.code, "E093")
        val report = diagnostic.aiPayload.getOrElse(fail("Missing structured E093 report"))
        assertEquals(field(report, "status"), Json.Str("incomplete"))
        assert(items(report, "issues").exists(_.field("kind").contains(Json.Str("predicate-undecidable"))))
    }

    val session = new ProofSession(searchPaths)
    def rpc(method: String, params: Json): Json = {
      val result = session.handleRequest(Json.obj("method" -> Json.Str(method), "params" -> params))
      assertEquals(field(result, "ok"), Json.Bool(true), result.pretty)
      field(result, "result")
    }

    val loaded = rpc("loadSource", Json.obj("source" -> Json.Str(successSource)))
    val directive = items(loaded, "directives").head
    assertEquals(field(directive, "directive"), Json.Str("model_check"))
    val witness = field(directive, "report")
    assertEquals(field(witness, "status"), Json.Str("witness"))
    val steps = field(witness, "witnessSteps")

    val checked = rpc("modelCheck", Json.obj("machine" -> Json.Str("Counter"), "maxDepth" -> Json.Num(1)))
    assertEquals(field(checked, "status"), Json.Str("checked"))
    val reached = rpc("modelCheck", Json.obj(
      "machine" -> Json.Str("Counter"),
      "mode" -> Json.Str("reach"),
      "predicate" -> Json.Str("reached")
    ))
    assertEquals(field(reached, "status"), Json.Str("witness"))
    assertEquals(field(reached, "witnessSteps"), steps)
    val replay = rpc("modelReplay", Json.obj("machine" -> Json.Str("Counter"), "steps" -> steps))
    assertEquals(field(replay, "state"), field(witness, "witnessState"))

    val directory = Files.createTempDirectory("tautic-model-replay-test")
    val input = directory.resolve("Incomplete.taut")
    val trace = directory.resolve("trace.json")
    try {
      Files.writeString(input, incompleteSource)
      Files.writeString(trace, steps.compact)
      val cli = List(
        "java", "-cp", System.getProperty("java.class.path"), "tautic.Main",
        "model-check", input.toString, "Counter", "--json"
      )
      def runCli(args: String*): (Int, Json) = {
        val process = new ProcessBuilder((cli ++ args)*).redirectErrorStream(true).start()
        val output = new String(process.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
        val exit = process.waitFor()
        val json = Json.parse(output).fold(error => fail(s"CLI exit $exit: $error\n$output"), identity)
        (exit, json)
      }

      val (reachExit, reachJson) = runCli("--reach", "reached")
      assertEquals(reachExit, 0, reachJson.pretty)
      assertEquals(field(field(reachJson, "report"), "witnessSteps"), steps)

      val (limitedExit, limitedJson) = runCli("--reach", "reached", "--max-states", "1")
      assertEquals(limitedExit, 2, limitedJson.pretty)
      val limited = field(limitedJson, "report")
      assertEquals(field(limited, "status"), Json.Str("incomplete"))
      assert(items(limited, "issues").exists(_.field("kind").contains(Json.Str("state-limit"))))

      val (replayExit, replayJson) = runCli("--replay", trace.toString)
      assertEquals(replayExit, 0, replayJson.pretty)
      assertEquals(field(replayJson, "ok"), Json.Bool(true))
      assertEquals(field(replayJson, "replay"), replay)
    } finally {
      Files.deleteIfExists(trace)
      Files.deleteIfExists(input)
      Files.deleteIfExists(directory)
    }
  }
}
