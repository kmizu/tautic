package tautic.verify

import java.nio.file.Paths
import munit.FunSuite
import tautic.ai.ProofSession
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.Term
import tautic.util.Json

class GraphCheckerSuite extends FunSuite {
  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val source =
    """import Prelude.*
      |import List.*
      |machine Counter {
      |  state { n: BigInt = 0z }
      |  invariant { 0z <= n }
      |  action inc { state.copy(n = n + 1z) }
      |  action reset { state.copy(n = 0z) }
      |}
      |def monotone(a: Counter, b: Counter): Bool = { a.n <= b.n }
      |def undecided(a: Counter): Prop = { forall (n: BigInt) => a.n === n }
      |""".stripMargin

  private def load(src: String) = Elaborator.checkSource("Check.taut", src, ElabEnv(searchPaths = paths))
  private lazy val env = load(source).fold(d => fail(d.formatHuman()), identity)

  test("step checks back edges and reports the previous state, destination and shortest path") {
    val report = GraphChecker.checkMachine(env, None, GraphCheckMode.Step(Term.Const("monotone")))
      .fold(e => fail(e), identity)
    assertEquals(report.status, "fail")
    assertEquals(report.violationTrace, Some(List("inc", "reset")))
    assertEquals(report.violationFrom, Some("Counter.Mk(1z)"))
    assertEquals(report.violationState, Some("Counter.Mk(0z)"))
    assertEquals(report.maxDepthReached, 2)
  }

  test("step includes self-loops and accepts typed inline predicates") {
    val diag = load(source + "#model_check step(Counter, (a: Counter) => (b: Counter) => a.n < b.n)")
      .left.toOption.getOrElse(fail("expected a counterexample"))
    assertEquals(diag.code, "E092")
    assertEquals(diag.aiPayload.flatMap(_.field("violationTrace")), Some(Json.Arr(List(Json.Str("reset")))))
  }

  test("ill-typed predicates, unsupported propositions and invalid bounds cannot pass") {
    for (query <- List("step(Counter, (c: Counter) => true)", "always(Counter, (n: BigInt) => true)",
        "always(Counter, (c: Counter) => c.n)", "always(Counter, undecided)")) {
      val diag = load(source + "#model_check " + query).left.toOption.getOrElse(fail(query))
      assertEquals(diag.code, if (query.contains("undecided")) "E093" else "E092")
    }
    assert(GraphChecker.checkMachine(env, None, maxDepth = -1).isLeft)
    assert(GraphChecker.checkMachine(env, None, maxStates = 0).isLeft)
    val unknown = GraphChecker.checkMachine(env, None, GraphCheckMode.Always(Term.Const("undecided")))
      .fold(e => fail(e), identity)
    assertEquals(unknown.status, "inconclusive")
    assert(!unknown.passed)
    assertEquals(unknown.violationTrace, None)
  }

  test("a saturated state budget is only inconclusive if new states were omitted") {
    val cut = GraphChecker.checkMachine(env, None, maxStates = 1).fold(e => fail(e), identity)
    assertEquals(cut.status, "inconclusive")
    assertEquals(cut.absorbingStates, 0)
    assert(!cut.passed)
    val exact = GraphChecker.checkMachine(env, None, maxDepth = 1, maxStates = 2).fold(e => fail(e), identity)
    assert(exact.passed)
    assertEquals(exact.transitionsExplored, 2)
  }

  test("integer samples include predicate literals and sampling is visible") {
    val modified = source.replace("action inc { state.copy(n = n + 1z) }",
      "action inc(n: BigInt) { if (0z <= n) state.copy(n = n) else state }")
    val checked = load(modified +
      """def target(q: Counter): Bool = { q.n == 379z }
        |#model_check reach(Counter, target)
        |#model_check reach(Counter, (q: Counter) => q.n == 379z)
        |""".stripMargin)
      .fold(d => fail(d.formatHuman()), identity)
    val report = GraphChecker.checkMachine(checked, None, maxDepth = 1).fold(e => fail(e), identity)
    assertEquals(report.sampledActions, List("inc"))
  }

  test("missing argument domains are reported, not silently skipped") {
    val modified = source.replace("action inc", "action inc(xs: List[BigInt])")
    val checked = load(modified).fold(d => fail(d.formatHuman()), identity)
    val report = GraphChecker.checkMachine(checked, None).fold(e => fail(e), identity)
    assertEquals(report.status, "inconclusive")
    assert(report.summary.contains("inc"))
  }

  test("RPC exposes step witnesses and validates mode and bounds") {
    val session = new ProofSession(paths)
    def request(method: String, params: Json) = session.handleRequest(
      Json.obj("method" -> Json.Str(method), "params" -> params))
    val loaded = request("loadSource", Json.obj("source" -> Json.Str(source)))
    assertEquals(loaded.field("ok"), Some(Json.Bool(true)))
    val result = request("modelCheck", Json.obj("mode" -> Json.Str("step"), "predicate" -> Json.Str("monotone")))
    assertEquals(result.field("result").flatMap(_.field("violationFrom")), Some(Json.Str("Counter.Mk(1z)")))
    for (bad <- List(Json.obj("maxStates" -> Json.Num(1.5)), Json.obj("mode" -> Json.Str("step"))))
      assertEquals(request("modelCheck", bad).field("ok"), Some(Json.Bool(false)))
  }

  private val finite =
    """import Prelude.*
      |import List.*
      |enum Switch: Type { case Off case On }
      |machine Progress {
      |  state { n: BigInt = 0z }
      |  invariant { 0z <= n }
      |  action advance { if (n < 8z) state.copy(n = n + 1z) else state }
      |  action reset { state.copy(n = 0z) }
      |  action observe(x: Switch, b: Bool) { state }
      |}
      |def early(s: Progress): Bool = { s.n <= 5z }
      |def impossible(s: Progress): Bool = { 8z < s.n }
      |def finished(s: Progress): Bool = { s.n == 8z }
      |""".stripMargin
  private lazy val finiteEnv = load(finite).fold(d => fail(d.formatHuman()), identity)

  test("exhaustive search closes a cycle, enumerates Bool x enum and honors the exact state budget") {
    val checked = load(finite +
      """#model_check exhaustive(Progress)
        |#model_check exhaustive(step(Progress, (a: Progress) => (b: Progress) => b.n <= a.n + 1z))
        |""".stripMargin).fold(d => fail(d.formatHuman()), identity)
    val report = GraphChecker.checkMachine(checked, None, maxStates = 9, exhaustive = true).fold(e => fail(e), identity)
    assert(report.passed)
    assertEquals(report.statesExplored, 9)
    assertEquals(report.transitionsExplored, 54)
    assertEquals(report.coverage, "exhaustive")
    assertEquals(report.depthLimit, None)
    val cut = GraphChecker.checkMachine(checked, None, maxStates = 8, exhaustive = true).fold(e => fail(e), identity)
    assertEquals(cut.status, "inconclusive")
    assertEquals(cut.coverage, "partial")
  }

  test("a bounded pass can hide a depth-six counterexample") {
    val query = GraphCheckMode.Always(Term.Const("early"))
    val shallow = GraphChecker.checkMachine(finiteEnv, None, query).fold(e => fail(e), identity)
    assertEquals(shallow.coverage, "bounded")
    assert(shallow.passed)
    val full = GraphChecker.checkMachine(finiteEnv, None, query, exhaustive = true).fold(e => fail(e), identity)
    assertEquals(full.status, "fail")
    assertEquals(full.violationTrace, Some(List.fill(6)("advance")))
    assertEquals(full.coverage, "partial")
  }

  test("reach distinguishes a witness from a closed graph without a target") {
    def reach(name: String) = GraphChecker.checkMachine(finiteEnv, None,
      GraphCheckMode.Reach(Term.Const(name)), exhaustive = true).fold(e => fail(e), identity)
    assertEquals(reach("finished").witnessTrace, Some(List.fill(8)("advance")))
    val impossible = reach("impossible")
    assertEquals(impossible.coverage, "exhaustive")
    assertEquals(impossible.status, "fail")
    assertEquals(impossible.witnessTrace, None)
  }

  test("exhaustive never accepts sampled integers, truncated products or undecidable propositions") {
    for (params <- List("n: BigInt", "a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, g: Bool")) {
      val src = finite.replace("x: Switch, b: Bool", params)
      val d = load(src + "#model_check exhaustive(Progress)").left.toOption.getOrElse(fail(params))
      assertEquals(d.code, "E092")
      assertEquals(d.aiPayload.flatMap(_.field("status")), Some(Json.Str("inconclusive")))
    }
    val result = GraphChecker.checkMachine(env, None, GraphCheckMode.Always(Term.Const("undecided")),
      maxStates = 10, exhaustive = true).fold(e => fail(e), identity)
    assertEquals(result.status, "inconclusive")
  }

  test("RPC and CLI expose the same exhaustive coverage") {
    val session = new ProofSession(paths)
    def request(method: String, params: Json) = session.handleRequest(
      Json.obj("method" -> Json.Str(method), "params" -> params))
    assertEquals(request("loadSource", Json.obj("source" -> Json.Str(finite))).field("ok"), Some(Json.Bool(true)))
    val rpc = request("modelCheck", Json.obj("exhaustive" -> Json.Bool(true))).field("result")
    assertEquals(rpc.flatMap(_.field("coverage")), Some(Json.Str("exhaustive")))
    assertEquals(rpc.flatMap(_.field("depthLimit")), Some(Json.Null))
    for (bad <- List(Json.obj("exhaustive" -> Json.Str("yes")),
        Json.obj("exhaustive" -> Json.Bool(true), "maxDepth" -> Json.Num(5)))) {
      assertEquals(request("modelCheck", bad).field("ok"), Some(Json.Bool(false)))
    }
    val path = java.nio.file.Files.createTempFile("full-search", ".taut")
    try {
      java.nio.file.Files.writeString(path, finite)
      val out = new java.io.ByteArrayOutputStream()
      Console.withOut(new java.io.PrintStream(out)) {
        tautic.Main.main(Array("model-check", path.toString, "--exhaustive", "--json"))
      }
      val cli = Json.parse(out.toString("UTF-8")).fold(e => fail(e), identity)
      assertEquals(cli.field("report"), rpc)
    } finally java.nio.file.Files.deleteIfExists(path)
  }
}
