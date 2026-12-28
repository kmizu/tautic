package tautic.ai

import java.io.{ByteArrayOutputStream, PrintStream}
import java.net.URI
import java.net.http.{HttpClient, HttpRequest, HttpResponse}
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Paths}
import munit.FunSuite
import tautic.Main
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.*
import tautic.runtime.MachineServer
import tautic.util.Json

class AiNativeLangSuite extends FunSuite {

  private val searchPaths = List(Paths.get("."), Paths.get("stdlib"))

  private def checkOk(name: String, src: String): ElabEnv =
    Elaborator.checkSource(name, src, ElabEnv(searchPaths = searchPaths)) match {
      case Left(diag) =>
        fail(s"Expected '$name' to verify cleanly, but got:\n${diag.formatHuman(Some(src))}")
      case Right(env) =>
        assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String], s"'$name' must be 100% axiom-free")
        env
    }

  test("E090 CounterexampleFinder refutes false properties, buggy ensures contracts, and broken machines") {
    // 1. False property with `= verify`
    val falsePropSrc =
      """object BadProp {
        |  import Prelude.*
        |  property alwaysNonPos(x: BigInt): (x <= 0z) === true = verify
        |}""".stripMargin
    Elaborator.checkSource("BadProp.taut", falsePropSrc, ElabEnv(searchPaths = searchPaths)) match {
      case Right(_) => fail("Expected BadProp to be falsified")
      case Left(diag) =>
        assertEquals(diag.code, "E090")
        val payload = diag.aiPayload.getOrElse(fail("Expected aiPayload on E090"))
        assertEquals(payload.field("status"), Some(Json.Str("REFUTED")))
        val bindings = payload.field("bindings").flatMap(_.asArr).getOrElse(Nil)
        assert(bindings.nonEmpty, s"Expected counterexample bindings, got: ${payload.pretty}")
    }

    // 2. Buggy `ensures` contract
    val badEnsuresSrc =
      """object BadEnsures {
        |  import Prelude.*
        |  def badInc(x: BigInt): BigInt ensures (r => (r < x) === true) = { x + 1z }
        |}""".stripMargin
    Elaborator.checkSource("BadEnsures.taut", badEnsuresSrc, ElabEnv(searchPaths = searchPaths)) match {
      case Right(_) => fail("Expected BadEnsures to be falsified")
      case Left(diag) =>
        assertEquals(diag.code, "E090")
        val payload = diag.aiPayload.getOrElse(fail("Expected aiPayload on buggy ensures"))
        assertEquals(payload.field("status"), Some(Json.Str("REFUTED")))
    }

    // 3. Buggy `machine` action violating invariant
    val badMachineSrc =
      """object BadMachine {
        |  import Prelude.*
        |  machine Counter {
        |    state {
        |      value: BigInt = 0z
        |    }
        |    invariant {
        |      0z <= value
        |    }
        |    action dec(delta: BigInt) {
        |      state.copy(value = value - delta)
        |    }
        |  }
        |}""".stripMargin
    Elaborator.checkSource("BadMachine.taut", badMachineSrc, ElabEnv(searchPaths = searchPaths)) match {
      case Right(_) => fail("Expected BadMachine to fail invariant check")
      case Left(diag) =>
        assertEquals(diag.code, "E090")
        val payload = diag.aiPayload.getOrElse(fail("Expected aiPayload on broken machine action"))
        assertEquals(payload.field("status"), Some(Json.Str("REFUTED")))
    }
  }

  test("@ground + automatic ensures contract propagation works symbolically and reduces concretely") {
    val src =
      """object GroundContractTest {
        |  import Prelude.*
        |
        |  @ground
        |  def clampedFee(amt: BigInt, pct: BigInt): BigInt
        |    requires (0z <= amt)
        |    requires (0z <= pct)
        |    requires (pct <= 10z)
        |    ensures  (fee => (0z <= fee) /\ (fee <= amt)) = {
        |    val raw = (amt * pct) / 100z
        |    if (amt <= raw) amt else if (raw < 0z) 0z else raw
        |  }
        |
        |  // Proves symbolically using automatically injected `clampedFee_ensures` without unfolding `clampedFee`:
        |  property callerRemainsNonNeg(
        |    amt: BigInt,
        |    pct: BigInt,
        |    hAmt: 0z <= amt,
        |    hP0: 0z <= pct,
        |    hP10: pct <= 10z
        |  ): (0z <= amt - clampedFee(amt, pct, hAmt, hP0, hP10)) === true = verify
        |
        |  // Concrete evaluation reduces `@ground` functions directly via `refl`:
        |  property concreteFeeCheck: clampedFee(200z, 5z, by { refl }, by { refl }, by { refl }) === 10z = by {
        |    refl
        |  }
        |}""".stripMargin

    val env = checkOk("GroundContractTest.taut", src)
    assert(env.kernelEnv.defs("clampedFee").groundOnly, "@ground definition must be marked groundOnly")
    assert(env.contractPostconditions.getOrElse("clampedFee", Nil).contains("clampedFee_ensures"))
  }

  test("bidirectional constructor type inference elides [TypeArgs] on Ok, Err, Some, None, Nil, Pair") {
    val src =
      """object BiDirCtors {
        |  import Prelude.*
        |  import List.*
        |  import Result.*
        |
        |  def checkPositive(n: BigInt): Result[String, BigInt] =
        |    { if (0z < n) Ok(n) else Err("non-positive") }
        |
        |  def optHead(xs: List[BigInt]): Option[BigInt] = { xs match {
        |    case List.Nil => None
        |    case List.Cons(h, _) => Some(h)
        |  } }
        |
        |  def emptyPair: Pair[List[BigInt], Option[String]] = { Pair(Nil, None) }
        |
        |  property p1: checkPositive(7z) === Ok(7z) = by { refl }
        |  property p2: checkPositive(0z) === Err("non-positive") = by { refl }
        |  property p3: optHead(Nil) === None = by { refl }
        |  property p4: optHead([42z]) === Some(42z) = by { refl }
        |}""".stripMargin

    checkOk("BiDirCtors.taut", src)
  }

  test("unified verify { claim(...); induct(xs) } discharges recursive list properties 100% axiom-free") {
    val src =
      """object VerifyBlockTest {
        |  import Prelude.*
        |  import List.*
        |  import BigUInt.*
        |
        |  def countPos(xs: List[BigInt]): BigInt = { xs match {
        |    case List.Nil => 0z
        |    case List.Cons(h, t) => if (0z < h) 1z + countPos(t) else countPos(t)
        |  } }
        |
        |  property countPosNonNeg(xs: List[BigInt]): (0z <= countPos(xs)) === true = verify {
        |    claim(hZero: (0z <= 0z) === true)
        |    induct(xs)
        |  }
        |
        |  property addZeroId(n: BigUInt): add(n, Zero) === n = verify {
        |    induct(n)
        |  }
        |}""".stripMargin

    checkOk("VerifyBlockTest.taut", src)
  }

  test("machine construct synthesizes LTL safety proofs and erases all proofs across all 5 extraction targets") {
    val src =
      """object MachineExtractTest {
        |  import Prelude.*
        |  import List.*
        |
        |  machine BoundedCounter {
        |    state {
        |      count: BigInt = 0z
        |      cap: BigInt = 10z
        |    }
        |    invariant {
        |      0z <= count
        |      count <= cap
        |    }
        |    action inc {
        |      if (count + 1z <= cap) {
        |        state.copy(count = count + 1z)
        |      } else {
        |        state
        |      }
        |    }
        |    action reset {
        |      state.copy(count = 0z)
        |    }
        |  }
        |}""".stripMargin

    val env = checkOk("MachineExtractTest.taut", src)
    val expectedSyms = List(
      "BoundedCounter_init",
      "BoundedCounter_Inv",
      "BoundedCounter_init_valid",
      "BoundedCounter_inc",
      "BoundedCounter_inc_preserves",
      "BoundedCounter_reset",
      "BoundedCounter_reset_preserves",
      "BoundedCounter_step",
      "BoundedCounter_step_preserves",
      "BoundedCounter_run",
      "BoundedCounter_run_preserves",
      "BoundedCounter_always_valid"
    )
    for (sym <- expectedSyms) {
      assert(env.kernelEnv.defs.contains(sym), s"Missing synthesized machine symbol '$sym'")
      assertEquals(env.kernelEnv.defs(sym).axiomsUsed, Set.empty[String])
    }

    val extracted = Erasure
      .extract(env, Erasure.ExtractionOptions(moduleName = "CounterMod", requireAxiomFree = true))
      .fold(err => fail(s"Extraction failed: $err"), identity)

    val targets = List(
      "Scala3" -> Scala3Emitter.emit(extracted),
      "TypeScript" -> TsEmitter.emit(extracted),
      "JavaScript" -> JsEmitter.emit(extracted),
      "Haskell" -> HaskellEmitter.emit(extracted),
      "OCaml" -> OCamlEmitter.emit(extracted)
    )
    for ((targetName, code) <- targets) {
      val lower = code.toLowerCase
      assert(!lower.contains("boundedcounter_inv"), s"$targetName output must erase BoundedCounter_Inv")
      assert(!lower.contains("boundedcounter_always_valid"), s"$targetName output must erase BoundedCounter_always_valid")
      assert(!lower.contains("_preserves"), s"$targetName output must erase _preserves properties")
      assert(lower.contains("boundedcounter_init"), s"$targetName output must emit BoundedCounter_init")
      assert(lower.contains("boundedcounter_step"), s"$targetName output must emit BoundedCounter_step")
      assert(lower.contains("boundedcounter_run"), s"$targetName output must emit BoundedCounter_run")
    }
  }

  test("ProofSession RPC supports falsify, autoVerify, and diagnose") {
    val session = new ProofSession()
    val loadRes = session.handleRequest(
      Json.obj(
        "id" -> Json.Num(1),
        "method" -> Json.Str("loadSource"),
        "params" -> Json.obj("source" -> Json.Str("object RpcTest { import Prelude.* }"))
      )
    )
    assertEquals(loadRes.field("ok"), Some(Json.Bool(true)))

    // falsify with statement
    val falsifyRes = session.handleRequest(
      Json.obj(
        "id" -> Json.Num(2),
        "method" -> Json.Str("falsify"),
        "params" -> Json.obj("statement" -> Json.Str("forall (x: BigInt) -> (x <= 0z) === true"))
      )
    )
    assertEquals(falsifyRes.field("ok"), Some(Json.Bool(true)))
    assertEquals(falsifyRes.field("result").flatMap(_.field("refuted")), Some(Json.Bool(true)))

    // startProof + diagnose
    val startRes = session.handleRequest(
      Json.obj(
        "id" -> Json.Num(3),
        "method" -> Json.Str("startProof"),
        "params" -> Json.obj("name" -> Json.Str("bigIntReflLe"), "statement" -> Json.Str("forall (x: BigInt) -> (x <= x) === true"))
      )
    )
    val stateId = startRes.field("result").flatMap(_.field("stateId")).flatMap(_.asInt).get
    val diagRes = session.handleRequest(
      Json.obj(
        "id" -> Json.Num(4),
        "method" -> Json.Str("diagnose"),
        "params" -> Json.obj("stateId" -> Json.Num(stateId))
      )
    )
    assertEquals(diagRes.field("ok"), Some(Json.Bool(true)))
    assertEquals(diagRes.field("result").flatMap(_.field("status")), Some(Json.Str("UNPROVED")))

    // autoVerify
    val autoRes = session.handleRequest(
      Json.obj(
        "id" -> Json.Num(5),
        "method" -> Json.Str("autoVerify"),
        "params" -> Json.obj("stateId" -> Json.Num(stateId))
      )
    )
    assertEquals(autoRes.field("ok"), Some(Json.Bool(true)))
    assertEquals(autoRes.field("result").flatMap(_.field("isSolved")), Some(Json.Bool(true)))
    assertEquals(autoRes.field("result").flatMap(_.field("axiomsUsed")), Some(Json.Arr(Nil)))
  }

  test("tautic synth CLI synthesizes provable holes and refutes impossible holes in JSON mode") {
    val tmpDir = Files.createTempDirectory("tautic-synth-test")
    val tmpFile = tmpDir.resolve("SynthSample.taut")
    try {
      Files.writeString(
        tmpFile,
        """object SynthSample {
          |  import Prelude.*
          |  property canProve(x: BigInt): (x <= x + 1z) === true = by { ?okHole }
          |  property cannotProve(x: BigInt): (x <= 0z) === true = by { ?badHole }
          |}""".stripMargin,
        StandardCharsets.UTF_8
      )
      val baos = new ByteArrayOutputStream()
      Console.withOut(new PrintStream(baos, true, StandardCharsets.UTF_8)) {
        Main.main(Array("synth", tmpFile.toString, "--json"))
      }
      val jsonOut = Json.parse(baos.toString(StandardCharsets.UTF_8)).fold(err => fail(err), identity)
      assertEquals(jsonOut.field("ok"), Some(Json.Bool(true)))
      val results = jsonOut.field("results").flatMap(_.asArr).getOrElse(Nil)
      assertEquals(results.length, 2)
      val byName = results.flatMap(r => r.field("name").flatMap(_.asString).map(_ -> r)).toMap
      assertEquals(byName("okHole").field("status"), Some(Json.Str("VERIFIED")))
      assertEquals(byName("okHole").field("synthesizedTactic"), Some(Json.Str("verify")))
      assertEquals(byName("badHole").field("status"), Some(Json.Str("REFUTED")))
    } finally {
      Files.deleteIfExists(tmpFile)
      Files.deleteIfExists(tmpDir)
    }
  }

  test("AiDiagnostics populates compact structured diff payload on E042 type mismatch") {
    val mismatchSrc =
      """object MismatchDiff {
        |  import Prelude.*
        |  def bad(b: Bool): BigInt = { b }
        |}""".stripMargin
    Elaborator.checkSource("MismatchDiff.taut", mismatchSrc, ElabEnv(searchPaths = searchPaths)) match {
      case Right(_) => fail("Expected E042 type mismatch")
      case Left(diag) =>
        assertEquals(diag.code, "E042")
        val payload = diag.aiPayload.getOrElse(fail("Expected aiPayload on E042"))
        assert(payload.pretty.contains("expected") || payload.pretty.contains("diff"), s"Unexpected aiPayload: ${payload.pretty}")
    }
  }

  test("E061 fuzzy symbol grounding suggests didYouMean candidates and SpecRetriever ranks relevant specs") {
    val typoSrc =
      """object TypoTest {
        |  import Prelude.*
        |  import String.*
        |  def badLen(s: String): BigInt = { strLength(s) }
        |}""".stripMargin
    Elaborator.checkSource("TypoTest.taut", typoSrc, ElabEnv(searchPaths = searchPaths)) match {
      case Right(_) => fail("Expected E061 undefined identifier")
      case Left(diag) =>
        assertEquals(diag.code, "E061")
        assert(diag.hint.exists(_.contains("strLen")), s"Expected didYouMean 'strLen' in hint: ${diag.hint}")
        val payload = diag.aiPayload.getOrElse(fail("Expected aiPayload on E061"))
        assertEquals(payload.field("status"), Some(Json.Str("UNDEFINED_SYMBOL")))
        assert(payload.pretty.contains("strLen"), s"Expected 'strLen' in aiPayload: ${payload.pretty}")
    }

    val listEnv = Elaborator
      .checkFile(Paths.get("stdlib", "List.taut"), ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)
    val specs = SpecRetriever.searchByQuery(listEnv, "append length", limit = 6)
    assert(specs.exists(_.name == "lengthAppend"), s"Expected lengthAppend in retrieved specs: ${specs.map(_.name)}")
  }

  test("tautic synth --write patches holes in-place and re-verifies 100% axiom-free") {
    val tmpDir = Files.createTempDirectory("tautic-synth-write")
    val tmpFile = tmpDir.resolve("AutoPatch.taut")
    try {
      Files.writeString(
        tmpFile,
        """object AutoPatch {
          |  import Prelude.*
          |  import List.*
          |
          |  def countPos(xs: List[BigInt]): BigInt = { xs match {
          |    case List.Nil => 0z
          |    case List.Cons(h, t) => if (0z < h) 1z + countPos(t) else countPos(t)
          |  } }
          |
          |  property p1(x: BigInt): (x <= x + 2z) === true = by { ?h1 }
          |  property p2(xs: List[BigInt]): (0z <= countPos(xs)) === true = by { ?h2 }
          |}""".stripMargin,
        StandardCharsets.UTF_8
      )
      val baos = new ByteArrayOutputStream()
      Console.withOut(new PrintStream(baos, true, StandardCharsets.UTF_8)) {
        Main.main(Array("synth", tmpFile.toString, "--write", "--strict", "--json"))
      }
      val jsonOut = Json.parse(baos.toString(StandardCharsets.UTF_8)).fold(err => fail(err), identity)
      assertEquals(jsonOut.field("ok"), Some(Json.Bool(true)))
      assertEquals(jsonOut.field("wroteFile"), Some(Json.Bool(true)))
      assertEquals(jsonOut.field("verifiedAfterPatch"), Some(Json.Bool(true)))
      assertEquals(jsonOut.field("patchedCount"), Some(Json.Num(2)))

      val patchedContent = Files.readString(tmpFile, StandardCharsets.UTF_8)
      assert(!patchedContent.contains("?h1") && !patchedContent.contains("?h2"), s"Holes should be patched:\n$patchedContent")
      checkOk("AutoPatch.taut", patchedContent)
    } finally {
      Files.deleteIfExists(tmpFile)
      Files.deleteIfExists(tmpDir)
    }
  }

  test("#refute directive succeeds on refutable specs and fails with E091 on valid tautologies") {
    val okRefuteSrc =
      """object OkRefute {
        |  import Prelude.*
        |  #refute forall (x: BigInt) -> (x <= 0z) === true
        |}""".stripMargin
    val env = checkOk("OkRefute.taut", okRefuteSrc)
    assert(env.directives.exists(d => d.directive == "refute" && d.output.contains("REFUTED")))

    val badRefuteSrc =
      """object BadRefute {
        |  import Prelude.*
        |  #refute forall (x: BigInt) -> (x <= x) === true
        |}""".stripMargin
    Elaborator.checkSource("BadRefute.taut", badRefuteSrc, ElabEnv(searchPaths = searchPaths)) match {
      case Right(_)   => fail("Expected #refute on tautology to fail with E091")
      case Left(diag) => assertEquals(diag.code, "E091")
    }
  }

  test("MachineServer serves verified machine Vault over live HTTP with state transitions") {
    val env = Elaborator
      .checkFile(Paths.get("examples", "AiNativeShowcase.taut"), ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)
    val server = MachineServer.start(env, Some("Vault"), port = 0).fold(err => fail(err), identity)
    try {
      val client = HttpClient.newHttpClient()
      def get(path: String): HttpResponse[String] =
        client.send(HttpRequest.newBuilder(URI.create(s"${server.url}$path")).GET().build(), HttpResponse.BodyHandlers.ofString())
      def postJson(path: String, body: String): HttpResponse[String] =
        client.send(
          HttpRequest
            .newBuilder(URI.create(s"${server.url}$path"))
            .header("Content-Type", "application/json")
            .POST(HttpRequest.BodyPublishers.ofString(body))
            .build(),
          HttpResponse.BodyHandlers.ofString()
        )

      val dash = get("/")
      assertEquals(dash.statusCode(), 200)
      assert(dash.body().contains("Verified Machine: Vault"))

      val specRes = Json.parse(get("/spec").body()).fold(e => fail(e), identity)
      assertEquals(specRes.field("machine"), Some(Json.Str("Vault")))
      assertEquals(specRes.field("isAxiomFree"), Some(Json.Bool(true)))

      val st0 = Json.parse(get("/state").body()).fold(e => fail(e), identity)
      assertEquals(st0.field("state").flatMap(_.field("balance")), Some(Json.Num(1000)))

      val dep = Json.parse(postJson("/action/deposit", """{"amount": 500}""").body()).fold(e => fail(e), identity)
      assertEquals(dep.field("ok"), Some(Json.Bool(true)))
      assertEquals(dep.field("state").flatMap(_.field("balance")), Some(Json.Num(1500)))

      val res = Json.parse(postJson("/action/reserve", """{"amount": 200}""").body()).fold(e => fail(e), identity)
      assertEquals(res.field("ok"), Some(Json.Bool(true)))
      assertEquals(res.field("state").flatMap(_.field("balance")), Some(Json.Num(1300)))
      assertEquals(res.field("state").flatMap(_.field("reserved")), Some(Json.Num(200)))
    } finally {
      server.stop()
    }
  }

  test("ProofSession RPC supports eval, findSpecs, and synthHoles") {
    val session = new ProofSession()
    val loadRes = session.handleRequest(
      Json.obj(
        "id" -> Json.Num(1),
        "method" -> Json.Str("loadFile"),
        "params" -> Json.obj("path" -> Json.Str("stdlib/List.taut"))
      )
    )
    assertEquals(loadRes.field("ok"), Some(Json.Bool(true)))

    val evalRes = session.handleRequest(
      Json.obj(
        "id" -> Json.Num(2),
        "method" -> Json.Str("eval"),
        "params" -> Json.obj("expr" -> Json.Str("20z + 22z"))
      )
    )
    assertEquals(evalRes.field("ok"), Some(Json.Bool(true)))
    assertEquals(evalRes.field("result").flatMap(_.field("value")), Some(Json.Str("42z")))

    val findRes = session.handleRequest(
      Json.obj(
        "id" -> Json.Num(3),
        "method" -> Json.Str("findSpecs"),
        "params" -> Json.obj("query" -> Json.Str("reverse"))
      )
    )
    assertEquals(findRes.field("ok"), Some(Json.Bool(true)))
    val foundSpecs = findRes.field("result").flatMap(_.field("specs")).flatMap(_.asArr).getOrElse(Nil)
    assert(foundSpecs.exists(_.field("name") == Some(Json.Str("reverseReverse"))))

    val synthRes = session.handleRequest(
      Json.obj(
        "id" -> Json.Num(4),
        "method" -> Json.Str("synthHoles"),
        "params" -> Json.obj(
          "source" -> Json.Str("object RpcSynth { import Prelude.*; property ok(x: BigInt): (x <= x + 1z) === true = by { ?h } }"),
          "strict" -> Json.Bool(true)
        )
      )
    )
    assertEquals(synthRes.field("ok"), Some(Json.Bool(true)))
    assertEquals(synthRes.field("result").flatMap(_.field("verifiedAfterPatch")), Some(Json.Bool(true)))
    assert(synthRes.field("result").flatMap(_.field("patchedSource")).flatMap(_.asString).exists(_.contains("= verify")))
  }

  test("anonymous property (`property:`, `property(x: BigInt):`, `property[A](...):`) verifies without polluting namespace") {
    val okSrc =
      """object AnonProps {
        |  import Prelude.*
        |  import List.*
        |  import Csv.*
        |
        |  property: csvParseRow("alice,100,pro") === ["alice", "100", "pro"] = by { refl }
        |  property: 2z + 2z === 4z = by { refl }
        |  property(x: BigInt): (x <= x + 1z) === true = verify
        |  property[A](xs: List[A]): xs ++ List.Nil[A] === xs = verify { induct(xs) }
        |}""".stripMargin
    val env = checkOk("AnonProps.taut", okSrc)
    assert(!env.kernelEnv.declOrder.exists(_.startsWith("_anon_prop_")))
    assert(!env.kernelEnv.defs.keys.exists(_.startsWith("_anon_prop_")), "Anonymous properties must not pollute kernelEnv.defs")

    // False anonymous property is still refuted with E090!
    val badSrc =
      """object BadAnon {
        |  import Prelude.*
        |  property(x: BigInt): (x <= 0z) === true = verify
        |}""".stripMargin
    Elaborator.checkSource("BadAnon.taut", badSrc, ElabEnv(searchPaths = searchPaths)) match {
      case Right(_)   => fail("Expected false anonymous property to be refuted")
      case Left(diag) => assertEquals(diag.code, "E090")
    }

    // `sorry` inside an anonymous property is still tracked in `allAxiomsUsed`!
    val sorrySrc =
      """object SorryAnon {
        |  import Prelude.*
        |  property: False = by { sorry }
        |}""".stripMargin
    Elaborator.checkSource("SorryAnon.taut", sorrySrc, ElabEnv(searchPaths = searchPaths)) match {
      case Left(diag) => fail(s"Expected sorry anonymous property to elaborate with axiom tracking: ${diag.message}")
      case Right(sEnv) =>
        assert(sEnv.kernelEnv.allAxiomsUsed.nonEmpty, "sorry in anonymous property must still be tracked as an axiom")
    }
  }
}
