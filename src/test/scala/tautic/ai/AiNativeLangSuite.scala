package tautic.ai

import java.io.{ByteArrayOutputStream, PrintStream}
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Paths}
import munit.FunSuite
import tautic.Main
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.*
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
      """module BadProp {
        |  import Prelude.*
        |  property alwaysNonPos(x: Z): (x <= 0z) === true = verify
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
      """module BadEnsures {
        |  import Prelude.*
        |  def badInc(x: Z): Z ensures (r => (r < x) === true) = x + 1z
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
      """module BadMachine {
        |  import Prelude.*
        |  machine Counter {
        |    state {
        |      value: Z = 0z
        |    }
        |    invariant {
        |      0z <= value
        |    }
        |    action dec(delta: Z) {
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
      """module GroundContractTest {
        |  import Prelude.*
        |
        |  @ground
        |  def clampedFee(amt: Z, pct: Z): Z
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
        |    amt: Z,
        |    pct: Z,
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
      """module BiDirCtors {
        |  import Prelude.*
        |  import List.*
        |  import Result.*
        |
        |  def checkPositive(n: Z): Result[String, Z] =
        |    if (0z < n) Ok(n) else Err("non-positive")
        |
        |  def optHead(xs: List[Z]): Option[Z] = xs match {
        |    case List.Nil => None
        |    case List.Cons(h, _) => Some(h)
        |  }
        |
        |  def emptyPair: Pair[List[Z], Option[String]] = Pair(Nil, None)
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
      """module VerifyBlockTest {
        |  import Prelude.*
        |  import List.*
        |  import Nat.*
        |
        |  def countPos(xs: List[Z]): Z = xs match {
        |    case List.Nil => 0z
        |    case List.Cons(h, t) => if (0z < h) 1z + countPos(t) else countPos(t)
        |  }
        |
        |  property countPosNonNeg(xs: List[Z]): (0z <= countPos(xs)) === true = verify {
        |    claim(hZero: (0z <= 0z) === true)
        |    induct(xs)
        |  }
        |
        |  property addZeroId(n: Nat): add(n, Zero) === n = verify {
        |    induct(n)
        |  }
        |}""".stripMargin

    checkOk("VerifyBlockTest.taut", src)
  }

  test("machine construct synthesizes LTL safety proofs and erases all proofs across all 5 extraction targets") {
    val src =
      """module MachineExtractTest {
        |  import Prelude.*
        |  import List.*
        |
        |  machine BoundedCounter {
        |    state {
        |      count: Z = 0z
        |      cap: Z = 10z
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
        "params" -> Json.obj("source" -> Json.Str("module RpcTest { import Prelude.* }"))
      )
    )
    assertEquals(loadRes.field("ok"), Some(Json.Bool(true)))

    // falsify with statement
    val falsifyRes = session.handleRequest(
      Json.obj(
        "id" -> Json.Num(2),
        "method" -> Json.Str("falsify"),
        "params" -> Json.obj("statement" -> Json.Str("forall (x: Z) -> (x <= 0z) === true"))
      )
    )
    assertEquals(falsifyRes.field("ok"), Some(Json.Bool(true)))
    assertEquals(falsifyRes.field("result").flatMap(_.field("refuted")), Some(Json.Bool(true)))

    // startProof + diagnose
    val startRes = session.handleRequest(
      Json.obj(
        "id" -> Json.Num(3),
        "method" -> Json.Str("startProof"),
        "params" -> Json.obj("name" -> Json.Str("zReflLe"), "statement" -> Json.Str("forall (x: Z) -> (x <= x) === true"))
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
        """module SynthSample {
          |  import Prelude.*
          |  property canProve(x: Z): (x <= x + 1z) === true = by { ?okHole }
          |  property cannotProve(x: Z): (x <= 0z) === true = by { ?badHole }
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
      """module MismatchDiff {
        |  import Prelude.*
        |  def bad(b: Bool): Z = b
        |}""".stripMargin
    Elaborator.checkSource("MismatchDiff.taut", mismatchSrc, ElabEnv(searchPaths = searchPaths)) match {
      case Right(_) => fail("Expected E042 type mismatch")
      case Left(diag) =>
        assertEquals(diag.code, "E042")
        val payload = diag.aiPayload.getOrElse(fail("Expected aiPayload on E042"))
        assert(payload.pretty.contains("expected") || payload.pretty.contains("diff"), s"Unexpected aiPayload: ${payload.pretty}")
    }
  }
}
