package tautic.practical

import java.nio.file.Paths
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, HaskellEmitter, JsEmitter, OCamlEmitter, Scala3Emitter, TsEmitter}
import tautic.runtime.{Runner, RuntimeHost}

class PracticalVerifSuite extends FunSuite {

  private val searchPaths = List(Paths.get("."), Paths.get("stdlib"))

  private def checkOk(code: String): ElabEnv = {
    Elaborator.checkSource("<test>", code, ElabEnv(searchPaths = searchPaths)) match {
      case Left(diag) => fail(s"Expected verification success, got:\n${diag.formatHuman(Some(code))}")
      case Right(env) =>
        assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String], "Must be 100% axiom-free")
        env
    }
  }

  private def checkErr(code: String, expectedCode: String): Unit = {
    Elaborator.checkSource("<test>", code, ElabEnv(searchPaths = searchPaths)) match {
      case Right(_) => fail(s"Expected error $expectedCode, but verification succeeded")
      case Left(diag) =>
        assertEquals(diag.code, expectedCode, s"Expected error $expectedCode, got ${diag.code}: ${diag.message}")
    }
  }

  test("s\"...\" string interpolation supports String, BigInt, Bool, Int32, expressions, and $$ escape") {
    checkOk(
      """module InterpTest {
        |  import Prelude.*
        |  import String.*
        |  import MachineInt.*
        |
        |  def summary(name: String, count: BigInt, ok: Bool, limit: Int32): String =
        |    { s"user=$name, count=${count + 1z}, ok=$ok, limit=$limit, price=$$99" }
        |
        |  property summarySpec:
        |    summary("Alice", 41z, true, i32(500z)) ===
        |      "user=Alice, count=42, ok=true, limit=500, price=$99" = by {
        |    refl
        |  }
        |
        |  property emptyInterpSpec: s"" === "" = by { refl }
        |}
        |""".stripMargin
    )
  }

  test("s\"...\" rejects unsupported interpolated expression types with E074") {
    checkErr(
      """module InterpBadType {
        |  import Prelude.*
        |  import List.*
        |  def bad(xs: List[BigInt]): String = { s"items=$xs" }
        |}
        |""".stripMargin,
      "E074"
    )
  }

  test("record.copy(...) supports partial updates, multi-field updates, and generic records") {
    checkOk(
      """module RecordCopyTest {
        |  import Prelude.*
        |
        |  case class Account(owner: String, balance: BigInt, active: Bool)
        |  case class Box[A](label: String, value: A)
        |
        |  def deposit(acc: Account, amt: BigInt): Account =
        |    { acc.copy(balance = acc.balance + amt) }
        |
        |  def deactivateAndZero(acc: Account): Account =
        |    { acc.copy(balance = 0z, active = false) }
        |
        |  def relabel[A](b: Box[A], newLabel: String): Box[A] =
        |    { b.copy(label = newLabel) }
        |
        |  property depositSpec(acc: Account, amt: BigInt, hBal: 0z <= acc.balance, hAmt: 0z <= amt):
        |    (0z <= deposit(acc, amt).balance) /\ (deposit(acc, amt).owner === acc.owner) = by {
        |    auto_cases
        |  }
        |
        |  property deactivateSpec:
        |    deactivateAndZero(Account("Bob", 100z, true)) === Account("Bob", 0z, false) = by {
        |    refl
        |  }
        |
        |  property relabelSpec:
        |    relabel[BigInt](Box[BigInt]("old", 7z), "new") === Box[BigInt]("new", 7z) = by {
        |    refl
        |  }
        |}
        |""".stripMargin
    )
  }

  test("record.copy(...) rejects unknown field names with E073") {
    checkErr(
      """module RecordCopyBadField {
        |  import Prelude.*
        |  case class Account(owner: String, balance: BigInt)
        |  def bad(acc: Account): Account = { acc.copy(nonexistent = 1z) }
        |}
        |""".stripMargin,
      "E073"
    )
  }

  test("auto_cases discharges nested enum, Bool, and record invariants in one tactic") {
    checkOk(
      """module AutoCasesTest {
        |  import Prelude.*
        |
        |  enum Tier: Type {
        |    case Free
        |    case Pro
        |    case Enterprise
        |  }
        |
        |  case class Quota(tier: Tier, used: BigInt, cap: BigInt)
        |
        |  def QuotaInv(q: Quota): Prop =
        |    { (0z <= q.used) /\ (q.used <= q.cap) }
        |
        |  def consume(q: Quota, n: BigInt): Quota = {
        |    q.tier match {
        |      case Tier.Enterprise =>
        |        if (0z < n) {
        |          if (q.used + n <= q.cap) { q.copy(used = q.used + n) } else { q }
        |        } else { q }
        |      case Tier.Pro =>
        |        if (0z < n) {
        |          if (q.used + n <= q.cap) { q.copy(used = q.used + n) } else { q }
        |        } else { q }
        |      case Tier.Free =>
        |        if (0z < n) {
        |          if (q.used + n <= q.cap) { q.copy(used = q.used + n) } else { q }
        |        } else { q }
        |    }
        |  }
        |
        |  property consumePreservesQuota(q: Quota, n: BigInt, h: QuotaInv(q)):
        |    QuotaInv(consume(q, n)) = by {
        |    auto_cases
        |  }
        |}
        |""".stripMargin
    )
  }

  test("VerifiedPayroll runs cleanly via Runner and extracts cleanly to all 5 targets") {
    val path = Paths.get("examples/VerifiedPayroll.taut")
    val env = Elaborator.checkFile(path, ElabEnv(searchPaths = searchPaths)).fold(
      diag => fail(diag.formatHuman()),
      identity
    )
    assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String])
    assertEquals(env.kernelEnv.allPartialDefs, Set.empty[String])

    // Run `main` via Runner with an in-memory RuntimeHost
    val lines = List.newBuilder[String]
    val host = RuntimeHost(
      args = Nil,
      readLine = () => "",
      print = s => lines += s,
      printLine = s => lines += s,
      readFile = _ => None,
      writeFile = (_, _) => false
    )
    val runRes = Runner.runFile(path, searchPaths, host = host, strict = true)
    assert(runRes.isRight, s"Runner failed: $runRes")
    assertEquals(lines.result().mkString("\n").trim, "[TauticCorp] treasury=3500, paid=6500, processed=2, skipped=2")

    // Extract to all 5 targets with 0-byte invariant erasure
    val module = Erasure
      .extract(env, Erasure.ExtractionOptions("VerifiedPayroll", requireAxiomFree = true, requireTotal = true))
      .fold(err => fail(err), identity)
    val scalaCode = Scala3Emitter.emit(module)
    val tsCode = TsEmitter.emit(module)
    val jsCode = JsEmitter.emit(module)
    val hsCode = HaskellEmitter.emit(module)
    val mlCode = OCamlEmitter.emit(module)

    assert(scalaCode.contains("def processEntry"))
    assert(tsCode.contains("export function processEntry"))
    assert(jsCode.contains("export function processEntry"))
    assert(hsCode.contains("processEntry ::"))
    assert(mlCode.contains("let processEntry"))
    for (code <- List(scalaCode, tsCode, jsCode, hsCode, mlCode)) {
      assert(!code.contains("payrollBatchSafe"), "Prop proof payrollBatchSafe must be erased to 0 bytes")
    }
  }
}
