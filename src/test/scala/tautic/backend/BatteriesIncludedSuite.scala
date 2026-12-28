package tautic.backend

import java.io.{ByteArrayOutputStream, PrintStream}
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Paths}
import munit.FunSuite
import tautic.Main
import tautic.ai.ProofSession
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erased, Erasure}
import tautic.util.Json
import tautic.verify.{ModelCheckMode, ModelChecker}

class BatteriesIncludedSuite extends FunSuite {

  private val searchPaths = List(Paths.get("."), Paths.get("stdlib"))

  test("batteries-included stdlib modules (MachineInt SInt16/32/64, Math, Set, Csv, Cli) verify 100% axiom-free") {
    val files = List("MachineInt.taut", "Math.taut", "Set.taut", "Csv.taut", "Cli.taut")
    for (f <- files) {
      val path = Paths.get("stdlib", f)
      val src = Files.readString(path, StandardCharsets.UTF_8)
      Elaborator.checkFile(path, ElabEnv(searchPaths = searchPaths)) match {
        case Left(diag) => fail(s"Stdlib '$f' failed:\n${diag.formatHuman(Some(src))}")
        case Right(env) =>
          assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String], s"'$f' must be 100% axiom-free")
          assertEquals(env.kernelEnv.allPartialDefs, Set.empty[String], s"'$f' must be 100% total")
      }
    }

    val miEnv = Elaborator
      .checkFile(Paths.get("stdlib", "MachineInt.taut"), ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)
    for (sym <- List("SInt8", "SInt16", "SInt32", "SInt64", "s16", "s16Add", "s16CheckedAdd", "s16SaturatingAdd", "s16WrappingAdd", "s16ToS32", "s32ToS64", "s32TryToS16")) {
      assert(miEnv.kernelEnv.defs.contains(sym), s"Missing MachineInt symbol '$sym'")
    }
  }

  test("BatteriesIncludedApp compiles to a program without its proofs") {
    assume(LlvmCompiler.clang.isRight, "requires clang")
    val file = Paths.get("examples", "BatteriesIncludedApp.taut")
    val env = Elaborator.checkFile(file, ElabEnv(searchPaths = searchPaths)).fold(d => fail(d.formatHuman()), identity)
    val extracted = Erasure
      .extract(env, Erasure.ExtractionOptions(moduleName = "BatteriesIncludedApp", requireAxiomFree = true))
      .fold(err => fail(err), identity)
    val code = Erased.text(extracted)
    assert(!code.contains("BatchQueue_Inv"), "Prop invariant must be erased")
    assert(!code.contains("BatchQueue_always_valid"), "LTL safety property must be erased")

    val dir = Files.createTempDirectory("tautic-batteries")
    try {
      val result = NativeCompiler.compile(file, searchPaths, dir.resolve("app")).fold(err => fail(err), identity)
      assertEquals(result.backendUsed, "llvm")
      assert(result.isAxiomFree)
      val process = new ProcessBuilder(result.outputPath.toString, "--label=demo").redirectErrorStream(true).start()
      val stdout = new String(process.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
      assertEquals(process.waitFor(), 0, s"The program failed:\n$stdout")
      assert(stdout.contains("CSV=demo,32767,2"), s"Unexpected stdout:\n$stdout")
      assert(stdout.contains("Queue: pending=8, processed=2"), s"Unexpected stdout:\n$stdout")
    } finally scala.util.Using.resource(Files.walk(dir)) { files =>
      files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
    }
  }

  test("built-in BFS ModelChecker verifies safety, finds shortest reach witness, catches E092 violations, and works via CLI + RPC") {
    val env = Elaborator
      .checkFile(Paths.get("examples", "BatteriesIncludedApp.taut"), ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)
    assert(env.directives.count(_.directive == "model_check") >= 3)

    // 1. Direct API safety check
    val report = ModelChecker.checkMachine(env, Some("BatchQueue"), ModelCheckMode.Safety, maxDepth = 4, maxStates = 120).fold(e => fail(e), identity)
    assert(report.passed)
    assert(report.statesExplored >= 5)

    // 2. `#model_check always(...)` fails with E092 and shortest counterexample trace when violated
    val badMcSrc =
      """object BadMc {
        |  import Prelude.*
        |  import List.*
        |  machine Counter {
        |    state { n: BigInt = 0z }
        |    invariant { 0z <= n }
        |    action inc { state.copy(n = n + 1z) }
        |  }
        |  #model_check always(Counter, (c: Counter) => c.n <= 1z)
        |}""".stripMargin
    Elaborator.checkSource("BadMc.taut", badMcSrc, ElabEnv(searchPaths = searchPaths)) match {
      case Right(_) => fail("Expected #model_check always violation to fail with E092")
      case Left(diag) =>
        assertEquals(diag.code, "E092")
        val payload = diag.aiPayload.getOrElse(fail("Expected aiPayload on E092"))
        assertEquals(payload.field("passed"), Some(Json.Bool(false)))
        val trace = payload.field("violationTrace").flatMap(_.asArr).getOrElse(Nil)
        assertEquals(trace.length, 2, s"Shortest counterexample trace to n=2 should be 2 steps: ${payload.pretty}")
    }

    // 3. CLI `tautic model-check --json`
    val baos = new ByteArrayOutputStream()
    Console.withOut(new PrintStream(baos, true, StandardCharsets.UTF_8)) {
      Main.main(Array("model-check", "examples/BatteriesIncludedApp.taut", "BatchQueue", "--depth", "4", "--json"))
    }
    val cliJson = Json.parse(baos.toString(StandardCharsets.UTF_8)).fold(e => fail(e), identity)
    assertEquals(cliJson.field("ok"), Some(Json.Bool(true)))

    // 4. ProofSession RPC `modelCheck`
    val session = new ProofSession()
    val loadRes = session.handleRequest(
      Json.obj("id" -> Json.Num(1), "method" -> Json.Str("loadFile"), "params" -> Json.obj("path" -> Json.Str("examples/BatteriesIncludedApp.taut")))
    )
    assertEquals(loadRes.field("ok"), Some(Json.Bool(true)))
    val mcRes = session.handleRequest(
      Json.obj("id" -> Json.Num(2), "method" -> Json.Str("modelCheck"), "params" -> Json.obj("machine" -> Json.Str("BatchQueue"), "maxDepth" -> Json.Num(4)))
    )
    assertEquals(mcRes.field("ok"), Some(Json.Bool(true)))
    assertEquals(mcRes.field("result").flatMap(_.field("passed")), Some(Json.Bool(true)))
  }
}
