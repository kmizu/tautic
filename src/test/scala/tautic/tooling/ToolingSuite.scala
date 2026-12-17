package tautic.tooling

import java.nio.file.{Files, Paths}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}

class ToolingSuite extends FunSuite {

  private val repoStdlib = Paths.get("stdlib").toAbsolutePath.normalize()

  test("initProject scaffolds tautic.toml + src/Main.taut + CI workflow and buildProject verifies & extracts cleanly") {
    val tmpDir = Files.createTempDirectory("tautic-init-build")
    val created = ProjectTooling.initProject(tmpDir, Some("demo-app")).fold(err => fail(err), identity)
    assertEquals(created.length, 3)
    assert(Files.exists(tmpDir.resolve("tautic.toml")))
    assert(Files.exists(tmpDir.resolve("src/Main.taut")))
    assert(Files.exists(tmpDir.resolve(".github/workflows/tautic.yml")))

    // Duplicate init is rejected cleanly
    assert(ProjectTooling.initProject(tmpDir, Some("demo-app")).isLeft)

    // Parse config
    val cfg = ProjectTooling.loadConfig(tmpDir)
    assertEquals(cfg.name, "demo-app")
    assertEquals(cfg.srcDir, "src")
    assertEquals(cfg.strict, true)
    assertEquals(cfg.total, true)
    assertEquals(cfg.extractTargets, List("scala3", "ts"))
    assertEquals(cfg.outDir, "dist")

    // Build project end-to-end (verify + extract to scala3 & ts)
    val report = ProjectTooling.buildProject(tmpDir, explicitStdlib = Some(repoStdlib))
    assert(report.ok, s"Build failed: ${report.toJson.pretty}")
    assertEquals(report.checkedFiles.length, 1)
    assert(report.checkedFiles.head.isAxiomFree)
    assert(report.checkedFiles.head.isTotal)
    assertEquals(report.artifacts.length, 2)
    assert(Files.exists(tmpDir.resolve("dist/scala3/Main.scala")))
    assert(Files.exists(tmpDir.resolve("dist/ts/Main.ts")))
    val scalaOut = Files.readString(tmpDir.resolve("dist/scala3/Main.scala"))
    assert(scalaOut.contains("def addPrices"), s"Expected addPrices in extracted Scala 3:\n$scalaOut")
    assert(!scalaOut.contains("InInt32"), "Range Prop must be erased")
  }

  test("CiReporters emit valid SARIF 2.1.0 and JUnit XML for passing and failing files") {
    val tmpDir = Files.createTempDirectory("tautic-ci-reporters")
    val badFile = tmpDir.resolve("BadOverflow.taut")
    Files.writeString(
      badFile,
      """import Prelude.*
        |import MachineInt.*
        |def bad: Int32 = { i32Add(i32Max, i32One) }
        |""".stripMargin
    )

    val searchPaths = ProjectTooling.resolveSearchPaths(tmpDir, Some(repoStdlib))
    val okOutcome = ProjectTooling.checkOne(Paths.get("examples/VerifiedMachineInt.taut"), searchPaths, strict = true)
    val failOutcome = ProjectTooling.checkOne(badFile, searchPaths, strict = true)
    assert(okOutcome.ok)
    assert(!failOutcome.ok)

    val sarif = CiReporters.toSarif(List(okOutcome, failOutcome))
    assertEquals(sarif.field("version").flatMap(_.asString), Some("2.1.0"))
    val results = sarif
      .field("runs")
      .flatMap(_.asArr)
      .flatMap(_.headOption)
      .flatMap(_.field("results"))
      .flatMap(_.asArr)
      .getOrElse(Nil)
    assertEquals(results.length, 1)
    assertEquals(results.head.field("ruleId").flatMap(_.asString), Some("E066"))

    val junit = CiReporters.toJunitXml("tautic-suite", List(okOutcome, failOutcome))
    assert(junit.contains("""tests="2" failures="1""""))
    assert(junit.contains("""<failure type="E066""""))
    assert(junit.contains("VerifiedMachineInt.taut"))
  }

  test("DocGenerator generates clean Markdown API and verified property documentation") {
    val path = Paths.get("examples/VerifiedMachineInt.taut")
    val searchPaths = ProjectTooling.resolveSearchPaths(Paths.get("."), Some(repoStdlib))
    val env = Elaborator.checkFile(path, ElabEnv(searchPaths = searchPaths)).fold(d => fail(d.formatHuman()), identity)
    val md = DocGenerator.generateMarkdown(path, env)
    assert(md.contains("# Module `VerifiedMachineInt`"))
    assert(md.contains("100% axiom-free, total"))
    assert(md.contains("## Data Types"))
    assert(md.contains("## Functions"))
    assert(md.contains("`addPrices`"))
    assert(md.contains("## Verified Properties"))
    assert(md.contains("`signedLinearInequality`"))
  }
}
