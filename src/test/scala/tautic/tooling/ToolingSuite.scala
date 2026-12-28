package tautic.tooling

import java.nio.file.{Files, Paths}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}

class ToolingSuite extends FunSuite {

  private val repoStdlib = Paths.get("stdlib").toAbsolutePath.normalize()

  test("doctor distinguishes optional native support from missing or broken Prelude") {
    val tmp = Files.createTempDirectory("tautic-doctor")
    val prelude = tmp.resolve("Prelude.taut")
    try {
      val paths = List(repoStdlib)
      val report = Doctor.evaluate(paths, None, false, None)
      assert(report.ok, report.text)
      assert(report.text.contains("[OPTIONAL] native"))
      assert(!Doctor.evaluate(paths, None, true, None).ok)
      assert(Doctor.evaluate(paths, None, true, Some(List("zig", "cc"))).ok)
      assert(!Doctor.evaluate(paths, Some(tmp), false, None).ok)
      Files.writeString(prelude, "object Prelude {}")
      assert(Doctor.evaluate(paths, Some(tmp), false, None).text.contains("missing Prelude types"))
      Files.writeString(prelude, "object Prelude { def bad = { invalid } }")
      assert(!Doctor.evaluate(paths, Some(tmp), false, None).ok)
    } finally {
      Files.deleteIfExists(prelude)
      Files.deleteIfExists(tmp)
    }
  }

  test("watch rechecks transitive imports outside the root and retains unrelated failures") {
    val base = Files.createTempDirectory("tautic-watch")
    val src = Files.createDirectory(base.resolve("src"))
    val client = src.resolve("Main.taut")
    val other = src.resolve("Other.taut")
    val bridge = base.resolve("Bridge.taut")
    val lib = base.resolve("Lib.taut")
    val watch = new ProjectWatch(src, List(base), strict = true)
    try {
      assertEquals(watch.poll(), Some(WatchBatch(Nil, 0, 0)))
      Files.writeString(client, "import Bridge.*\ndef total = { answer }")
      Files.writeString(other, "def broken = { missing }")
      Files.writeString(bridge, "import Lib.*")
      assertEquals(watch.poll().get.failed, 2)
      assertEquals(watch.poll(), None)
      Files.writeString(lib, "object Lib { def answer = { 1z } }")
      val repaired = watch.poll().get
      assertEquals(repaired.updated.map(_.file), List(client))
      assertEquals(repaired.failed, 1)
      Files.writeString(lib, "object Lib {}")
      assertEquals(watch.poll().get.failed, 2)
      Files.delete(other)
      assertEquals(watch.poll(), Some(WatchBatch(Nil, 1, 1)))
      Files.writeString(client, "def total = { 42z }")
      assertEquals(watch.poll().get.failed, 0)
      Files.delete(lib)
      assertEquals(watch.poll(), None)
      Files.delete(client)
      assertEquals(watch.poll(), Some(WatchBatch(Nil, 0, 0)))
    } finally {
      List(client, other, bridge, lib, src, base).foreach(Files.deleteIfExists(_))
    }
  }

  test("project discovery prunes generated subtrees but respects explicitly selected roots") {
    val tmp = Files.createTempDirectory("tautic-discovery")
    val root = Files.createDirectory(tmp.resolve("target"))
    val generated = List("target", "dist", ".git", ".metals", ".idea", ".bloop", "node_modules")
      .map(n => Files.createDirectory(root.resolve(n)))
    val copies = generated.map(p => Files.writeString(p.resolve("Copy.taut"), "invalid"))
    val src = root.resolve("Original.taut")
    try {
      assertEquals(ProjectTooling.discoverTautFiles(tmp), Nil)
      val empty = ProjectTooling.buildProject(root, Some(repoStdlib))
      assert(!empty.ok)
      assert(empty.checkedFiles.head.diagnostic.exists(_.message.contains("No .taut sources")))
      Files.writeString(src, "def original = { 1 }")
      assertEquals(ProjectTooling.discoverTautFiles(root), List(src))
      assertEquals(ProjectTooling.discoverTautFiles(src), List(src))
      assertEquals(ProjectTooling.discoverTautFiles(generated.head), List(copies.head))
      assertEquals(ProjectSources.scan(List(root, root)), List(src))
    } finally {
      (copies ++ generated ++ List(src, root, tmp)).foreach(Files.deleteIfExists(_))
    }
  }

  test("init preserves existing entry points and workflows without partially initializing") {
    for (name <- List("src/Main.taut", ".github/workflows/tautic.yml")) {
      val root = Files.createTempDirectory("tautic-existing")
      val existing = root.resolve(name)
      Files.createDirectories(existing.getParent)
      Files.writeString(existing, "keep")
      assert(ProjectTooling.initProject(root).isLeft)
      assertEquals(Files.readString(existing), "keep")
      assert(!Files.exists(root.resolve("tautic.toml")))
    }
  }

  test("typos in project verification flags cannot disable checks") {
    val cfg = ProjectTooling.parseToml("strict = ture\ntotal = 0")
    assert(cfg.strict && cfg.total)
    val relaxed = ProjectTooling.parseToml("strict = false\ntotal = false")
    assert(!relaxed.strict && !relaxed.total)
  }

  test("initProject scaffolds tautic.toml + src/Main.taut + CI workflow and buildProject compiles a program that runs") {
    val tmpDir = Files.createTempDirectory("tautic-init-build")
    val created = ProjectTooling.initProject(tmpDir, Some("demo-app")).fold(err => fail(err), identity)
    assertEquals(created.length, 4)
    assert(Files.exists(tmpDir.resolve("tautic.toml")))
    assert(Files.exists(tmpDir.resolve("src/Main.taut")))
    val workflow = Files.readString(tmpDir.resolve(".github/workflows/tautic.yml"))
    assert(workflow.contains(s"--version ${tautic.Main.Version} "), workflow)

    // Duplicate init is rejected cleanly
    assert(ProjectTooling.initProject(tmpDir, Some("demo-app")).isLeft)

    // Parse config
    val cfg = ProjectTooling.loadConfig(tmpDir)
    assertEquals(cfg.name, "demo-app")
    assertEquals(cfg.srcDir, "src")
    assertEquals(cfg.strict, true)
    assertEquals(cfg.total, true)
    assertEquals(cfg.outDir, "dist")

    // Build project end-to-end (verify + compile)
    val report = ProjectTooling.buildProject(tmpDir, explicitStdlib = Some(repoStdlib))
    assert(report.ok, s"Build failed: ${report.toJson.pretty}")
    assertEquals(report.checkedFiles.length, 1)
    assert(report.checkedFiles.head.isAxiomFree)
    assert(report.checkedFiles.head.isTotal)
    assertEquals(report.artifacts.length, 1)
    // Without a C compiler the program is a JAR.
    val out = report.artifacts.head.outputPath
    assertEquals(out.getParent, tmpDir.resolve("dist"))
    val command = if (out.toString.endsWith(".jar")) Seq("java", "-jar", out.toString) else Seq(out.toString)
    assertEquals(scala.sys.process.Process(command :+ "Alice").!!.trim, "Alice: 5000")
  }

  test("build only verifies a project without a main, and reports a program that cannot be compiled") {
    val dir = Files.createTempDirectory("tautic-build")
    val file = Files.createDirectories(dir.resolve("src")).resolve("Main.taut")
    Files.writeString(dir.resolve("tautic.toml"), "[build]\nout_dir = \"out\"\n")
    Files.writeString(file, "import Prelude.*\ndef one: BigInt = { 1z }\n")
    val library = ProjectTooling.buildProject(dir, explicitStdlib = Some(repoStdlib))
    assert(library.ok && library.artifacts.isEmpty, library.toJson.pretty)
    assert(!Files.exists(dir.resolve("out")))

    Files.writeString(file, "import Prelude.*\nimport IO.*\ndef main: IO[Unit] = { IO.Pure(Unit.Mk) }\n")
    val program = ProjectTooling.buildProject(dir, explicitStdlib = Some(repoStdlib))
    assert(program.checkedFiles.forall(_.ok), program.toJson.pretty)
    assert(!program.ok && program.error.nonEmpty && program.artifacts.isEmpty, program.toJson.pretty)
    assert(program.toJson.field("error").nonEmpty)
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
