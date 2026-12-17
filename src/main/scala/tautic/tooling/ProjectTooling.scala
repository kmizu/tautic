package tautic.tooling

import java.nio.file.{Files, Path, Paths}
import java.time.LocalTime
import java.time.format.DateTimeFormatter
import scala.collection.mutable
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, HaskellEmitter, JsEmitter, OCamlEmitter, Scala3Emitter, TsEmitter}
import tautic.util.{Diagnostic, Json, Span}

final case class ProjectConfig(
  name: String = "tautic-project",
  srcDir: String = "src",
  strict: Boolean = true,
  total: Boolean = true,
  extractTargets: List[String] = List("scala3"),
  outDir: String = "dist",
  extraSearchPaths: List[String] = Nil
)

final case class FileCheckOutcome(
  file: Path,
  ok: Boolean,
  properties: Int,
  functions: Int,
  inductives: Int,
  isAxiomFree: Boolean,
  isTotal: Boolean,
  axiomsUsed: Set[String],
  partialFunctions: Set[String],
  diagnostic: Option[Diagnostic],
  elapsedMs: Long
)

final case class BuildArtifact(
  sourceFile: Path,
  target: String,
  outputPath: Path
)

final case class BuildReport(
  config: ProjectConfig,
  checkedFiles: List[FileCheckOutcome],
  artifacts: List[BuildArtifact],
  ok: Boolean
) {
  def toJson: Json = Json.obj(
    "ok" -> Json.Bool(ok),
    "project" -> Json.Str(config.name),
    "files" -> Json.Arr(checkedFiles.map { f =>
      Json.obj(
        "file" -> Json.Str(f.file.toString),
        "ok" -> Json.Bool(f.ok),
        "properties" -> Json.Num(f.properties),
        "isAxiomFree" -> Json.Bool(f.isAxiomFree),
        "isTotal" -> Json.Bool(f.isTotal),
        "elapsedMs" -> Json.Num(f.elapsedMs.toDouble),
        "error" -> f.diagnostic.map(d => Json.Str(s"${d.code}: ${d.message}")).getOrElse(Json.Null)
      )
    }),
    "artifacts" -> Json.Arr(artifacts.map { a =>
      Json.obj(
        "source" -> Json.Str(a.sourceFile.toString),
        "target" -> Json.Str(a.target),
        "output" -> Json.Str(a.outputPath.toString)
      )
    })
  )
}

object ProjectTooling {

  /**
   * Discover stdlib and project search paths from explicit flags, `TAUTIC_STDLIB`,
   * the project directory, CWD, and the location of the compiled Tautic classes/jar.
   */
  def resolveSearchPaths(
    projectDir: Path = Paths.get("."),
    explicitStdlib: Option[Path] = None,
    extraPaths: List[Path] = Nil
  ): List[Path] = {
    val candidates = mutable.ListBuffer.empty[Path]
    explicitStdlib.foreach(candidates += _)
    Option(System.getenv("TAUTIC_STDLIB"))
      .map(_.trim)
      .filter(_.nonEmpty)
      .foreach(p => candidates += Paths.get(p))

    candidates += projectDir
    candidates += projectDir.resolve("src")
    candidates += projectDir.resolve("stdlib")
    candidates += Paths.get(".")
    candidates += Paths.get("stdlib")
    candidates ++= extraPaths

    // Also probe relative to the Tautic binary/classes location (useful when invoked from another directory)
    try {
      val codeLoc = Paths.get(getClass.getProtectionDomain.getCodeSource.getLocation.toURI)
      var cur = if (Files.isDirectory(codeLoc)) codeLoc else codeLoc.getParent
      var depth = 0
      while (cur != null && depth < 5) {
        val candidateStdlib = cur.resolve("stdlib")
        if (Files.isDirectory(candidateStdlib)) {
          candidates += candidateStdlib
        }
        cur = cur.getParent
        depth += 1
      }
    } catch {
      case _: Throwable => ()
    }

    candidates
      .map(_.toAbsolutePath.normalize())
      .distinct
      .filter(p => Files.exists(p))
      .toList
  }

  /** Parse a minimal `tautic.toml` manifest file (0 external dependencies). */
  def parseToml(content: String): ProjectConfig = {
    var section = ""
    var cfg = ProjectConfig()
    for (rawLine <- content.linesIterator) {
      val stripped = rawLine.takeWhile(_ != '#').trim
      if (stripped.nonEmpty) {
        if (stripped.startsWith("[") && stripped.endsWith("]")) {
          section = stripped.substring(1, stripped.length - 1).trim.toLowerCase
        } else {
          val eqIdx = stripped.indexOf('=')
          if (eqIdx > 0) {
            val key = stripped.substring(0, eqIdx).trim.toLowerCase
            val rawVal = stripped.substring(eqIdx + 1).trim
            def unquote(s: String): String =
              if ((s.startsWith("\"") && s.endsWith("\"")) || (s.startsWith("'") && s.endsWith("'")))
                s.substring(1, s.length - 1)
              else s
            def parseStringList(s: String): List[String] =
              if (s.startsWith("[") && s.endsWith("]")) {
                s.substring(1, s.length - 1)
                  .split(",")
                  .map(x => unquote(x.trim))
                  .filter(_.nonEmpty)
                  .toList
              } else List(unquote(s)).filter(_.nonEmpty)

            (section, key) match {
              case ("project" | "", "name")       => cfg = cfg.copy(name = unquote(rawVal))
              case ("project" | "", "src")        => cfg = cfg.copy(srcDir = unquote(rawVal))
              case ("project" | "", "strict")     => cfg = cfg.copy(strict = rawVal.equalsIgnoreCase("true"))
              case ("project" | "", "total")      => cfg = cfg.copy(total = rawVal.equalsIgnoreCase("true"))
              case ("project" | "", "paths")      => cfg = cfg.copy(extraSearchPaths = parseStringList(rawVal))
              case ("extract", "targets")         => cfg = cfg.copy(extractTargets = parseStringList(rawVal).map(_.toLowerCase))
              case ("extract", "out_dir" | "out") => cfg = cfg.copy(outDir = unquote(rawVal))
              case _                              => ()
            }
          }
        }
      }
    }
    cfg
  }

  def loadConfig(projectDir: Path): ProjectConfig = {
    val manifestPath = projectDir.resolve("tautic.toml")
    if (Files.exists(manifestPath)) parseToml(Files.readString(manifestPath))
    else ProjectConfig(name = Option(projectDir.toAbsolutePath.normalize().getFileName).map(_.toString).getOrElse("tautic-project"))
  }

  /** Discover all `.taut` files under `dir` (skipping `target/`, `dist/`, `.git/`). */
  def discoverTautFiles(dir: Path): List[Path] = {
    if (!Files.exists(dir)) return Nil
    if (Files.isRegularFile(dir)) return if (dir.toString.endsWith(".taut")) List(dir) else Nil
    val stream = Files.walk(dir)
    try {
      stream
        .toArray
        .map(_.asInstanceOf[Path])
        .filter { p =>
          val s = p.toString.replace('\\', '/')
          Files.isRegularFile(p) &&
          s.endsWith(".taut") &&
          !s.contains("/target/") &&
          !s.contains("/dist/") &&
          !s.contains("/.git/")
        }
        .sortBy(_.toString)
        .toList
    } finally {
      stream.close()
    }
  }

  /** Scaffold a new Tautic project (`tautic.toml`, `src/Main.taut`, `.github/workflows/tautic.yml`). */
  def initProject(targetDir: Path, nameOpt: Option[String] = None): Either[String, List[Path]] = {
    val absDir = targetDir.toAbsolutePath.normalize()
    val projectName = nameOpt
      .orElse(Option(absDir.getFileName).map(_.toString))
      .filter(_.nonEmpty)
      .getOrElse("tautic-app")

    val manifestPath = absDir.resolve("tautic.toml")
    if (Files.exists(manifestPath)) {
      return Left(s"Project already initialized: '${manifestPath}' already exists")
    }

    val srcDir = absDir.resolve("src")
    val mainTautPath = srcDir.resolve("Main.taut")
    val ghWorkflowPath = absDir.resolve(".github").resolve("workflows").resolve("tautic.yml")

    Files.createDirectories(srcDir)
    Files.createDirectories(ghWorkflowPath.getParent)

    val tomlContent =
      s"""[project]
         |name = "$projectName"
         |src = "src"
         |strict = true
         |total = true
         |
         |[extract]
         |targets = ["scala3", "ts"]
         |out_dir = "dist"
         |""".stripMargin

    val mainTautContent =
      """object Main {
        |  import Prelude.*
        |  import MachineInt.*
        |
        |  // Overflow-free verified Int32 price addition (0 axioms, 0-byte runtime proof erasure!)
        |  def addPrices(priceA: Int32, priceB: Int32): Int32
        |    requires (0z <= priceA.value)
        |    requires (priceA.value <= 1_000_000z)
        |    requires (0z <= priceB.value)
        |    requires (priceB.value <= 1_000_000z)
        |    ensures  (total => total.value === priceA.value + priceB.value) = {
        |    i32Add(priceA, priceB)
        |  }
        |
        |  def sampleTotal: Int32 = { addPrices(i32(1200z), i32(3800z)) }
        |
        |  property sampleTotalIs5000: sampleTotal.value === 5000z = by {
        |    reflexivity
        |  }
        |}
        |""".stripMargin

    val workflowContent =
      """name: Tautic Verification
        |
        |on: [push, pull_request]
        |
        |jobs:
        |  verify:
        |    runs-on: ubuntu-latest
        |    steps:
        |      - uses: actions/checkout@v4
        |      - uses: actions/setup-java@v4
        |        with:
        |          distribution: temurin
        |          java-version: 21
        |      - name: Verify all Tautic specifications
        |        run: tautic verify-project . --strict --format sarif > tautic.sarif
        |      - name: Upload SARIF report
        |        if: always()
        |        uses: github/codeql-action/upload-sarif@v3
        |        with:
        |          sarif_file: tautic.sarif
        |""".stripMargin

    Files.writeString(manifestPath, tomlContent)
    Files.writeString(mainTautPath, mainTautContent)
    Files.writeString(ghWorkflowPath, workflowContent)

    Right(List(manifestPath, mainTautPath, ghWorkflowPath))
  }

  /** Verify a single file and return a structured `FileCheckOutcome`. */
  def checkOne(
    file: Path,
    searchPaths: List[Path],
    strict: Boolean,
    total: Boolean = false
  ): FileCheckOutcome = {
    val started = System.nanoTime()
    val res = Elaborator.checkFile(file, ElabEnv(searchPaths = searchPaths))
    val elapsedMs = (System.nanoTime() - started) / 1_000_000L
    res match {
      case Right(env) =>
        val axioms = env.kernelEnv.allAxiomsUsed
        val partials = env.kernelEnv.allPartialDefs
        val strictOk = !(strict && axioms.nonEmpty)
        val totalOk = !(total && partials.nonEmpty)
        val ok = strictOk && totalOk
        val diagOpt =
          if (!strictOk)
            Some(Diagnostic(Diagnostic.Severity.Error, "S001", s"Strict check failed: uses axiom(s): ${axioms.toList.sorted.mkString(", ")}", Span.synthetic.copy(file = file.toString)))
          else if (!totalOk)
            Some(Diagnostic(Diagnostic.Severity.Error, "S002", s"Total check failed: contains partial function(s): ${partials.toList.sorted.mkString(", ")}", Span.synthetic.copy(file = file.toString)))
          else None
        FileCheckOutcome(
          file = file,
          ok = ok,
          properties = env.kernelEnv.defs.values.count(_.isProperty),
          functions = env.kernelEnv.defs.values.count(!_.isProperty),
          inductives = env.kernelEnv.inductives.size,
          isAxiomFree = axioms.isEmpty,
          isTotal = partials.isEmpty,
          axiomsUsed = axioms,
          partialFunctions = partials,
          diagnostic = diagOpt,
          elapsedMs = elapsedMs
        )
      case Left(diag) =>
        FileCheckOutcome(
          file = file,
          ok = false,
          properties = 0,
          functions = 0,
          inductives = 0,
          isAxiomFree = false,
          isTotal = false,
          axiomsUsed = Set.empty,
          partialFunctions = Set.empty,
          diagnostic = Some(diag),
          elapsedMs = elapsedMs
        )
    }
  }

  /** Verify all project files and extract to all targets configured in `tautic.toml`. */
  def buildProject(
    projectDir: Path,
    explicitStdlib: Option[Path] = None
  ): BuildReport = {
    val absDir = projectDir.toAbsolutePath.normalize()
    val cfg = loadConfig(absDir)
    val searchPaths = resolveSearchPaths(
      absDir,
      explicitStdlib,
      cfg.extraSearchPaths.map(p => absDir.resolve(p))
    )
    val srcRoot = absDir.resolve(cfg.srcDir)
    val files = discoverTautFiles(if (Files.exists(srcRoot)) srcRoot else absDir)

    val outcomes = mutable.ListBuffer.empty[FileCheckOutcome]
    val artifacts = mutable.ListBuffer.empty[BuildArtifact]
    var allOk = true

    for (file <- files) {
      val started = System.nanoTime()
      Elaborator.checkFile(file, ElabEnv(searchPaths = searchPaths)) match {
        case Left(diag) =>
          allOk = false
          val elapsedMs = (System.nanoTime() - started) / 1_000_000L
          outcomes += FileCheckOutcome(file, ok = false, 0, 0, 0, false, false, Set.empty, Set.empty, Some(diag), elapsedMs)
        case Right(env) =>
          val axioms = env.kernelEnv.allAxiomsUsed
          val partials = env.kernelEnv.allPartialDefs
          val strictOk = !(cfg.strict && axioms.nonEmpty)
          val totalOk = !(cfg.total && partials.nonEmpty)
          val ok = strictOk && totalOk
          val elapsedMs = (System.nanoTime() - started) / 1_000_000L
          if (!ok) allOk = false
          outcomes += FileCheckOutcome(
            file = file,
            ok = ok,
            properties = env.kernelEnv.defs.values.count(_.isProperty),
            functions = env.kernelEnv.defs.values.count(!_.isProperty),
            inductives = env.kernelEnv.inductives.size,
            isAxiomFree = axioms.isEmpty,
            isTotal = partials.isEmpty,
            axiomsUsed = axioms,
            partialFunctions = partials,
            diagnostic = None,
            elapsedMs = elapsedMs
          )
          if (ok) {
            val baseName = file.getFileName.toString.stripSuffix(".taut")
            val modName = baseName.replaceAll("[^A-Za-z0-9_]", "_")
            Erasure.extract(
              env,
              Erasure.ExtractionOptions(moduleName = modName, requireAxiomFree = cfg.strict, requireTotal = cfg.total)
            ) match {
              case Right(extracted) =>
                for (target <- cfg.extractTargets) {
                  val (ext, code) = target match {
                    case "ts" | "typescript" => ("ts", TsEmitter.emit(extracted))
                    case "js" | "javascript" => ("js", JsEmitter.emit(extracted))
                    case "hs" | "haskell"    => ("hs", HaskellEmitter.emit(extracted))
                    case "ml" | "ocaml"      => ("ml", OCamlEmitter.emit(extracted))
                    case _                   => ("scala", Scala3Emitter.emit(extracted))
                  }
                  val outFile = absDir.resolve(cfg.outDir).resolve(target).resolve(s"$modName.$ext")
                  Files.createDirectories(outFile.getParent)
                  Files.writeString(outFile, code)
                  artifacts += BuildArtifact(file, target, outFile)
                }
              case Left(_) =>
                allOk = false
            }
          }
      }
    }

    BuildReport(cfg, outcomes.toList, artifacts.toList, allOk && files.nonEmpty)
  }

  /** Watch `.taut` files and re-verify automatically on save (fast, in-JVM, 0 dependencies). */
  def watchLoop(targetPath: Path, searchPaths: List[Path], strict: Boolean): Unit = {
    val timeFmt = DateTimeFormatter.ofPattern("HH:mm:ss")
    def snapshot(): Map[Path, Long] =
      discoverTautFiles(targetPath).map(p => p -> Files.getLastModifiedTime(p).toMillis).toMap

    def runOnce(files: List[Path]): Unit = {
      val ts = LocalTime.now().format(timeFmt)
      println(s"\n[$ts] Verifying ${files.length} file(s)...")
      var failed = 0
      for (f <- files) {
        val out = checkOne(f, searchPaths, strict)
        if (out.ok) {
          println(f"  [PASS] ${f.toString}%-35s  properties=${out.properties}%2d  axiomFree=${out.isAxiomFree}%-5s  (${out.elapsedMs}ms)")
        } else {
          failed += 1
          val msg = out.diagnostic.map(d => s"${d.code}: ${d.message}").getOrElse("failed")
          println(f"  [FAIL] ${f.toString}%-35s  $msg")
        }
      }
      if (failed == 0) println(s"[$ts] All ${files.length} file(s) verified. Watching for changes (Ctrl+C to stop)...")
      else println(s"[$ts] $failed file(s) failed. Watching for changes (Ctrl+C to stop)...")
    }

    var last = snapshot()
    runOnce(last.keys.toList.sortBy(_.toString))
    while (true) {
      Thread.sleep(300L)
      val current = snapshot()
      if (current != last) {
        val changed = current.collect { case (p, m) if !last.get(p).contains(m) => p }.toList.sortBy(_.toString)
        last = current
        if (changed.nonEmpty) runOnce(changed)
        else runOnce(current.keys.toList.sortBy(_.toString))
      }
    }
  }
}
