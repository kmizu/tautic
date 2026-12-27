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
  extraSearchPaths: List[String] = Nil,
  /** Let a strict check accept the axioms of `Classical`. */
  classical: Boolean = false,
  /** The oldest version of Tautic that can check the project. */
  tautic: Option[String] = None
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
  diagnostics: List[Diagnostic],
  elapsedMs: Long
) {
  private def warnings: List[Diagnostic] = diagnostics.filter(_.severity == Diagnostic.Severity.Warning)
  private def errors: List[Diagnostic] = diagnostics.diff(warnings)

  /** The first error. */
  def diagnostic: Option[Diagnostic] = errors.headOption

  /** One line per error, without source excerpts. */
  def errorLines: List[String] =
    if (errors.isEmpty) List("failed") else errors.map(line)

  /** One line per warning, without source excerpts. */
  def warningLines: List[String] = warnings.map(w => s"warning: ${line(w)}")

  private def line(d: Diagnostic): String = {
    val at = if (d.span.start.line > 0) s"${d.span.start.line}:${d.span.start.col}: " else ""
    s"$at${d.code}: ${d.message}"
  }

  private[tautic] def errorFields: List[(String, Json)] = List(
    "error" -> diagnostic.map(d => Json.Str(s"${d.code}: ${d.message}")).getOrElse(Json.Null),
    "diagnostics" -> Json.Arr(diagnostics.map(_.toJson)))
}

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
      Json.Obj(List(
        "file" -> Json.Str(f.file.toString),
        "ok" -> Json.Bool(f.ok),
        "properties" -> Json.Num(f.properties),
        "isAxiomFree" -> Json.Bool(f.isAxiomFree),
        "isTotal" -> Json.Bool(f.isTotal),
        "elapsedMs" -> Json.Num(f.elapsedMs.toDouble)
      ) ++ f.errorFields)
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
    // PackageStore reads [dependencies], where a mistake is an error.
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
              // Only an explicit false may relax verification.
              case ("project" | "", "strict")     => cfg = cfg.copy(strict = !rawVal.equalsIgnoreCase("false"))
              case ("project" | "", "total")      => cfg = cfg.copy(total = !rawVal.equalsIgnoreCase("false"))
              case ("project" | "", "classical")  => cfg = cfg.copy(classical = rawVal.equalsIgnoreCase("true"))
              case ("project" | "", "tautic")     => cfg = cfg.copy(tautic = Some(unquote(rawVal)))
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

  def discoverTautFiles(dir: Path): List[Path] =
    if (Files.notExists(dir)) Nil else ProjectSources.scan(List(dir), includeFileLinks = true)

  def noSources(path: Path): FileCheckOutcome = {
    val message = if (Files.notExists(path)) s"Path does not exist: $path"
                  else s"No .taut sources found in $path"
    val error = Diagnostic(Diagnostic.Severity.Error, "E001", message, Span.synthetic)
    FileCheckOutcome(path, false, 0, 0, 0, false, false, Set.empty, Set.empty, List(error), 0L)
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

    val testsPath = srcDir.resolve("Main.test.json")
    val outputs = List(manifestPath, mainTautPath, testsPath, ghWorkflowPath)
    outputs.find(p => Files.exists(p, java.nio.file.LinkOption.NOFOLLOW_LINKS)) match {
      case Some(path) => return Left(s"Refusing to overwrite '$path'")
      case None => ()
    }
    Files.createDirectories(srcDir)
    Files.createDirectories(ghWorkflowPath.getParent)

    val tomlContent =
      s"""[project]
         |name = "$projectName"
         |src = "src"
         |tautic = "${tautic.Main.Version.takeWhile(_ != '-')}"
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
        |  import List.*
        |  import String.*
        |  import AppIO.*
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
        |
        |  def main: AppIO[Unit] = {
        |    do {
        |      val args <- getArgs
        |      val label: String = args match {
        |        case List.Nil        => "Total"
        |        case List.Cons(h, _) => h
        |      }
        |      printLine(label ++ ": " ++ bigIntToString(sampleTotal.value))
        |    }
        |  }
        |
        |  property receiptForAlice:
        |    runAppIO[Unit](main, AppWorld(["Alice"], List.Nil[String], List.Nil[String])).world.stdout ===
        |      ["Alice: 5000"] = by {
        |    reflexivity
        |  }
        |}
        |""".stripMargin

    val scenarios =
      """[
        |  {"name":"default receipt","stdout":"Total: 5000\n","expectFiles":{}},
        |  {"name":"named receipt","args":["Alice"],"stdout":"Alice: 5000\n","expectFiles":{}}
        |]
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
        |      - name: Install Tautic
        |        run: |
        |          curl -fsSL https://kmizu.github.io/tautic/install.sh | sh -s -- --version @version@ --no-modify-path
        |          echo "$HOME/.tautic/bin" >> "$GITHUB_PATH"
        |      - name: Verify all Tautic specifications
        |        run: tautic verify-project src --strict --total --format sarif > tautic.sarif
        |      - name: Run the scenarios
        |        run: tautic test
        |      - name: Package verified application
        |        run: tautic compile src/Main.taut --strict --backend jvm -o dist/Main.jar
        |      - name: Upload SARIF report
        |        if: always() && hashFiles('tautic.sarif') != ''
        |        uses: actions/upload-artifact@v4
        |        with:
        |          name: verification
        |          path: |
        |            tautic.sarif
        |            dist/Main.jar
        |""".stripMargin.replace("@version@", tautic.Main.Version)

    Files.writeString(manifestPath, tomlContent, java.nio.file.StandardOpenOption.CREATE_NEW)
    Files.writeString(mainTautPath, mainTautContent, java.nio.file.StandardOpenOption.CREATE_NEW)
    Files.writeString(testsPath, scenarios, java.nio.file.StandardOpenOption.CREATE_NEW)
    Files.writeString(ghWorkflowPath, workflowContent, java.nio.file.StandardOpenOption.CREATE_NEW)

    Right(outputs)
  }

  /** Verify a single file and return a structured `FileCheckOutcome`. */
  def checkOne(
    file: Path,
    searchPaths: List[Path],
    strict: Boolean,
    total: Boolean = false,
    onLookup: (Path, Span) => Unit = (_, _) => (),
    classical: Boolean = false
  ): FileCheckOutcome = {
    val started = System.nanoTime()
    val res = Elaborator.checkFileAll(file, ElabEnv(searchPaths = searchPaths), onLookup)
    val elapsedMs = (System.nanoTime() - started) / 1_000_000L
    res match {
      case Right(env) =>
        val axioms = env.kernelEnv.allAxiomsUsed
        val partials = env.kernelEnv.allPartialDefs
        val rejected = tautic.elab.AxiomPolicy.rejected(env.kernelEnv, strict, classical)
        val strictOk = rejected.isEmpty
        val totalOk = !(total && partials.nonEmpty)
        val ok = strictOk && totalOk
        val diagOpt =
          if (!strictOk)
            Some(Diagnostic(Diagnostic.Severity.Error, "S001", s"Strict check failed: uses axiom(s): ${rejected.mkString(", ")}", Span.synthetic.copy(file = file.toString)))
          else if (!totalOk)
            Some(Diagnostic(Diagnostic.Severity.Error, "S002", s"Total check failed: contains partial function(s): ${partials.toList.sorted.mkString(", ")}", Span.synthetic.copy(file = file.toString)))
          else None
        FileCheckOutcome(
          file = file,
          ok = ok,
          properties = env.declared.defs.values.count(_.isProperty),
          functions = env.declared.defs.values.count(!_.isProperty),
          inductives = env.declared.inductives.size,
          isAxiomFree = axioms.isEmpty,
          isTotal = partials.isEmpty,
          axiomsUsed = axioms,
          partialFunctions = partials,
          diagnostics = diagOpt.toList ++ env.warnings,
          elapsedMs = elapsedMs
        )
      case Left(errors) =>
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
          diagnostics = errors,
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
      absDir.resolve(cfg.srcDir) :: cfg.extraSearchPaths.map(p => absDir.resolve(p))
    )
    val srcRoot = absDir.resolve(cfg.srcDir)
    val input = if (Files.exists(srcRoot)) srcRoot else absDir
    val files = discoverTautFiles(input)
    if (files.isEmpty) return BuildReport(cfg, List(noSources(input)), Nil, ok = false)

    val outcomes = mutable.ListBuffer.empty[FileCheckOutcome]
    val artifacts = mutable.ListBuffer.empty[BuildArtifact]
    var allOk = true

    for (file <- files) {
      val started = System.nanoTime()
      Elaborator.checkFileAll(file, ElabEnv(searchPaths = searchPaths)) match {
        case Left(errors) =>
          allOk = false
          val elapsedMs = (System.nanoTime() - started) / 1_000_000L
          outcomes += FileCheckOutcome(file, ok = false, 0, 0, 0, false, false, Set.empty, Set.empty, errors, elapsedMs)
        case Right(env) =>
          val axioms = env.kernelEnv.allAxiomsUsed
          val partials = env.kernelEnv.allPartialDefs
          val strictOk = tautic.elab.AxiomPolicy.rejected(env.kernelEnv, cfg.strict, cfg.classical).isEmpty
          val totalOk = !(cfg.total && partials.nonEmpty)
          val ok = strictOk && totalOk
          val elapsedMs = (System.nanoTime() - started) / 1_000_000L
          if (!ok) allOk = false
          outcomes += FileCheckOutcome(
            file = file,
            ok = ok,
            properties = env.declared.defs.values.count(_.isProperty),
            functions = env.declared.defs.values.count(!_.isProperty),
            inductives = env.declared.inductives.size,
            isAxiomFree = axioms.isEmpty,
            isTotal = partials.isEmpty,
            axiomsUsed = axioms,
            partialFunctions = partials,
            diagnostics = env.warnings,
            elapsedMs = elapsedMs
          )
          if (ok) {
            val baseName = file.getFileName.toString.stripSuffix(".taut")
            val modName = baseName.replaceAll("[^A-Za-z0-9_]", "_")
            Erasure.extract(
              env,
              Erasure.ExtractionOptions(moduleName = modName, requireAxiomFree = cfg.strict, requireTotal = cfg.total, classical = cfg.classical)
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
    val watch = new ProjectWatch(targetPath, searchPaths, strict)
    while (true) {
      try watch.poll().foreach { batch =>
        val ts = LocalTime.now().format(timeFmt)
        println(s"[$ts] Rechecked ${batch.updated.size} file(s).")
        for (out <- batch.updated) {
          if (out.ok)
            println(f"  [PASS] ${out.file.toString}%-35s  properties=${out.properties}%2d  axiomFree=${out.isAxiomFree}%-5s  (${out.elapsedMs}ms)")
          else {
            println(s"  [FAIL] ${out.file}")
            out.errorLines.foreach(line => println(s"         $line"))
          }
          out.warningLines.foreach(line => println(s"         $line"))
        }
        val status = if (batch.total == 0) s"No .taut sources under $targetPath."
          else if (batch.failed == 0) s"All ${batch.total} file(s) verified."
          else s"${batch.failed} of ${batch.total} file(s) failed."
        println(s"[$ts] $status Watching for changes (Ctrl+C to stop)...")
      } catch {
        case e: java.io.IOException => System.err.println(s"Watch will retry: ${e.getMessage}")
      }
      Thread.sleep(300L)
    }
  }
}
