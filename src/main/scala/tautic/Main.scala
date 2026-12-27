package tautic

import java.io.IOException
import java.nio.file.{Files, Path, Paths}
import scala.util.Try
import tautic.ai.{Guide, McpServer, ProofSessionServer, Repl}
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, HaskellEmitter, JsEmitter, OCamlEmitter, Scala3Emitter, TsEmitter}
import tautic.kernel.Pretty
import tautic.lsp.LspServer
import tautic.runtime.{HostOps, Runner, RuntimeHost, WebServer}
import tautic.tactic.{ProofGoal, ProofSearch}
import tautic.tooling.{CiReporters, DocGenerator, ProjectTooling, ProofStore}
import tautic.ui.StudioServer
import tautic.util.Json
import tautic.verify.{ModelChecker, ModelCheckMode, ModelCheckStatus, ModelCheckStep}

/**
 * CLI entrypoint for Tautic (`tautic`).
 */
object Main {
  /** Results show the names as the source spells them. */
  private def println(text: Any): Unit = Console.println(tautic.syntax.LocalNames.written(text.toString))


  val Version: String = Option(getClass.getPackage.getImplementationVersion).getOrElse("0.1.11")

  // Checking and interpretation recurse with the depth of the data. The stack is
  // reserved address space, so small programs do not use this much memory.
  private val StackBytes: Long = 1L << 30

  def main(args: Array[String]): Unit = {
    val worker = new Thread(null, () => {
      try dispatch(args) catch {
        case _: StackOverflowError =>
          System.err.println("Error: The recursion depth limit was exceeded")
          sys.exit(1)
        case e: tautic.kernel.FuelExceededException =>
          System.err.println(s"Error: ${e.getMessage}")
          sys.exit(1)
      }
    }, "main", StackBytes)
    worker.setUncaughtExceptionHandler { (_, e) =>
      e.printStackTrace()
      sys.exit(1)
    }
    worker.start()
    worker.join()
  }

  private def dispatch(args: Array[String]): Unit = {
    if (args.isEmpty) {
      printUsage()
      return
    }

    val (stdlibOpt, cleanArgs) = extractGlobalStdlib(args)
    if (cleanArgs.isEmpty) {
      printUsage()
      return
    }

    val searchPaths = ProjectTooling.resolveSearchPaths(Paths.get("."), stdlibOpt)

    cleanArgs(0) match {
      case "doctor" =>
        val options = cleanArgs.drop(1)
        if (options.exists(arg => arg != "--json" && arg != "--native")) {
          System.err.println("Usage: tautic doctor [--stdlib <dir>] [--native] [--json]")
          sys.exit(2)
        }
        val configured = stdlibOpt.orElse(sys.env.get("TAUTIC_STDLIB").map(_.trim).filter(_.nonEmpty).map(Paths.get(_)))
        val report = tautic.tooling.Doctor.inspect(searchPaths, configured, options.contains("--native"))
        println(if (options.contains("--json")) report.json.pretty else report.text)
        if (!report.ok) sys.exit(1)
      case "toolchain"            => runToolchain(cleanArgs.drop(1))
      case "run"                  => runProgram(cleanArgs.drop(1), stdlibOpt)
      case "test"                 => runTests(cleanArgs.drop(1), stdlibOpt)
      case "compile"              => runCompile(cleanArgs.drop(1), stdlibOpt)
      case "model-check"          =>
        if (cleanArgs.exists(Set("--exhaustive", "--mode", "--predicate"))) runGraphCheck(cleanArgs.drop(1), searchPaths)
        else runModelCheck(cleanArgs.drop(1), searchPaths)
      case "serve-web"            => runServeWeb(cleanArgs.drop(1), searchPaths)
      case "serve-machine"        => runServeMachine(cleanArgs.drop(1), searchPaths)
      case "init"                 => runInit(cleanArgs.drop(1))
      case "add"                  => runAdd(cleanArgs.drop(1))
      case "fetch"                => runFetch(cleanArgs.drop(1))
      case "build"                => runBuild(cleanArgs.drop(1), stdlibOpt)
      case "watch"                => runWatch(cleanArgs.drop(1), searchPaths)
      case "surface"              => runSurface(cleanArgs.drop(1), searchPaths)
      case "fmt"                  => runFormat(cleanArgs.drop(1))
      case "check"                => runCheck(cleanArgs.drop(1), searchPaths)
      case "own"                  => runOwn(cleanArgs.drop(1), searchPaths)
      case "synth"                => runSynth(cleanArgs.drop(1), searchPaths)
      case "goals"                => runGoals(cleanArgs.drop(1), searchPaths)
      case "verify-project"       => runVerifyProject(cleanArgs.drop(1), searchPaths)
      case "extract"              => runExtract(cleanArgs.drop(1), searchPaths)
      case "doc"                  => runDoc(cleanArgs.drop(1), searchPaths)
      case "search"               => runSearch(cleanArgs.drop(1), searchPaths)
      case "lsp"                  => new LspServer(searchPaths).runStdio()
      case "studio" | "ui"        => runStudio(cleanArgs.drop(1), searchPaths)
      case "serve"                => ProofSessionServer.runStdio(searchPaths)
      case "mcp"                  => McpServer.runStdio(stdlibOpt, Version)
      case "guide"                => runGuide(cleanArgs.drop(1))
      case "repl"                 => Repl.run(searchPaths)
      case "version" | "--version" | "-v" => println(s"tautic $Version")
      case "--help" | "-h" | "help"       => printUsage()
      case other =>
        System.err.println(s"Unknown command '$other'")
        printUsage()
        sys.exit(1)
    }
  }

  private def runGuide(args: Array[String]): Unit =
    Guide.page(args.headOption.getOrElse("language")) match {
      case Right(text) => println(text)
      case Left(message) =>
        System.err.println(message)
        sys.exit(2)
    }

  private def extractGlobalStdlib(args: Array[String]): (Option[Path], Array[String]) = {
    val idx = args.takeWhile(_ != "--").indexOf("--stdlib")
    if (idx >= 0 && idx + 1 < args.length) {
      val path = Paths.get(args(idx + 1))
      val rest = args.zipWithIndex.collect { case (a, i) if i != idx && i != idx + 1 => a }
      (Some(path), rest)
    } else {
      (None, args)
    }
  }

  private def flagValue(args: Array[String], flag: String): Option[String] = {
    val idx = args.indexOf(flag)
    if (idx >= 0 && idx + 1 < args.length) Some(args(idx + 1)) else None
  }

  private def positionalArgs(args: Array[String], valueFlags: Set[String]): List[String] = {
    val skipIndices = valueFlags.flatMap { fl =>
      val idx = args.indexOf(fl)
      if (idx >= 0) Set(idx, idx + 1) else Set.empty[Int]
    }
    args.zipWithIndex.collect {
      case (arg, i) if !arg.startsWith("--") && !skipIndices.contains(i) => arg
    }.toList
  }

  private def printUsage(): Unit = {
    println(
      s"""Tautic v$Version — Pragmatic, Readable, AI-Friendly Dependently-Typed Program Verifier
         |
         |Usage:
         |  tautic run [file.taut|project] [--strict] [--total] [-- args...]  Verify and execute a Tautic program (`main`) directly
         |  tautic compile [file.taut|project] [--total] [-o out] [--backend auto|native|llvm|c|jvm|wasm] [--strict] [--debug]  Verify and compile to native, C11, JAR, or WebAssembly with an ES module
         |  tautic model-check <file.taut> [MachineName] [--mode always|reach|step --predicate name] [--depth 5 | --exhaustive] [--max-states 200] [--json]  Run built-in BFS bounded model checker on a verified `machine`
         |  tautic model-check <file.taut> [MachineName] [--reach NAME | --always NAME] [--depth 5] [--max-states 200] [--max-argument-tuples 8] [--json]  Check a `machine` within a bounded scope
         |  tautic model-check <file.taut> [MachineName] --replay <trace.json> [--json]  Replay a JSON array of trace steps
         |  tautic serve-web <file.taut> [--port 8080] [--strict]  Verify and serve a `WebApp[S]` over live HTTP
         |  tautic serve-machine <file.taut> [MachineName] [--port 8080] [--strict]  Serve any verified `machine` as a live HTTP JSON API + dashboard
         |  tautic synth <file.taut> [--write] [--strict] [--json]  Synthesize proofs for `?holes` (with optional verified in-place patching)
         |  tautic init [dir] [--name Name]     Scaffold a new Tautic project (tautic.toml, src/Main.taut, CI workflow)
         |  tautic add <git url|dir> [--tag v1.2.0|--rev commit] [--name Name]  Add a package to tautic.toml and download it
         |  tautic fetch [dir] [--json]         Download the packages in tautic.toml and record exact versions in tautic.lock
         |  tautic build [dir] [--json]         Verify and extract all targets configured in tautic.toml
         |  tautic test [file.taut|project] [--strict] [--total] [--json]  Execute sibling .test.json scenarios in memory
         |  tautic watch [path] [--strict]      Watch .taut files and re-verify live on save
         |  tautic surface <file.taut> [--json]
         |  tautic fmt [path...] [--check | --stdin]  Format .taut files in place, or report the ones that would change
         |  tautic check <file.taut> [--strict [--classical]] [--total] [--json] [--format text|json|ai|sarif|junit]
         |  tautic own <path...> [--signatures] [--api] [--json]  Check that run-time values have one owner
         |  tautic synth <file.taut> [--json]      Synthesize verified proofs for ?holes (or refute with counterexamples)
         |  tautic verify-project [dir] [--strict [--classical]] [--total] [--json] [--format text|json|sarif|junit]
         |  tautic extract <file.taut> [--target scala3|ts|js|haskell|ocaml] [--module Name] [--out <path>] [--strict] [--total] [--json]
         |  tautic doc <file.taut> [--out <path>]  Generate Markdown API & specification documentation
         |  tautic goals <file.taut> [--json]      Inspect open ?holes with goal states and tactic suggestions
         |  tautic search <file.taut> <query> [--json]
         |  tautic lsp                          Start Language Server Protocol (LSP) server over stdio
         |  tautic studio [--port 8080]         Launch Tautic Studio (Interactive Web IDE & Docs Hub)
         |  tautic serve                        Start AI-native NDJSON interactive proof server (stdin/stdout)
         |  tautic mcp                          Start a Model Context Protocol server for AI coding tools (stdin/stdout)
         |  tautic guide [topic]                Print a short language guide written for AI agents
         |  tautic repl                         Start interactive multi-line human REPL
         |  tautic version                      Print Tautic version
         |  tautic toolchain install|remove     Download or delete a C and LLVM compiler for native programs
         |  tautic doctor [--native] [--json]    Check Java, Prelude and C compiler discovery
         |
         |Global options:
         |  --stdlib <dir>                      Override standard library path (or set TAUTIC_STDLIB)
         |""".stripMargin
    )
  }

  private def runToolchain(args: Array[String]): Unit = args.toList match {
    case List("install") =>
      tautic.backend.NativeToolchain.install(println) match {
        case Right(path) => println(s"The toolchain is ready in $path")
        case Left(error) =>
          System.err.println(s"Error: $error")
          sys.exit(1)
      }
    case List("remove") =>
      println(if (tautic.backend.NativeToolchain.remove()) "Removed the toolchain." else "No toolchain is installed.")
    case _ =>
      System.err.println("Usage: tautic toolchain install|remove")
      sys.exit(2)
  }

  private case class Program(file: Path, paths: List[Path], strict: Boolean, total: Boolean, output: Path, classical: Boolean)

  private def resolveProgram(args: Array[String], pos: List[String], stdlib: Option[Path]): Program = {
    def fail(message: String): Nothing = {
      if (args.contains("--json")) println(Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(message)).pretty)
      else System.err.println(s"Error: $message")
      sys.exit(1)
    }
    if (pos.size > 1) fail("Expected one file or project. Pass program arguments after --")
    val input = Paths.get(pos.headOption.getOrElse("."))
    val strict = args.contains("--strict")
    val total = args.contains("--total")
    val classical = args.contains("--classical")
    if (Files.isDirectory(input)) {
      val root = input.toAbsolutePath.normalize()
      if (!Files.isRegularFile(root.resolve("tautic.toml")))
        fail(s"No tautic.toml in '$root'. Run tautic init or specify a .taut file.")
      val cfg = ProjectTooling.loadConfig(root)
      val src = root.resolve(cfg.srcDir)
      val entry = src.resolve("Main.taut")
      if (!Files.isRegularFile(entry)) fail(s"Missing project entry point '$entry'")
      val paths = ProjectTooling.resolveSearchPaths(root, stdlib, src :: cfg.extraSearchPaths.map(p => root.resolve(p)))
      Program(entry, paths, strict || cfg.strict, total || cfg.total, root.resolve(cfg.outDir).resolve("Main"), classical || cfg.classical)
    } else {
      if (!Files.isRegularFile(input)) fail(s"Missing source file '$input'")
      Program(input, ProjectTooling.resolveSearchPaths(Paths.get("."), stdlib), strict, total,
        Paths.get("target", "tautic-bin", input.getFileName.toString.stripSuffix(".taut")), classical)
    }
  }

  private def runAdd(args: Array[String]): Unit = {
    val flags = Set("--tag", "--rev", "--name")
    val pos = positionalArgs(args, flags)
    val usage = "Usage: tautic add <git url|dir> [--tag v1.2.0|--rev commit] [--name Name] [--json]"
    if (args.contains("--help")) { println(usage); return }
    if (pos.size != 1 || args.exists(a => a.startsWith("-") && !flags(a) && a != "--json") ||
        flags.exists(f => args.contains(f) && flagValue(args, f).isEmpty) || (args.contains("--tag") && args.contains("--rev"))) {
      System.err.println(usage)
      sys.exit(2)
    }
    reportPackages(args, tautic.tooling.PackageStore.add(Paths.get("."), pos.head, flagValue(args, "--name"),
      flagValue(args, "--tag"), flagValue(args, "--rev"), System.err.println(_)))
  }

  private def runFetch(args: Array[String]): Unit = {
    val pos = positionalArgs(args, Set.empty)
    val usage = "Usage: tautic fetch [dir] [--json]"
    if (args.contains("--help")) { println(usage); return }
    if (pos.size > 1 || args.exists(a => a.startsWith("-") && a != "--json")) {
      System.err.println(usage)
      sys.exit(2)
    }
    reportPackages(args, tautic.tooling.PackageStore.fetch(Paths.get(pos.headOption.getOrElse(".")), System.err.println(_)))
  }

  private def reportPackages(args: Array[String], result: Either[String, List[tautic.tooling.Locked]]): Unit = result match {
    case Left(error) =>
      if (args.contains("--json")) println(Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(error)).pretty)
      else System.err.println(s"Error: $error")
      sys.exit(1)
    case Right(locked) =>
      if (args.contains("--json")) println(Json.obj("ok" -> Json.Bool(true), "packages" -> Json.Arr(locked.map(_.json))).pretty)
      else if (locked.isEmpty) println("No downloaded packages")
      else locked.foreach(l => println(s"${l.label}  ${l.commit.take(12)}"))
  }

  private def runTests(args: Array[String], stdlib: Option[Path]): Unit = {
    val json = args.contains("--json")
    if (args.exists(a => a.startsWith("-") && !Set("--strict", "--classical", "--total", "--json").contains(a))) {
      val usage = "Usage: tautic test [file.taut|project] [--strict] [--total] [--json]"
      if (args.contains("--help")) { println(usage); return }
      if (json) println(Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(usage)).pretty)
      else System.err.println(usage)
      sys.exit(2)
    }
    val app = resolveProgram(args, positionalArgs(args, Set.empty), stdlib)
    tautic.tooling.AppTests.run(app.file, app.paths, app.strict, app.total, app.classical) match {
      case Left(error) =>
        if (json) println(Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(error)).pretty)
        else System.err.println(error)
        sys.exit(1)
      case Right(results) =>
        val passed = results.count(_.errors.isEmpty)
        val ok = passed == results.size
        if (json) println(Json.obj("ok" -> Json.Bool(ok), "tests" -> Json.Arr(results.map(_.json))).pretty)
        else {
          results.foreach { r =>
            println((if (r.errors.isEmpty) "[PASS] " else "[FAIL] ") + r.name)
            r.errors.foreach(e => println("  " + e))
          }
          println(s"$passed/${results.size} passed")
        }
        if (!ok) sys.exit(1)
    }
  }

  private def runProgram(args: Array[String], stdlib: Option[Path]): Unit = {
    val sepIdx = args.indexOf("--")
    val (tauticArgs, progArgs) =
      if (sepIdx >= 0) (args.take(sepIdx), args.drop(sepIdx + 1).toList)
      else (args, Nil)
    val usage = "Usage: tautic run [file.taut|project] [--strict] [--total] [-- args...]"
    if (tauticArgs.exists(a => a == "--help" || a == "-h")) {
      println(usage)
      return
    }
    if (tauticArgs.exists(a => a.startsWith("-") && !Set("--strict", "--classical", "--total").contains(a))) {
      System.err.println(usage)
      sys.exit(2)
    }
    val app = resolveProgram(tauticArgs, positionalArgs(tauticArgs, Set.empty), stdlib)
    Runner.runFile(app.file, app.paths, RuntimeHost.live(progArgs), app.strict, app.total, app.classical) match {
      case Left(err) =>
        System.err.println(err)
        sys.exit(1)
      case Right(_) => if (HostOps.exitCode != 0) sys.exit(HostOps.exitCode)
    }
  }

  private def runCompile(args: Array[String], stdlib: Option[Path]): Unit = {
    val jsonMode = args.contains("--json")
    def invalid(message: String): Nothing = {
      if (jsonMode) println(Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(message)).pretty)
      else System.err.println(message)
      sys.exit(2)
    }
    val valueFlags = Set("-o", "--out", "--backend")
    if (args.exists(a => a == "--help" || a == "-h")) {
      printUsage()
      return
    }
    for ((arg, i) <- args.zipWithIndex) {
      if (valueFlags.contains(arg)) {
        if (args.lift(i + 1).forall(_.startsWith("-"))) invalid(s"Missing value for $arg")
      } else if (arg.startsWith("-") && !Set("--strict", "--classical", "--total", "--json", "--debug").contains(arg))
        invalid(s"Unknown compile option '$arg'")
    }
    val outOpt = flagValue(args, "-o").orElse(flagValue(args, "--out"))
    val backendStr = flagValue(args, "--backend").map(_.toLowerCase).getOrElse("auto")
    val backend = backendStr match {
      case "native" => tautic.backend.CompileBackend.Native
      case "c"      => tautic.backend.CompileBackend.C
      case "jvm"    => tautic.backend.CompileBackend.Jvm
      case "wasm"   => tautic.backend.CompileBackend.Wasm
      case "llvm"   => tautic.backend.CompileBackend.Llvm
      case "auto"   => tautic.backend.CompileBackend.Auto
      case other    => invalid(s"Unknown backend '$other'")
    }
    val pos = positionalArgs(args, valueFlags)
    val app = resolveProgram(args, pos, stdlib)
    val outPath = outOpt.map(Paths.get(_)).getOrElse(app.output)
    tautic.backend.NativeCompiler.compile(app.file, app.paths, outPath, backend, app.strict, app.total, args.contains("--debug"), app.classical) match {
      case Left(err) =>
        if (jsonMode) println(Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(err)).pretty)
        else System.err.println(err)
        sys.exit(1)
      case Right(res) =>
        if (jsonMode) {
          println(
            Json.obj(
              "ok" -> Json.Bool(true),
              "backend" -> Json.Str(res.backendUsed),
              "outputPath" -> Json.Str(res.outputPath.toString),
              "cSourcePath" -> res.cSourcePath.map(p => Json.Str(p.toString)).getOrElse(Json.Null),
              "verifiedProperties" -> Json.Num(res.verifiedProperties),
              "erasedPropositions" -> Json.Num(res.erasedPropositions),
              "isAxiomFree" -> Json.Bool(res.isAxiomFree)
            ).pretty
          )
        } else {
          println(s"[COMPILED] backend=${res.backendUsed} output=${res.outputPath} (properties=${res.verifiedProperties}, erasedProps=${res.erasedPropositions}, axiomFree=${res.isAxiomFree})")
        }
    }
  }

  private def runGraphCheck(args: Array[String], searchPaths: List[Path]): Unit = {
    val jsonMode = args.contains("--json")
    def invalid(message: String): Nothing = {
      if (jsonMode) println(Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(message)).pretty)
      else System.err.println(message)
      sys.exit(1)
    }
    val exhaustive = args.contains("--exhaustive")
    if (exhaustive && args.contains("--depth")) invalid("Choose either --depth or --exhaustive.")
    val flags = Set("--depth", "--max-states", "--mode", "--predicate")
    args.filter(_.startsWith("--")).foreach { flag =>
      if (!flags.contains(flag) && flag != "--json" && flag != "--exhaustive") invalid(s"Unknown option $flag")
      if (args.count(_ == flag) > 1) invalid(s"Duplicate option $flag")
      if (flags.contains(flag) && flagValue(args, flag).forall(_.startsWith("--"))) invalid(s"Missing value for $flag")
    }
    def limit(flag: String, default: Int): Int =
      flagValue(args, flag).map(v => v.toIntOption.getOrElse(invalid(s"Invalid integer for $flag"))).getOrElse(default)
    val maxDepth = limit("--depth", 5)
    val maxStates = limit("--max-states", 200)
    val mode = tautic.verify.GraphCheckMode.named(
      flagValue(args, "--mode").getOrElse("safety"), flagValue(args, "--predicate")
    ).fold(invalid, identity)
    val pos = positionalArgs(args, flags)
    if (pos.isEmpty || pos.length > 2) invalid("Expected a file path and optional machine name.")
    val filePath = Paths.get(pos.head)
    val machineOpt = pos.drop(1).headOption
    Elaborator.checkFile(filePath, ElabEnv(searchPaths = searchPaths)) match {
      case Left(diag) =>
        if (jsonMode) println(Json.obj("ok" -> Json.Bool(false), "diagnostics" -> Json.Arr(List(diag.toJson))).pretty)
        else System.err.print(formatDiagnostic(diag))
        sys.exit(1)
      case Right(env) =>
        tautic.verify.GraphChecker.checkMachine(env, machineOpt, mode, maxDepth, maxStates, exhaustive) match {
          case Left(err) =>
            if (jsonMode) println(Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(err)).pretty)
            else System.err.println(err)
            sys.exit(1)
          case Right(report) =>
            if (jsonMode) println(Json.obj("ok" -> Json.Bool(report.passed), "report" -> report.toJson).pretty)
            else println(report.formatHuman)
            if (!report.passed) sys.exit(1)
        }
    }
  }


  private def runModelCheck(args: Array[String], searchPaths: List[Path]): Unit = {
    val jsonMode = args.contains("--json")
    def fail(error: String): Nothing = {
      if (jsonMode) println(Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(error)).pretty)
      else System.err.println(error)
      sys.exit(2)
    }

    def integerFlag(flag: String, default: Int, minimum: Int): Int = {
      if (args.contains(flag)) {
        flagValue(args, flag).flatMap(_.toIntOption).filter(_ >= minimum).getOrElse {
          fail(s"$flag requires an integer of at least $minimum")
        }
      } else default
    }

    val replayPath = if (args.contains("--replay")) {
      Some(flagValue(args, "--replay").filterNot(_.startsWith("--")).getOrElse(fail("--replay requires a JSON file path")))
    } else None
    val queryFlags = List("--reach", "--always").filter(args.contains(_))
    val mode = queryFlags match {
      case Nil => ModelCheckMode.Safety
      case flag :: Nil if replayPath.isEmpty =>
        val predicate = flagValue(args, flag).filter(value => value.nonEmpty && !value.startsWith("--"))
        ModelCheckMode.fromPredicateName(flag.drop(2), predicate).fold(fail, identity)
      case _ => fail("Choose one of --reach, --always, or --replay")
    }
    val maxDepth = integerFlag("--depth", 5, 0)
    val maxStates = integerFlag("--max-states", 200, 1)
    val maxArgumentTuples = integerFlag("--max-argument-tuples", 8, 1)
    val pos = positionalArgs(args, Set("--depth", "--max-states", "--max-argument-tuples", "--reach", "--always", "--replay"))
    val sourcePath = pos.headOption.getOrElse(fail("'model-check' requires a source file path"))
    val filePath = Try(Paths.get(sourcePath)).getOrElse(fail(s"Invalid source path '$sourcePath'"))
    val machineOpt = pos.drop(1).headOption
    // Run the requested check or replay even if an embedded model check failed.
    val initialEnv = ElabEnv(searchPaths = searchPaths, skipModelCheckDirectives = true)
    val checkedSource = try Elaborator.checkFile(filePath, initialEnv)
    catch {
      case err: IOException => fail(s"Cannot read source '$sourcePath': ${err.getMessage}")
    }
    checkedSource match {
      case Left(diag) =>
        if (jsonMode) println(Json.obj("ok" -> Json.Bool(false), "diagnostics" -> Json.Arr(List(diag.toJson))).pretty)
        else System.err.print(formatDiagnostic(diag))
        sys.exit(2)
      case Right(env) =>
        replayPath match {
          case Some(path) =>
            val replay = for {
              source <- Try(Files.readString(Paths.get(path))).toEither.left.map(err => s"Cannot read trace '$path': ${err.getMessage}")
              json <- Json.parse(source)
              steps <- ModelCheckStep.traceFromJson(json)
              result <- ModelChecker.replayTrace(env, machineOpt, steps)
            } yield result
            replay match {
              case Left(err) => fail(err)
              case Right(report) =>
                if (jsonMode) println(Json.obj("ok" -> Json.Bool(true), "replay" -> report.toJson).pretty)
                else println(report.formatHuman)
            }
          case None =>
            ModelChecker.checkMachine(env, machineOpt, mode, maxDepth, maxStates, maxArgumentTuples) match {
              case Left(err) => fail(err)
              case Right(report) =>
                if (jsonMode) println(Json.obj("ok" -> Json.Bool(report.passed), "report" -> report.toJson).pretty)
                else println(report.formatHuman)
                if (!report.passed) sys.exit(if (report.status == ModelCheckStatus.Incomplete) 2 else 1)
            }
        }
    }
  }

  private def runServeWeb(args: Array[String], searchPaths: List[Path]): Unit = {
    val strict = args.contains("--strict")
    val port = flagValue(args, "--port").flatMap(_.toIntOption).getOrElse(8080)
    val pos = positionalArgs(args, Set("--port"))
    val filePath = pos.headOption.map(Paths.get(_)).getOrElse {
      System.err.println("Error: 'serve-web' requires a source file path")
      sys.exit(1)
    }
    WebServer.start(filePath, searchPaths, port, strict) match {
      case Left(err) =>
        System.err.println(err)
        sys.exit(1)
      case Right(running) =>
        println("==================================================================")
        println(s"  Tautic Verified WebApp running at: ${running.url}")
        println(s"  Source: $filePath (strict=$strict)")
        println("  Press Ctrl+C to stop.")
        println("==================================================================")
        Runtime.getRuntime.addShutdownHook(new Thread(() => running.stop()))
        Thread.currentThread().join()
    }
  }

  private def runServeMachine(args: Array[String], searchPaths: List[Path]): Unit = {
    val strict = args.contains("--strict")
    val port = flagValue(args, "--port").flatMap(_.toIntOption).getOrElse(8080)
    val pos = positionalArgs(args, Set("--port"))
    val filePath = pos.headOption.map(Paths.get(_)).getOrElse {
      System.err.println("Error: 'serve-machine' requires a source file path")
      sys.exit(1)
    }
    val machineNameOpt = pos.drop(1).headOption
    Elaborator.checkFile(filePath, ElabEnv(searchPaths = searchPaths)) match {
      case Left(diag) =>
        System.err.print(formatDiagnostic(diag))
        sys.exit(1)
      case Right(env) =>
        if (strict && env.kernelEnv.allAxiomsUsed.nonEmpty) {
          System.err.println(s"Strict mode violation: axioms used: ${env.kernelEnv.allAxiomsUsed.mkString(", ")}")
          sys.exit(1)
        }
        tautic.runtime.MachineServer.start(env, machineNameOpt, port) match {
          case Left(err) =>
            System.err.println(err)
            sys.exit(1)
          case Right(running) =>
            println("==================================================================")
            println(s"  Tautic Verified Machine (${running.meta.name}) running at: ${running.url}")
            println(s"  Source: $filePath (strict=$strict, axiomFree=${env.kernelEnv.allAxiomsUsed.isEmpty})")
            println(s"  Endpoints: GET /state, GET /spec, POST /action/<name>")
            println("  Press Ctrl+C to stop.")
            println("==================================================================")
            Runtime.getRuntime.addShutdownHook(new Thread(() => running.stop()))
            Thread.currentThread().join()
        }
    }
  }

  private def runInit(args: Array[String]): Unit = {
    val nameOpt = flagValue(args, "--name")
    val pos = positionalArgs(args, Set("--name"))
    val targetDir = pos.headOption.map(Paths.get(_)).getOrElse(Paths.get("."))
    ProjectTooling.initProject(targetDir, nameOpt) match {
      case Left(err) =>
        System.err.println(s"Error: $err")
        sys.exit(1)
      case Right(created) =>
        println(s"Initialized Tautic project in '${targetDir.toAbsolutePath.normalize()}':")
        created.foreach(p => println(s"  + $p"))
        println("\nNext steps:")
        if (pos.nonEmpty) println(s"""  cd "$targetDir"""")
        println("  tautic run -- Alice")
        println("  tautic test")
        println("  tautic build")
        println("  tautic compile --backend jvm")
        println("  java -jar dist/Main.jar Alice")
        println("  tautic watch src --strict")
    }
  }

  private def runBuild(args: Array[String], stdlibOpt: Option[Path]): Unit = {
    val jsonMode = args.contains("--json")
    val pos = positionalArgs(args, Set.empty)
    val projectDir = pos.headOption.map(Paths.get(_)).getOrElse(Paths.get("."))
    val report = ProjectTooling.buildProject(projectDir, stdlibOpt)

    if (jsonMode) {
      println(report.toJson.pretty)
    } else {
      println(s"Building Tautic project '${report.config.name}' (strict=${report.config.strict}, total=${report.config.total})...")
      for (f <- report.checkedFiles) {
        if (f.ok) {
          println(f"  [PASS] ${f.file.toString}%-35s  properties=${f.properties}%2d  axiomFree=${f.isAxiomFree}%-5s  (${f.elapsedMs}ms)")
        } else {
          println(s"  [FAIL] ${f.file}")
          f.errorLines.foreach(line => println(s"         $line"))
        }
        f.warningLines.foreach(line => println(s"         $line"))
      }
      if (report.artifacts.nonEmpty) {
        println("\nExtracted artifacts:")
        for (a <- report.artifacts) {
          println(s"  -> [${a.target}] ${a.outputPath}")
        }
      }
      println(s"\nBuild status: ${if (report.ok) "SUCCEEDED" else "FAILED"}")
    }
    if (!report.ok) sys.exit(1)
  }

  private def runWatch(args: Array[String], searchPaths: List[Path]): Unit = {
    val strict = args.contains("--strict")
    val pos = positionalArgs(args, Set.empty)
    val targetPath = pos.headOption.map(Paths.get(_)).getOrElse(Paths.get("."))
    ProjectTooling.watchLoop(targetPath, searchPaths, strict)
  }

  private def runDoc(args: Array[String], searchPaths: List[Path]): Unit = {
    val outPathOpt = flagValue(args, "--out").map(Paths.get(_))
    val pos = positionalArgs(args, Set("--out"))
    val filePath = pos.headOption.map(Paths.get(_)).getOrElse {
      System.err.println("Error: 'doc' requires a source file path")
      sys.exit(1)
    }
    Elaborator.checkFile(filePath, ElabEnv(searchPaths = searchPaths)) match {
      case Left(diag) =>
        System.err.print(formatDiagnostic(diag))
        sys.exit(1)
      case Right(env) =>
        val md = DocGenerator.generateMarkdown(filePath, env)
        outPathOpt match {
          case Some(outPath) =>
            Option(outPath.toAbsolutePath.getParent).foreach(Files.createDirectories(_))
            Files.writeString(outPath, md)
            println(s"Generated specification docs at '$outPath'")
          case None =>
            print(md)
        }
    }
  }

  private def runStudio(args: Array[String], searchPaths: List[Path]): Unit = {
    val port = flagValue(args, "--port").flatMap(_.toIntOption).getOrElse(8080)
    val server = StudioServer.start(port, searchPaths)
    println("==================================================================")
    println(s"  Tautic Studio is running at: ${server.url}")
    println("  Features: Live Kernel Infoview | Interactive Proof Tree | Code Extractor | Kindful Docs")
    println("  Press Ctrl+C to stop.")
    println("==================================================================")
    Runtime.getRuntime.addShutdownHook(new Thread(() => server.stop()))
    Thread.currentThread().join()
  }

  // Imported declarations can report a span in a different file from the CLI argument.
  private def formatDiagnostic(d: tautic.util.Diagnostic, searchPaths: List[Path] = Nil): String = {
    val source = scala.util.Try(Paths.get(d.span.file)).toOption
      .filter(p => Files.isRegularFile(p)).flatMap(p => scala.util.Try(Files.readString(p)).toOption)
    val words = for {
      text <- source if d.code == "E090"
      found <- d.aiPayload.flatMap(_.field("bindings")).flatMap(_.asArr)
      values = found.flatMap(b => b.field("name").flatMap(_.asString).zip(b.field("value").flatMap(_.asString)))
      sentence <- tautic.explain.Explain.refuted(d.span.file, text, searchPaths, d.span.start.offset, values)
    } yield sentence
    words.fold("")(_ + "\n\n") + d.formatHuman(source)
  }

  private def runSurface(args: Array[String], searchPaths: List[Path]): Unit = {
    val files = args.filterNot(_ == "--json")
    if (files.length != 1) {
      System.err.println("Usage: tautic surface <file.taut> [--json]")
      sys.exit(1)
    }
    tautic.syntax.SurfaceModules.fromFile(Paths.get(files.head), searchPaths) match {
      case Left(d) =>
        if (args.contains("--json")) println(d.toJson.compact) else System.err.print(formatDiagnostic(d))
        sys.exit(1)
      case Right(surface) =>
        println(if (args.contains("--json")) surface.json.compact else surface.json.pretty)
    }
  }

  private def runFormat(args: Array[String]): Unit = {
    import tautic.tooling.{Formatter, ProjectSources}
    val (options, paths) = args.toList.partition(_.startsWith("--"))
    val check = options.contains("--check")
    val stdin = options.contains("--stdin")
    if (options.exists(o => o != "--check" && o != "--stdin") || (stdin && (check || paths.nonEmpty))) {
      System.err.println("Usage: tautic fmt [path...] [--check | --stdin]")
      sys.exit(2)
    }
    if (stdin) {
      val source = new String(System.in.readAllBytes(), java.nio.charset.StandardCharsets.UTF_8)
      Formatter.format("<stdin>", source) match {
        case Right(text) =>
          System.out.write(text.getBytes(java.nio.charset.StandardCharsets.UTF_8))
          System.out.flush()
        case Left(d) =>
          System.err.print(d.formatHuman(Some(source)))
          sys.exit(1)
      }
      return
    }
    val roots = (if (paths.isEmpty) List(".") else paths).map(Paths.get(_))
    roots.filterNot(Files.exists(_)).foreach { p =>
      System.err.println(s"Error: File not found: $p")
      sys.exit(1)
    }
    var changed = 0
    var failed = 0
    val files = ProjectSources.scan(roots)
    for (file <- files) {
      val source = Files.readString(file)
      Formatter.format(file.toString, source) match {
        case Right(text) if text != source =>
          changed += 1
          if (check) println(s"$file needs formatting")
          else {
            Files.writeString(file, text)
            println(s"Formatted $file")
          }
        case Right(_) => ()
        case Left(d) =>
          failed += 1
          System.err.print(d.formatHuman(Some(source)))
      }
    }
    if (check) println(if (changed == 0) s"${files.size} file(s) checked" else s"$changed of ${files.size} file(s) need formatting. Run: tautic fmt")
    else println(s"$changed of ${files.size} file(s) changed")
    if (failed > 0 || (check && changed > 0)) sys.exit(1)
  }

  private def runOwn(args: Array[String], searchPaths: List[Path]): Unit = {
    import tautic.own.{OwnershipReport, Passing}
    val (options, paths) = args.toList.partition(_.startsWith("--"))
    if (paths.isEmpty || options.exists(o => !Set("--signatures", "--api", "--json")(o))) {
      System.err.println("Usage: tautic own <path...> [--signatures] [--api] [--json]")
      sys.exit(2)
    }
    paths.filterNot(p => Files.exists(Paths.get(p))).foreach { p =>
      System.err.println(s"Error: File not found: $p")
      sys.exit(1)
    }
    val json = options.contains("--json")
    val files = tautic.tooling.ProjectSources.scan(paths.map(Paths.get(_)))
    // A library writes down how its public functions receive arguments. Callers then do not depend on the bodies.
    val results = files.map(f => f -> OwnershipReport.of(f, searchPaths).map(r =>
      if (options.contains("--api")) r.copy(errors = (r.errors ++ r.unwritten).sortBy(_.span.start.offset)) else r))
    def shown(p: Passing): String = p.toString.toLowerCase
    if (json) println(Json.Arr(results.map {
      case (f, Left(errors)) => Json.obj("file" -> Json.Str(f.toString), "ok" -> Json.Bool(false), "diagnostics" -> Json.Arr(errors.map(_.toJson)))
      case (f, Right(r)) => Json.obj("file" -> Json.Str(f.toString), "ok" -> Json.Bool(r.errors.isEmpty && r.imported.isEmpty),
        "diagnostics" -> Json.Arr(r.errors.map(_.toJson)), "importedErrors" -> Json.Arr(r.imported.map(Json.Str(_))),
        "signatures" -> Json.Arr(r.signatures.map(s => Json.obj("name" -> Json.Str(s.name),
          "params" -> Json.Arr(s.params.map((n, p) => Json.obj("name" -> Json.Str(n), "passing" -> Json.Str(shown(p)))))))))
    }).pretty)
    else {
      val reported = scala.collection.mutable.Set.empty[tautic.util.Diagnostic]
      for ((f, result) <- results) result match {
        // Files that import a broken file repeat its errors.
        case Left(errors) => System.err.print(errors.filter(reported.add).map(formatDiagnostic(_, searchPaths)).mkString("\n"))
        case Right(r) =>
          if (options.contains("--signatures"))
            r.signatures.foreach(s => println(s"def ${s.name}(${s.params.map((n, p) => s"${shown(p)} $n").mkString(", ")})"))
          System.err.print(r.errors.map(formatDiagnostic(_, searchPaths)).mkString("\n"))
          for (i <- r.imported if !files.exists(_.toAbsolutePath.normalize().toString == i)) System.err.println(s"$f imports a file with ownership errors. Run: tautic own $i")
      }
      val count = reported.size + results.flatMap(_._2.toOption).map(_.errors.size).sum
      println(s"${files.size} file(s) checked, $count error(s)")
    }
    if (results.exists(_._2.fold(_ => true, r => r.errors.nonEmpty || r.imported.nonEmpty))) sys.exit(1)
  }

  private def runCheck(args: Array[String], searchPaths: List[Path]): Unit = {
    val format = flagValue(args, "--format").map(_.toLowerCase).getOrElse(if (args.contains("--json")) "json" else "text")
    val strictMode = args.contains("--strict")
    val totalMode = args.contains("--total")
    val pos = positionalArgs(args, Set("--format"))

    val filePath = pos.headOption.map(Paths.get(_)).getOrElse {
      System.err.println("Error: 'check' requires a source file path")
      sys.exit(1)
    }

    if (format == "sarif" || format == "junit") {
      val outcome = ProjectTooling.checkOne(filePath, searchPaths, strictMode, totalMode, classical = args.contains("--classical"))
      if (format == "sarif") println(CiReporters.toSarif(List(outcome)).pretty)
      else print(CiReporters.toJunitXml(filePath.toString, List(outcome)))
      if (!outcome.ok) sys.exit(1)
      return
    }

    val aiMode = format == "ai"
    val jsonMode = format == "json" || aiMode
    val checked = new tautic.explain.Explain.Checked
    val initialEnv = ElabEnv(searchPaths = searchPaths, onImports = if (jsonMode) None else checked.hook)

    ProofStore.reuse(initialEnv, strictMode)(Elaborator.checkFileAll(filePath, _)) match {
      case Left(errors) =>
        if (aiMode) {
          val status = if (errors.head.code == "E090") "REFUTED" else "ERROR"
          println(
            Json.obj(
              "ok" -> Json.Bool(false),
              "status" -> Json.Str(status),
              "diagnostics" -> Json.Arr(errors.map(_.toJson))
            ).pretty
          )
        } else if (jsonMode) {
          println(Json.obj("ok" -> Json.Bool(false), "diagnostics" -> Json.Arr(errors.map(_.toJson))).pretty)
        } else {
          System.err.print(errors.map(formatDiagnostic(_, searchPaths)).mkString("\n"))
          if (errors.size > 1) System.err.println(s"\n${errors.size} errors")
        }
        sys.exit(1)

      case Right(env) =>
        val axioms = env.kernelEnv.allAxiomsUsed
        val partials = env.kernelEnv.allPartialDefs
        val rejected = tautic.elab.AxiomPolicy.rejected(env.kernelEnv, strictMode, args.contains("--classical"))
        val strictFailed = rejected.nonEmpty
        val totalFailed = totalMode && partials.nonEmpty
        val failed = strictFailed || totalFailed
        val propertiesCount = env.declared.defs.values.count(_.isProperty)
        val defsCount = env.declared.defs.values.count(!_.isProperty)
        val indsCount = env.declared.inductives.size

        if (aiMode) {
          val out = Json.obj(
            "ok" -> Json.Bool(!failed),
            "status" -> Json.Str(if (failed) "POLICY_FAILED" else "VERIFIED"),
            "file" -> Json.Str(filePath.toString),
            "counts" -> Json.obj(
              "inductives" -> Json.Num(indsCount),
              "functions" -> Json.Num(defsCount),
              "properties" -> Json.Num(propertiesCount)
            ),
            "axiomsUsed" -> Json.Arr(axioms.toList.sorted.map(Json.Str(_))),
            "isAxiomFree" -> Json.Bool(axioms.isEmpty),
            "isTotal" -> Json.Bool(partials.isEmpty),
            "diagnostics" -> Json.Arr(env.warnings.map(_.toJson)),
            "contracts" -> Json.Arr(env.contractPostconditions.keys.toList.sorted.map(Json.Str(_))),
            "holes" -> Json.Arr(env.holes.map(_.toJson(env.kernelEnv)))
          )
          println(out.pretty)
        } else if (jsonMode) {
          val out = Json.obj(
            "ok" -> Json.Bool(!failed),
            "file" -> Json.Str(filePath.toString),
            "inductives" -> Json.Num(indsCount),
            "functions" -> Json.Num(defsCount),
            "properties" -> Json.Num(propertiesCount),
            "axiomsUsed" -> Json.Arr(axioms.toList.sorted.map(Json.Str(_))),
            "partialFunctions" -> Json.Arr(partials.toList.sorted.map(Json.Str(_))),
            "isAxiomFree" -> Json.Bool(axioms.isEmpty),
            "isTotal" -> Json.Bool(partials.isEmpty),
            "diagnostics" -> Json.Arr(env.warnings.map(_.toJson)),
            "directives" -> Json.Arr(env.directives.map(_.toJson)),
            "holes" -> Json.Arr(env.holes.map(_.toJson(env.kernelEnv)))
          )
          println(out.pretty)
        } else {
          env.directives.foreach(d => println(s"[#${d.directive}] ${d.output}"))
          env.warnings.foreach(w => System.err.println(formatDiagnostic(w)))
          if (strictFailed) {
            System.err.println(
              s"STRICT CHECK FAILED: '${filePath}' uses axiom(s): ${rejected.mkString(", ")}"
            )
          } else if (totalFailed) {
            System.err.println(
              s"TOTAL CHECK FAILED: '${filePath}' contains partial function(s): ${partials.toList.sorted.mkString(", ")}"
            )
          } else {
            val trustMsg =
              if (axioms.isEmpty && partials.isEmpty) "100% axiom-free, total"
              else if (axioms.isEmpty) s"100% axiom-free, partial: ${partials.toList.sorted.mkString(", ")}"
              else s"uses axiom(s): ${axioms.toList.sorted.mkString(", ")}"
            println(
              s"OK: Verified '$filePath' ($indsCount types, $defsCount functions, $propertiesCount properties; $trustMsg)"
            )
            scala.util.Try(Files.readString(filePath)).toOption
              .flatMap(checked.report(_, env))
              .map(_.short).filter(_.nonEmpty).foreach(note => println("\n" + note))
          }
        }
        if (failed) sys.exit(1)
    }
  }

  private def runExtract(args: Array[String], searchPaths: List[Path]): Unit = {
    val jsonMode = args.contains("--json")
    val strictMode = args.contains("--strict")
    val totalMode = args.contains("--total")

    val target = flagValue(args, "--target").getOrElse("scala3").toLowerCase
    val moduleName = flagValue(args, "--module").getOrElse("ExtractedTautic")
    val outPathOpt = flagValue(args, "--out").map(Paths.get(_))
    val pos = positionalArgs(args, Set("--target", "--module", "--out"))

    val filePath = pos.headOption.map(Paths.get(_)).getOrElse {
      System.err.println("Error: 'extract' requires a source file path")
      sys.exit(1)
    }

    val initialEnv = ElabEnv(searchPaths = searchPaths)

    Elaborator.checkFile(filePath, initialEnv) match {
      case Left(diag) =>
        if (jsonMode) {
          println(Json.obj("ok" -> Json.Bool(false), "diagnostics" -> Json.Arr(List(diag.toJson))).pretty)
        } else {
          System.err.print(formatDiagnostic(diag))
        }
        sys.exit(1)

      case Right(env) =>
        Erasure.extract(env, Erasure.ExtractionOptions(moduleName, requireAxiomFree = strictMode, requireTotal = totalMode, classical = args.contains("--classical"))) match {
          case Left(err) =>
            if (jsonMode) {
              println(Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(err)).pretty)
            } else {
              System.err.println(s"Extraction error: $err")
            }
            sys.exit(1)

          case Right(module) =>
            val code = target match {
              case "ts" | "typescript" => TsEmitter.emit(module)
              case "js" | "javascript" => JsEmitter.emit(module)
              case "hs" | "haskell"    => HaskellEmitter.emit(module)
              case "ml" | "ocaml"      => OCamlEmitter.emit(module)
              case _                   => Scala3Emitter.emit(module)
            }
            outPathOpt match {
              case Some(outPath) =>
                Option(outPath.toAbsolutePath.getParent).foreach(Files.createDirectories(_))
                Files.writeString(outPath, code)
                if (jsonMode) {
                  println(Json.obj("ok" -> Json.Bool(true), "outputPath" -> Json.Str(outPath.toString), "manifest" -> module.manifest.toJson).pretty)
                } else {
                  println(s"Extracted verified $target code to '$outPath' (axiom-free: ${module.manifest.isAxiomFree})")
                }
              case None =>
                if (jsonMode) {
                  println(Json.obj("ok" -> Json.Bool(true), "target" -> Json.Str(target), "code" -> Json.Str(code), "manifest" -> module.manifest.toJson).pretty)
                } else {
                  print(code)
                }
            }
        }
    }
  }

  private def runSearch(args: Array[String], searchPaths: List[Path]): Unit = {
    val jsonMode = args.contains("--json")
    val positional = positionalArgs(args, Set.empty)
    if (positional.length < 2) {
      System.err.println("Error: 'search' requires <file.taut> and <query>")
      sys.exit(1)
    }
    val filePath = Paths.get(positional(0))
    val query = positional(1).toLowerCase
    val initialEnv = ElabEnv(searchPaths = searchPaths)

    Elaborator.checkFile(filePath, initialEnv) match {
      case Left(diag) =>
        System.err.print(diag.formatHuman())
        sys.exit(1)
      case Right(env) =>
        val matches = env.declared.defs.toList.collect {
          case (name, entry)
              if name.toLowerCase.contains(query) || Pretty.show(entry.ty).toLowerCase.contains(query) =>
            (name, if (entry.isProperty) "property" else "def", Pretty.show(entry.ty))
        }.sortBy(_._1)

        if (jsonMode) {
          val items = matches.map { case (n, kind, ty) =>
            Json.obj("name" -> Json.Str(n), "kind" -> Json.Str(kind), "type" -> Json.Str(ty))
          }
          println(Json.obj("ok" -> Json.Bool(true), "query" -> Json.Str(positional(1)), "matches" -> Json.Arr(items)).pretty)
        } else {
          for ((name, kind, ty) <- matches) {
            println(s"$kind $name : $ty")
          }
        }
    }
  }

  private def runGoals(args: Array[String], searchPaths: List[Path]): Unit = {
    val jsonMode = args.contains("--json")
    val pos = positionalArgs(args, Set.empty)
    val filePath = pos.headOption.map(Paths.get(_)).getOrElse {
      System.err.println("Error: 'goals' requires a source file path")
      sys.exit(1)
    }
    val initialEnv = ElabEnv(searchPaths = searchPaths, holeCollectionMode = true)

    Elaborator.checkFile(filePath, initialEnv) match {
      case Left(diag) =>
        if (jsonMode) {
          println(Json.obj("ok" -> Json.Bool(false), "diagnostics" -> Json.Arr(List(diag.toJson))).pretty)
        } else {
          System.err.print(formatDiagnostic(diag))
        }
        sys.exit(1)
      case Right(env) =>
        val holeReports = env.holes.zipWithIndex.map { case (h, idx) =>
          val goal = ProofGoal(idx, h.name.getOrElse(s"hole_$idx"), h.localCtx, h.expectedType)
          val suggestions = ProofSearch.suggest(env, goal)
          (h, goal, suggestions)
        }
        if (jsonMode) {
          val jsonHoles = holeReports.map { case (h, goal, sugs) =>
            Json.obj(
              "hole" -> h.toJson(env.kernelEnv),
              "goalShape" -> Json.Str(goal.goalShape(env.kernelEnv)),
              "suggestions" -> Json.Arr(sugs.map(_.toJson))
            )
          }
          println(Json.obj("ok" -> Json.Bool(true), "holeCount" -> Json.Num(jsonHoles.length), "holes" -> Json.Arr(jsonHoles)).pretty)
        } else {
          if (holeReports.isEmpty) {
            println(s"No open proof holes in '$filePath'.")
          } else {
            println(s"Found ${holeReports.length} open proof hole(s) in '$filePath':\n")
            for ((h, goal, sugs) <- holeReports) {
              println(s"At ${h.span}:")
              print(goal.formatHuman(env.kernelEnv))
              val topSugs = sugs.take(4).map(s => s"${s.tactic} (${(s.confidence * 100).toInt}%)").mkString(", ")
              println(s"  suggestions: $topSugs\n")
            }
          }
        }
    }
  }

  private def runSynth(args: Array[String], searchPaths: List[Path]): Unit = {
    val jsonMode = args.contains("--json")
    val writeMode = args.contains("--write")
    val strictMode = args.contains("--strict")
    val pos = positionalArgs(args, Set.empty)
    val filePath = pos.headOption.map(Paths.get(_)).getOrElse {
      System.err.println("Error: 'synth' requires a source file path")
      sys.exit(1)
    }
    if (!Files.exists(filePath)) {
      System.err.println(s"Error: file not found: $filePath")
      sys.exit(1)
    }
    val source = Files.readString(filePath)

    tautic.ai.HoleSynthesizer.synthesizeSource(filePath.toString, source, searchPaths, strict = strictMode) match {
      case Left(diag) =>
        if (jsonMode) {
          println(Json.obj("ok" -> Json.Bool(false), "diagnostics" -> Json.Arr(List(diag.toJson))).pretty)
        } else {
          System.err.print(formatDiagnostic(diag))
        }
        sys.exit(1)
      case Right(report) =>
        var wroteFile = false
        if (writeMode && report.verifiedAfterPatch) {
          report.patchedSource.foreach { patched =>
            Files.writeString(filePath, patched, java.nio.charset.StandardCharsets.UTF_8)
            wroteFile = true
          }
        }
        if (jsonMode) {
          val baseFields = report.toJson match {
            case Json.Obj(fs) => fs
            case _            => Nil
          }
          println(Json.Obj(baseFields :+ ("wroteFile" -> Json.Bool(wroteFile))).pretty)
        } else if (report.results.isEmpty) {
          println(s"No open holes to synthesize in '$filePath'.")
        } else {
          for (r <- report.results) {
            r.status match {
              case "VERIFIED" => println(s"[SYNTH OK] ?${r.name} at ${r.span} -> replace with: ${r.synthesizedExpr.getOrElse("verify")}")
              case "REFUTED"  => println(s"[REFUTED ] ?${r.name} at ${r.span} -> counterexample:\n${r.counterexample.get.formatHuman}")
              case _          => println(s"[UNPROVED] ?${r.name} at ${r.span} -> could not synthesize proof")
            }
          }
          if (wroteFile) {
            println(s"\nWrote ${report.patchedCount} kernel-verified patch(es) to '$filePath'.")
          } else if (writeMode && report.patchedCount > 0) {
            System.err.println(s"\nDid NOT write patches because re-verification failed: ${report.patchError.getOrElse("unknown error")}")
          }
        }
    }
  }

  private def runVerifyProject(args: Array[String], searchPaths: List[Path]): Unit = {
    val format = flagValue(args, "--format").map(_.toLowerCase).getOrElse(if (args.contains("--json")) "json" else "text")
    val strictMode = args.contains("--strict")
    val totalMode = args.contains("--total")
    val pos = positionalArgs(args, Set("--format"))
    val dirPath = pos.headOption.map(Paths.get(_)).getOrElse(Paths.get("."))

    val files = ProjectTooling.discoverTautFiles(dirPath)
    val outcomes = if (files.isEmpty) List(ProjectTooling.noSources(dirPath))
                   else files.map(f => ProjectTooling.checkOne(f, searchPaths, strictMode, totalMode, classical = args.contains("--classical")))
    val allPassed = outcomes.forall(_.ok)

    format match {
      case "sarif" =>
        println(CiReporters.toSarif(outcomes).pretty)
      case "junit" =>
        print(CiReporters.toJunitXml(dirPath.toString, outcomes))
      case "json" =>
        val reports = outcomes.map { o =>
          if (o.ok)
            Json.obj(
              "file" -> Json.Str(o.file.toString),
              "ok" -> Json.Bool(true),
              "properties" -> Json.Num(o.properties),
              "isAxiomFree" -> Json.Bool(o.isAxiomFree),
              "isTotal" -> Json.Bool(o.isTotal),
              "elapsedMs" -> Json.Num(o.elapsedMs.toDouble),
              "diagnostics" -> Json.Arr(o.diagnostics.map(_.toJson))
            )
          else
            Json.Obj(List(
              "file" -> Json.Str(o.file.toString),
              "ok" -> Json.Bool(false),
              "elapsedMs" -> Json.Num(o.elapsedMs.toDouble)
            ) ++ o.errorFields)
        }
        val errors = if (files.isEmpty) reports.head.field("error").map("error" -> _) else None
        println(Json.Obj(List(
          "ok" -> Json.Bool(allPassed),
          "fileCount" -> Json.Num(files.length),
          "files" -> Json.Arr(if (files.isEmpty) Nil else reports)
        ) ++ errors).pretty)
      case _ =>
        for (o <- outcomes) {
          if (o.ok) {
            println(f"  [PASS        ] ${o.file.toString}%-35s  properties=${o.properties}%2d  axiomFree=${o.isAxiomFree}%-5s  (${o.elapsedMs}ms)")
          } else {
            println(s"  [FAIL        ] ${o.file}")
            o.errorLines.foreach(line => println(s"                 $line"))
          }
          o.warningLines.foreach(line => println(s"                 $line"))
        }
        println(s"\nVerified ${files.length} file(s); status: ${if (allPassed) "ALL PASSED" else "FAILED"}")
    }
    if (!allPassed) sys.exit(1)
  }
}
