package tautic.backend

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path, Paths}
import scala.util.Try
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, ExtractedType, IntegerNumbers}
import tautic.tooling.ProofStore

enum CompileBackend {
  case Llvm, Wasm
}

final case class CompileResult(
  backendUsed: String,
  outputPath: Path,
  verifiedProperties: Int,
  erasedPropositions: Int,
  isAxiomFree: Boolean
)

/**
 * Direct compiler for Tautic (`tautic compile <file.taut> [-o out] [--backend llvm|wasm]`).
 *
 * Verifies the `.taut` source through the Trusted Kernel,
 * erases 100% of `Prop` proofs, and compiles directly to:
 *  - `llvm`: standalone machine-code executable, the default,
 *  - `wasm`: WebAssembly binary and matching browser ES module.
 */
object NativeCompiler {

  private[backend] def argumentLaunch(module: tautic.extract.ExtractedModule): Boolean = {
    import ExtractedType.*
    module.defDecls.exists(d => d.name == "main" && d.valueParams.isEmpty && (d.returnType match {
      case TInd("Launch", List(_)) => true
      case _ => false
    })) && module.dataDecls.exists { d =>
      d.name == "Launch" && d.typeParams.size == 1 && d.constructors.size == 1 && {
        val build = TFun(TInd("List", List(TString)), TInd("Parallel", List(TVar(d.typeParams.head))))
        val ctor = d.constructors.head
        ctor.name == "WithArgs" && ctor.fields.map(_._2) == List(build)
      }
    }
  }

  // IO.taut also declares an unrelated three-parameter Eff with Done/Call.
  private[backend] def parallelMain(module: tautic.extract.ExtractedModule): Boolean = {
    import ExtractedType.*
    val unit = TInd("Unit", Nil)
    val reply = TInd("Either", List(TString, TInd("List", List(TString))))
    module.defDecls.exists(d => d.name == "main" && d.valueParams.isEmpty && (d.returnType match {
      case TInd("Parallel", List(_)) => true
      case TInd("Launch", List(_)) => argumentLaunch(module)
      case _ => false
    })) && module.dataDecls.exists { d =>
      d.name == "Parallel" && d.typeParams.size == 1 && d.constructors.size == 1 && {
        val ctor = d.constructors.head
        val row = TVar(d.typeParams.head)
        val task = TFun(unit, TInd("Eff", List(row, TString)))
        val finish = TFun(reply, TInd("Eff", List(row, unit)))
        ctor.name == "Jobs" && ctor.fields.map(_._2) == List(TZ, TInd("List", List(task)), finish, TInd("List", List(TInd("Pair", List(TZ, TZ)))))
      }
    }
  }

  private[backend] def ioEntryPoint(module: tautic.extract.ExtractedModule): Option[String] = {
    val common = Map("Pure" -> 1, "PrintLine" -> 2, "Print" -> 2, "ReadLine" -> 1,
      "ReadFile" -> 2, "WriteFile" -> 3, "GetArgs" -> 1)
    module.defDecls.find(_.name == "main").flatMap { main =>
      main.returnType match {
        case ExtractedType.TInd(raw @ ("AppIO" | "Eff" | "Parallel" | "Launch"), _)
            if raw == "AppIO" || raw == "Eff" || parallelMain(module) =>
          val name = if (raw == "Parallel" || raw == "Launch") "Eff" else raw
          val expected = if (name == "Eff") common.updated("Raise", 1) else common
          module.dataDecls.find(_.name == name).filter { d =>
            val all = d.constructors.map(c => c.name -> c.fields.length).toMap
            val layout = if (all.get("Host").contains(2)) all - "Host" else all
            val atomic = expected.updated("ReplaceFile", 3)
            val streaming = atomic ++ Map("FoldLines" -> 4, "CompareReplace" -> 4)
            val pair = streaming.updated("ReadBoth", 3)
            layout == expected || (name == "Eff" && (layout == atomic ||
              layout == streaming || layout == pair || layout == pair.updated("StreamGroup", 5) ||
              layout == pair.updated("StreamGroup", 5).updated("Local", 3)))
          }.map(_.name)
        case _ => None
      }
    }
  }

  /** Whether `main` can reach a definition that builds a request of `Host.taut`. */
  private[backend] def usesRequests(module: tautic.extract.ExtractedModule): Boolean = {
    import tautic.extract.ExtractedExpr.{EConst, ECtor, EVar}
    val bodies = module.defDecls.map(d => d.name -> d.body).toMap
    val seen = scala.collection.mutable.Set("main")
    var todo: List[Any] = bodies.get("main").toList
    def visit(name: String): Unit = if (seen.add(name)) todo = bodies.get(name).toList ++ todo
    while (todo.nonEmpty) {
      val x = todo.head
      todo = todo.tail
      x match {
        case ECtor("HostOp", _, _, _) => return true
        case EConst(name, _) => visit(name)
        case EVar(name) => visit(name)
        case _ =>
      }
      x match {
        case xs: Iterable[?] => todo = xs.toList ++ todo
        case p: Product => todo = p.productIterator.toList ++ todo
        case _ =>
      }
    }
    false
  }

  /** Where the installer of LLVM puts it, which is not on PATH by default. */
  private[backend] val LlvmOnWindows = List("C:\\Program Files\\LLVM\\bin\\clang.exe")

  private[tautic] def detect(candidates: List[List[String]]): Option[List[String]] =
    candidates.find { cmd =>
      try {
        val pb = new ProcessBuilder((cmd :+ "--version")*)
        pb.redirectOutput(ProcessBuilder.Redirect.DISCARD)
        pb.redirectError(ProcessBuilder.Redirect.DISCARD)
        val p = pb.start()
        try p.waitFor(5, java.util.concurrent.TimeUnit.SECONDS) && p.exitValue() == 0
        finally if (p.isAlive) p.destroyForcibly()
      } catch {
        case _: java.io.IOException => false
        case _: SecurityException => false
      }
    }

  def compile(
    filePath: Path,
    searchPaths: List[Path],
    outputPath: Path,
    backend: CompileBackend = CompileBackend.Llvm,
    strict: Boolean = true,
    total: Boolean = false,
    debug: Boolean = false,
    classical: Boolean = false,
    dev: Boolean = false
  ): Either[String, CompileResult] = {
    val name = filePath.getFileName.toString.stripSuffix(".taut").replaceAll("[^A-Za-z0-9_]", "_")
    val options = Erasure.ExtractionOptions(moduleName = name, requireAxiomFree = strict, requireTotal = total, classical = classical)
    backend match {
      case CompileBackend.Llvm =>
        Option(outputPath.getParent).foreach(Files.createDirectories(_))
        LlvmCompiler.compile(filePath, searchPaths, outputPath, options, debug = debug, dev = dev).left.map { error =>
          if (error.contains("error[E120]") || error.contains("error[E121]"))
            error.stripTrailing + "\n\nCompiled programs free memory without a garbage collector and need these rules. " +
              "`tautic run` runs the program without them."
          else error
        }
      case CompileBackend.Wasm if debug => Left("Debug information needs --backend llvm.")
      case CompileBackend.Wasm if dev => Left("--dev needs --backend llvm.")
      case CompileBackend.Wasm => compileWasm(filePath, searchPaths, outputPath, options)
    }
  }

  private def compileWasm(filePath: Path, searchPaths: List[Path], outputPath: Path,
                          options: Erasure.ExtractionOptions): Either[String, CompileResult] = {
    val source = Option.when(Files.exists(filePath))(Files.readString(filePath, StandardCharsets.UTF_8))
    ProofStore.reuse(ElabEnv(searchPaths = searchPaths), options.requireAxiomFree)(Elaborator.checkFile(filePath, _))
      .left.map(diag => diag.formatHuman(Try(Files.readString(Path.of(diag.span.file))).toOption.orElse(source)))
      .flatMap(env => Erasure.extract(env, options).map(IntegerNumbers.lower(env, _)))
      .flatMap { extracted =>
        if (usesRequests(extracted))
          Left("readInput, printError, setExitCode, getEnv, currentMillis, appendFile, deleteFile, listFiles, foldFile, runCommand and callC need --backend llvm.")
        else {
          Option(outputPath.getParent).foreach(Files.createDirectories(_))
          val base = outputPath.toString.stripSuffix(".wasm")
          val wasm = Paths.get(base + ".wasm")
          try {
            val binary = WasmEmitter.emit(extracted)
            val runtime = scala.util.Using.resource(getClass.getResourceAsStream("/tautic/wasm.mjs"))(_.readAllBytes())
            Files.write(Paths.get(base + ".mjs"), runtime)
            Files.write(wasm, binary)
            Right(CompileResult("wasm", wasm, extracted.manifest.verifiedProperties.size,
              extracted.manifest.erasedPropositions.size, extracted.manifest.isAxiomFree))
          } catch {
            case scala.util.control.NonFatal(e) => Left(s"WebAssembly compilation failed: ${e.getMessage}")
          }
        }
      }
  }
}
