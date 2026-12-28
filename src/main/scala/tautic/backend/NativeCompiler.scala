package tautic.backend

import java.io.{File, FileOutputStream}
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path, Paths}
import java.util.jar.{Attributes, JarEntry, JarFile, JarOutputStream, Manifest}
import scala.util.Try
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, ExtractedType, IntegerNumbers, Scala3Emitter}
import tautic.tooling.ProofStore

enum CompileBackend {
  case Auto, Native, C, Jvm, Wasm, Llvm
}

final case class CompileResult(
  backendUsed: String,
  outputPath: Path,
  cSourcePath: Option[Path],
  verifiedProperties: Int,
  erasedPropositions: Int,
  isAxiomFree: Boolean
)

/**
 * Direct compiler for Tautic (`tautic compile <file.taut> [-o out] [--backend auto|native|llvm|c|jvm|wasm]`).
 *
 * Eliminates manual `extract` steps: verifies the `.taut` source through the Trusted Kernel,
 * erases 100% of `Prop` proofs, and compiles directly to:
 *  - `native`: standalone machine-code executable via C11 (`clang` / `gcc` / `cc` / `zig cc`),
 *  - `c`:      standalone zero-dependency C11 source file,
 *  - `wasm`:   WebAssembly binary and matching browser ES module,
 *  - `jvm`:    standalone executable `.jar` (with embedded `AppIO` and `Eff` runtime driver).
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

  private def hasRequests(module: tautic.extract.ExtractedModule): Boolean =
    ioEntryPoint(module).exists(io => module.dataDecls.exists(d => d.name == io && d.constructors.exists(_.name == "Host")))

  /** Whether `main` can reach a definition that builds a request of `Host.taut`. */
  private def usesRequests(module: tautic.extract.ExtractedModule): Boolean = {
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

  private def usesAtomicFiles(module: tautic.extract.ExtractedModule): Boolean =
    ioEntryPoint(module).contains("Eff") &&
      module.dataDecls.exists(d => d.name == "Eff" && d.constructors.exists(_.name == "ReplaceFile"))

  /** Where the installer of LLVM puts it, which is not on PATH by default. */
  private[backend] val LlvmOnWindows = List("C:\\Program Files\\LLVM\\bin\\clang.exe")

  def detectCCompiler(): Option[List[String]] = {
    val pathCandidates = List(
      List("clang"),
      List("gcc"),
      List("cc"),
      List("zig", "cc")
    )
    val osIsWin = System.getProperty("os.name", "").toLowerCase.contains("win")
    val absoluteCandidates: List[List[String]] =
      if (osIsWin)
        List(
          LlvmOnWindows,
          List("C:\\msys64\\ucrt64\\bin\\gcc.exe"),
          List("C:\\msys64\\mingw64\\bin\\gcc.exe"),
          List("C:\\MinGW\\bin\\gcc.exe")
        ).filter(c => Files.exists(Paths.get(c.head)))
      else Nil

    // The first start of the toolchain can take longer than a probe allows. Its digest was checked when it was installed.
    NativeToolchain.command.orElse(detect(absoluteCandidates ++ pathCandidates))
  }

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
    backend: CompileBackend = CompileBackend.Auto,
    strict: Boolean = true,
    total: Boolean = false,
    debug: Boolean = false,
    classical: Boolean = false
  ): Either[String, CompileResult] = if (backend == CompileBackend.Auto && (debug || LlvmCompiler.clang.isRight)) {
    compile(filePath, searchPaths, outputPath, CompileBackend.Llvm, strict, total, debug, classical).left.map { error =>
      if (error.contains("error[E120]") || error.contains("error[E121]"))
        error.stripTrailing + "\n\nThe default, LLVM output, frees memory without a garbage collector and needs these rules. " +
          "`--backend native` and `--backend jvm` compile without them."
      else error
    }
  } else if (backend == CompileBackend.Llvm) {
    val name = filePath.getFileName.toString.stripSuffix(".taut").replaceAll("[^A-Za-z0-9_]", "_")
    Option(outputPath.getParent).foreach(Files.createDirectories(_))
    LlvmCompiler.compile(filePath, searchPaths, outputPath,
      Erasure.ExtractionOptions(moduleName = name, requireAxiomFree = strict, requireTotal = total, classical = classical), debug = debug)
  } else if (debug) {
    Left("Debug information needs --backend llvm.")
  } else {
    val sourceOpt = if (Files.exists(filePath)) Some(Files.readString(filePath, StandardCharsets.UTF_8)) else None
    ProofStore.reuse(ElabEnv(searchPaths = searchPaths), strict)(Elaborator.checkFile(filePath, _)) match {
      case Left(diag) => Left(diag.formatHuman(Try(Files.readString(Path.of(diag.span.file))).toOption.orElse(sourceOpt)))
      case Right(env) =>
        val modName = filePath.getFileName.toString.stripSuffix(".taut").replaceAll("[^A-Za-z0-9_]", "_")
        Erasure.extract(env, Erasure.ExtractionOptions(moduleName = modName, requireAxiomFree = strict, requireTotal = total, classical = classical)).map(IntegerNumbers.lower(env, _)) match {
          case Left(err) => Left(err)
          case Right(extracted) if extracted.defDecls.exists { d =>
            d.name == "main" && (d.returnType match {
              case ExtractedType.TInd("IO", _) => backend != CompileBackend.Wasm
              case _ => false
            })
          } => Left("Standalone compilation cannot drive IO. Use tautic run.")
          case Right(extracted) =>
            Option(outputPath.getParent).foreach(Files.createDirectories(_))
            // AppIO uses length-delimited UTF-16 strings, including embedded NUL.
            lazy val cCode = if (ioEntryPoint(extracted).contains("AppIO")) AppIOCEmitter.emit(extracted)
              else CNativeEmitter.emit(extracted)
            val requests = usesRequests(extracted)
            val chosen = backend match {
              case CompileBackend.C      => "c"
              case CompileBackend.Wasm   => "wasm"
              case CompileBackend.Jvm    => "jvm"
              case CompileBackend.Native | CompileBackend.Llvm => "native"
              // There is no clang for LLVM output here.
              case CompileBackend.Auto   => if (!requests && detectCCompiler().isDefined) "native" else "jvm"
            }

            if (Set("c", "native", "wasm")(chosen) && requests)
              Left("readInput, printError, setExitCode, getEnv, currentMillis, appendFile, deleteFile, listFiles, foldFile, runCommand and callC need --backend llvm or --backend jvm.")
            else chosen match {
              case "wasm" =>
                val base = outputPath.toString.stripSuffix(".wasm")
                val wasm = Paths.get(base + ".wasm")
                val js = Paths.get(base + ".mjs")
                try {
                  val binary = WasmEmitter.emit(extracted)
                  val runtime = scala.util.Using.resource(getClass.getResourceAsStream("/tautic/wasm.mjs"))(_.readAllBytes())
                  Files.write(js, runtime)
                  Files.write(wasm, binary)
                  Right(CompileResult("wasm", wasm, None, extracted.manifest.verifiedProperties.size,
                    extracted.manifest.erasedPropositions.size, extracted.manifest.isAxiomFree))
                } catch {
                  case scala.util.control.NonFatal(e) => Left(s"WebAssembly compilation failed: ${e.getMessage}")
                }
              case "c" =>
                val cOut =
                  if (outputPath.toString.endsWith(".c")) outputPath
                  else Paths.get(outputPath.toString + ".c")
                Files.writeString(cOut, cCode, StandardCharsets.UTF_8)
                Right(
                  CompileResult(
                    "c",
                    cOut,
                    Some(cOut),
                    extracted.manifest.verifiedProperties.length,
                    extracted.manifest.erasedPropositions.length,
                    extracted.manifest.isAxiomFree
                  )
                )

              case "native" =>
                detectCCompiler() match {
                  case None =>
                    Left("No native C11 compiler (clang, gcc, cc, zig cc) found. Run `tautic toolchain install` to download one, or use `--backend c` to emit C11 source or `--backend jvm` for a standalone JVM executable JAR.")
                  case Some(ccCmd) =>
                    val osIsWin = System.getProperty("os.name", "").toLowerCase.contains("win")
                    val exePath =
                      if (osIsWin && !outputPath.toString.toLowerCase.endsWith(".exe")) Paths.get(outputPath.toString + ".exe")
                      else outputPath
                    val cPath = Paths.get(outputPath.toString + ".c")
                    Files.writeString(cPath, cCode, StandardCharsets.UTF_8)
                    val fullCmd = ccCmd ++ (if (osIsWin) Nil else List("-pthread")) ++ List("-O2", "-std=c11", cPath.toAbsolutePath.toString, "-o", exePath.toAbsolutePath.toString)
                    val pb = new ProcessBuilder(fullCmd*)
                    pb.redirectErrorStream(true)
                    val proc = pb.start()
                    val log = new String(proc.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
                    val exit = proc.waitFor()
                    if (exit != 0) Left(s"Native C11 compilation failed (exit $exit):\n$log")
                    else
                      Right(
                        CompileResult(
                          "native",
                          exePath,
                          Some(cPath),
                          extracted.manifest.verifiedProperties.length,
                          extracted.manifest.erasedPropositions.length,
                          extracted.manifest.isAxiomFree
                        )
                      )
                }

              case "jvm" =>
                compileJvmStandalone(env, extracted, modName, outputPath)
            }
        }
    }
  }

  private def compileJvmStandalone(
    env: ElabEnv,
    extracted: tautic.extract.ExtractedModule,
    fileName: String,
    outputPath: Path
  ): Either[String, CompileResult] = {
    // The types that the driver uses. A program may give any other type the name of a class of Java or Scala.
    val used = extracted.dataDecls.map(_.name).filter(Set("List", "Option", "Either", "Pair", "Bool", "Unit", "Bytes", "HostOp", "HostReply", "CValue",
      "Region", "Launch", "Parallel", "AppIO", "Eff"))
    val modName = if (used.contains(fileName) || Set("java", "scala", "TauticStandaloneMain").contains(fileName)) fileName + "0" else fileName
    val methods = tautic.runtime.FastDefinitions.methods(env).filter((name, _) => extracted.defDecls.exists(_.name == name))
    val collections = JvmCollections.replacements(env, extracted)
    val scalaCode = Scala3Emitter.emit(extracted.copy(moduleName = modName), methods = methods, replaced = collections)
    val mainDeclOpt = extracted.defDecls.find(_.name == "main")
    val ioType = ioEntryPoint(extracted)

    val driverBody =
      if (ioType.isDefined) {
        val io = ioType.get
        val params = if (io == "Eff") "[E, A]" else "[A]"
        val replaceCase = if (usesAtomicFiles(extracted))
          """case Eff.ReplaceFile(p, c, next) =>
            |      val ok = _root_.tautic.runtime.AtomicFiles.parallelReplace(p, c)
            |      drive(next(if (ok) Bool.True else Bool.False), args)""".stripMargin
        else ""
        val groupCase = if (io == "Eff" && extracted.dataDecls.exists(d =>
          d.name == "Eff" && d.constructors.exists(_.name == "StreamGroup")))
          """case Eff.StreamGroup(files, width, seed, step, next) =>
            |      val paths = new java.util.ArrayList[String]()
            |      var rest = files
            |      var more = true
            |      while (more) rest match {
            |        case List.Cons(head, tail) => paths.add(head); rest = tail
            |        case List.Nil() => more = false
            |      }
            |      val r = access(false)(_root_.tautic.runtime.AtomicFiles.streamGroup(paths, if (width.isValidInt) width.toInt else 0, seed,
            |        (acc, line) => step(acc)(line) match {
            |          case Option.Some(v) => v
            |          case Option.None() => null
            |        }))
            |      drive(next(if (r(1) == null) Either.Right[String,String](r(0)) else Either.Left[String,String](r(1))), args)""".stripMargin
        else ""
        val bytes = if (collections.types.contains("Bytes"))
          """def raw(bytes: Bytes): scala.Array[scala.Byte] = bytes.toArray
            |      def bytesOf(b: scala.Array[scala.Byte]): Bytes = _root_.tautic.runtime.PackedBytes.of(b)""".stripMargin
        else
          """def raw(bytes: Bytes): scala.Array[scala.Byte] = {
            |        val out = new java.io.ByteArrayOutputStream()
            |        var rest = bytes.items
            |        var more = true
            |        while (more) rest match {
            |          case List.Cons(b, tail) => out.write(b.toInt); rest = tail
            |          case List.Nil() => more = false
            |        }
            |        out.toByteArray
            |      }
            |      def bytesOf(b: scala.Array[scala.Byte]): Bytes = Bytes(b.foldRight[List[BigInt]](List.Nil[BigInt]())((h, t) => List.Cons[BigInt](BigInt(h & 255), t)))""".stripMargin
        val requestCase = if (hasRequests(extracted))
          s"""case $io.Host(op, next) =>
             |      type Reply = _root_.tautic.runtime.HostOps.Reply
             |      def ask(name: String, args: AnyRef*): Reply = _root_.tautic.runtime.HostOps.request(name, args*)
             |      $bytes
             |      def numbers(list: List[BigInt]): String = {
             |        val out = new java.util.StringJoiner(",")
             |        var rest = list
             |        var more = true
             |        while (more) rest match {
             |          case List.Cons(n, tail) => out.add(n.toString); rest = tail
             |          case List.Nil() => more = false
             |        }
             |        out.toString
             |      }
             |      def texts(list: List[String]): scala.Array[String] = {
             |        val out = new java.util.ArrayList[String]()
             |        var rest = list
             |        var more = true
             |        while (more) rest match {
             |          case List.Cons(s, tail) => out.add(s); rest = tail
             |          case List.Nil() => more = false
             |        }
             |        out.toArray(new scala.Array[String](0))
             |      }
             |      val reply: Reply = op match {
             |        case HostOp.ReadInput =>
             |          val line = utfIn.readLine()
             |          if (line == null) _root_.tautic.runtime.HostOps.Reply.failed("failed") else _root_.tautic.runtime.HostOps.Reply.of(line)
             |        case HostOp.PrintError(text) => ask("PrintError", text)
             |        case HostOp.SetExitCode(code) => ask("SetExitCode", code.toString)
             |        case HostOp.GetEnv(name) => ask("GetEnv", name)
             |        case HostOp.Now => ask("Now")
             |        case HostOp.AppendFile(p, text) => access(true)(ask("AppendFile", p, text))
             |        case HostOp.DeleteFile(p) => access(true)(ask("DeleteFile", p))
             |        case HostOp.ListFiles(p) => access(false)(ask("ListFiles", p))
             |        case HostOp.ReadBytes(p) => access(false)(ask("ReadBytes", p))
             |        case HostOp.ReadLines(p, start, count) => access(false)(ask("ReadLines", p, start.toString, count.toString))
             |        case HostOp.WriteBytes(p, bytes) => access(true)(ask("WriteBytes", p, raw(bytes)))
             |        case HostOp.AppendBytes(p, bytes) => access(true)(ask("AppendBytes", p, raw(bytes)))
             |        case HostOp.MoveFile(from, to) => access(true)(ask("MoveFile", from, to))
             |        case HostOp.SyncFile(p) => access(false)(ask("SyncFile", p))
             |        case HostOp.RandomBytes(count) => ask("RandomBytes", count.toString)
             |        case HostOp.Connect(host, port, wait) => ask("Connect", host, port.toString, wait.toString)
             |        case HostOp.Listen(host, port) => ask("Listen", host, port.toString)
             |        case HostOp.Accept(socket, wait) => ask("Accept", socket.toString, wait.toString)
             |        case HostOp.Receive(socket, limit, wait) => ask("Receive", socket.toString, limit.toString, wait.toString)
             |        case HostOp.Send(socket, bytes, wait) => ask("Send", socket.toString, raw(bytes), wait.toString)
             |        case HostOp.SendSome(socket, bytes) => ask("SendSome", socket.toString, raw(bytes))
             |        case HostOp.Ready(reading, writing, timeout) => ask("Ready", numbers(reading), numbers(writing), timeout.toString)
             |        case HostOp.Close(socket) => ask("Close", socket.toString)
             |        case HostOp.StartTls(socket, host, roots, wait) => ask("StartTls", socket.toString, host, roots, wait.toString)
             |        case HostOp.ServeTls(socket, certificate, key) => ask("ServeTls", socket.toString, certificate, key)
             |        case HostOp.Dial(host, port, secure, roots, wait) => ask("Dial", host, port.toString, (if (secure == Bool.True) "true" else "false"), roots, wait.toString)
             |        case HostOp.Dialed(socket) => ask("Dialed", socket.toString)
             |        case HostOp.Run(program, list, input, env, directory, wait) =>
             |          ask("Run", program, texts(list), raw(input), texts(env), directory, wait.toString)
             |        case HostOp.CallC(function, list) =>
             |          val out = new java.util.ArrayList[AnyRef]()
             |          var rest = list
             |          var more = true
             |          while (more) rest match {
             |            case List.Cons(v, tail) =>
             |              out.add(v match {
             |                case CValue.Number(n) => n.bigInteger
             |                case CValue.Text(s) => s
             |                case CValue.Data(b) => raw(b)
             |                case CValue.Null => null
             |              })
             |              rest = tail
             |            case List.Nil() => more = false
             |          }
             |          ask("CallC", function, out.toArray)
             |      }
             |      drive(next(if (reply.failure != null) HostReply.Failed(reply.failure)
             |        else if (reply.data != null) HostReply.Data(bytesOf(reply.data))
             |        else if (reply.values != null) HostReply.Values(reply.values.foldRight[List[CValue]](List.Nil[CValue]())((h, t) => List.Cons[CValue](h match {
             |          case null => CValue.Null
             |          case n: java.math.BigInteger => CValue.Number(BigInt(n))
             |          case b: scala.Array[scala.Byte] => CValue.Data(bytesOf(b))
             |          case s => CValue.Text(s.toString)
             |        }, t)))
             |        else HostReply.Texts(reply.texts.foldRight[List[String]](List.Nil[String]())((h, t) => List.Cons[String](h, t)))), args)""".stripMargin
        else ""
        val asyncCase = if (io == "Eff" && extracted.dataDecls.exists(d =>
          d.name == "Eff" && d.constructors.exists(_.name == "ReadBoth")))
          """case Eff.ReadBoth(x, y, next) =>
            |      val values = access(false)(_root_.tautic.runtime.AtomicFiles.readBoth(x, y))
            |      val reply = if (values == null) Option.None[Pair[String, String]]()
            |        else Option.Some[Pair[String, String]](Pair(values(0), values(1)))
            |      drive(next(reply), args)""".stripMargin
        else ""
        val localCase = if (io == "Eff" && extracted.dataDecls.exists(d =>
          d.name == "Eff" && d.constructors.exists(_.name == "Local")))
          """case Eff.Local(initial, code, next) =>
            |      val cells = new java.util.ArrayList[String]()
            |      var xs = initial
            |      var more = true
            |      while (more) xs match {
            |        case List.Cons(s,t) => cells.add(s); xs = t
            |        case List.Nil() => more = false
            |      }
            |      var op = code
            |      var reply: Option[String] = Option.None[String]()
            |      more = true
            |      while (more) op match {
            |        case _ if java.lang.Thread.currentThread().isInterrupted => throw new java.util.concurrent.CancellationException()
            |        case Region.Done(s) => reply = Option.Some[String](s); more = false
            |        case Region.Read(i,k) =>
            |          if (i < 0 || i >= cells.size()) more = false else op = k(cells.get(i.toInt))
            |        case Region.Write(i,s,t) =>
            |          if (i < 0 || i >= cells.size()) more = false
            |          else { cells.set(i.toInt,s); op = t }
            |      }
            |      drive(next(reply),args)""".stripMargin
        else ""
        val streamCases = if (io == "Eff" && extracted.dataDecls.exists(d =>
          d.name == "Eff" && d.constructors.exists(_.name == "FoldLines")))
          """case Eff.FoldLines(p, seed, step, next) =>
            |      val s = access(false)(_root_.tautic.runtime.AtomicFiles.foldLines(p, seed, (a, line) =>
            |        step(a)(line) match {
            |          case Option.Some(value) => value
            |          case Option.None() => null
            |        }))
            |      drive(next(if (s == null) Option.None[String]() else Option.Some[String](s)), args)
            |    case Eff.CompareReplace(p, old, content, next) =>
            |      val reply = access(true)(_root_.tautic.runtime.AtomicFiles.compareReplace(p, old, content)) match {
            |        case 1 => Option.Some[Bool](Bool.True)
            |        case 0 => Option.Some[Bool](Bool.False)
            |        case _ => Option.None[Bool]()
            |      }
            |      drive(next(reply), args)""".stripMargin
        else ""
        val parallel = parallelMain(extracted)
        val access = if (parallel) "_root_.tautic.runtime.AtomicFiles.access(write, () => body)" else "body"
        val launch = if (argumentLaunch(extracted))
          s"$modName.main match { case Launch.WithArgs(build) => launch(build(argv)) }"
        else s"launch($modName.main)"
        val entry = if (!parallel) s"drive($modName.main, argv)" else
          s"""def launch[E](job: Parallel[E]): scala.Unit = job match {
             |      case Parallel.Jobs(width, children, finish, limits) =>
             |        val chunks = new java.util.ArrayList[scala.Array[Int]]()
             |        var specs = limits
             |        var reading = true
             |        while (reading) specs match {
             |          case List.Cons(c,t) =>
             |            chunks.add(Array(if (c.first.isValidInt) c.first.toInt else 0,
             |              if (c.second.isValidInt) c.second.toInt else 0))
             |            specs = t
             |          case List.Nil() => reading = false
             |        }
             |        val tasks = new java.util.ArrayList[Unit => Eff[E,String]]()
             |        var xs = children
             |        var more = true
             |        while (more) xs match {
             |          case List.Cons(f,t) => tasks.add(f); xs = t
             |          case List.Nil() => more = false
             |        }
             |        val r = _root_.tautic.runtime.AtomicFiles.dispatch(if (width.isValidInt) width.toInt else 0,
             |          tasks, chunks, task => drive(task(Unit.Mk), argv))
             |        val reply = if (r(0) == null) {
             |          var values: List[String] = List.Nil[String]()
             |          var i = r.length - 1
             |          while (i > 0) { values = List.Cons[String](r(i), values); i -= 1 }
             |          Either.Right[String,List[String]](values)
             |        } else Either.Left[String,List[String]](r(0))
             |        drive(finish(reply), argv)
             |    }
             |    $launch""".stripMargin.replace("\n", "\n  ")
        val finish = if (hasRequests(extracted)) "if (_root_.tautic.runtime.HostOps.exitCode != 0) sys.exit(_root_.tautic.runtime.HostOps.exitCode)" else ""
        val failCase = if (io == "Eff")
          """case Eff.Raise(msg) => throw new EffectFailure(msg)"""
        else ""
        s"""  private class EffectFailure(msg: String) extends RuntimeException(msg)
           |  private def access[T](write: Boolean)(body: => T): T = $access
           |  @scala.annotation.tailrec
           |  private def drive$params(prog: $io$params, args: List[String]): A = prog match {
           |    case _ if java.lang.Thread.currentThread().isInterrupted => throw new java.util.concurrent.CancellationException()
           |    case $io.Pure(v) => v
           |    case $io.PrintLine(msg, next) =>
           |      utfOut.println(msg)
           |      drive(next(Unit.Mk), args)
           |    case $io.Print(msg, next) =>
           |      utfOut.print(msg)
           |      utfOut.flush()
           |      drive(next(Unit.Mk), args)
           |    case $io.ReadLine(next) =>
           |      val line = utfIn.readLine()
           |      drive(next(if (line == null) "" else line), args)
           |    case $io.ReadFile(p, next) =>
           |      val res: Option[String] = access(false) { try {
           |        val path = java.nio.file.Paths.get(p)
           |        if (java.nio.file.Files.isRegularFile(path)) Option.Some[String](java.nio.file.Files.readString(path))
           |        else Option.None[String]()
           |      } catch { case scala.util.control.NonFatal(_) => Option.None[String]() } }
           |      drive(next(res), args)
           |    case $io.WriteFile(p, c, next) =>
           |      val ok = access(true) { try {
           |        val path = java.nio.file.Paths.get(p)
           |        scala.Option(path.toAbsolutePath.getParent).foreach(java.nio.file.Files.createDirectories(_))
           |        java.nio.file.Files.writeString(path, c)
           |        Bool.True
           |      } catch { case scala.util.control.NonFatal(_) => Bool.False } }
           |      drive(next(ok), args)
           |    case $io.GetArgs(next) => drive(next(args), args)
           |    $replaceCase
           |    $requestCase
           |    $groupCase
           |    $asyncCase
           |    $localCase
           |    $streamCases
           |    $failCase
           |  }
           |
           |  private def start(args: scala.Array[String]): scala.Unit = {
           |    val argv = args.foldRight[List[String]](List.Nil[String]())((h, t) => List.Cons[String](h, t))
           |    try {
           |      $entry
           |      $finish
           |    } catch {
           |      case e: EffectFailure => utfErr.println("Unhandled Fail effect: " + e.getMessage); sys.exit(1)
           |    }
           |  }""".stripMargin
      } else if (mainDeclOpt.isDefined) {
        s"""  private def start(args: scala.Array[String]): scala.Unit = {
           |    utfOut.println($modName.main)
           |  }""".stripMargin
      } else {
        s"""  private def start(args: scala.Array[String]): scala.Unit = {
           |    println("Compiled verified Tautic module '$modName' (0 axioms).")
           |  }""".stripMargin
      }

    val fullScala =
      s"""$scalaCode
         |
         |object TauticStandaloneMain {
         |  ${if (used.isEmpty) "" else used.mkString(s"import $modName.{", ", ", "}")}
         |  private lazy val utfOut = new java.io.PrintStream(java.lang.System.out, true, java.nio.charset.StandardCharsets.UTF_8)
         |  private lazy val utfErr = new java.io.PrintStream(java.lang.System.err, true, java.nio.charset.StandardCharsets.UTF_8)
         |  private lazy val utfIn = new java.io.BufferedReader(new java.io.InputStreamReader(java.lang.System.in, java.nio.charset.StandardCharsets.UTF_8))
         |$driverBody
         |
         |  // Recursion depth follows the size of the data, so use a large reserved stack.
         |  def main(args: scala.Array[String]): scala.Unit = {
         |    val worker = new java.lang.Thread(null, () => {
         |      try start(args) catch {
         |        case _: StackOverflowError =>
         |          utfErr.println("Error: The recursion depth limit was exceeded")
         |          sys.exit(1)
         |        case e: Throwable =>
         |          e.printStackTrace()
         |          sys.exit(1)
         |      }
         |    }, "main", 1L << 30)
         |    worker.start()
         |    worker.join()
         |  }
         |}
         |""".stripMargin

    val tmpDir = Files.createTempDirectory("tautic-jvm-compile")
    try buildJar(extracted, modName, outputPath, fullScala, tmpDir,
      (if (methods.nonEmpty) List("Digests", "Digests$Keyed") else Nil) ++ JvmCollections.helpers(collections))
    finally {
      val paths = Files.walk(tmpDir)
      try paths.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
      finally paths.close()
    }
  }

  private def buildJar(
    extracted: tautic.extract.ExtractedModule,
    modName: String,
    outputPath: Path,
    fullScala: String,
    tmpDir: Path,
    libraryHelpers: List[String]
  ): Either[String, CompileResult] = {
    val srcFile = tmpDir.resolve(s"$modName.scala")
    val classesDir = tmpDir.resolve("classes")
    Files.createDirectories(classesDir)
    Files.writeString(srcFile, fullScala, StandardCharsets.UTF_8)

    val cp = System.getProperty("java.class.path")
    // The bundled runtime is not necessarily on PATH.
    val java = Paths.get(System.getProperty("java.home"), "bin", "java").toString
    val pb = new ProcessBuilder(
      java, "-cp", cp, "dotty.tools.dotc.Main",
      "-classpath", cp,
      "-d", classesDir.toAbsolutePath.toString,
      srcFile.toAbsolutePath.toString
    )
    pb.redirectErrorStream(true)
    val proc = pb.start()
    val compilerOut = new String(proc.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
    val exit = proc.waitFor()
    if (exit != 0) {
      Left(s"Standalone JVM compilation failed (exit $exit):\n$compilerOut")
    } else {
      val jarPath =
        if (outputPath.toString.endsWith(".jar")) outputPath
        else Paths.get(outputPath.toString + ".jar")
      val manifest = new Manifest()
      manifest.getMainAttributes.put(Attributes.Name.MANIFEST_VERSION, "1.0")
      manifest.getMainAttributes.put(Attributes.Name.MAIN_CLASS, "TauticStandaloneMain")
      // For C functions.
      manifest.getMainAttributes.put(new Attributes.Name("Enable-Native-Access"), "ALL-UNNAMED")
      val jos = new JarOutputStream(new FileOutputStream(jarPath.toFile), manifest)
      try {
        // Include only the host primitive needed by this driver, without the compiler.
        val helpers = (if (usesAtomicFiles(extracted)) List("AtomicFiles") else Nil) ++
          (if (hasRequests(extracted)) List("HostOps", "HostOps$Reply", "Sockets", "Sockets$Failure", "Sockets$Dial", "Programs", "Programs$Failure", "Programs$Reader", "Tls", "Tls$1",
            "ForeignCalls", "ForeignCalls$Refused", "ForeignCalls$Handle", "ForeignCalls$1Out") else Nil) ++
          libraryHelpers
        for (helper <- helpers) {
          val entry = s"tautic/runtime/$helper.class"
          jos.putNextEntry(new JarEntry(entry))
          val in = classOf[tautic.runtime.HostOps].getResourceAsStream("/" + entry)
          try in.transferTo(jos)
          finally in.close()
          jos.closeEntry()
        }
        // For classes that Java has cached, the location of a class is not a valid URL if the path has a space.
        val library = new JarFile(cp.split(File.pathSeparator).map(Paths.get(_).toFile)
          .find(f => f.getName.startsWith("scala-library") && f.getName.endsWith(".jar"))
          .getOrElse(Paths.get(classOf[scala.Option[?]].getProtectionDomain.getCodeSource.getLocation.toURI).toFile))
        try {
          library.stream().filter(e => e.getName.startsWith("scala/") && e.getName.endsWith(".class")).forEach { e =>
            jos.putNextEntry(new JarEntry(e.getName))
            val in = library.getInputStream(e)
            try in.transferTo(jos)
            finally in.close()
            jos.closeEntry()
          }
        } finally library.close()
        val stream = Files.walk(classesDir)
        try {
          val it = stream.iterator()
          while (it.hasNext) {
            val p = it.next()
            if (Files.isRegularFile(p)) {
              val rel = classesDir.relativize(p).toString.replace('\\', '/')
              jos.putNextEntry(new JarEntry(rel))
              jos.write(Files.readAllBytes(p))
              jos.closeEntry()
            }
          }
        } finally {
          stream.close()
        }
      } finally {
        jos.close()
      }
      Right(
        CompileResult(
          "jvm",
          jarPath,
          None,
          extracted.manifest.verifiedProperties.length,
          extracted.manifest.erasedPropositions.length,
          extracted.manifest.isAxiomFree
        )
      )
    }
  }
}
