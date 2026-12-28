package tautic.backend

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path, Paths}
import tautic.extract.Erasure
import tautic.own.OwnershipReport

/** Compiles to a native executable through LLVM IR. The program has to pass the ownership check. */
object LlvmCompiler {
  private val Runtime = List("value", "integer", "text", "system", "io", "tls", "net", "collections", "bytes", "hash", "float", "foreign", "process")

  def runtime: String = Runtime.map { n =>
    scala.util.Using.resource(getClass.getResourceAsStream(s"/tautic/llvm/$n.c"))(in => new String(in.readAllBytes(), StandardCharsets.UTF_8))
  }.mkString("\n")

  private val Hint = "Run `tautic toolchain install` to download one."

  /** The version of a clang that reads the IR, which uses opaque pointers. */
  private[tautic] lazy val clang: Either[String, List[String]] = NativeToolchain.command.toRight("").orElse(systemClang)

  private def systemClang: Either[String, List[String]] = NativeCompiler.detect(List(List("clang"), NativeCompiler.LlvmOnWindows)) match {
    case Some(cmd) =>
      val version = "version (\\d+)".r.findFirstMatchIn(output(cmd :+ "--version")._2).map(_.group(1).toInt)
      if (version.exists(_ >= 15)) Right(cmd) else Left(s"Compiling a program needs clang 15 or later. $Hint")
    case None => Left(s"Compiling a program needs clang 15 or later. $Hint")
  }

  private def output(cmd: List[String]): (Int, String) = {
    val p = new ProcessBuilder(cmd*).redirectErrorStream(true).start()
    val log = new String(p.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
    (p.waitFor(), log)
  }

  /** Compiles the C runtime on another thread while the program is checked. */
  private final class RuntimeObject(cmd: List[String]) {
    private val source = Files.createTempFile("tautic-runtime", ".c")
    private val out = Files.createTempFile("tautic-runtime", ".o")
    private var result: Either[Throwable, (Int, String)] = Right((1, ""))
    private val worker = new Thread(() => result = scala.util.Try {
      Files.writeString(source, runtime)
      output(cmd ++ List("-x", "c", "-std=c11", "-D_GNU_SOURCE", "-fno-strict-aliasing", "-c", source.toString, "-o", out.toString))
    }.toEither, "tautic-runtime")
    worker.start()

    def await(): (Path, (Int, String)) = {
      worker.join()
      (out, result.fold(e => throw e, identity))
    }
    def delete(): Unit = {
      worker.join()
      Files.deleteIfExists(source)
      Files.deleteIfExists(out)
    }
  }

  /** `flags` are passed to clang, for example to count blocks with `-DTAUT_CHECK`.
    * `debug` keeps the code as written and adds the information for a debugger.
    * `dev` skips the optimization of the program, which takes most of the time of clang.
    * `narrow` is for tests, see [[LlvmEmitter]]. */
  def compile(file: Path, searchPaths: List[Path], out: Path, options: Erasure.ExtractionOptions,
              flags: List[String] = Nil, debug: Boolean = false, narrow: Boolean = false,
              dev: Boolean = false): Either[String, CompileResult] =
    clang.flatMap { cmd =>
      val windows = System.getProperty("os.name", "").toLowerCase.contains("win")
      val mac = System.getProperty("os.name", "").toLowerCase.contains("mac")
      val base = cmd ++ (if (windows) Nil else List("-pthread")) ++ flags
      // With `debug`, the runtime is optimized and has no line numbers, so that a debugger steps over it.
      val runtime = new RuntimeObject(base ++ List("-O2") ++
        (if (debug || dev) Nil else List("-Xclang", "-disable-llvm-passes", "-emit-llvm")))
      try for {
        program <- OwnershipReport.compile(file, searchPaths, options).left.map(_.map(d =>
          d.formatHuman(scala.util.Try(Files.readString(Path.of(d.span.file))).toOption)).mkString("\n"))
        module = program.module
        info = Option.when(debug)(new LlvmDebug(module, program.positions, program.site, file))
        emitter = new LlvmEmitter(module, program.defs, program.site, info, narrow, program.fast)
        ir <- try Right(emitter.emit()) catch { case e: LlvmEmitter.Unsupported => Left(e.getMessage) }
        result <- {
          val exe = if (windows && !out.toString.toLowerCase.endsWith(".exe")) Paths.get(s"$out.exe") else out
          val ll = Paths.get(s"$out.ll")
          Files.writeString(ll, ir)
          val link = List("-Wno-override-module", ll.toString, "-o", exe.toString) ++ (if (windows) List("-lshell32", "-lws2_32", "-ladvapi32", "-lsecur32", "-lcrypt32", "-lncrypt", "-lbcrypt") else if (mac) Nil else List("-ldl")) ++
            emitter.foreign.flags(windows)
          val (exit, log) = runtime.await() match {
            case (o, (0, _)) =>
              // The functions of the runtime that the program needs join its module before the
              // optimization, so that small ones are inlined. The others cost no time.
              output(base ++ (if (debug) List("-O0", "-g", o.toString) else if (dev) List("-O0", o.toString) else List("-O2", "-Xclang", "-mlink-builtin-bitcode", "-Xclang", o.toString)) ++ link)
            case (_, failed) => failed
          }
          val called = emitter.foreign.flags(windows)
          val hint = if (called.isEmpty) "" else s"\nThe program calls C functions, so the linker needs ${called.mkString(" ")}. " +
            s"Install the development files of a missing library, or name their folder in ${if (windows) "LIB" else "LIBRARY_PATH"}."
          if (exit != 0) Left(s"clang failed (exit $exit):\n$log$hint")
          else Right(CompileResult("llvm", exe, module.manifest.verifiedProperties.size,
            module.manifest.erasedPropositions.size, module.manifest.isAxiomFree))
        }
      } yield result
      finally runtime.delete()
    }
}
