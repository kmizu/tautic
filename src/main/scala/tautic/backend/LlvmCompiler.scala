package tautic.backend

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path, Paths}
import tautic.extract.Erasure
import tautic.own.OwnershipReport

/** Compiles to a native executable through LLVM IR. The program has to pass the ownership check. */
object LlvmCompiler {
  private val Runtime = List("value", "integer", "text", "system", "io", "collections")

  def runtime: String = Runtime.map { n =>
    scala.util.Using.resource(getClass.getResourceAsStream(s"/tautic/llvm/$n.c"))(in => new String(in.readAllBytes(), StandardCharsets.UTF_8))
  }.mkString("\n")

  private val Hint = "Run `tautic toolchain install` to download one."

  /** The version of a clang that reads the IR, which uses opaque pointers. */
  private[backend] lazy val clang: Either[String, List[String]] = NativeCompiler.detect(NativeToolchain.command.toList :+ List("clang")) match {
    case Some(cmd) =>
      val version = "version (\\d+)".r.findFirstMatchIn(output(cmd :+ "--version")._2).map(_.group(1).toInt)
      if (version.exists(_ >= 15)) Right(cmd) else Left(s"The LLVM backend needs clang 15 or later. $Hint")
    case None => Left(s"The LLVM backend needs clang 15 or later. $Hint")
  }

  private def output(cmd: List[String]): (Int, String) = {
    val p = new ProcessBuilder(cmd*).redirectErrorStream(true).start()
    val log = new String(p.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
    (p.waitFor(), log)
  }

  /** `flags` are passed to clang, for example to count blocks with `-DTAUT_CHECK`.
    * `debug` keeps the code as written and adds the information for a debugger.
    * `narrow` is for tests, see [[LlvmEmitter]]. */
  def compile(file: Path, searchPaths: List[Path], out: Path, options: Erasure.ExtractionOptions,
              flags: List[String] = Nil, debug: Boolean = false, narrow: Boolean = false): Either[String, CompileResult] =
    for {
      cmd <- clang
      program <- OwnershipReport.compile(file, searchPaths, options).left.map(_.map(d =>
        d.formatHuman(scala.util.Try(Files.readString(Path.of(d.span.file))).toOption)).mkString("\n"))
      module = program.module
      info = Option.when(debug)(new LlvmDebug(module, program.positions, program.site, file))
      ir <- try Right(new LlvmEmitter(module, program.defs, program.site, info, narrow).emit()) catch { case e: LlvmEmitter.Unsupported => Left(e.getMessage) }
      result <- {
        val windows = System.getProperty("os.name", "").toLowerCase.contains("win")
        val exe = if (windows && !out.toString.toLowerCase.endsWith(".exe")) Paths.get(s"$out.exe") else out
        val ll = Paths.get(s"$out.ll")
        val c = Files.createTempFile("tautic-runtime", ".c")
        try {
          Files.writeString(ll, ir)
          Files.writeString(c, runtime)
          val threads = if (windows) Nil else List("-pthread")
          val libraries = if (windows) List("-lshell32") else Nil
          val runtimeInput = List("-x", "c", "-std=c11", "-D_GNU_SOURCE", "-fno-strict-aliasing", c.toString)
          val (exit, log) =
            if (!debug) {
              // The program is linked into the runtime before the optimization, so that small
              // functions of the runtime are inlined.
              val bc = Files.createTempFile("tautic-program", ".bc")
              try output(cmd ++ List("-O2", "-Xclang", "-disable-llvm-passes", "-Wno-override-module", "-c", "-emit-llvm",
                  ll.toString, "-o", bc.toString)) match {
                case (0, _) => output(cmd ++ threads ++ List("-O2") ++ flags ++
                  List("-Xclang", "-mlink-bitcode-file", "-Xclang", bc.toString) ++ runtimeInput ++ List("-o", exe.toString) ++ libraries)
                case failed => failed
              } finally Files.deleteIfExists(bc)
            }
            else {
              // The runtime is optimized and has no line numbers, so that a debugger steps over it.
              val o = Files.createTempFile("tautic-runtime", ".o")
              try output(cmd ++ threads ++ List("-O2") ++ flags ++ List("-c") ++ runtimeInput ++ List("-o", o.toString)) match {
                case (0, _) => output(cmd ++ threads ++ List("-O0", "-g", "-Wno-override-module") ++ flags ++
                  List(ll.toString, o.toString, "-o", exe.toString) ++ libraries)
                case failed => failed
              } finally Files.deleteIfExists(o)
            }
          if (exit != 0) Left(s"clang failed (exit $exit):\n$log")
          else Right(CompileResult("llvm", exe, None, module.manifest.verifiedProperties.size,
            module.manifest.erasedPropositions.size, module.manifest.isAxiomFree))
        } finally Files.deleteIfExists(c)
      }
    } yield result
}
