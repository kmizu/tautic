package tautic.backend

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path, Paths}
import tautic.extract.Erasure
import tautic.own.OwnershipReport

/** Compiles to a native executable through LLVM IR. The program has to pass the ownership check. */
object LlvmCompiler {
  private val Runtime = List("value", "integer", "text", "system", "io")

  def runtime: String = Runtime.map { n =>
    scala.util.Using.resource(getClass.getResourceAsStream(s"/tautic/llvm/$n.c"))(in => new String(in.readAllBytes(), StandardCharsets.UTF_8))
  }.mkString("\n")

  /** The version of a clang that reads the IR, which uses opaque pointers. */
  private[backend] lazy val clang: Either[String, List[String]] = NativeCompiler.detect(List(List("clang"))) match {
    case Some(cmd) =>
      val version = "version (\\d+)".r.findFirstMatchIn(output(cmd :+ "--version")._2).map(_.group(1).toInt)
      if (version.exists(_ >= 15)) Right(cmd) else Left("The LLVM backend needs clang 15 or later.")
    case None => Left("The LLVM backend needs clang 15 or later in PATH.")
  }

  private def output(cmd: List[String]): (Int, String) = {
    val p = new ProcessBuilder(cmd*).redirectErrorStream(true).start()
    val log = new String(p.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
    (p.waitFor(), log)
  }

  /** `flags` are passed to clang, for example to count blocks with `-DTAUT_CHECK`. */
  def compile(file: Path, searchPaths: List[Path], out: Path, options: Erasure.ExtractionOptions,
              flags: List[String] = Nil): Either[String, CompileResult] =
    for {
      cmd <- clang
      program <- OwnershipReport.compile(file, searchPaths, options).left.map(_.map(d =>
        d.formatHuman(scala.util.Try(Files.readString(Path.of(d.span.file))).toOption)).mkString("\n"))
      (module, defs) = program
      ir <- try Right(new LlvmEmitter(module, defs).emit()) catch { case e: LlvmEmitter.Unsupported => Left(e.getMessage) }
      result <- {
        val windows = System.getProperty("os.name", "").toLowerCase.contains("win")
        val exe = if (windows && !out.toString.toLowerCase.endsWith(".exe")) Paths.get(s"$out.exe") else out
        val ll = Paths.get(s"$out.ll")
        val c = Files.createTempFile("tautic-runtime", ".c")
        try {
          Files.writeString(ll, ir)
          Files.writeString(c, runtime)
          val (exit, log) = output(cmd ++ (if (windows) Nil else List("-pthread")) ++
            List("-O2", "-Wno-override-module") ++ flags ++ List(ll.toString, "-x", "c", "-std=c11", "-D_GNU_SOURCE", c.toString, "-o", exe.toString) ++
            (if (windows) List("-lshell32") else Nil))
          if (exit != 0) Left(s"clang failed (exit $exit):\n$log")
          else Right(CompileResult("llvm", exe, None, module.manifest.verifiedProperties.size,
            module.manifest.erasedPropositions.size, module.manifest.isAxiomFree))
        } finally Files.deleteIfExists(c)
      }
    } yield result
}
