package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

object StandaloneBackends {
  /** Every backend that builds a program for this machine. */
  lazy val all: List[CompileBackend] = Option.when(LlvmCompiler.clang.isRight)(CompileBackend.Llvm).toList
  if (sys.env.get("TAUTIC_REQUIRE_NATIVE").contains("true")) assert(all.nonEmpty, "clang 15 is required")

  /** What a program prints when it is compiled and run. */
  def output(source: String, paths: List[Path]): String = {
    val dir = Files.createTempDirectory("tautic-output")
    try {
      val file = Files.writeString(dir.resolve("Program.taut"), source)
      val exe = NativeCompiler.compile(file, paths, dir.resolve("program"))
        .fold(e => throw new AssertionError(e), _.outputPath)
      val p = new ProcessBuilder(exe.toString).redirectErrorStream(true).start()
      val out = new String(p.getInputStream.readAllBytes(), UTF_8).replace("\r\n", "\n").trim
      if (p.waitFor() != 0) throw new AssertionError(s"The program failed:\n$out")
      out
    } finally scala.util.Using.resource(Files.walk(dir)) { files =>
      files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
    }
  }
}
