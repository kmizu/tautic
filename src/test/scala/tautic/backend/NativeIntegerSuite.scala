package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Paths}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{Runner, RuntimeHost}

class NativeIntegerSuite extends FunSuite {
  test("interpreter, JAR and native agree on arbitrary precision and code point boundaries") {
    assume(NativeCompiler.detectCCompiler().isDefined, "requires a C compiler")
    val min = "-9223372036854775808z"
    val max = "9223372036854775807z"
    val cases = List(
      min, max, "9223372036854775808z", "-9223372036854775809z",
      s"$max + 1z", s"$min + (-1z)", s"$min - 1z", s"$max - (-1z)", s"$min - ($min)",
      s"$max * 2z", s"($min) * (-1z)", s"($min) * 1z", s"($min) * 0z",
      s"($min) / (-1z)", s"($min) % (-1z)", s"bigIntMod($min, -1z)", s"bigIntMod(-1z, $min)",
      "(-7z) / 3z", "(-7z) % 3z", "bigIntMod(-7z, -3z)", "7z / 0z", "7z % 0z", "bigIntMod(7z, 0z)",
      """strToBigInt("9223372036854775808")""", """strToBigInt("-9223372036854775808")""",
      """strToBigInt("-9223372036854775809")""", """strToBigInt("123x")""", """-strToBigInt("-9223372036854775808")"""
    )
    val a = "1867829336278937836701905782367847591023478590123784z"
    val b = "39861275451239846031875z"
    val numbers = cases ++ List(
      s"$a * $b", s"(-$a) / $b", s"(-$a) % (-$b)", s"bigIntMod(-$a, -$b)",
      s"bigIntMod(-$a, $a)", s"$a - $b", s"$b - $a", s"($a * $b) / $a",
      s"$a / 0z", s"if ($a < $b) 1z else 2z", s"if (($a + $b) - $b == $a) 1z else 0z",
      """strLen("")""", """strLen("あ😀")""", """strIndexOf("あ😀x", "x")""",
      """strIndexOf("あ😀", "a")""", """strIndexOf("あ😀", "")""")
    val expressions = numbers.map(n => s"bigIntToString($n)") ++ List(
      """strSlice("あ😀x", 1z, 2z)""", """strSlice("あ😀x", 2z, 1z)""",
      s"""strSlice("あ😀x", -$a, $a)""", """strSlice("", 0z, 1z)""")
    val separator = " ++ \"|\" ++ "
    val blocks = expressions.grouped(6).toList.zipWithIndex
    val helpers = blocks.map((xs, i) => s"def part$i: String = { " + xs.mkString(separator) + " }").mkString("\n")
    val source = "import Prelude.*\nimport String.*\n" + helpers + "\ndef main: String = { " +
      blocks.map((_, i) => s"part$i").mkString(separator) + " ++ \"!\" }"
    val paths = List(Paths.get("."), Paths.get("stdlib"))
    val dir = Files.createTempDirectory("tautic-native-z")
    try {
      val file = Files.writeString(dir.resolve("Boundaries.taut"), source)
      val env = Elaborator.checkFile(file, ElabEnv(searchPaths = paths)).fold(d => fail(d.formatHuman()), identity)
      val host = RuntimeHost.live(Nil).copy(printLine = _ => ())
      val expected = Runner.runEnv(env.kernelEnv, host).fold(e => fail(e), identity)
      assert(expected.endsWith("|0|2|2|-1|0|😀||あ😀x|!"), expected)
      for (backend <- List(CompileBackend.Native, CompileBackend.Jvm)) {
        val exe = NativeCompiler.compile(file, paths, dir.resolve("boundaries"), backend)
          .fold(e => fail(e), identity).outputPath
        val cmd = if (backend == CompileBackend.Native) List(exe.toString) else List("java", "-jar", exe.toString)
        val p = new ProcessBuilder(cmd*).redirectErrorStream(true).start()
        val out = new String(p.getInputStream.readAllBytes(), UTF_8).trim
        assertEquals((p.waitFor(), out), (0, expected), backend.toString)
      }
    } finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
      finally files.close()
    }
  }
}
