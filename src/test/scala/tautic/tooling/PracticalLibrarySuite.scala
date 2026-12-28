package tautic.tooling

import java.nio.file.{Files, Paths}
import java.nio.charset.StandardCharsets.UTF_8
import munit.FunSuite
import tautic.backend.{LlvmCompiler, NativeCompiler}
import tautic.runtime.{Runner, RuntimeHost}
import tautic.elab.{ElabEnv, Elaborator}

class PracticalLibrarySuite extends FunSuite {
  private val paths = ProjectTooling.resolveSearchPaths()
  private val report = Paths.get("examples/SalesReport.taut")

  for ((name, count) <- List("SalesReport" -> 6, "StockCheck" -> 5)) {
    test(s"$name passes strict, total and isolated input/output tests") {
      val cases = AppTests.run(Paths.get(s"examples/$name.taut"), paths, strict = true, total = true)
        .fold(e => fail(e), identity)
      assertEquals(cases.size, count)
      cases.foreach(c => assert(c.errors.isEmpty, c.toString))
    }
  }

  test("CSV windows preserve CRLF, quote escapes, Unicode, and global offsets") {
    val env = Elaborator.checkFile(report, ElabEnv(searchPaths = paths)).fold(d => fail(d.formatHuman()), identity)
    val header = "date,amount,shop\n2024-03-01,0.01,"
    val settings = "since=2024-02-29"
    def run(input: String): String = {
      val out = new StringBuilder
      val host = RuntimeHost(Nil, () => "", s => out.append(s), s => out.append(s),
        p => Map("report.conf" -> settings, "sales.csv" -> input).get(p),
        (_, _) => fail("unexpected file write"))
      Runner.runEnv(env.kernelEnv, host).fold(e => fail(e), identity)
      out.result()
    }
    val prefix = "🍎" * (2047 - header.length)
    assertEquals(run(header + prefix + "\r\n2024-03-02,0.04," + prefix),
      "\"shop\",\"total\"\r\n\"" + prefix + "\",\"0.05\"")
    val quoted = "a" * (2046 - header.length)
    assertEquals(run(header + "\"" + quoted + "\"\"b\""),
      "\"shop\",\"total\"\r\n\"" + quoted + "\"\"b\",\"0.01\"")
    assertEquals(run(header + prefix + "a\""), "error: invalid CSV quote at offset 2048")
  }

  test("standalone sales report aggregates 5000 records and preserves exact amounts") {
    assume(LlvmCompiler.clang.isRight, "requires clang")
    val dir = Files.createTempDirectory("tautic sales ")
    try {
      val app = NativeCompiler.compile(report, paths, dir.resolve("sales"),
        strict = true, total = true).fold(e => fail(e), identity).outputPath
      Files.writeString(dir.resolve("report.conf"), "since=2024-02-29")
      Files.writeString(dir.resolve("sales.csv"), "date,shop,amount\n" + "2024-03-01,store,1.20\n" * 5000)
      val proc = new ProcessBuilder(app.toAbsolutePath.toString)
        .directory(dir.toFile).redirectErrorStream(true).start()
      val output = new String(proc.getInputStream.readAllBytes(), UTF_8).trim
      assertEquals(proc.waitFor(), 0, output.take(500))
      assertEquals(output, "\"shop\",\"total\"\r\n\"store\",\"6000.00\"")
    } finally {
      scala.util.Using.resource(Files.walk(dir)) { files =>
        files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
      }
    }
  }
}
