package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, Paths}
import java.util.concurrent.TimeUnit
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.Term
import tautic.runtime.{AtomicFiles, Runner, RuntimeHost}
import tautic.verify.{GraphChecker, GraphCheckMode}

class StreamAndConcurrencySuite extends FunSuite {
  override val munitTimeout = scala.concurrent.duration.DurationInt(180).seconds
  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val sum = Paths.get("examples/StreamSum.taut")
  private val counter = Paths.get("examples/ConcurrentCounter.taut")
  private def checked(path: Path) = Elaborator.checkFile(path, ElabEnv(searchPaths = paths))
    .fold(d => fail(d.formatHuman()), identity)
  private lazy val writers = checked(counter)
  private def workspace(f: Path => Unit): Unit = {
    val dir = Files.createTempDirectory("tautic-stream")
    try f(dir)
    finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
      finally files.close()
    }
  }
  private def build(dir: Path, source: Path, backend: CompileBackend): List[String] = {
    val path = NativeCompiler.compile(source, paths, dir.resolve("app"), backend).fold(e => fail(e), identity).outputPath
    if (backend == CompileBackend.Jvm) List("java", "-jar", path.toString) else List(path.toString)
  }
  private def finish(p: Process): (Int, String, String) = {
    if (!p.waitFor(20, TimeUnit.SECONDS)) {
      p.destroyForcibly().waitFor()
      fail("program did not terminate")
    }
    (p.exitValue(), new String(p.getInputStream.readAllBytes(), UTF_8).trim,
      new String(p.getErrorStream.readAllBytes(), UTF_8).trim)
  }

  test("new operations require FileSys and simulations check without partial definitions") {
    for ((call, ty) <- List(
        """compareReplace[Console]("x", "0", "1")""" -> "Bool",
        """foldLines[Console]("x", "", (a: String) => (l: String) => Option.Some[String](a))""" -> "String")) {
      val src = s"import Prelude.*\nimport Effect.*\ndef bad: Option[$ty] + Console! = { $call }"
      val result = Elaborator.checkSource("Bad.taut", src, ElabEnv(searchPaths = paths))
      assertEquals(result.left.toOption.map(_.code), Some("E066"))
    }
    for (env <- List(writers, checked(sum))) {
      assert(env.kernelEnv.allAxiomsUsed.isEmpty && env.kernelEnv.allPartialDefs.isEmpty)
      assert(env.kernelEnv.defs("effWPBoundedSound").isProperty)
    }
  }

  test("reader closes immediately on callback cancellation and exception") {
    workspace { dir =>
      val p = Files.writeString(dir.resolve("numbers"), "1\nstop\n3\n")
      var seen = List.empty[String]
      val result = AtomicFiles.foldLines(p.toString, "", (acc, line) => {
        seen = seen :+ line
        if (line == "stop") null else acc + line
      })
      assert(result == null)
      assertEquals(seen, List("1", "stop"))
      intercept[IllegalStateException] {
        AtomicFiles.foldLines(p.toString, "", (_, _) => throw new IllegalStateException())
      }
      Files.delete(p)
    }
  }

  test("three runners fold 100000 rows, reject a bad row without partial output and handle EOF") {
    workspace { dir =>
      val data = dir.resolve("input")
      val env = checked(sum)
      val commands = List(CompileBackend.Jvm, CompileBackend.Native)
        .filter(b => b == CompileBackend.Jvm || NativeCompiler.detectCCompiler().isDefined)
        .map(b => build(dir, sum, b))
      def verify(value: Option[String]): Unit = {
        val expected = value.fold((1, "", "Unhandled Fail effect: Read failed or invalid number"))(s => (0, s, ""))
        for (cmd <- commands) assertEquals(finish(new ProcessBuilder((cmd :+ data.toString)*).start()), expected)
        val out = new StringBuilder
        val host = RuntimeHost.live(List(data.toString)).copy(printLine = s => out.append(s))
        val actual = Runner.runEnv(env.kernelEnv, host).fold(e => (1, out.toString, e), _ => (0, out.toString, ""))
        assertEquals(actual, expected)
      }
      verify(None)
      Files.writeString(data, "")
      verify(Some("0"))
      Files.writeString(data, "1\r\n" * 100000)
      verify(Some("100000"))
      Files.writeString(data, "1\n" * 10000 + "stop\n1")
      verify(None)
      Files.writeString(data, "9223372036854775808\n2")
      verify(Some("9223372036854775810"))
      Files.write(data, Array[Byte](49, 10, -1))
      verify(None)
      Files.delete(data)
    }
  }

  test("plain replacement loses an update, guarded model closes all interleavings") {
    def report(name: String) = GraphChecker.checkMachine(writers, Some("Writers"),
      GraphCheckMode.Always(Term.Const(name)), exhaustive = true).fold(e => fail(e), identity)
    assertEquals(report("unsafePreserved").violationTrace, Some(List("start(false)", "readA", "readB", "saveA", "saveB")))
    val safe = report("safePreserved")
    assertEquals((safe.status, safe.coverage, safe.statesExplored, safe.transitionsExplored),
      ("pass", "exhaustive", 24, 144))
  }

  test("stale snapshots retry once across processes and leave a reusable lock") {
    workspace { dir =>
      val jvm = build(dir, counter, CompileBackend.Jvm)
      val native = NativeCompiler.detectCCompiler().map(_ => build(dir, counter, CompileBackend.Native))
      val p = dir.resolve("count")
      for (cmds <- List(List(jvm, jvm)) ++ native.toList.flatMap(c => List(List(c,c), List(jvm,c)))) {
        Files.writeString(p, "0")
        val procs = cmds.map(cmd => new ProcessBuilder((cmd ++ List(p.toString, "0"))*).start())
        assertEquals(procs.map(finish).sortBy(_._2), List((0, "Committed 1", ""), (0, "Retried 2", "")))
        assertEquals(Files.readString(p), "2")
        val out = new StringBuilder
        val host = RuntimeHost.live(List(p.toString, "1")).copy(printLine = s => out.append(s))
        assertEquals(Runner.runEnv(writers.kernelEnv, host), Right("()"))
        assertEquals(out.toString, "Retried 3")
        assertEquals(Files.readString(p), "3")
      }
      Files.delete(p)
      assertEquals(AtomicFiles.compareReplace(p.toString, "3", "4"), -1)
      Files.writeString(p, "3")
      assertEquals(AtomicFiles.compareReplace(p.toString, "3", "4"), 1)
      assertEquals(dir.toFile.list().count(_.endsWith(".tmp")), 0)
    }
  }
}
