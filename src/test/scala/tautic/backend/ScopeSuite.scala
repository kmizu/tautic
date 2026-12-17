package tautic.backend

import java.nio.file.{Files, Paths}
import java.nio.charset.StandardCharsets.UTF_8
import java.util.concurrent.{CountDownLatch, TimeUnit}
import java.util.concurrent.atomic.AtomicInteger
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{AtomicFiles, Runner, RuntimeHost}

class ScopeSuite extends FunSuite {
  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val source = Paths.get("examples/ParallelRead.taut")

  test("unfinished, double joined and overfilled scopes and missing capabilities are rejected") {
    val prefix = "import Prelude.*\nimport Effect.*\nimport Scope.*\n"
    val one = """ReadScope.First(ReadScope.Begin, "a")"""
    val both = s"""ReadScope.Second($one, "b")"""
    val joined = s"ReadScope.Join($both)"
    def run(scope: String) = s"def bad: Eff[EffAdd[Async, FileSys], Option[Pair[String, String]]] = { runScope[EffAdd[Async, FileSys]]($scope) }"
    for (body <- List(run(one), run(both), run(s"ReadScope.Join($joined)"),
        run(s"""ReadScope.Join(ReadScope.Second($both, "c"))"""),
        s"def bad: Eff[Async, Option[Pair[String, String]]] = { runScope[Async]($joined) }",
        s"def bad: Eff[FileSys, Option[Pair[String, String]]] = { runScope[FileSys]($joined) }")) {
      val d = Elaborator.checkSource("Bad.taut", prefix + body, ElabEnv(searchPaths = paths))
        .left.toOption.getOrElse(fail(body))
      assert(Set("E042", "E066").contains(d.code), d.formatHuman())
    }
    Elaborator.checkSource("Good.taut", prefix + run(joined), ElabEnv(searchPaths = paths))
      .fold(d => fail(d.formatHuman()), identity)
  }

  test("both children overlap, sibling cancellation and cleanup precede return") {
    val slowReady = new CountDownLatch(1)
    val closed = new AtomicInteger()
    val stopped = new AtomicInteger()
    val result = AtomicFiles.readBoth("slow", "bad", path => {
      try {
        if (path == "slow") {
          // Cancellation may arrive as soon as the failing reader returns.
          // Signal readiness only inside the interruptible region we measure.
          try {
            slowReady.countDown()
            Thread.sleep(10000)
          } catch { case _: InterruptedException => stopped.incrementAndGet() }
        } else assert(slowReady.await(5, TimeUnit.SECONDS))
        null
      } finally closed.incrementAndGet()
    })
    assert(result == null)
    assertEquals((closed.get(), stopped.get()), (2,1))
  }

  test("parent interruption cancels both readers, joins and restores the interrupt bit") {
    val entered = new CountDownLatch(2)
    val closed = new AtomicInteger()
    val restored = new AtomicInteger()
    val parent = new Thread(() => {
      val result = AtomicFiles.readBoth("a", "b", _ => {
        entered.countDown()
        try Thread.sleep(10000)
        catch { case _: InterruptedException => () }
        finally closed.incrementAndGet()
        null
      })
      if (result == null && Thread.currentThread().isInterrupted && closed.get() == 2) restored.set(1)
    })
    parent.start()
    assert(entered.await(5, TimeUnit.SECONDS))
    parent.interrupt()
    parent.join(5000)
    assertEquals(restored.get(), 1)
  }

  test("CLI argument binding, ordered UTF-8 results and no partial output across drivers") {
    val dir = Files.createTempDirectory("tautic-pair")
    try {
      val env = Elaborator.checkFile(source, ElabEnv(searchPaths = paths)).fold(d => fail(d.formatHuman()), identity)
      val left = Files.writeString(dir.resolve("left"), "あ😀")
      val right = Files.writeString(dir.resolve("right"), "B")
      val commands = List(CompileBackend.Jvm, CompileBackend.Native)
        .filter(b => b == CompileBackend.Jvm || NativeCompiler.detectCCompiler().isDefined)
        .map { b =>
          val exe = NativeCompiler.compile(source, paths, dir.resolve("pair"), b).fold(e => fail(e), identity).outputPath
          if (b == CompileBackend.Jvm) List("java", "-jar", exe.toString) else List(exe.toString)
        }
      def verify(a: String, b: String, expected: Option[String]): Unit = {
        val argv = List(a,b)
        val want = expected.fold((1, "", "Unhandled Fail effect: Read group failed"))(s => (0,s,""))
        val out = new StringBuilder
        val host = RuntimeHost.live(argv).copy(printLine = s => out.append(s))
        val got = Runner.runEnv(env.kernelEnv, host).fold(e => (1,out.toString,e), _ => (0,out.toString,""))
        assertEquals(got, want)
        for (cmd <- commands) {
          val p = new ProcessBuilder((cmd ++ argv)*).start()
          val stdout = new String(p.getInputStream.readAllBytes(), UTF_8).trim
          val stderr = new String(p.getErrorStream.readAllBytes(), UTF_8).trim
          assertEquals((p.waitFor(), stdout, stderr), want)
        }
      }
      verify(left.toString, right.toString, Some("あ😀|B"))
      verify(right.toString, left.toString, Some("B|あ😀"))
      Files.writeString(left, "")
      verify(left.toString, right.toString, Some("|B"))
      Files.write(left, Array[Byte](-1))
      verify(left.toString, right.toString, None)
      Files.delete(left)
      verify(left.toString, right.toString, None)
      verify(right.toString, left.toString, None)
    } finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
      finally files.close()
    }
  }
}
