package tautic.backend

import java.nio.file.{Files, Paths}
import java.nio.charset.StandardCharsets.UTF_8
import java.util.concurrent.TimeUnit
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{AtomicFiles, Runner, RuntimeHost}

class GroupSuite extends FunSuite {
  override val munitTimeout = 120.seconds
  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val source = Paths.get("examples/AsyncStreams.taut")

  test("ownership regions reject stale paths, missing releases, aliases and captures") {
    def check(s: String) = Elaborator.checkSource("Owned.taut",
      "import Prelude.*\ndef transfer(flag: Bool): String = { withOwner(\"hi\", (x: String) => {\n" +
        s + "\n}) }", ElabEnv(searchPaths = paths))
    val move = "val y = move(x)\n"
    val cases = List(
      move + "release(x)",
      move + "val z = move(x)\nrelease(z)",
      move + "val z = borrow(x, (r: String) => strLen(r))\nrelease(y)",
      "val z = borrow(x, (r: String) => { val y = move(x)\nstrLen(r) })\nrelease(x)",
      "val z = borrow(x, (r: String) => { val fn = (s: String) => strLen(r)\nfn(r) })\nrelease(x)",
      "val z = borrow(x, (r: String) => { val alias = r\nval f = (s: String) => strLen(alias)\nf(r) })\nrelease(x)",
      "val z = borrow(x, (r: String) => strLen(withOwner(r, (y: String) => release(y))))\nrelease(x)",
      "val z = (s: String) => x\nrelease(x)",
      "val z = x\nrelease(x)",
      "if (flag) release(x) else x",
      "if (flag) release(x) else { val y = move(x)\nrelease(x) }",
      "flag match { case Bool.True => release(x) case Bool.False => x }")
    for (s <- cases) assertEquals(check(s).left.toOption.map(_.code), Some("E095"), s)
    check("if (flag) release(x) else { " + move + "release(y) }").fold(d => fail(d.formatHuman()), identity)
  }

  test("parent interruption wakes producers waiting for space and joins them") {
    val path = Files.createTempFile("cancel-group", ".txt")
    try {
      Files.writeString(path, "row\n" * 5000)
      val ready = new java.util.concurrent.CountDownLatch(1)
      val finished = new java.util.concurrent.atomic.AtomicBoolean()
      val parent = new Thread(() => {
        val inputs = java.util.Collections.nCopies(7, path.toString)
        val result = AtomicFiles.streamGroup(inputs, 3, "", (acc, _) => {
          ready.countDown()
          try Thread.sleep(10000)
          catch { case _: InterruptedException => Thread.currentThread().interrupt() }
          acc
        })
        finished.set(result(1) == "cancel" && Thread.currentThread().isInterrupted)
      })
      parent.start()
      assert(ready.await(5, TimeUnit.SECONDS))
      parent.interrupt()
      parent.join(5000)
      assert(finished.get())
    } finally Files.deleteIfExists(path)
  }

  test("multiple waves, invalid UTF-8, oversize line, missing path and consumer cancellation") {
    val env = Elaborator.checkFile(source, ElabEnv(searchPaths = paths)).fold(d => fail(d.formatHuman()), identity)
    val dir = Files.createTempDirectory("group")
    try {
      val a = Files.writeString(dir.resolve("one"), "1\r\n" * 1000)
      val b = Files.writeString(dir.resolve("two"), "2")
      val c = dir.resolve("third")
      val commands = List(CompileBackend.Jvm, CompileBackend.Native)
        .filter(b => b == CompileBackend.Jvm || NativeCompiler.detectCCompiler().isDefined)
        .map { b =>
          val exe = NativeCompiler.compile(source, paths, dir.resolve("group"), b).fold(e => fail(e), identity).outputPath
          if (b == CompileBackend.Jvm) List("java","-jar",exe.toString) else List(exe.toString)
        }
      def verify(files: List[java.nio.file.Path], out: String, failure: String = ""): Unit = {
        val argv = files.map(_.toString)
        val want = if (failure.isEmpty) (0,out,"") else (1,"","Unhandled Fail effect: " + failure)
        val text = new StringBuilder
        val host = RuntimeHost.live(argv).copy(printLine = s => text.append(s))
        assertEquals(Runner.runEnv(env.kernelEnv, host).fold(e => (1,text.toString,e), _ => (0,text.toString,"")), want)
        for (cmd <- commands) {
          val proc = new ProcessBuilder((cmd ++ argv)*).start()
          if (!proc.waitFor(15, TimeUnit.SECONDS)) {
            proc.destroyForcibly().waitFor()
            fail("join timed out")
          }
          val stdout = new String(proc.getInputStream.readAllBytes(), UTF_8).trim
          val stderr = new String(proc.getErrorStream.readAllBytes(), UTF_8).trim
          assertEquals((proc.exitValue(), stdout, stderr), want)
        }
      }
      verify(Nil,"0")
      verify(List(a,b,a,b,b,b,a),"3008")
      verify(List(a,c,b,a),"","read:" + c)
      Files.writeString(c, "x")
      verify(List(c,a,a),"","stop:" + c)
      Files.write(c,Array[Byte](-1))
      verify(List(b,c),"","read:" + c)
      Files.writeString(c, "1" * 65537)
      verify(List(c,a),"","line:" + c)
      Files.writeString(c, "3")
      val inputs = java.util.List.of(b.toString,c.toString,b.toString)
      for (n <- List(0,65))
        assertEquals(AtomicFiles.streamGroup(inputs,n,"",_ + _)(1), "width")
      assertEquals(AtomicFiles.streamGroup(inputs,2,"",_ + _)(0), "232")
      intercept[IllegalStateException] {
        AtomicFiles.streamGroup(java.util.List.of(a.toString,a.toString),2,"",(_,_) => throw new IllegalStateException())
      }
    } finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
      finally files.close()
    }
  }
}
