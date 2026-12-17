package tautic.backend

import java.nio.file.{Files, Paths}
import java.nio.charset.StandardCharsets.UTF_8
import java.util.concurrent.{CountDownLatch, TimeUnit}
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{AtomicFiles, Runner, RuntimeHost}

class ParallelSuite extends FunSuite {
  override val munitTimeout = 120.seconds
  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val source = Paths.get("examples/ParallelEffects.taut")
  private val env = ElabEnv(searchPaths = paths)

  test("checked contracts survive imports and reject stale owners, unverified forwarding and shadowing") {
    val dir = Files.createTempDirectory("contracts")
    val lib = dir.resolve("Contracts.taut")
    try {
      Files.writeString(lib, """module Contracts {
        |  import Prelude.*
        |  @owned def relay(s: String): String = { release(s) }
        |  @borrowed def size(s: String): BigInt = { strLen(s) }
        |  def raw(s: String): BigInt = { strLen(s) }
        |}""".stripMargin)
      def check(body: String) = Elaborator.checkSource("Client.taut", "import Contracts.*\n" + body,
        env.copy(searchPaths = dir :: paths))
      def region(s: String) = "def client(x: String): String = { withOwner(x, (a: String) => {\n" + s + "\n}) }"
      val moved = "val b = relay(move(a))\n"
      check(region("val n = size(borrow(a))\n" + moved + "release(b)"))
        .fold(d => fail(d.formatHuman()), identity)
      val invalid = List(
        region(moved + "release(a)"),
        region(moved + "val n = size(borrow(a))\nrelease(b)"),
        region("val n = raw(borrow(a))\nrelease(a)"),
        region("val b = size(move(a))\nrelease(b)"),
        region("val b = relay(borrow(a))\nrelease(a)"),
        region("val n = strLen(x)\nrelease(a)"),
        region("val size = raw\nval n = size(borrow(a))\nrelease(a)"),
        "def alias: String => String = { relay }",
        "def rawCall(s: String): String = { Contracts.relay(s) }",
        "@owned def bad(s: String): String = { val y = relay(move(s))\nrelease(s) }",
        "@borrowed def bad(s: String): BigInt = { raw(s) }",
        "@borrowed def bad(s: String): BigInt = { val f = (x: String) => size(s)\nf(\"a\") }",
        "@borrowed def bad(s: String): BigInt = { val y = s\nsize(y) }",
        "@borrowed def bad(s: String): String = { s }",
        "@owned def bad(s: String): String = { if (strIsBigInt(\"1\")) release(s) else s }")
      invalid.foreach(s => assertEquals(check(s).left.toOption.map(_.code), Some("E095"), s))
    } finally { Files.deleteIfExists(lib); Files.deleteIfExists(dir) }
  }

  test("Async and SharedIO must both be proved, including for an empty group") {
    def check(row: String) = Elaborator.checkSource("Grant.taut",
      s"""import Prelude.*
         |import List.*
         |import Effect.*
         |import Parallel.*
         |def Row: Type = { $row }
         |def main: Parallel[Row] = { parallel[Row](1z, [],
         |  (r: Either[String,List[String]]) => pure[Row, Unit](Unit.Mk)) }""".stripMargin, env)
    check("EffAdd[Async, SharedIO]").fold(d => fail(d.formatHuman()), identity)
    assert(check("Async").isLeft)
    assert(check("SharedIO").isLeft)
  }

  test("bounded waves, invalid widths, child cancellation and joining before return") {
    val inputs = java.util.List.of("a","b","c")
    for (w <- List(0,65)) assertEquals(AtomicFiles.parallel(w, inputs, _ => fail("started"))(0), "width")
    assertEquals(AtomicFiles.parallel(1, java.util.List.of[String](), identity).length, 1)
    val ready = new CountDownLatch(1)
    val joined = new CountDownLatch(1)
    val late = new java.util.concurrent.atomic.AtomicBoolean()
    val r = AtomicFiles.parallel(2, inputs, {
      case "a" =>
        ready.countDown()
        try { Thread.sleep(15000); "timeout" } finally joined.countDown()
      case "b" =>
        assert(ready.await(5, TimeUnit.SECONDS))
        throw new IllegalStateException("stop")
      case _ => late.set(true); "later"
    })
    assertEquals(r(0), "child:1:stop")
    assertEquals(joined.getCount, 0L)
    assert(!late.get())
  }

  test("readers overlap and a queued writer cannot enter until both release") {
    val readers = new CountDownLatch(2)
    val leave = new CountDownLatch(1)
    val finished = new CountDownLatch(2)
    val r = AtomicFiles.parallel(3, java.util.List.of("a", "b", "write"), key => {
      if (key == "write") {
        if (!readers.await(5, TimeUnit.SECONDS)) throw new IllegalStateException("readers serialized")
        leave.countDown()
        AtomicFiles.access(true, () => if (finished.getCount == 0) key else "race")
      } else AtomicFiles.access(false, () => {
        readers.countDown()
        if (!leave.await(5, TimeUnit.SECONDS)) throw new IllegalStateException("reader timeout")
        finished.countDown()
        key
      })
    })
    assertEquals(r.toList, List(null, "a", "b", "write"))
  }

  test("file publication while stdin is blocked, ordered join, and parent recovery on all runtimes") {
    val checked = Elaborator.checkFile(source, env).fold(d => fail(d.formatHuman()), identity)
    val entered = new CountDownLatch(1)
    val published = new CountDownLatch(1)
    val output = new StringBuilder
    val host = RuntimeHost.live(List("dest")).copy(
      readLine = () => {
        entered.countDown()
        if (!published.await(8, TimeUnit.SECONDS)) throw new IllegalStateException("no publication")
        "hello"
      },
      replaceFile = (_, _) => {
        if (!entered.await(8, TimeUnit.SECONDS)) throw new IllegalStateException("no reader")
        published.countDown()
        true
      },
      printLine = s => output.append(s).append("\n"))
    val result = Runner.runEnv(checked.kernelEnv, host)
    assert(result.isRight, result.toString)
    assertEquals(output.toString, "hello\nfile\ndone\n")
    output.clear()
    assert(Runner.runEnv(checked.kernelEnv, host.copy(args = Nil)).isRight)
    assertEquals(output.toString, "child:1:missing output\n")
    val dir = Files.createTempDirectory("parallel")
    try {
      for (b <- List(CompileBackend.Jvm, CompileBackend.Native)
          if b == CompileBackend.Jvm || NativeCompiler.detectCCompiler().isDefined) {
        val exe = NativeCompiler.compile(source, paths, dir.resolve("job"), b).fold(e => fail(e), identity).outputPath
        val cmd = if (b == CompileBackend.Jvm) List("java", "-jar", exe.toString) else List(exe.toString)
        val dest = dir.resolve("out")
        for (success <- List(true, false)) {
          val proc = new ProcessBuilder((cmd ++ (if (success) List(dest.toString) else Nil))*).start()
          try {
            if (success) {
              val deadline = 10.seconds.fromNow
              while (!Files.exists(dest) && proc.isAlive && deadline.hasTimeLeft()) Thread.sleep(10)
              assertEquals(Files.readString(dest), "saved")
              proc.getOutputStream.write("hello\n".getBytes(UTF_8))
            }
            proc.getOutputStream.close()
            assert(proc.waitFor(15, TimeUnit.SECONDS))
            assertEquals(proc.exitValue(), 0, new String(proc.getErrorStream.readAllBytes(), UTF_8))
            val text = new String(proc.getInputStream.readAllBytes(), UTF_8).replace("\r","")
            assertEquals(text, if (success) "hello\nfile\ndone\n" else "child:1:missing output\n")
          } finally if (proc.isAlive) proc.destroyForcibly().waitFor()
        }
      }
    } finally {
      val files = Files.list(dir)
      try files.forEach(p => Files.deleteIfExists(p)) finally files.close()
      Files.deleteIfExists(dir)
    }
  }
}
