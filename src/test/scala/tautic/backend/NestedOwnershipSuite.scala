package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Paths}
import java.util.concurrent.{ConcurrentHashMap, CyclicBarrier, TimeUnit}
import scala.concurrent.duration.*
import scala.jdk.CollectionConverters.*
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{AtomicFiles, Runner, RuntimeHost}

class NestedOwnershipSuite extends FunSuite {
  override val munitTimeout = 150.seconds
  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val initial = ElabEnv(searchPaths = paths)
  private val generic = Paths.get("examples/GenericOwnership.taut")
  private val nested = Paths.get("examples/NestedWorkers.taut")

  test("polymorphic transfers, verified callback forwarding and consuming wrappers") {
    val env = Elaborator.checkFile(generic, initial).fold(d => fail(d.formatHuman()), identity)
    assertEquals(env.argumentModes("prefer"), List("own", "own", "observes", "takes"))
    assertEquals(env.argumentModes("measure"), List("borrow", "observes"))
    assert(env.kernelEnv.allAxiomsUsed.isEmpty && env.kernelEnv.allPartialDefs.isEmpty)
    assertEquals(Runner.runEnv(env.kernelEnv, RuntimeHost.live(Nil).copy(printLine = _ => (), print = _ => ())), Right("abc"))
    val wrapper = """def consume[A](v: A): A = { own (x = v) { pass[A](move(x)) } }
      |def call(s: String): String = { consume[String](s) }""".stripMargin
    val next = Elaborator.checkSource("Wrapper.taut", wrapper, env).fold(d => fail(d.formatHuman()), identity)
    assertEquals(next.argumentModes("call"), List("consume"))
    val bad = "def stale(s: String): String = { val y = consume[String](s); s }"
    assertEquals(Elaborator.checkSource("Bad.taut", bad, next).left.toOption.map(_.code), Some("E095"))
  }

  test("ownership contracts reject wrong callbacks, escapes, captures and double moves") {
    val env = Elaborator.checkFile(generic, initial).fold(d => fail(d.formatHuman()), identity)
    val header = """def raw(x: String): String = { x }
      |def unchecked(x: String): BigInt = { strLen(x) }
      |""".stripMargin
    for (bad <- List(
      "def bad(s: String): String = { own (x = s) { applyOwned[String,String](move(x), raw) } }",
      "def bad(s: String): String = { own (x = s) { applyOwned[String,BigInt](move(x), size) } }",
      "def bad(s: String): String = { own (x = s) { val n = measure[String](borrow(x), unchecked); release(x) } }",
      "def bad(s: String): String = { own (x = s) { applyOwned[String,String](move(x), (v: String) => x) } }",
      "def bad(s: String): String = { own (x = s) { applyOwned[String,String](move(x), (v: String) => v) } }",
      "def bad(s: String): String = { own (x = s) { val n = measure[String](borrow(x), (v: String) => unchecked(v)); release(x) } }",
      "def bad[A](own x: A, takes f: A => A): A = { val g = f; release(x) }",
      "def bad[A](own x: A, takes f: A => A): A = { val y = f(move(x)); f(move(x)) }",
      "def bad[A](own x: A, takes f: A => A): A = { val f = pass[A]; f(move(x)) }",
      "def bad[A](own x: A, takes f: A => A): A = { f(x) }",
      "def bad[A](borrow x: A, observes f: A => BigInt): BigInt = { val g = f; g(x) }",
      "def bad[A](borrow x: A, observes f: A => A): BigInt = { 0z }",
      "def bad(s: String): String = { applyOwned[String,String](s, raw) }",
      "def bad[A](own x: A): A = { val y = pass[A](move(x)); release(x) }")) {
      val d = Elaborator.checkSource("Bad.taut", header + bad, env).left.toOption
      assertEquals(d.map(_.code), Some("E095"), bad + " " + d.map(_.message))
    }
  }

  test("saturated workers can join recursively without creating producers or pair readers") {
    val path = Files.createTempFile("nested", ".txt")
    try {
      Files.writeString(path, "a\r\nb\n")
      val threads = ConcurrentHashMap.newKeySet[Long]()
      val barrier = new CyclicBarrier(2)
      val input = List("0","1","2","3").asJava
      val files = List.fill(8)(path.toString).asJava
      def id(): Long = Thread.currentThread().threadId()
      val result = AtomicFiles.parallel[String](2, input, label => {
        val slot = id()
        threads.add(slot)
        barrier.await(5, TimeUnit.SECONDS)
        val inner = AtomicFiles.parallel[String](64, input, item => {
          if (id() != slot) throw new IllegalStateException("extra worker")
          val pair = AtomicFiles.readBoth("a","b", key => {
            if (id() != slot) throw new IllegalStateException("extra reader")
            key
          })
          val folded = AtomicFiles.streamGroup(files,64,"",(s,line) => {
            // Attribute the scanner to this operation only. Concurrent
            // top-level groups elsewhere in the JVM have independent budgets.
            val inline = Thread.currentThread().getStackTrace.exists(f =>
              f.getClassName == classOf[AtomicFiles].getName && f.getMethodName == "scan")
            if (!inline || id() != slot) throw new IllegalStateException("extra producer")
            s + line
          })
          if (folded(0) != "ab" * 8 || pair.mkString != "ab") throw new IllegalStateException("bad input")
          item
        })
        if (inner(0) != null || inner.drop(1).toList != input.asScala.toList)
          throw new IllegalStateException("nested join failed: " + inner(0))
        label
      })
      assertEquals(result.toList, null :: input.asScala.toList)
      assertEquals(threads.size(), 2)
      val stop = AtomicFiles.parallel[String](1, List("only").asJava, _ =>
        AtomicFiles.streamGroup(files, 64, "", (_,_) => null)(1))
      assertEquals(stop(1), "stop:" + path)
    } finally Files.deleteIfExists(path)
  }

  test("nested groups agree on success and indexed failure across runtimes") {
    val dir = Files.createTempDirectory("nested-jobs")
    try {
      Files.writeString(dir.resolve("a"), "a")
      val second = dir.resolve("b")
      val checked = Elaborator.checkFile(nested, initial).fold(d => fail(d.formatHuman()), identity)
      for (name <- List("joined", "missing", "stopAndJoin"))
        assert(checked.kernelEnv.defs(name).isProperty)
      val host = RuntimeHost.live(Nil).copy(
        streamGroup = (_,w,z,f) => {
          assertEquals(w, 64)
          Right(List("a","b","a").foldLeft(z)((s,l) => f(s,l).get))
        }, readBoth = (_,_) => Some(("a","b")), printLine = _ => ())
      assert(Runner.runEnv(checked.kernelEnv, host).isRight)
      val failure = Runner.runEnv(checked.kernelEnv, host.copy(streamGroup = (_,_,_,_) => Left("read:b")))
      assert(failure.left.exists(_.contains(":child:0:read:b")), failure.toString)
      for (backend <- List(CompileBackend.Jvm, CompileBackend.Native)
          if backend == CompileBackend.Jvm || NativeCompiler.detectCCompiler().isDefined) {
        val exe = NativeCompiler.compile(nested, paths, dir.resolve("jobs"), backend).fold(e => fail(e), identity).outputPath
        val cmd = if (backend == CompileBackend.Jvm) List("java","-jar",exe.toString) else List(exe.toString)
        for (ok <- List(true, false)) {
          if (ok) Files.writeString(second, "b") else Files.delete(second)
          val proc = new ProcessBuilder(cmd*).directory(dir.toFile).start()
          try {
            assert(proc.waitFor(20, TimeUnit.SECONDS))
            val err = new String(proc.getErrorStream.readAllBytes(), UTF_8)
            assertEquals(proc.exitValue(), if (ok) 0 else 1, err)
            assertEquals(new String(proc.getInputStream.readAllBytes(), UTF_8).replace("\r",""),
              if (ok) "left\nright\nlast\n" else "")
            if (!ok) assert(err.contains(":child:0:read:b"), err)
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
