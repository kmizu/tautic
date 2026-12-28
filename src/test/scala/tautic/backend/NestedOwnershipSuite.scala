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
      for (backend <- StandaloneBackends.all) {
        val exe = NativeCompiler.compile(nested, paths, dir.resolve("jobs"), backend).fold(e => fail(e), identity).outputPath
        val cmd = List(exe.toString)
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
