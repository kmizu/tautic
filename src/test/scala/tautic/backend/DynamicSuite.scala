package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Paths}
import java.util.concurrent.{CountDownLatch, TimeUnit}
import java.util.concurrent.atomic.AtomicInteger
import scala.concurrent.duration.*
import scala.jdk.CollectionConverters.*
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{AtomicFiles, Runner, RuntimeHost}

class DynamicSuite extends FunSuite {
  override val munitTimeout = 180.seconds
  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val initial = ElabEnv(searchPaths = paths)
  private val audit = Paths.get("examples/ShardAudit.taut")
  private val memory = Paths.get("examples/PrivateMemory.taut")
  private lazy val env = Elaborator.checkFile(audit, initial).fold(d => fail(d.formatHuman()), identity)
  private val names = List("api","billing","search","web")
  private val files = (for (name <- names; i <- 0 to 2) yield
    s"$name.$i.log" -> ("ERROR\n" * (i + 1))).toMap
  private val expected = names.map(_ + " errors=6 peak=3 shard=2")
  private val snapshots = List("shared/a","shared/b","bounds","bounds","bounds","shared")

  test("a later shard must start before the first one can finish") {
    // Keep blocking operations outside munit's assertion evaluation.
    for (_ <- 1 to 20) {
      val later = new CountDownLatch(1)
      val entered = new CountDownLatch(4)
      val seen = new java.util.concurrent.ConcurrentLinkedQueue[String]()
      val active = names.map(_ -> new AtomicInteger).toMap
      val total = new AtomicInteger
      val out = scala.collection.mutable.ListBuffer.empty[String]
      val host = RuntimeHost.live(Nil).copy(printLine = s => { out += s; () },
        foldLines = (path, seed, step) => {
          seen.add(path)
          val count = active(path.takeWhile(_ != '.'))
          if (count.incrementAndGet() > 2) fail("inner limit exceeded")
          if (total.incrementAndGet() > 4) fail("outer limit exceeded")
          try {
            if (path.endsWith(".0.log")) {
              entered.countDown()
              if (!entered.await(5, TimeUnit.SECONDS)) fail("did not overlap: " + seen)
            }
            if (path == "api.0.log" && !later.await(5, TimeUnit.SECONDS)) fail("no refill: " + seen)
            if (path.endsWith(".1.log")) later.countDown()
            files(path).linesIterator.foldLeft(Option(seed))((s,l) => s.flatMap(step(_,l)))
          } finally { count.decrementAndGet(); total.decrementAndGet() }
        })
      val result = Runner.runEnv(env.kernelEnv, host)
      assert(result.isRight, result.toString)
      assertEquals(total.get(), 0)
      assertEquals(out.toList, expected)
    }
  }

  test("per-group limit holds even with excess capacity and no padding") {
    val active = new AtomicInteger
    val started = new AtomicInteger
    val release = new CountDownLatch(2)
    val tasks = (0 until 24).map(_.toString).toList
    val result = AtomicFiles.dispatch[String](8, tasks.asJava, List(Array(24,2)).asJava, key => {
      if (active.incrementAndGet() > 2) fail("inner limit exceeded")
      started.incrementAndGet()
      release.countDown()
      if (!release.await(5, TimeUnit.SECONDS)) fail("workers did not overlap")
      active.decrementAndGet()
      key
    })
    assertEquals(result.drop(1).toList, tasks)
    assertEquals(started.get(), 24)
    assertEquals(active.get(), 0)
    for (bad <- List(Array(25,2),Array(23,2),Array(24,0),Array(24,65),Array(-1,2))) {
      val r = AtomicFiles.dispatch[String](4, tasks.asJava, List(bad).asJava, _ => fail("started"))
      assertEquals(r(0), "width")
    }
  }

  test("indexed failure cancels siblings, joins and stops dispatch") {
    val entered = new CountDownLatch(2)
    val closed = new AtomicInteger
    val result = AtomicFiles.dispatch[String](2, List("slow","bad","later").asJava,
      List(Array(3,2)).asJava, key => {
        try {
          if (key == "later") fail("started a pending job after failure")
          entered.countDown()
          if (!entered.await(5, TimeUnit.SECONDS)) fail("readers did not overlap")
          if (key == "bad") throw new IllegalStateException("missing")
          Thread.sleep(10000)
          fail("cancellation was not delivered")
        } catch { case _: InterruptedException => "cancelled" }
        finally closed.incrementAndGet()
      })
    assertEquals(result(0), "child:1:missing")
    assertEquals(closed.get(), 2)
  }

  test("region values cannot escape as handles and snapshots match the pure handler") {
    val e = Elaborator.checkFile(memory, initial).fold(d => fail(d.formatHuman()), identity)
    assert(e.kernelEnv.defs("isolated").isProperty)
    assert(e.kernelEnv.allAxiomsUsed.isEmpty && e.kernelEnv.allPartialDefs.isEmpty)
    val out = scala.collection.mutable.ListBuffer.empty[String]
    assert(Runner.runEnv(e.kernelEnv, RuntimeHost.live(Nil).copy(printLine = s => { out += s; () })).isRight)
    assertEquals(out.toList, snapshots)
    for (bad <- List(
      "def bad: Region = { Region.Read(0z, (ptr: List[String]) => Region.Done(ptr)) }",
      "def bad(code: Region): Region = { Region.Done(code) }",
      "def bad: Region = { Region.Write(0z, [\"x\"], Region.Done(\"x\")) }",
      "def bad: Region = { Region.Read(0z, (s: String) => printLine[ResourceRow](s)) }")) {
      assert(Elaborator.checkSource("Bad.taut", bad, e).isLeft, bad)
    }
  }

  test("serial semantics handle empties and reject invalid widths before starting") {
    val source = """def blank = { parallel[ResourceRow](1z, [], (r: Either[String,List[String]]) => printLine[ResourceRow]("empty")) }
      |property emptyGroup: serialSchedule[ResourceRow](dynamicPool[ResourceRow](8z, [blank]),
      |  emptyWorld).world.stdout === ["empty"] = by { refl }
      |property invalid: serialSchedule[ResourceRow](dynamicPool[ResourceRow](2z,
      |  [blank,parallel[ResourceRow](65z,[],printTaskResults)]), emptyWorld).outcome ===
      |  Either.Left[String,Unit]("width") = by { refl }
      |property noGroups: serialSchedule[ResourceRow](dynamicPool[ResourceRow](4z, []),
      |  emptyWorld).world === emptyWorld = by { refl }""".stripMargin
    Elaborator.checkSource("DynamicProofs.taut", source, env).fold(d => fail(d.formatHuman()), _ => ())
  }

  for (backend <- List(CompileBackend.Jvm, CompileBackend.Native)) {
    test(s"$backend dynamic and fixed order, failure, worker reuse and memory bounds") {
      assume(backend == CompileBackend.Jvm || NativeCompiler.detectCCompiler().isDefined)
      val dir = Files.createTempDirectory("shards")
      try {
        for (src <- List(memory, audit)) {
          val exe = NativeCompiler.compile(src, paths, dir.resolve(src.getFileName.toString), backend)
            .fold(e => fail(e), identity).outputPath
          val cmd = if (backend == CompileBackend.Jvm) List("java","-jar",exe.toString) else List(exe.toString)
          def run(args: List[String], lines: List[String], failure: Boolean = false): Unit = {
            val proc = new ProcessBuilder((cmd ++ args)*).directory(dir.toFile).start()
            try {
              assert(proc.waitFor(30, TimeUnit.SECONDS))
              val err = new String(proc.getErrorStream.readAllBytes(), UTF_8)
              assertEquals(proc.exitValue(), if (failure) 1 else 0, err)
              assertEquals(new String(proc.getInputStream.readAllBytes(), UTF_8).linesIterator.toList, lines)
              if (failure) assert(err.contains("child:4:read:billing.1.log"), err)
            } finally if (proc.isAlive) proc.destroyForcibly().waitFor()
          }
          if (src == memory) run(Nil, snapshots)
          else {
            files.foreach((path, s) => Files.writeString(dir.resolve(path), s))
            run(List("waves"), expected)
            run(Nil, expected)
            Files.delete(dir.resolve("billing.1.log"))
            run(Nil, Nil, failure = true)
          }
        }
      } finally {
        val paths = Files.list(dir)
        try paths.forEach(p => Files.deleteIfExists(p)) finally paths.close()
        Files.deleteIfExists(dir)
      }
    }
  }
}
