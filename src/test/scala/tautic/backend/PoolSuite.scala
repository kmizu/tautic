package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Paths}
import java.util.concurrent.{CyclicBarrier, TimeUnit}
import java.util.concurrent.atomic.AtomicInteger
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{Runner, RuntimeHost}

class PoolSuite extends FunSuite {
  override val munitTimeout = 180.seconds
  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val initial = ElabEnv(searchPaths = paths)
  private val example = Paths.get("examples/LogPeaks.taut")
  private lazy val env = Elaborator.checkFile(example, initial).fold(d => fail(d.formatHuman()), identity)
  private def check(source: String, base: ElabEnv = env): ElabEnv =
    Elaborator.checkSource("PoolTest.taut", source, base).fold(d => fail(d.formatHuman()), identity)

  private val inputs = Map("api.log" -> "INFO", "api.log.1" -> "ERROR\nERROR",
    "billing.log" -> "INFO", "billing.log.1" -> "ok")
  private val expected = List("ALERT api peak=2 limit=1", "OK billing peak=0 limit=0")
  private def variant(main: String, cap: Int = 2): ElabEnv = check(Files.readString(example)
    .replace("parallel.group(limit = 2,", s"parallel.group(limit = $cap,")
    .replaceAll("def main: .*", "def main: Parallel[ResourceRow] = { " + main + " }"), initial)

  test("same four scans use two nested slots or four shared slots, with both limits enforced") {
    for ((program, peak) <- List((variant("baseline"),2), (env,4),
        (variant("""pooled[ResourceRow](4z, [logs("api", "1"), logs("billing", "0")])""",1),2))) {
      val active = new AtomicInteger
      val max = new AtomicInteger
      val barrier = new CyclicBarrier(peak)
      val out = scala.collection.mutable.ListBuffer.empty[String]
      val host = RuntimeHost.live(Nil).copy(printLine = s => out.synchronized { out += s; () },
        foldLines = (path, seed, step) => {
          max.accumulateAndGet(active.incrementAndGet(), Math.max)
          try {
            barrier.await(10, TimeUnit.SECONDS)
            inputs(path).linesIterator.foldLeft(Option(seed))((a,line) => a.flatMap(step(_, line)))
          } finally active.decrementAndGet()
        })
      val result = Runner.runEnv(program.kernelEnv, host)
      assert(result.isRight, result.toString)
      assertEquals(active.get(), 0)
      assertEquals(max.get(), peak)
      assertEquals(out.toList.sorted, expected)
      if (peak == 4) assertEquals(out.toList, expected)
    }
  }

  test("uneven groups, empty groups, partial waves and invalid caps") {
    val source = """def emit(s: String): Unit => Eff[ResourceRow,String] =
      |  { (u: Unit) => pure[ResourceRow,String](s) }
      |def narrow: Parallel[ResourceRow] = { parallel[ResourceRow](1z, [emit("a"),emit(""),emit("c")], printTaskResults) }
      |def wide: Parallel[ResourceRow] = { parallel[ResourceRow](3z, [emit("x"),emit("y")], printTaskResults) }
      |def empty: Parallel[ResourceRow] = { parallel[ResourceRow](2z, [], (r: Either[String,List[String]]) => printLine[ResourceRow]("empty")) }
      |def uneven: Parallel[ResourceRow] = { pooled[ResourceRow](3z, [narrow,empty,wide]) }
      |property orderedPool: serialSchedule[ResourceRow](uneven, emptyWorld).world.stdout ===
      |  ["a","","c","empty","x","y"] = by { refl }
      |property invalidInner: serialSchedule[ResourceRow](pooled[ResourceRow](4z,
      |  [empty,parallel[ResourceRow](65z,[], printTaskResults)]), emptyWorld).outcome ===
      |  Either.Left[String,Unit]("width") = by { refl }
      |property invalidOuter: serialSchedule[ResourceRow](pooled[ResourceRow](0z,
      |  [empty]), emptyWorld).outcome === Either.Left[String,Unit]("width") = by { refl }
      |property noGroups: serialSchedule[ResourceRow](pooled[ResourceRow](4z,[]), emptyWorld).world ===
      |  emptyWorld = by { refl }""".stripMargin
    val checked = check(source)
    assert(checked.kernelEnv.defs("orderedPool").isProperty)
  }

  test("invalid arguments fail before any read") {
    for (args <- List(List("api"), List("api","1","billing","-1"), List("../api","0"), List("api","nan"))) {
      val scans = new AtomicInteger
      val host = RuntimeHost.live(args).copy(foldLines = (_,_,_) => { scans.incrementAndGet(); None })
      val result = Runner.runEnv(env.kernelEnv, host)
      assert(result.left.exists(_.contains("usage:")), result.toString)
      assertEquals(scans.get(), 0)
    }
  }

  test("compiled reports and failure before publication") {
    val dir = Files.createTempDirectory("logpeaks")
    try {
      for (backend <- StandaloneBackends.all) {
        val exe = NativeCompiler.compile(example, paths, dir.resolve("peak"), backend).fold(e => fail(e), identity).outputPath
        val cmd = List(exe.toString)
        inputs.foreach((name,data) => Files.writeString(dir.resolve(name),data))
        for (ok <- List(true, false)) {
          if (!ok) Files.delete(dir.resolve("api.log.1"))
          val proc = new ProcessBuilder((cmd ++ List("api","1","billing","0"))*).directory(dir.toFile).start()
          try {
            assert(proc.waitFor(60, TimeUnit.SECONDS))
            val err = new String(proc.getErrorStream.readAllBytes(), UTF_8)
            assertEquals(proc.exitValue(), if (ok) 0 else 1, err)
            assertEquals(new String(proc.getInputStream.readAllBytes(), UTF_8).linesIterator.toList,
              if (ok) expected else Nil)
            if (!ok) assert(err.contains("child:2:read:api.log.1"), err)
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
