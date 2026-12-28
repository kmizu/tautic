package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Paths}
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicInteger
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{Runner, RuntimeHost}

class CheckedTasksSuite extends FunSuite {
  override val munitTimeout = 150.seconds
  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val demo = Paths.get("examples/CheckedCopies.taut")
  private val initial = ElabEnv(searchPaths = paths)
  private lazy val copies = Elaborator.checkFile(demo, initial).fold(d => fail(d.formatHuman()), identity)
  private def check(src: String) = Elaborator.checkSource("Dynamic.taut", src, initial)

  test("no child I/O on rejection, even for an earlier independent destination") {
    assert(copies.kernelEnv.defs("rejectionLeavesWorld").isProperty)
    assert(copies.kernelEnv.allAxiomsUsed.isEmpty && copies.kernelEnv.allPartialDefs.isEmpty)
    val calls = new AtomicInteger()
    for ((names, reason) <- List(
      List("a", "b", "b") -> "conflict:copy:b",
      List("a", "input.txt") -> "conflict:copy:input.txt",
      List("a", "../bad") -> "invalid:copy:../bad",
      List("a", "nul.txt") -> "invalid:copy:nul.txt")) {
      val host = RuntimeHost.live(names).copy(
        readFile = _ => { calls.incrementAndGet(); Some("input") },
        replaceFile = (_, _) => { calls.incrementAndGet(); true },
        printLine = _ => { calls.incrementAndGet(); () })
      assertEquals(Runner.runEnv(copies.kernelEnv, host), Left("Unhandled Fail effect: " + reason))
      assertEquals(calls.get(), 0)
    }
  }

  test("static mode still requires evidence and each is opt-in") {
    val src = """import Prelude.*
      |import List.*
      |import Parallel.*
      |import Resources.*
      |import Effect.*
      |import CheckedTasks.*
      |def plan(key: String): Parallel[ResourceRow] = { parallel in "." limit 2 {
      |  task one { save(key, "") yield key }
      |} }""".stripMargin
    assertEquals(check(src).left.toOption.map(_.code), Some("E099"))
    assertEquals(check(src.replace("task one", "task one each dest in [key]")).left.toOption.map(_.code), Some("P078"))
    assertEquals(check(src.replace("CheckedTasks", "Resources").replace("parallel in", "parallel checked in"))
      .left.toOption.map(_.code), Some("E096"))
    val dynamic = src.replace("parallel in", "parallel checked in")
    assertEquals(check(dynamic.replace("limit 2", "limit 65")).left.toOption.map(_.code), Some("E097"))
    assertEquals(check(dynamic.replace("task one { save(key, \"\") yield key }", "task one = key"))
      .left.toOption.map(_.code), Some("E098"))
  }

  test("plans cannot relabel a job or construct a group without its proof") {
    val header = """import Prelude.*
      |import List.*
      |import Parallel.*
      |import Resources.*
      |import Effect.*
      |import CheckedTasks.*
      |def writer: Job([Claim.Own("out")]) = { job { save("out", "data") yield "out" } }
      |""".stripMargin
    assert(check(header + """def ok: Plan = { Plan.Add("a", [Claim.Own("out")], writer, Plan.Empty) }""").isRight)
    assert(check(header + """def forged = { Plan.Add("a", [Claim.Read("out")], writer, Plan.Empty) }""").isLeft)
    assert(check(header + """def forged = { Group.Add([Claim.Own("out")], [Claim.Own("out")], writer,
      |  Group.Add([Claim.Own("out")], [], writer, Group.Empty, refl), refl) }""".stripMargin).isLeft)
  }

  test("parallel.map binds one element per job and keeps the result in input order") {
    val src = """import Prelude.*
      |import List.*
      |import Parallel.*
      |import Resources.*
      |import Effect.*
      |import CheckedTasks.*
      |def batch(keys: List[String]): Parallel[ResourceRow] = { parallel.map(keys, limit = 2, dir = "data") { key =>
      |  do { text <- load(key) } yield key ++ text
      |} }
      |property results: serialSchedule[ResourceRow](batch(["b", "a", "b"]),
      |  EffWorld([], [], [], [FileEntry("data/a","1"), FileEntry("data/b","2")])).world.stdout ===
      |  ["b2","a1","b2"] = by { refl }
      |""".stripMargin
    val env = check(src).fold(d => fail(d.formatHuman(Some(src))), identity)
    assert(env.kernelEnv.defs("results").isProperty)
    assert(check(src.replace("keys: List[String]", "keys: List[BigInt]")).isLeft)
  }

  test("fixed and expanded jobs share one check and one ordered finish") {
    val src = """import Prelude.*
      |import List.*
      |import Parallel.*
      |import Resources.*
      |import Effect.*
      |import CheckedTasks.*
      |def writeTo(k: String): Job([Claim.Own(k)]) = { job { save(k, "ok") yield k } }
      |def report(reply: Either[String,List[String]]): Eff[ResourceRow,Unit] = { reply match {
      |  case Either.Left(reason) => printLine[ResourceRow](reason)
      |  case Either.Right(xs) => printTaskValues(xs)
      |} }
      |def batch(names: List[String]): Parallel[ResourceRow] = { parallel.checked(limit = 1, onComplete = report)(
      |  do {} yield "before",
      |  names.map { name => writeTo(name) },
      |  do { text <- load("last") } yield text
      |) }
      |def main: Launch[ResourceRow] = { withArguments(batch) }""".stripMargin
    val env = check(src).fold(d => fail(d.formatHuman(Some(src))), identity)
    for ((args, expected) <- List(Nil -> "before,end", List("c","a") -> "before,c,a,end",
        List("c","last") -> "conflict:writeTo#2:last")) {
      val lines = new StringBuilder
      val host = RuntimeHost.live(args).copy(readFile = _ => Some("end"), replaceFile = (_,_) => true,
        printLine = s => lines.append(s).append(","))
      assert(Runner.runEnv(env.kernelEnv, host).isRight)
      assertEquals(lines.toString.stripSuffix(","), expected)
    }
  }

  test("compiled proof erasure preserves preflight, args, ordering and child failures") {
    for (backend <- StandaloneBackends.all) {
      val dir = Files.createTempDirectory("checked-copies")
      try {
        val exe = NativeCompiler.compile(demo, paths, dir.resolve("copies"), backend).fold(e => fail(e), identity).outputPath
        val cmd = List(exe.toString)
        def run(names: List[String], expected: String, error: String = ""): Unit = {
          val p = new ProcessBuilder((cmd ++ names)*).directory(dir.toFile).start()
          try {
            assert(p.waitFor(20, TimeUnit.SECONDS))
            val stderr = new String(p.getErrorStream.readAllBytes(), UTF_8)
            assertEquals(p.exitValue(), if (error.isEmpty) 0 else 1, stderr)
            assertEquals(new String(p.getInputStream.readAllBytes(), UTF_8).replace("\r",""), expected)
            if (error.nonEmpty) assert(stderr.contains(error), stderr)
          } finally if (p.isAlive) p.destroyForcibly().waitFor()
        }
        run(Nil, "")
        run(List("a"), "", "load failed: input.txt")
        val input = Files.writeString(dir.resolve("input.txt"), "あ😀")
        val original = Files.writeString(dir.resolve("a"), "unchanged")
        run(List("a","b","b"), "", "conflict:copy:b")
        run(List("a","invalid/key"), "", "invalid:copy:invalid/key")
        run(List("a","input.txt"), "", "conflict:copy:input.txt")
        assertEquals(Files.readString(original), "unchanged")
        assertEquals(Files.readString(input), "あ😀")
        assert(!Files.exists(dir.resolve("b")))
        val keys = List("b","a","d","e","f")
        run(keys, keys.mkString("", "\n", "\n"))
        keys.foreach(k => assertEquals(Files.readString(dir.resolve(k)), "あ😀"))
      } finally {
        val files = Files.list(dir)
        try files.forEach(p => Files.deleteIfExists(p)) finally files.close()
        Files.deleteIfExists(dir)
      }
    }
  }
}
