package tautic.backend

import java.nio.file.{Files, Paths}
import java.nio.charset.StandardCharsets.UTF_8
import java.util.concurrent.TimeUnit
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.ai.ProofSession
import tautic.elab.{ElabEnv, Elaborator}
import tautic.lsp.LspServer
import tautic.runtime.{Runner, RuntimeHost}
import tautic.util.Json

class QuickSyntaxSuite extends FunSuite {
  override val munitTimeout = 120.seconds
  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val demo = Paths.get("examples/QuickTasks.taut")
  private val initial = ElabEnv(searchPaths = paths)
  private lazy val resources = Elaborator.checkFile(Paths.get("stdlib/Resources.taut"), initial)
    .fold(d => fail(d.formatHuman()), identity)
  private def check(src: String) = Elaborator.checkSource("Client.taut", src, resources)
  private def verified(src: String) = check(src).fold(d => fail(d.formatHuman(Some(src))), identity)
  private val clash = """import Resources.*
    |def main = { parallel(limit = 2)(
    |  do { save("out.txt", "ok") } yield "wrote",
    |  do {} yield "done",
    |  do { text <- load("out" ++ ".txt") } yield text
    |) }""".stripMargin

  test("do propagates the expected row while preserving capability checks") {
    val src = Files.readString(Paths.get("examples/QuickEffects.taut")).replace("\r\n", "\n")
    verified(src)
    verified(src.replace("yield message", "yield (message)"))
    verified(src.replace("name <-", "val name <-").replace("yield message\n    }", "} yield message"))
    val doubleYield = src.replace("yield message\n    }", "yield message } yield message")
    assertEquals(check(doubleYield).left.toOption.map(_.code), Some("P077"))
    assertEquals(check(doubleYield + "}").left.toOption.map(_.code), Some("P001"))
    verified(src.replace("readLine()", "readLine[Console]()").replace("yield message", "pure(message)"))
    val missing = check(src.replace("readLine()", "readFile(\"data\")")).swap.toOption.get
    assertEquals(missing.code, "E066")
    assert(missing.message.contains("HasEff(FileSys, Console)"))
    verified(src.replace("yield message", "yield message; printLine(name)"))
    assertEquals(check(src.replace("yield message", "yield message; readFile(\"data\")")).swap.toOption.get.code, "E066")
  }

  test("yield exits only its own do, skipping actions and other yields") {
    val src = """import Effect.*
      |def testExit(x: String): String + Console! = { do {
      |  printLine("start")
      |  if (x == "a") { yield "first" }
      |  if (x == "b") yield "second"
      |  inner <- do {
      |    yield "inner"
      |    printLine("unreachable")
      |  }
      |  printLine(inner)
      |  yield "last"
      |  printLine("also unreachable")
      |  yield "wrong"
      |} }
      |def main: String + Console! = { do {
      |  a <- testExit("a")
      |  b <- testExit("b")
      |  c <- testExit("c")
      |  printLine(a ++ b ++ c)
      |  yield c
      |} }
      |property output: runEffect[Console,String](main, emptyWorld).world.stdout ===
      |  ["start", "start", "start", "inner", "firstsecondlast"] = by { refl }
      |""".stripMargin
    val env = verified(src)
    val log = new StringBuilder
    assert(Runner.runEnv(env.kernelEnv, RuntimeHost.live(Nil).copy(printLine = x => log.append(x))).isRight)
    assertEquals(log.toString, "startstartstartinnerfirstsecondlast")
    assert(check(src.replace("yield \"first\"", "yield 1z")).isLeft)
    assertEquals(check("def bad: String + Console! = { do { if (true) yield \"x\" } }").left.toOption.map(_.code), Some("P077"))
    verified("""def result: String + Console! = { do { if (true) yield "a" else yield "b" } }""")
  }

  test("early job exits keep claims and skip all later effects") {
    val src = """def early = { job { yield "ok" save("dest", "bad") } }
      |def main = { parallel(limit = 2)(early, do { yield "joined" }) }""".stripMargin
    val env = verified(src)
    val out = new StringBuilder
    val host = RuntimeHost.live(Nil).copy(printLine = s => out.append(s),
      replaceFile = (_,_) => fail("write after yield"))
    assert(Runner.runEnv(env.kernelEnv, host).isRight)
    assertEquals(out.toString, "okjoined")
    val clash = src.replace("yield \"joined\"", "save(\"dest\", \"other\") yield \"joined\"")
    assertEquals(check(clash).left.toOption.map(_.code), Some("E099"))
    assertEquals(check(src.replace("yield \"ok\"", "if (false) yield \"ok\"")).left.toOption.map(_.code), Some("P071"))
  }

  test("parallel options, separators and sequential do blocks") {
    verified("""def main = { parallel(limit = 1, dir = "files",)(
      |  do { text <- load("a") val both = text ++ text } yield both,
      |  do {} yield "ok",
      |) }
      |property order: serialSchedule[ResourceRow](main,
      |  EffWorld([], [], [], [FileEntry("files/a", "x")])).world.stdout === ["xx", "ok"] = by { refl }
      |""".stripMargin)
    verified("def main = { parallel(limit = 1)() }")
    for ((expr, code) <- List(
      "parallel(limit = 2, limit = 3)()" -> "P079",
      "parallel(lmit = 2)()" -> "P079",
      "parallel(dir = \".\")()" -> "P079",
      "parallel(limit = 0)()" -> "E097",
      "parallel(limit = 2)(do {} yield \"a\" do {} yield \"b\")" -> "P080",
      "parallel(limit = 2)(do { save(\"a\", \"b\") })" -> "P071",
      "parallel(limit = 2)(do { k <- receive() save(k, k) } yield k)" -> "P076",
      "parallel(limit = 2)([\"a\"].map { k => do {} yield k })" -> "P078",
      "parallel.map([\"a\"], limit = 2) { k => do {} yield k }" -> "E096"
    )) assertEquals(check("def main = { " + expr + " }").left.toOption.map(_.code), Some(code), expr)
  }

  test("inline ownership modes, inferred owner types, aliases, and contextual identifiers") {
    val src = Files.readString(Paths.get("examples/QuickOwnership.taut"))
    val env = verified(src)
    assertEquals(env.argumentModes("choose"), List("own","own","borrow"))
    assertEquals(env.argumentModes("select"), List("consume","consume","consume"))
    val wrong = check(src.replace("choose(move(x)", "choose(x")).swap.toOption.get
    assertEquals(wrong.code, "E095")
    assertEquals(wrong.aiPayload.flatMap(_.field("example")), Some(Json.Str("move(x)")))
    assert(check(src.replace("y = b", "y = a")).isLeft)
    assert(check(src.replace("borrow(view)", "borrow(x)")).isLeft)
    verified("""def job(own: String, borrow: String): String = { own ++ borrow }
      |def main = { job("one", "two") }""".stripMargin)
  }

  test("a named job lowers to the same checked terms, including failure and ordered finish") {
    val src = """def repeat(key: String) = { job {
      |  val text <- load(key)
      |  val both = text ++ text
      |  save("out", both)
      |  yield both
      |} }
      |def after(r: Either[String,List[String]]): Eff[ResourceRow,Unit] = { r match {
      |  case Either.Left(msg) => printLine[ResourceRow](msg)
      |  case Either.Right(xs) => printLine[ResourceRow]("ok")
      |} }
      |def main = { parallel(dir = ".", limit = 1, onComplete = after)(repeat("in")) }
      |def legacy = { parallel in "." limit 1 { task duplicate = repeat("in") } then after }
      |property compatibleSyntax: main === legacy = by { refl }
      |property equivalent: main === runGroup(".", 1z, [Claim.Read("in"), Claim.Own("out")],
      |  Group.Add([Claim.Read("in"), Claim.Own("out")], [], repeat("in"), Group.Empty, refl), after) = by { refl }
      |property missing: serialSchedule[ResourceRow](main, emptyWorld).world.stdout ===
      |  ["child:0:load failed: in"] = by { refl }""".stripMargin
    val env = verified(src)
    assert(env.kernelEnv.allAxiomsUsed.isEmpty)
    assert(env.kernelEnv.allPartialDefs.isEmpty)
    assert(env.kernelEnv.defs("equivalent").isProperty)
    val out = new StringBuilder
    val host = RuntimeHost.live(Nil).copy(readFile = _ => Some("x"), replaceFile = (_, _) => false,
      printLine = s => out.append(s))
    assert(Runner.runEnv(env.kernelEnv, host).isRight)
    assertEquals(out.toString, "child:0:save failed: out")
  }

  test("lines, arguments, receive, send, empty group and explicit failure") {
    val env = verified("""def main = { parallel in "." limit 2 {
      |  task io {
      |    val args <- arguments()
      |    val line <- receive()
      |    send(line)
      |    yield "sent"
      |  }
      |  task fold {
      |    val key = "data"
      |    val all <- lines(key, "", (a: String) => (s: String) => Option.Some[String](a ++ s))
      |    yield all
      |  }
      |} }
      |property output: serialSchedule[ResourceRow](main,
      |  EffWorld([], ["hello"], [], [FileEntry("./data", "a\nb")])).world.stdout ===
      |  ["hello", "sent", "ab"] = by { refl }""".stripMargin)
    assert(env.kernelEnv.defs("output").isProperty)
    val empty = verified("""def main = { parallel in "." limit 1 {} }""")
    assert(Runner.runEnv(empty.kernelEnv, RuntimeHost.live(Nil)).isRight)
    val stop = verified("""def main = { parallel in "." limit 1 { task x { fail "halt" } } }""")
    assertEquals(Runner.runEnv(stop.kernelEnv, RuntimeHost.live(Nil)), Left("Unhandled Fail effect: child:0:halt"))
  }

  test("bad syntax, dynamic keys, invalid widths, conflicting and untyped tasks are rejected") {
    def program(body: String) = "def main = { parallel in \".\" limit 2 { " + body + " } }"
    for ((body, code) <- List(
      """task a { yield "1" } task a { yield "2" }""" -> "P070",
      """task a { send("x") }""" -> "P071",
      """task a { val x <- receive() val x = "y" yield x }""" -> "P072",
      """task a { val x <- read("a") yield x }""" -> "P073",
      """task a { load("a") yield "x" }""" -> "P074",
      """task a { save("a") yield "" }""" -> "P075",
      """task a { val x <- receive() save(x, "data") yield x }""" -> "P076",
      """task a = "not a job" """ -> "E098",
      """task a { save("../bad", "") yield "" }""" -> "E099",
      """task a { send("1") yield "" } task b { send("2") yield "" }""" -> "E099")) {
      assertEquals(check(program(body)).left.toOption.map(_.code), Some(code), body)
    }
    assertEquals(check(program("").replace("limit 2","limit 0")).left.toOption.map(_.code), Some("E097"))
    assertEquals(Elaborator.checkSource("Missing.taut", program(""), initial).left.toOption.map(_.code), Some("E096"))
    val d = check(clash).swap.toOption.get
    assertEquals(d.code, "E099")
    assertEquals(d.span.start.line, 3)
    assertEquals(d.aiPayload.flatMap(_.field("otherSpan")).flatMap(_.field("startLine")), Some(Json.Num(5)))
    assert(d.found.exists(_.contains("out.txt")))
  }

  test("repeated AI previews do not register declarations and LSP reports both sides of a conflict") {
    val session = new ProofSession(paths)
    def request(method: String, src: String) = session.handleRequest(Json.obj(
      "method" -> Json.Str(method), "params" -> Json.obj("source" -> Json.Str(src))))
    val guide = request("syntaxGuide", "").compact
    assert(guide.contains("parallel.map") && guide.contains("parallel(limit = 2)"))
    assert(!guide.contains("task copy") && !guide.contains("parallel in") && !guide.contains("parallel checked in"))
    assert(request("checkSource", clash).compact.contains("resourceConflict"))
    val fixed = clash.replace("out.txt", "separate.txt")
    for (_ <- 1 to 2) assertEquals(request("checkSource", fixed).field("result").flatMap(_.field("valid")), Some(Json.Bool(true)))
    assert(!session.environment.kernelEnv.defs.contains("main"))
    assertEquals(request("loadSource", fixed).field("ok"), Some(Json.Bool(true)))
    val lsp = new LspServer(paths)
    def message(method: String) = lsp.handleMessage(Json.obj("method" -> Json.Str("textDocument/" + method),
      "id" -> Json.Num(1), "params" -> Json.obj("textDocument" -> Json.obj(
        "uri" -> Json.Str("file:///Task.taut"), "text" -> Json.Str(clash)))))._1.head.compact
    val error = message("didOpen")
    assert(error.contains("job#1") && error.contains("job#3") && error.contains("out.txt"))
    assert(message("completion").contains("parallel.map"))
  }

  test("a guarded yield leaves the destination intact and joins siblings on all backends") {
    val path = Paths.get("examples/EarlyYield.taut")
    val env = Elaborator.checkFile(path, initial).fold(d => fail(d.formatHuman()), identity)
    val dir = Files.createTempDirectory("early-yield")
    try {
      val input = dir.resolve("input.txt")
      val output = dir.resolve("output.txt")
      def exercise(run: () => String): Unit = {
        for (data <- List("", "あ😀")) {
          Files.writeString(input, data)
          Files.writeString(output, "original")
          val result = run()
          assertEquals(result, (if (data.isEmpty) "skipped" else "saved") + "\njoined\n")
          assertEquals(Files.readString(output), if (data.isEmpty) "original" else data)
        }
      }
      exercise(() => {
        val out = new StringBuilder
        val host = RuntimeHost.live(Nil).copy(
          readFile = p => Some(Files.readString(dir.resolve(p))),
          replaceFile = (p,s) => { Files.writeString(dir.resolve(p), s); true },
          printLine = s => out.append(s).append("\n"))
        assert(Runner.runEnv(env.kernelEnv, host).isRight)
        out.toString
      })
      for (b <- List(CompileBackend.Jvm, CompileBackend.Native)
          if b == CompileBackend.Jvm || NativeCompiler.detectCCompiler().isDefined) {
        val exe = NativeCompiler.compile(path, paths, dir.resolve("early"), b).fold(e => fail(e), identity).outputPath
        val cmd = if (b == CompileBackend.Jvm) List("java","-jar",exe.toString) else List(exe.toString)
        exercise(() => {
          val proc = new ProcessBuilder(cmd*).directory(dir.toFile).start()
          try {
            assert(proc.waitFor(20, TimeUnit.SECONDS))
            assertEquals(proc.exitValue(), 0, new String(proc.getErrorStream.readAllBytes(), UTF_8))
            new String(proc.getInputStream.readAllBytes(), UTF_8).replace("\r","")
          } finally if (proc.isAlive) proc.destroyForcibly().waitFor()
        })
      }
    } finally {
      val files = Files.list(dir)
      try files.forEach(p => Files.deleteIfExists(p)) finally files.close()
      Files.deleteIfExists(dir)
    }
  }

  test("quick tasks publish real files, preserve result order and propagate failure across runtimes") {
    val env = Elaborator.checkFile(demo, initial).fold(d => fail(d.formatHuman()), identity)
    val dir = Files.createTempDirectory("quick")
    try {
      val input = Files.writeString(dir.resolve("input.txt"), "あ😀")
      def checkFiles(): Unit = for (name <- List("a.txt", "b.txt")) {
        val file = dir.resolve(name)
        assertEquals(Files.readString(file), "あ😀")
        Files.delete(file)
      }
      val out = new StringBuilder
      val host = RuntimeHost.live(Nil).copy(
        readFile = p => Some(Files.readString(dir.resolve(p))),
        replaceFile = (p,c) => { Files.writeString(dir.resolve(p), c); true },
        printLine = s => out.append(s).append("\n"))
      val expected = "a.txt\nb.txt\ncharacters=2\n"
      assert(Runner.runEnv(env.kernelEnv, host).isRight)
      assertEquals(out.toString, expected)
      checkFiles()
      for (b <- List(CompileBackend.Jvm, CompileBackend.Native)
          if b == CompileBackend.Jvm || NativeCompiler.detectCCompiler().isDefined) {
        val exe = NativeCompiler.compile(demo, paths, dir.resolve("quick"), b).fold(e => fail(e), identity).outputPath
        val cmd = if (b == CompileBackend.Jvm) List("java","-jar",exe.toString) else List(exe.toString)
        for (success <- List(true,false)) {
          if (success) Files.writeString(input, "あ😀") else Files.delete(input)
          val proc = new ProcessBuilder(cmd*).directory(dir.toFile).start()
          try {
            assert(proc.waitFor(20, TimeUnit.SECONDS))
            val err = new String(proc.getErrorStream.readAllBytes(), UTF_8)
            val text = new String(proc.getInputStream.readAllBytes(), UTF_8).replace("\r","")
            assertEquals(proc.exitValue(), if (success) 0 else 1, err)
            assertEquals(text, if (success) expected else "")
            if (success) checkFiles() else assert(err.contains("load failed: input.txt"), err)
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
