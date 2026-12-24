package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, Paths}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{AtomicFiles, Runner, RuntimeHost}

class CheckpointSuite extends FunSuite {
  private val paths = List(Paths.get("."), Paths.get("stdlib"))
  private val source = Paths.get("examples", "VerifiedCheckpoint.taut")
  private lazy val checked = Elaborator.checkFile(source, ElabEnv(searchPaths = paths))
    .fold(d => fail(d.formatHuman()), identity)

  private def inWorkspace(f: Path => Unit): Unit = {
    val dir = Files.createTempDirectory("tautic-checkpoint")
    try f(dir)
    finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
      finally files.close()
    }
  }

  test("atomic publication requires FileSys and the checked operation also requires Fail") {
    val prelude = "import Prelude.*\nimport Effect.*\n"
    for (definition <- List(
        """def bad: Bool + Console! = { replaceFile[Console]("p", "v") }""",
        """def bad: Unit + FileSys! = { replaceChecked[FileSys]("p", "v") }""")) {
      val res = Elaborator.checkSource("Denied.taut", prelude + definition, ElabEnv(searchPaths = paths))
      assertEquals(res.left.toOption.map(_.code), Some("E066"))
    }
    val k = checked.kernelEnv
    assert(k.allAxiomsUsed.isEmpty && k.allPartialDefs.isEmpty)
    for (name <- List("saveNextValid", "replaceRejected", "writeRejected", "savedProgress", "effWPBind", "effWPSound"))
      assert(k.defs(name).isProperty)
  }

  test("a custom host never falls back to ordinary write and handleFail can recover") {
    val program = """import Prelude.*
      |import Effect.*
      |def main: Unit + (FileSys, Fail)! =
      |  { handleFail[EffAdd[FileSys, Fail], Unit](
      |    replaceChecked[EffAdd[FileSys, Fail]]("p", "v"),
      |    (_: String) => pure[EffAdd[FileSys, Fail], Unit](Unit.Mk)) }
      |""".stripMargin
    val k = Elaborator.checkSource("Recover.taut", program, ElabEnv(searchPaths = paths))
      .fold(d => fail(d.formatHuman()), _.kernelEnv)
    var attempted = false
    val host = RuntimeHost(Nil, () => "", _ => (), _ => (), _ => None, (_, _) => { attempted = true; true })
    assertEquals(Runner.runEnv(k, host), Right("()"))
    assert(!attempted)
  }

  test("failure while encoding temporary content preserves the old destination and cleans up") {
    inWorkspace { dir =>
      val target = Files.writeString(dir.resolve("saved"), "before")
      assert(!AtomicFiles.replace(target.toString, "bad" + 0xd800.toChar))
      assertEquals(Files.readString(target), "before")
      assertEquals(dir.toFile.list().toList, List("saved"))
    }
  }

  // Run the same scenarios against the interpreter and fresh JVM/native processes.
  private def exercise(backend: Option[CompileBackend]): Unit = inWorkspace { dir =>
    val data = Files.createDirectory(dir.resolve("data"))
    val checkpoint = data.resolve("saved")
    val command = backend.map { kind =>
      val output = NativeCompiler.compile(source, paths, dir.resolve("checkpoint"), kind, strict = true)
        .fold(e => fail(e), identity).outputPath.toString
      if (kind == CompileBackend.Jvm) List("java", "-jar", output) else List(output)
    }
    def run(file: Path, args: String*): (Int, String, String) = {
      val argv = file.toString :: args.toList
      command match {
        case Some(cmd) =>
          val proc = new ProcessBuilder((cmd ++ argv)*).start()
          val out = new String(proc.getInputStream.readAllBytes(), UTF_8).trim
          val err = new String(proc.getErrorStream.readAllBytes(), UTF_8).trim
          (proc.waitFor(), out, err)
        case None =>
          val messages = new StringBuilder()
          val host = RuntimeHost.live(argv).copy(printLine = s => messages.append(s))
          Runner.runEnv(checked.kernelEnv, host) match {
            case Right(_) => (0, messages.toString, "")
            case Left(e) => (1, messages.toString, e)
          }
      }
    }

    assertEquals(run(checkpoint), (1, "", "Unhandled Fail effect: Cannot read checkpoint"))
    assert(!Files.exists(checkpoint))
    assertEquals(run(checkpoint, "reset"), (0, "Stage 0/8", ""))
    // Truncation would mutate the old file through both names.
    val old = Files.createLink(data.resolve("old"), checkpoint)
    assertEquals(run(checkpoint), (0, "Stage 1/8", ""))
    assertEquals(Files.readString(old), "0")
    assertEquals(Files.readString(checkpoint), "1")
    Files.writeString(checkpoint, "7")
    assertEquals(run(checkpoint), (0, "Stage 8/8", ""))
    assertEquals(run(checkpoint), (0, "Stage 8/8", ""))
    for (invalid <- List("9", "-1", "broken")) {
      Files.writeString(checkpoint, invalid)
      assertEquals(run(checkpoint), (1, "", "Unhandled Fail effect: Invalid checkpoint"))
      assertEquals(Files.readString(checkpoint), invalid)
    }
    val corrupt = "5" + 0.toChar + "9"
    Files.writeString(checkpoint, corrupt)
    val (code, out, err) = run(checkpoint)
    assertEquals(code, 1)
    assertEquals(out, "")
    assert(err.endsWith("Invalid checkpoint") || err.endsWith("Cannot read checkpoint"))
    assertEquals(Files.readString(checkpoint), corrupt)
    val blocked = Files.createDirectory(data.resolve("blocked"))
    val marker = Files.writeString(blocked.resolve("marker"), "untouched")
    assertEquals(run(blocked, "reset"), (1, "", s"Unhandled Fail effect: Replace failed: $blocked"))
    assertEquals(Files.readString(marker), "untouched")
    assertEquals(data.toFile.list().toSet, Set("saved", "old", "blocked"))
  }

  test("interpreter resumes a saved checkpoint and preserves old contents on failure") {
    exercise(None)
  }
  test("standalone JAR resumes a saved checkpoint and preserves old contents on failure") {
    exercise(Some(CompileBackend.Jvm))
  }
  test("native program resumes a saved checkpoint and preserves old contents on failure") {
    assume(NativeCompiler.detectCCompiler().isDefined, "requires a C compiler")
    exercise(Some(CompileBackend.Native))
  }
  test("LLVM program resumes a saved checkpoint and preserves old contents on failure") {
    assume(LlvmCompiler.clang.isRight, "requires clang")
    exercise(Some(CompileBackend.Llvm))
  }
}
