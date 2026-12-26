package tautic.backend

import java.io.{ByteArrayOutputStream, PrintStream}
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, Paths}
import java.util.concurrent.TimeUnit
import scala.concurrent.duration.*
import scala.jdk.CollectionConverters.*
import scala.util.Using
import munit.FunSuite
import tautic.runtime.{Runner, RuntimeHost}

class BackendParitySuite extends FunSuite {
  override val munitTimeout: Duration = 3.minutes

  private val source = Paths.get("src/test/resources/BackendParity.taut")
  private val searchPaths = List(Paths.get("."), Paths.get("stdlib"))
  private val line = "A\u0000B" + ("x" * 4200) + "😀あ"
  private val number = "  +123456789012345678901234567890123456789  "

  test("native C11 matches the reference evaluator on BigInt, Unicode strings and AppIO") {
    val compiler = NativeCompiler.detectCCompiler()
    if (sys.env.get("TAUTIC_REQUIRE_NATIVE").contains("true")) {
      assert(compiler.isDefined, "Native parity is required but no C11 compiler is available")
    }
    assume(compiler.isDefined, "Native parity requires a C11 compiler")
    compareWithReference(CompileBackend.Native)
  }

  test("LLVM matches the reference evaluator on BigInt, Unicode strings and AppIO") {
    assume(LlvmCompiler.clang.isRight, "requires clang")
    compareWithReference(CompileBackend.Llvm)
  }

  test("standalone java -jar matches the reference evaluator on BigInt, Unicode strings and AppIO") {
    compareWithReference(CompileBackend.Jvm)
  }

  test("WebAssembly matches the reference evaluator on BigInt, Unicode strings and AppIO") {
    compareWithReference(CompileBackend.Wasm)
  }

  sys.env.get("TAUTIC_UBSAN_CC").foreach { cc =>
    test(s"optimized C11 matches the reference under $cc with undefined behavior checks") {
      compareWithReference(CompileBackend.C, Some(cc))
    }
  }

  test("standalone compilation rejects an unsupported effect driver before writing any artifact") {
    val temp = Files.createTempDirectory("tautic-unsupported-entry")
    try {
      for (backend <- List(CompileBackend.C, CompileBackend.Jvm) ++ StandaloneBackends.native.filter(_ == CompileBackend.Llvm)) {
        val result = NativeCompiler.compile(
          Paths.get("src/test/resources/UnsupportedIO.taut"), searchPaths, temp.resolve("app"), backend, strict = true
        )
        assert(result.left.exists(_.contains("tautic run")), result.toString)
      }
    } finally Files.delete(temp)
  }

  private def referenceOutput(directory: Path): Array[Byte] = {
    val lines = Iterator(line, number)
    val bytes = new ByteArrayOutputStream()
    val stdout = new PrintStream(bytes, true, UTF_8)
    val host = RuntimeHost.live(List(directory.toString)).copy(
      readLine = () => lines.nextOption().getOrElse(""),
      print = text => stdout.print(text),
      printLine = text => stdout.println(text)
    )
    Runner.runFile(source, searchPaths, host, strict = true).fold(fail(_), identity)
    val output = bytes.toString(UTF_8)
    assert(output.startsWith("Z=9223372036854775808 9223372036854775808 -9223372036854775809"))
    assert(output.contains("9223372036854775808,0,0 2,-1,2 -2,-1,2 -2,1,1 0,0,0"))
    assert(output.contains("4|2|😀|日😀本A|A\u0000B|true|4205|中x"))
    assert(output.contains("97,233,28450,128512,0,|-1,-1,-1,-1,-1,|a漢"), output)
    assert(output.contains("missing true false missing"))
    bytes.toByteArray
  }

  private def compareWithReference(backend: CompileBackend, sanitizerCompiler: Option[String] = None): Unit = {
    val temp = Files.createTempDirectory("tautic-backend-parity")
    try {
      val reference = Files.createDirectory(temp.resolve("reference"))
      val actual = Files.createDirectory(temp.resolve("actual"))
      val dataFile = Paths.get("nested", "記録.txt")
      val expectedOutput = referenceOutput(reference)
      val expectedFile = Files.readAllBytes(reference.resolve(dataFile))
      assertEquals(new String(expectedFile, UTF_8), "始😀" + line + "終")

      val result = NativeCompiler.compile(source, searchPaths, temp.resolve("app"), backend, strict = true)
        .fold(fail(_), identity)
      val command = backend match {
        case CompileBackend.Native | CompileBackend.Llvm => List(result.outputPath.toString)
        case CompileBackend.Jvm => List("java", "-jar", result.outputPath.toString)
        case CompileBackend.Wasm =>
          val driver = Files.writeString(temp.resolve("driver.mjs"), """
            |import {load,runIO} from "./app.mjs";
            |import fs from "node:fs";
            |const lines = fs.readFileSync(0,"utf8").split(/\r?\n/);
            |const app = await load(fs.readFileSync("app.wasm"));
            |await runIO(app.main(), {
            |  args: process.argv.slice(2), newline: (await import('node:os')).EOL,
            |  readLine: () => lines.shift() ?? "",
            |  write: text => process.stdout.write(text),
            |  readFile(path) {
            |    try { return fs.readFileSync(path,"utf8"); } catch { return null; }
            |  },
            |  writeFile(path,text) {
            |    try {
            |      fs.mkdirSync(new URL("./actual/nested/",import.meta.url),{recursive:true});
            |      fs.writeFileSync(path,text);
            |      return true;
            |    } catch { return false; }
            |  }
            |});
            |""".stripMargin)
          List("node", driver.toString)
        case CompileBackend.C =>
          val binary = temp.resolve("sanitized")
          val compile = new ProcessBuilder(
            sanitizerCompiler.get, "-std=c11", "-O2", "-fsanitize=undefined", "-fno-sanitize-recover",
            result.outputPath.toString, "-o", binary.toString
          ).inheritIO().start()
          assertEquals(compile.waitFor(), 0)
          List(binary.toString)
        case CompileBackend.Auto => fail("Choose a concrete backend for parity testing")
      }
      val stdin = Files.writeString(temp.resolve("stdin"), line + "\r\n" + number + "\n", UTF_8)
      val stdout = temp.resolve("stdout")
      val builder = new ProcessBuilder((command :+ actual.toString)*)
        .directory(temp.toFile)
        .redirectInput(stdin.toFile)
        .redirectOutput(stdout.toFile)
        .redirectError(ProcessBuilder.Redirect.INHERIT)
      builder.environment().remove("CLASSPATH")
      val program = builder.start()
      if (!program.waitFor(30, TimeUnit.SECONDS)) {
        program.destroyForcibly().waitFor()
        fail(s"$backend execution timed out")
      }
      assertEquals(program.exitValue(), 0)
      assertSameBytes("stdout", expectedOutput, Files.readAllBytes(stdout))
      assertSameBytes("written file", expectedFile, Files.readAllBytes(actual.resolve(dataFile)))
    } finally {
      Using.resource(Files.walk(temp)) { paths =>
        paths.iterator().asScala.toList.reverse.foreach(Files.deleteIfExists)
      }
    }
  }

  private def assertSameBytes(label: String, expected: Array[Byte], actual: Array[Byte]): Unit = {
    val index = java.util.Arrays.mismatch(expected, actual)
    assertEquals(index, -1, s"$label differs at byte $index (expected ${expected.length} bytes, got ${actual.length})")
  }
}
