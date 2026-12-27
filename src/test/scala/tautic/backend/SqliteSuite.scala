package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.extract.Erasure

/** Uses a database in a file, if SQLite is installed. */
class SqliteSuite extends FunSuite {
  override val munitTimeout: Duration = 5.minutes

  private val paths = List(Path.of("."), Path.of("stdlib"))
  private val program = Path.of("src/test/resources/SqliteTalk.taut")

  private def installed: Boolean = {
    val found = System.getProperty("os.name") == "Linux" && LlvmCompiler.clang.isRight &&
      execute(List("sh", "-c", "echo '#include <sqlite3.h>' | cc -E - > /dev/null"))._1 == 0
    if (sys.env.get("TAUTIC_REQUIRE_NATIVE").contains("true") && System.getProperty("os.name") == "Linux")
      assert(found, "clang and SQLite are required")
    found
  }

  private def execute(command: List[String]): (Int, String) = {
    val p = new ProcessBuilder(command*).redirectError(ProcessBuilder.Redirect.DISCARD).start()
    val out = new String(p.getInputStream.readAllBytes(), UTF_8)
    (p.waitFor(), out)
  }

  private def expected(size: Int): String =
    s"""done
      |1 [t,n,b,none,raw,f,empty,kind,size] ''; DROP TABLE account; -- é😀',-9223372036854775808,1,null,3 bytes,0.1,0 bytes,'blob',28
      |1 [?1 = x'00ff5c',?2 = '',typeof(?2)] 1,1,'text'
      |20 A number does not fit into 64 bits
      |21 The statement has 2 parameters, but 1 were given
      |21 Only one statement is allowed here
      |1 [1] 1
      |21 Only one statement is allowed here
      |1 [CAST(x'41ff42' AS TEXT)] 'A\uFFFDB'
      |1 [zero] 'a\u0000b'
      |21 The text contains the character U+0000
      |0 []${" "}
      |1 near "SELEC": syntax error
      |1555 UNIQUE constraint failed: account.name
      |0 []${" "}
      |1 [name] 'c'
      |1 []${" "}
      |1 paid
      |275 CHECK constraint failed: money >= 0
      |2 [name,money] 'a',70 | 'b',30
      |$size rows
      |1555 UNIQUE constraint failed: account.name
      |1 [count(*),sum(money)] ${size + 2},${100L + size.toLong * (size - 1) / 2}
      |${size + 2} ${size + 2}
      |0 []${" "}
      |787 FOREIGN KEY constraint failed
      | closed
      |1 [count(*)] ${size + 2}
      |""".stripMargin.replace("\r\n", "\n")

  /** `command` receives the path for a compiled program. */
  private def check(size: Int)(command: Path => List[String]): Unit = {
    assume(installed, "requires clang and SQLite")
    val dir = Files.createTempDirectory("tautic-sqlite")
    var result: Option[scala.util.Try[Unit]] = None
    val work = new Thread(null, () => result = Some(scala.util.Try {
      val run = command(dir.resolve("app"))
      assertEquals(execute(run ::: List(dir.resolve("data.db").toString, size.toString)), (0, expected(size)))
      assertEquals(execute(run ::: List(dir.resolve("none/data.db").toString)), (0, "14 unable to open database file\n"))
    }), "large-stack", 1L << 29)
    try { work.start(); work.join(); result.get.get }
    finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p)) finally files.close()
    }
  }

  test("LLVM output keeps rows in a file") {
    check(20000) { out =>
      List(LlvmCompiler.compile(program, paths, out, Erasure.ExtractionOptions(), List("-DTAUT_CHECK")).fold(e => fail(e), _.outputPath.toString))
    }
  }

  test("a JAR keeps rows in a file") {
    check(2000)(out => List("java", "-jar", NativeCompiler.compile(program, paths, out, CompileBackend.Jvm).fold(e => fail(e), _.outputPath.toString)))
  }

  test("the evaluator keeps rows in a file") {
    check(100)(_ => List("java", "-Xss512m", "-cp", sys.props("java.class.path"), "tautic.Main", "run", program.toString, "--"))
  }

  test("a scenario test gets the same answers without a file") {
    assume(installed, "requires clang and SQLite")
    val dir = Files.createTempDirectory("tautic-scenario")
    val copy = Files.copy(program, dir.resolve("SqliteTalk.taut"))
    Files.writeString(dir.resolve("SqliteTalk.test.json"),
      s"""[{"name":"talk","args":["data.db","100"],"stdout":${tautic.util.Json.Str(expected(100)).compact},"expectFiles":{},
         |"expectRows":[{"database":"data.db","query":"SELECT count(*) FROM account","rows":[[102]]}]}]""".stripMargin)
    var results: Either[String, List[String]] = Left("no result")
    val work = new Thread(null, () => results = tautic.tooling.AppTests.run(copy, paths, strict = true, total = true).map(_.flatMap(_.errors)), "large-stack", 1L << 29)
    work.start()
    work.join()
    assertEquals(results, Right(Nil))
  }
}
