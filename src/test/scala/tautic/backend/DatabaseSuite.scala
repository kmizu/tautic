package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import scala.concurrent.duration.*
import scala.jdk.CollectionConverters.*
import munit.FunSuite
import tautic.extract.Erasure

/** Starts a PostgreSQL server, if one is installed. */
class DatabaseSuite extends FunSuite {
  override val munitTimeout: Duration = 5.minutes

  private val paths = List(Path.of("."), Path.of("stdlib"))
  private val program = Path.of("src/test/resources/DatabaseTalk.taut")

  private def execute(command: String*): (Int, String) = {
    val p = new ProcessBuilder(command*).redirectError(ProcessBuilder.Redirect.DISCARD).start()
    val out = new String(p.getInputStream.readAllBytes(), UTF_8)
    (p.waitFor(), out.replace("\r\n", "\n"))
  }

  private lazy val installed: Option[Path] = {
    val versions = Path.of("/usr/lib/postgresql")
    if (!Files.isDirectory(versions)) None
    else {
      val found = Files.list(versions)
      try found.iterator.asScala.map(_.resolve("bin")).filter(d => Files.isExecutable(d.resolve("initdb"))).toList.sorted.lastOption
      finally found.close()
    }
  }

  private var port = 0
  private var directory = ""
  // The server refuses to run as root.
  private val user = if (System.getProperty("user.name") == "root") List("runuser", "-u", "postgres", "--") else Nil

  private def control(arguments: String*): Unit = {
    val (exit, out) = execute((user ::: installed.get.resolve("pg_ctl").toString :: "-D" :: s"$directory/data" :: arguments.toList)*)
    assertEquals(exit, 0, out)
  }

  override def beforeAll(): Unit = {
    if (sys.env.get("TAUTIC_REQUIRE_NATIVE").contains("true") && System.getProperty("os.name") == "Linux")
      assert(installed.isDefined, "PostgreSQL is required")
    if (installed.isDefined) {
      directory = execute((user ::: List("mktemp", "-d"))*)._2.trim
      val script = """printf 's\303\251cret p\n' > "$1/pw" && "$2/initdb" -D "$1/data" -U tester -A scram-sha-256 --pwfile="$1/pw" -E UTF8 --no-locale &&
        |printf 'host all open 127.0.0.1/32 trust\nhost all plain 127.0.0.1/32 password\nhost all all 127.0.0.1/32 scram-sha-256\nlocal all all trust\n' > "$1/data/pg_hba.conf"""".stripMargin
      val (exit, out) = execute((user ::: List("sh", "-c", script, "sh", directory, installed.get.toString))*)
      assertEquals(exit, 0, out)
      // The key belongs to the user of the server.
      val certificate = "openssl req -x509 -newkey rsa:2048 -nodes -days 30 -subj /CN=localhost -addext subjectAltName=DNS:localhost" +
        " -keyout \"$1/data/server.key\" -out \"$1/data/server.crt\" && chmod 755 \"$1\" && cp \"$1/data/server.crt\" \"$1/root.pem\" && chmod 644 \"$1/root.pem\""
      val (made, log) = execute((user ::: List("sh", "-c", certificate, "sh", directory))*)
      assertEquals(made, 0, log)
      val free = new java.net.ServerSocket(0)
      port = free.getLocalPort
      free.close()
      control("-w", "-l", s"$directory/log", "-o", s"-p $port -k $directory -c listen_addresses=127.0.0.1 -c ssl=on", "start")
      for (name <- List("open", "plain")) {
        val made = execute(installed.get.resolve("psql").toString, "-h", directory, "-p", port.toString, "-U", "tester", "-c", s"CREATE ROLE $name LOGIN SUPERUSER PASSWORD 'secret'", "postgres")
        assertEquals(made._1, 0)
      }
    }
  }

  override def afterAll(): Unit = if (port != 0) {
    control("-m", "immediate", "stop")
    execute((user ::: List("rm", "-r", directory))*)
  }

  private def expected(size: Int): String =
    s"""done
      |1 [t,n,b,none,raw,dec,day] ''; DROP TABLE account; -- é😀',-9007199254740993,yes,null,3 bytes,'1.50','2026-12-26'
      |1 [?column?] yes
      |1 [a,b,c,d] 0.1,-1.5e300,NaN,-Infinity
      |2 [name,money] 'a',100 | 'b',0
      |23505 duplicate key value violates unique constraint "account_pkey" (Key (name)=(a) already exists.)
      |42601 syntax error at or near "SELEC"
      |22021 invalid byte sequence for encoding "UTF8": 0x00
      |22023 The statement contains the character U+0000
      |08P01 bind message supplies 0 parameters, but prepared statement "" requires 1
      |0 []${" "}
      |0 []${" "}
      |30 rows
      |23514 new row for relation "account" violates check constraint "account_money_check" (Failing row contains (a, -10).)
      |25P02 The transaction was undone, because a statement in it had failed
      |2 [name,money] 'a',70 | 'b',30
      |$size rows
      |23505 duplicate key value violates unique constraint "account_pkey" (Key (name)=(m0) already exists.)
      |1 [count,?column?] ${size + 2},yes
      |$size $size $size,'${"é" * 40}'
      |${size * 100}
      |0 []${" "}
      |1 [a "b"] 1
      | timeout
      | closed
      | terminating connection due to administrator command
      | closed
      |""".stripMargin.replace("\r\n", "\n")

  private def withProgram(backend: CompileBackend)(body: String => Unit): Unit = {
    val dir = Files.createTempDirectory("tautic-database")
    var result: Option[scala.util.Try[Unit]] = None
    val work = new Thread(null, () => result = Some(scala.util.Try {
      val out = dir.resolve("app")
      body((if (backend == CompileBackend.Llvm) LlvmCompiler.compile(program, paths, out, Erasure.ExtractionOptions(), List("-DTAUT_CHECK"))
        else NativeCompiler.compile(program, paths, out, backend)).fold(e => fail(e), identity).outputPath.toString)
    }), "large-stack", 1L << 29)
    try { work.start(); work.join(); result.get.get }
    finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p)) finally files.close()
    }
  }

  test("LLVM output logs in with a password and uses PostgreSQL") {
    assume(installed.isDefined, "requires PostgreSQL")
    assume(LlvmCompiler.clang.isRight, "requires clang")
    withProgram(CompileBackend.Llvm) { app =>
      assertEquals(execute(app, s"postgres://tester:s%C3%A9cret%20p@127.0.0.1:$port/postgres?sslmode=disable", "20000"), (0, expected(20000)))
      assertEquals(execute(app, s"postgres://tester:secret@127.0.0.1:$port/postgres"), (0, "28P01 password authentication failed for user \"tester\"\n"))
      assertEquals(execute(app, s"postgres://plain:secret@127.0.0.1:$port/postgres"),
        (0, " The server asks for a password without SCRAM-SHA-256, which is not safe without TLS\n"))
      assertEquals(execute(app, s"postgres://open@127.0.0.1:$port/none"), (0, "3D000 database \"none\" does not exist\n"))
      // The certificate is for "localhost" and comes from no known authority.
      assertEquals(execute(app, s"postgres://open@localhost:$port/postgres?sslmode=require"), (0, " untrusted\n"))
      assertEquals(execute(app, s"postgres://open@127.0.0.1:$port/postgres", "10", s"$directory/root.pem"), (0, " untrusted\n"))
      assertEquals(execute(app, s"postgres://tester:s%C3%A9cret%20p@localhost:$port/postgres", "20000", s"$directory/root.pem"), (0, expected(20000)))
      assertEquals(execute(app, s"postgres://plain:secret@localhost:$port/postgres", "10", s"$directory/root.pem"), (0, expected(10)))
      assertEquals(execute(app, s"postgres://plain:wrong@localhost:$port/postgres", "10", s"$directory/root.pem"),
        (0, "28P01 password authentication failed for user \"plain\"\n"))
      control("-w", "-l", s"$directory/log", "-o", s"-p $port -k $directory -c listen_addresses=127.0.0.1", "restart")
      assertEquals(execute(app, s"postgres://open@localhost:$port/postgres?sslmode=verify-full"), (0, " The server does not support TLS\n"))
      control("-w", "-l", s"$directory/log", "-o", s"-p $port -k $directory -c listen_addresses=127.0.0.1 -c ssl=on", "restart")
    }
  }

  test("a JAR uses PostgreSQL") {
    assume(installed.isDefined, "requires PostgreSQL")
    withProgram(CompileBackend.Jvm)(app => assertEquals(execute("java", "-jar", app, s"postgres://tester:s%C3%A9cret%20p@localhost:$port/postgres", "600", s"$directory/root.pem"), (0, expected(600))))
  }

  test("the evaluator uses PostgreSQL") {
    assume(installed.isDefined, "requires PostgreSQL")
    assertEquals(execute("java", "-Xss512m", "-cp", sys.props("java.class.path"), "tautic.Main", "run", program.toString, "--",
      s"postgres://tester:s%C3%A9cret%20p@localhost:$port/postgres", "20", s"$directory/root.pem"), (0, expected(20)))
  }
}
