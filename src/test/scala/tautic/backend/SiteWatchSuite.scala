package tautic.backend

import java.net.InetSocketAddress
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import java.util.HexFormat
import java.util.concurrent.{ConcurrentLinkedQueue, CyclicBarrier, Executors, TimeUnit}
import javax.crypto.Mac
import javax.crypto.spec.SecretKeySpec
import scala.concurrent.duration.*
import scala.jdk.CollectionConverters.*
import com.sun.net.httpserver.{HttpExchange, HttpServer}
import munit.FunSuite
import tautic.extract.Erasure

/** Runs examples/site-watch with a site that fails, a receiver of notices and a database in a file. */
class SiteWatchSuite extends FunSuite {
  override val munitTimeout: Duration = 5.minutes

  private val paths = List(Path.of("."), Path.of("stdlib"))
  private val program = Path.of("examples/site-watch/src/Main.taut")

  private def installed: Boolean =
    System.getProperty("os.name") == "Linux" && LlvmCompiler.clang.isRight &&
      new ProcessBuilder("sh", "-c", "echo '#include <sqlite3.h>' | cc -E - > /dev/null 2>&1").start().waitFor() == 0

  private def check(command: Path => List[String]): Unit = {
    assume(installed, "requires clang and SQLite")
    val dir = Files.createTempDirectory("tautic-watch")
    val server = HttpServer.create(new InetSocketAddress("127.0.0.1", 0), 0)
    @volatile var status = 200
    @volatile var receives = true
    val notices = new ConcurrentLinkedQueue[(String, String)]()
    def answer(x: HttpExchange, code: Int, text: String): Unit = {
      val bytes = text.getBytes(UTF_8)
      x.sendResponseHeaders(code, bytes.length.toLong)
      x.getResponseBody.write(bytes)
      x.close()
    }
    server.createContext("/site", x => answer(x, status, "welcome"))
    server.createContext("/notices", { x =>
      val body = new String(x.getRequestBody.readAllBytes(), UTF_8)
      if (receives) notices.add((body, x.getRequestHeaders.getFirst("X-Signature")))
      answer(x, if (receives) 200 else 503, "")
    })
    val threads = Executors.newCachedThreadPool()
    val meeting = new CyclicBarrier(3)
    server.setExecutor(threads)
    server.createContext("/meet", { x =>
      meeting.await(60, TimeUnit.SECONDS)
      answer(x, 200, "")
    })
    server.start()
    try {
      val base = s"http://127.0.0.1:${server.getAddress.getPort}"
      val settings = dir.resolve("settings.json")
      Files.writeString(settings, s"""{"database": "${dir.resolve("watch.db")}", "every": "1s", "failures": 2, "webhook": "$base/notices",
        "sites": [{"name": "good", "url": "$base/site", "contains": "come"}, {"name": "text", "url": "$base/site", "contains": "bye"}]}""")
      val run = command(dir.resolve("app"))
      def start(arguments: String*): Process = {
        val p = new ProcessBuilder((run ++ arguments)*).redirectErrorStream(true)
        p.environment.put("SITE_WATCH_SECRET", "key")
        p.start()
      }
      def finish(arguments: String*): (Int, List[String]) = {
        val p = start(arguments*)
        val out = new String(p.getInputStream.readAllBytes(), UTF_8)
        (p.waitFor(), out.linesIterator.map(_.replaceAll("\\d+ ms", "N ms")).toList)
      }
      val file = settings.toString
      val waits = "the notice could not be sent and waits for the next round"

      assertEquals(finish(file, "once"), (0, List("good: good, N ms", "text: the text is missing")))
      status = 500
      receives = false
      // Each program starts with what the one before stored.
      assertEquals(finish(file, "once"), (0, List("good: status 500", "text: status 500", waits)))
      assertEquals(finish(file, "once"), (0, List("good: status 500", "text: status 500", waits)))
      status = 200
      receives = true
      assertEquals(finish(file, "once"), (0, List("good: good, N ms", "text: the text is missing")))
      val received = notices.asScala.toList
      assertEquals(received.map(_._1.replaceAll("\"at\":\"[^\"]*Z\"", "AT")), List(
        """{"site":"text","state":"down",AT,"detail":"status 500"}""",
        """{"site":"good","state":"down",AT,"detail":"status 500"}""",
        """{"site":"good","state":"up",AT,"detail":""}"""))
      for ((body, signature) <- received) {
        val mac = Mac.getInstance("HmacSHA256")
        mac.init(new SecretKeySpec("key".getBytes(UTF_8), "HmacSHA256"))
        assertEquals(signature, "sha256=" + HexFormat.of().formatHex(mac.doFinal(body.getBytes(UTF_8))))
      }
      assertEquals(finish(file, "report"), (0, List("The last 24 hours",
        "good: 50.00% of 4 checks good, N ms on average, now up", "text: 0.00% of 4 checks good, N ms on average, now down")))

      val watch = start(file, "watch")
      try {
        val lines = watch.inputReader(UTF_8)
        val begin = System.nanoTime()
        val rounds = List.fill(6)(lines.readLine().takeWhile(_ != ','))
        assertEquals(rounds, List.fill(3)(List("good: good", "text: the text is missing")).flatten)
        val seconds = (System.nanoTime() - begin) / 1e9
        assert(seconds > 1.0 && seconds < 60, s"three rounds took $seconds seconds")
      } finally {
        watch.destroyForcibly()
        watch.waitFor(60, TimeUnit.SECONDS)
      }
      assertEquals(notices.size, 3)

      // Each of the three sites answers only when the requests to the others are there too.
      Files.writeString(settings, s"""{"database": "${dir.resolve("other.db")}", "sites": [${List("a", "b", "c").map(n =>
        s"""{"name": "$n", "url": "$base/meet"}""").mkString(", ")}]}""")
      assertEquals(finish(file, "once"), (0, List("a: good, N ms", "b: good, N ms", "c: good, N ms")))

      Files.writeString(settings, """{"database": "w.db", "evry": "1s", "sites": []}""")
      assertEquals(finish(file, "once"), (1, List(s"$file: /evry: unknown field")))
    } finally {
      server.stop(0)
      threads.shutdownNow()
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p)) finally files.close()
    }
  }

  test("the site watch reports each change once, also after a restart") {
    check(out => List(LlvmCompiler.compile(program, paths, out, Erasure.ExtractionOptions(), List("-DTAUT_CHECK")).fold(e => fail(e), _.outputPath.toString)))
  }

  test("the site watch works in a JAR") {
    check(out => List("java", "-jar", NativeCompiler.compile(program, paths, out, CompileBackend.Jvm).fold(e => fail(e), _.outputPath.toString)))
  }
}
