package tautic.backend

import java.net.URI
import java.net.http.{HttpClient, HttpRequest, HttpResponse}
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import java.security.KeyStore
import java.util.concurrent.{CompletableFuture, TimeUnit}
import javax.net.ssl.{SSLContext, TrustManagerFactory}
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.extract.Erasure

/** Runs examples/private-tasks with real connections and a database in a file. */
class PrivateTasksSuite extends FunSuite {
  override val munitTimeout: Duration = 5.minutes

  private val paths = List(Path.of("."), Path.of("stdlib"))
  private val program = Path.of("examples/private-tasks/src/Main.taut")

  private def installed: Boolean =
    System.getProperty("os.name") == "Linux" && LlvmCompiler.clang.isRight &&
      new ProcessBuilder("sh", "-c", "echo '#include <sqlite3.h>' | cc -E - > /dev/null 2>&1").start().waitFor() == 0

  private def check(command: Path => List[String]): Unit = {
    assume(installed, "requires clang and SQLite")
    val dir = Files.createTempDirectory("tautic-tasks")
    try {
      val run = command(dir.resolve("app"))
      val database = dir.resolve("tasks.db").toString

      /** Starts the program at a free port, and passes the function that sends requests to it. */
      def serving(arguments: String*)(body: ((String, String, String) => HttpResponse[String]) => Unit): Unit = {
        val p = new ProcessBuilder((run ++ (database +: "0" +: arguments))*).redirectError(ProcessBuilder.Redirect.INHERIT).start()
        try {
          val address = p.inputReader(UTF_8).readLine()
          assert(address != null, "the server did not start")
          // The certificate names localhost.
          val base = address.replace("127.0.0.1", "localhost")
          val client = (if (arguments.length < 2) HttpClient.newBuilder() else HttpClient.newBuilder().sslContext(trusting(dir))).build()
          body { (path, cookie, form) =>
            val request = HttpRequest.newBuilder(URI.create(base + path)).timeout(java.time.Duration.ofMinutes(1))
            if (cookie.nonEmpty) request.header("Cookie", cookie)
            if (form.nonEmpty) request.header("Content-Type", "application/x-www-form-urlencoded").POST(HttpRequest.BodyPublishers.ofString(form))
            client.send(request.build(), HttpResponse.BodyHandlers.ofString())
          }
        } finally {
          p.destroyForcibly()
          p.waitFor(60, TimeUnit.SECONDS)
        }
      }
      def cookie(r: HttpResponse[String]): String = {
        assertEquals(r.statusCode, 303, r.body)
        r.headers.firstValue("Set-Cookie").get
      }

      var ann = ""
      serving() { send =>
        val set = cookie(send("register", "", "name=Ann&password=correct+horse"))
        assert(set.matches("session=[A-Za-z0-9_-]{43}; Path=/; Max-Age=604800; HttpOnly; SameSite=Lax"), set)
        ann = set.takeWhile(_ != ';')
        val bob = cookie(send("register", "", "name=Bob&password=battery+staple")).takeWhile(_ != ';')
        assertNotEquals(ann, bob)
        assertEquals(send("tasks", ann, "text=caf%C3%A9+%26+%3Cb%3E").statusCode, 303)
        assertEquals(send("tasks/delete", bob, "task=1").statusCode, 404)
        assert(send("", ann, "").body.contains("<span>café &amp; &lt;b&gt;</span>"))
        assert(!send("", bob, "").body.contains("café"))
        assertEquals(send("sign-in", "", "name=Ann&password=battery+staple").statusCode, 401)
        // Other pages do not wait for passwords.
        val checks = List.fill(3)(CompletableFuture.supplyAsync(() => send("sign-in", "", "name=Ann&password=battery+staple").statusCode))
        assertEquals(send("", "", "").statusCode, 200)
        assert(checks.exists(!_.isDone))
        for (check <- checks) assertEquals(check.get(60, TimeUnit.SECONDS).intValue, 401)
      }
      val stored = new String(Files.readAllBytes(Path.of(database)), java.nio.charset.StandardCharsets.ISO_8859_1)
      assert(stored.contains("pbkdf2-sha256$600000$"))
      for (secret <- List("correct horse", ann.drop("session=".length))) assert(!stored.contains(secret))

      // Sessions and passwords are still there after a restart, now with https.
      val tls = new TlsServer(dir, Array("TLSv1.3"))
      try serving(tls.certificate.toString, tls.key.toString) { send =>
        assert(send("", ann, "").body.contains("Tasks of Ann"))
        assert(cookie(send("sign-in", "", "name=ann&password=correct+horse")).endsWith("; Secure"))
        assert(cookie(send("sign-out", ann, " ")).contains("Max-Age=0"))
        assert(send("", ann, "").body.contains("<h2>Sign in</h2>"))
      }
      finally tls.close()

      // Behind a proxy with https, the program itself uses http.
      serving("proxy") { send => assert(cookie(send("sign-in", "", "name=ann&password=correct+horse")).endsWith("; Secure")) }
    } finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p)) finally files.close()
    }
  }

  private def trusting(dir: Path): SSLContext = {
    val store = KeyStore.getInstance("PKCS12")
    store.load(null, null)
    val authority = Files.newInputStream(dir.resolve("ca.pem"))
    try store.setCertificateEntry("ca", java.security.cert.CertificateFactory.getInstance("X.509").generateCertificate(authority))
    finally authority.close()
    val managers = TrustManagerFactory.getInstance(TrustManagerFactory.getDefaultAlgorithm)
    managers.init(store)
    val context = SSLContext.getInstance("TLS")
    context.init(null, managers.getTrustManagers, null)
    context
  }

  test("private tasks keeps users apart, also after a restart and with https") {
    check(out => List(LlvmCompiler.compile(program, paths, out, Erasure.ExtractionOptions(), List("-DTAUT_CHECK")).fold(e => fail(e), _.outputPath.toString)))
  }

  test("private tasks works in a JAR") {
    check(out => List("java", "-jar", NativeCompiler.compile(program, paths, out, CompileBackend.Jvm).fold(e => fail(e), _.outputPath.toString)))
  }
}
