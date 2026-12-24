package tautic.backend

import java.net.URI
import java.net.http.{HttpClient, HttpRequest, HttpResponse}
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, Paths}
import java.util.concurrent.TimeUnit
import scala.concurrent.duration.*
import scala.jdk.CollectionConverters.*
import scala.util.Using
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{Runner, RuntimeHost, WebServer}
import tautic.util.Json

class BookingParitySuite extends FunSuite {
  override val munitTimeout: Duration = 3.minutes

  private val source = Paths.get("examples", "VerifiedBookingApp.taut")
  private val searchPaths = List(Paths.get("."), Paths.get("stdlib"))

  private case class Totals(held: Int, confirmed: Int, revenue: Int)
  private case class Step(command: String, status: Int, current: Totals, event: String = "none", invalid: Boolean = false) {
    val Array(op, booking, request) = command.split(":")
  }

  private val empty = Totals(0, 0, 0)
  private val paid = Totals(1, 1, 5000)
  private val refunded = Totals(1, 0, 1000)
  private val released = Totals(0, 0, 1000)
  private val full = Totals(50, 0, 1000)

  // One uninterrupted session. Identical commands must return the original reply
  // even when the current state and the event emitted by this call have changed.
  private val steps = List(
    Step("hold:bad:1", 400, empty, invalid = true),
    Step("hold:1:0", 400, empty, invalid = true),
    Step("hold:1:1", 200, Totals(1, 0, 0)),
    Step("hold:2:2", 200, Totals(2, 0, 0)),
    Step("confirm:1:3", 201, paid, "charge"),
    Step("confirm:1:3", 201, paid),
    Step("confirm:2:3", 409, paid),
    Step("cancel:1:3", 409, paid),
    Step("confirm:1:4", 400, paid),
    Step("cancel:1:5", 200, refunded, "refund"),
    Step("confirm:1:3", 201, refunded),
    Step("cancel:1:5", 200, refunded),
    Step("cancel:1:6", 400, refunded),
    Step("release:2:7", 200, released),
    // Truncating these IDs to 64 bits would alias booking 1 and request 3.
    Step("hold:18446744073709551617:18446744073709551619", 200, refunded),
    Step("release:18446744073709551617:8", 200, released)
  ) ++ (3 to 52).map { id =>
    Step(s"hold:$id:${id + 100}", 200, Totals(id - 2, 0, 1000))
  } ++ List(
    Step("hold:53:153", 400, full),
    Step("release:3:154", 200, Totals(49, 0, 1000)),
    Step("hold:53:153", 400, Totals(49, 0, 1000)),
    Step("hold:53:155", 200, full)
  )

  private val arguments = steps.map(_.command) :+ "snapshot"

  private lazy val kernel = {
    val env = Elaborator.checkFile(source, ElabEnv(searchPaths = searchPaths)).fold(d => fail(d.formatHuman()), identity)
    assert(env.kernelEnv.allAxiomsUsed.isEmpty)
    assert(env.kernelEnv.allPartialDefs.isEmpty)
    for (name <- List("retryAfter", "conflictAfter", "paymentsAtMostOnce", "stepSettled",
                      "allCommandsPreserveTotals", "allHttpStatesValid", "neverReturns5xx")) {
      assert(env.kernelEnv.defs.contains(name), s"Missing proof $name")
    }
    env.kernelEnv
  }

  test("bypassing a recorded receipt breaks the proof of the cached step") {
    val file = source.resolveSibling("BookingReplay.taut")
    val original = Files.readString(file)
    val mutant = original.replace(
      "case Option.Some(old) => Outcome(s, cachedReply(s, c, old), BookingEvent.NoEvent)",
      "case Option.Some(old) => remember(s, c, decide(s.booking, c))"
    )
    assertNotEquals(mutant, original)
    val env = ElabEnv(searchPaths = file.getParent :: searchPaths)
    val error = Elaborator.checkSource(file.toString, mutant, env).left.toOption
      .getOrElse(fail("Re-executing a cached command must fail verification"))
    assertEquals(error.code, "T010", error.formatHuman())
  }

  private lazy val reference = {
    val text = new StringBuilder
    val host = RuntimeHost.live(arguments).copy(
      print = s => text.append(s),
      printLine = s => text.append(s).append('\n')
    )
    Runner.runEnv(kernel, host).fold(fail(_), identity)
    text.toString.linesIterator.toList
  }

  test("retries keep the first response and emit no new payment, including after cancellation or a sellout") {
    assertEquals(reference.size, arguments.size)
    val replies = scala.collection.mutable.Map.empty[String, String]
    val events = steps.zip(reference).zipWithIndex.map { case ((step, line), index) =>
      val clue = s"step ${index + 1} ${step.command}"
      val fields = line.split("\t", -1)
      assertEquals(fields.length, 3, clue)
      val Array(status, body, snapshot) = fields
      assertEquals(status, step.status.toString, clue)
      val reply = Json.parse(body).fold(fail(_), identity)
      val state = Json.parse(snapshot).fold(fail(_), identity)
      val replay = replies.contains(step.command)
      assertEquals(body, replies.getOrElseUpdate(step.command, body), clue)
      val Totals(held, confirmed, revenue) = step.current
      val expected = List(
        "available" -> (50 - held - confirmed), "held" -> held, "confirmed" -> confirmed,
        "customerBalance" -> (100000 - revenue), "venueRevenue" -> revenue
      )
      for ((key, value) <- expected) {
        assertEquals(state.field(key), Some(Json.Num(value)), clue)
        if (step.status < 300 && !replay) assertEquals(reply.field(key), Some(Json.Num(value)), clue)
      }
      // Json.Num stores a Double. Inspect the exact decimal ID even above 2^63.
      val id = if (step.invalid) "0" else step.booking
      assert(snapshot.contains(s""""bookingId":$id,""") || snapshot.endsWith(s""""bookingId":$id}"""), clue)
      val event = state.field("event").flatMap(_.asString).getOrElse(fail(clue))
      assertEquals(event, step.event, clue)
      event
    }
    assertEquals(events.filterNot(_ == "none"), List("charge", "refund"))
    val snapshot = Json.parse(reference.last).fold(fail(_), identity)
    val history = snapshot.field("history").flatMap(_.asArr).getOrElse(fail("Missing receipts"))
    assertEquals(history.size, steps.filterNot(_.invalid).map(_.request).distinct.size)
    val seats = snapshot.field("seats").flatMap(_.asArr).getOrElse(fail("Missing seat history"))
    assertEquals(seats.size, 59)
    assert(reference.last.contains("""[1,"cancelled"]"""))
    assert(reference.last.contains("""[2,"released"]"""))
  }

  test("HTTP returns the CLI response and exposes the current state and event after every request") {
    val running = WebServer.startFromEnv(kernel, "app", port = 0).fold(fail(_), identity)
    try {
      val client = HttpClient.newHttpClient()
      def request(path: String) =
        HttpRequest.newBuilder(URI.create(running.url + path)).timeout(java.time.Duration.ofSeconds(10))
      val state = request("/api/state").GET().build()
      val lines = steps.map { step =>
        val form = s"booking=${step.booking}&request=${step.request}"
        val post = request(s"/api/${step.op}").POST(HttpRequest.BodyPublishers.ofString(form)).build()
        val reply = client.send(post, HttpResponse.BodyHandlers.ofString(UTF_8))
        val current = client.send(state, HttpResponse.BodyHandlers.ofString(UTF_8))
        assertEquals(current.statusCode(), 200, step.command)
        s"${reply.statusCode()}\t${reply.body()}\t${current.body()}"
      }
      val snapshot = client.send(request("/api/snapshot").GET().build(), HttpResponse.BodyHandlers.ofString(UTF_8))
      assertEquals(snapshot.statusCode(), 200)
      compare("HTTP", lines :+ snapshot.body())
    } finally running.stop()
  }

  test("standalone java -jar preserves the booking trace") {
    checkExecutable(CompileBackend.Jvm)
  }

  test("native C11 preserves the booking trace") {
    val compiler = NativeCompiler.detectCCompiler()
    if (sys.env.get("TAUTIC_REQUIRE_NATIVE").contains("true")) {
      assert(compiler.isDefined, "Native parity is required but no C11 compiler is available")
    }
    assume(compiler.isDefined, "Native parity requires a C11 compiler")
    checkExecutable(CompileBackend.Native)
  }

  test("LLVM preserves the booking trace") {
    assume(LlvmCompiler.clang.isRight, "requires clang")
    checkExecutable(CompileBackend.Llvm)
  }

  private def compare(engine: String, lines: List[String]): Unit = {
    assertEquals(lines.size, arguments.size, engine)
    assertEquals(reference.size, arguments.size, "reference")
    lines.zip(reference).zipWithIndex.foreach { case ((actual, expected), i) =>
      assertEquals(actual, expected, s"$engine step ${i + 1} ${arguments(i)}")
    }
  }

  private def checkExecutable(backend: CompileBackend): Unit = {
    val dir = Files.createTempDirectory("tautic-booking")
    try {
      val result = NativeCompiler.compile(source, searchPaths, dir.resolve("booking"), backend, strict = true)
        .fold(fail(_), identity)
      val app = result.outputPath.toString
      if (backend == CompileBackend.Jvm) {
        runExecutable(dir, List("java", "-jar", app))
      } else {
        runExecutable(dir, List(app))
        sys.env.get("TAUTIC_UBSAN_CC").filter(_ => backend == CompileBackend.Native).foreach { cc =>
          val checked = dir.resolve("booking-ubsan").toString
          val compile = new ProcessBuilder(
            cc, "-std=c11", "-O2", "-fsanitize=undefined", "-fno-sanitize-recover",
            result.cSourcePath.get.toString, "-o", checked
          ).inheritIO().start()
          assertEquals(compile.waitFor(), 0)
          runExecutable(dir, List(checked))
        }
      }
    } finally {
      Using.resource(Files.walk(dir)) { paths =>
        paths.iterator().asScala.toList.reverse.foreach(Files.deleteIfExists)
      }
    }
  }

  private def runExecutable(dir: Path, command: List[String]): Unit = {
    val output = dir.resolve("stdout")
    val builder = new ProcessBuilder((command ++ arguments)*)
      .directory(dir.toFile)
      .redirectOutput(output.toFile)
      .redirectError(ProcessBuilder.Redirect.INHERIT)
    builder.environment().remove("CLASSPATH")
    val process = builder.start()
    if (!process.waitFor(30, TimeUnit.SECONDS)) {
      process.destroyForcibly().waitFor()
      fail(s"${command.head} timed out")
    }
    assertEquals(process.exitValue(), 0)
    compare(command.head, Files.readString(output, UTF_8).linesIterator.toList)
  }
}
