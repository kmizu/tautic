package tautic.practical

import java.net.URI
import java.net.http.{HttpClient, HttpRequest, HttpResponse}
import java.nio.file.{Files, Paths}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, HaskellEmitter, JsEmitter, OCamlEmitter, Scala3Emitter, TsEmitter}
import tautic.runtime.WebServer
import tautic.tooling.ProjectTooling

class RealWorldAppSuite extends FunSuite {

  private val searchPaths = ProjectTooling.resolveSearchPaths(Paths.get("."), Some(Paths.get("stdlib").toAbsolutePath))
  private val client = HttpClient.newBuilder().followRedirects(HttpClient.Redirect.NEVER).build()

  private def send(baseUrl: String, method: String, path: String, body: String = ""): HttpResponse[String] = {
    val builder = HttpRequest.newBuilder().uri(URI.create(s"$baseUrl$path"))
    method match {
      case "POST" => builder.POST(HttpRequest.BodyPublishers.ofString(body))
      case _      => builder.GET()
    }
    client.send(builder.build(), HttpResponse.BodyHandlers.ofString())
  }

  private def checkOk(code: String): ElabEnv = {
    Elaborator.checkSource("<test>", code, ElabEnv(searchPaths = searchPaths)) match {
      case Left(diag) => fail(s"Expected verification success, got:\n${diag.formatHuman(Some(code))}")
      case Right(env) =>
        assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String], "Must be 100% axiom-free")
        env
    }
  }

  private def checkErr(code: String, expectedCode: String): Unit = {
    Elaborator.checkSource("<test>", code, ElabEnv(searchPaths = searchPaths)) match {
      case Right(_) => fail(s"Expected error $expectedCode, but verification succeeded")
      case Left(diag) =>
        assertEquals(diag.code, expectedCode, s"Expected error $expectedCode, got ${diag.code}: ${diag.message}")
    }
  }

  test("new StrPrimOps (strIndexOf, strReplace, strTrim, strStartsWith, strEqRefl) extract and run on Scala 3 JVM") {
    val env = checkOk(
      """module StrPrimTest {
        |  import Prelude.*
        |  import String.*
        |
        |  def sanitize(raw: String): String =
        |    { raw |> strTrim |> ((s: String) => strReplace(s, "foo", "bar")) }
        |
        |  def findSlash(s: String): BigInt = { strIndexOf(s, "/") }
        |  def hasApi(s: String): Bool = { strStartsWith(s, "/api/") }
        |
        |  property sanitizeSpec: sanitize("  hello foo  ") === "hello bar" = by { refl }
        |  property replaceEmptyOld: strReplace("abc", "", "X") === "abc" = by { refl }
        |  property indexOfFound: strIndexOf("tautic-web", "web") === 7z = by { refl }
        |  property indexOfMissing: strIndexOf("tautic-web", "xyz") === -1z = by { refl }
        |  property startsWithSpec: strStartsWith("/api/tasks", "/api/") === true = by { refl }
        |  property eqReflSpec(s: String): (s == s) === true = by { refl }
        |}
        |""".stripMargin
    )

    val extracted = Erasure
      .extract(env, Erasure.ExtractionOptions("ExtractedStrPrim", requireAxiomFree = true, requireTotal = true))
      .fold(err => fail(err), identity)
    val scalaCode = Scala3Emitter.emit(extracted)
    val tsCode = TsEmitter.emit(extracted)
    val jsCode = JsEmitter.emit(extracted)
    val hsCode = HaskellEmitter.emit(extracted)
    val mlCode = OCamlEmitter.emit(extracted)

    assert(tsCode.contains("startsWith"))
    assert(jsCode.contains("indexOf"))
    assert(hsCode.contains("replaceEmptyOld") == false)
    assert(mlCode.contains("Buffer.contents"))

    val driver =
      s"""$scalaCode
         |
         |object StrPrimRunner {
         |  import ExtractedStrPrim.*
         |  def main(args: Array[String]): scala.Unit = {
         |    val s1 = sanitize("  hello foo ")
         |    val idx = findSlash("alpha/beta")
         |    val sw = hasApi("/api/v1") match {
         |      case Bool.True  => "yes"
         |      case Bool.False => "no"
         |    }
         |    val esc = htmlEscape("<a>")
         |    println(s"$$s1|$$idx|$$sw|$$esc")
         |  }
         |}
         |""".stripMargin

    val tmpDir = Files.createTempDirectory("tautic-str-prim")
    val srcFile = tmpDir.resolve("ExtractedStrPrim.scala")
    val outClasses = tmpDir.resolve("classes")
    Files.createDirectories(outClasses)
    Files.writeString(srcFile, driver)

    val cp = System.getProperty("java.class.path")
    val cProc = new ProcessBuilder("java", "-cp", cp, "dotty.tools.dotc.Main", "-classpath", cp, "-d", outClasses.toString, srcFile.toString)
      .redirectErrorStream(true)
      .start()
    val cOut = new String(cProc.getInputStream.readAllBytes())
    assertEquals(cProc.waitFor(), 0, s"Extracted Scala 3 failed to compile:\n$cOut")

    val runCp = s"${outClasses.toString}${java.io.File.pathSeparator}$cp"
    val rProc = new ProcessBuilder("java", "-cp", runCp, "StrPrimRunner").redirectErrorStream(true).start()
    val rOut = new String(rProc.getInputStream.readAllBytes()).trim
    assertEquals(rProc.waitFor(), 0, s"JVM run failed:\n$rOut")
    assertEquals(rOut, "hello bar|5|yes|&lt;a&gt;")
  }

  test("ergonomic syntax: pipeline |>, match guards (if), and val (a, b) = pair") {
    checkOk(
      """module ErgonomicsTest {
        |  import Prelude.*
        |  import String.*
        |  import AppIO.*
        |
        |  def doubleBigInt(x: BigInt): BigInt = { x * 2z }
        |  def incBigInt(x: BigInt): BigInt = { x + 1z }
        |
        |  property pipeSpec: (5z |> doubleBigInt |> incBigInt) === 11z = by { refl }
        |
        |  def classifyPath(path: String): String = {
        |    path match {
        |      case "/" => "root"
        |      case p if strStartsWith(p, "/api/") => "api:" ++ p
        |      case p if strTrim(p) == "" => "blank"
        |      case _ => "other"
        |    }
        |  }
        |
        |  property guardApiSpec: classifyPath("/api/v1") === "api:/api/v1" = by { refl }
        |  property guardBlankSpec: classifyPath("   ") === "blank" = by { refl }
        |  property guardOtherSpec: classifyPath("/about") === "other" = by { refl }
        |
        |  def classifyOpt(o: Option[BigInt]): BigInt = {
        |    o match {
        |      case Option.Some(x) if 10z <= x => x
        |      case Option.Some(_)             => 0z
        |      case Option.None                => -1z
        |    }
        |  }
        |
        |  property adtGuardSpec: (classifyOpt(Option.Some(15z)) + classifyOpt(Option.Some(3z))) === 15z = by { refl }
        |
        |  def swapSum(p: Pair[BigInt, BigInt]): BigInt = {
        |    val (a, b) = p
        |    val (_, c) = Pair.Mk(a, b + 10z)
        |    a * 2z + c
        |  }
        |
        |  property pairDestructSpec: swapSum(Pair.Mk(3z, 4z)) === 20z = by { refl }
        |}
        |""".stripMargin
    )
  }

  test("match guards enforce exhaustiveness (E071) when no unguarded fallback follows") {
    checkErr(
      """module GuardNonExhaustiveStr {
        |  import Prelude.*
        |  import String.*
        |  def bad(s: String): String = {
        |    s match {
        |      case p if strStartsWith(p, "/a") => "a"
        |    }
        |  }
        |}
        |""".stripMargin,
      "E071"
    )
    checkErr(
      """module GuardNonExhaustiveAdt {
        |  import Prelude.*
        |  def bad(o: Option[BigInt]): BigInt = {
        |    o match {
        |      case Option.Some(x) if 0z < x => x
        |      case Option.None              => 0z
        |    }
        |  }
        |}
        |""".stripMargin,
      "E071"
    )
  }

  test("VerifiedTaskTrackerApp live HTTP: dashboard, XSS escaping, form 303 redirect, JSON create, filter, and complete") {
    val running = WebServer
      .start(Paths.get("examples/VerifiedTaskTrackerApp.taut"), searchPaths, port = 0, strict = true)
      .fold(err => fail(err), identity)
    try {
      // 1. Initial dashboard
      val home0 = send(running.url, "GET", "/")
      assertEquals(home0.statusCode(), 200)
      assert(home0.body().contains("Summary: total=0, open=0, done=0"))
      assert(home0.body().contains("""action="/tasks""""))

      // 2. JSON API task creation with XSS payload -> 201 Created, escaped on HTML dashboard
      val c1 = send(running.url, "POST", "/api/tasks", """{"title":"<script>alert(1)</script>","priority":1}""")
      assertEquals(c1.statusCode(), 201)
      assert(c1.body().contains(""""totalCount":1,"openCount":1,"doneCount":0"""))

      val home1 = send(running.url, "GET", "/")
      assertEquals(home1.statusCode(), 200)
      assert(home1.body().contains("&lt;script&gt;alert(1)&lt;/script&gt;"))
      assert(!home1.body().contains("<script>alert(1)</script>"))

      // 3. URL-encoded HTML form submission -> 303 See Other -> /
      val c2 = send(running.url, "POST", "/tasks", "title=Write+docs&priority=2")
      assertEquals(c2.statusCode(), 303)
      assertEquals(c2.headers().firstValue("Location").orElse(""), "/")

      // 4. Query param filtering: ?status=open shows both tasks
      val openJson = send(running.url, "GET", "/api/tasks?status=open")
      assertEquals(openJson.statusCode(), 200)
      assert(openJson.body().contains(""""totalCount":2,"openCount":2,"doneCount":0"""))
      assert(openJson.body().contains(""""title":"Write docs""""))

      // 5. Complete task #1 via path-parameterized route (matched by guard!)
      val done1 = send(running.url, "POST", "/api/tasks/1/complete")
      assertEquals(done1.statusCode(), 200)
      assert(done1.body().contains(""""totalCount":2,"openCount":1,"doneCount":1"""))

      // Duplicate completion rejected -> 400 Bad Request, state unchanged
      assertEquals(send(running.url, "POST", "/api/tasks/1/complete").statusCode(), 400)

      // Query param filtering: ?status=done contains only #1
      val doneJson = send(running.url, "GET", "/api/tasks?status=done")
      assertEquals(doneJson.statusCode(), 200)
      assert(doneJson.body().contains(""""id":1"""))
      assert(!doneJson.body().contains(""""title":"Write docs""""))

      // Invalid JSON rejected cleanly with 400 (no 500)
      assertEquals(send(running.url, "POST", "/api/tasks", "{bad").statusCode(), 400)
    } finally {
      running.stop()
    }
  }

  test("VerifiedTaskTrackerApp extracts cleanly to all 5 targets with 0-byte safety proof erasure") {
    val env = Elaborator
      .checkFile(Paths.get("examples/VerifiedTaskTrackerApp.taut"), ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)
    val extracted = Erasure
      .extract(env, Erasure.ExtractionOptions("ExtractedTaskTracker", requireAxiomFree = true, requireTotal = true))
      .fold(err => fail(err), identity)
    for (
      code <- List(
        Scala3Emitter.emit(extracted),
        TsEmitter.emit(extracted),
        JsEmitter.emit(extracted),
        HaskellEmitter.emit(extracted),
        OCamlEmitter.emit(extracted)
      )
    ) {
      assert(!code.contains("alwaysConservesTaskCounts"), "LTL proof alwaysConservesTaskCounts must erase to 0 bytes")
      assert(!code.contains("TrackerInv"), "Prop predicate TrackerInv must erase to 0 bytes")
    }
  }
}
