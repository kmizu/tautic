package tautic.web

import java.net.URI
import java.net.http.{HttpClient, HttpRequest, HttpResponse}
import java.nio.file.Paths
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, HaskellEmitter, JsEmitter, OCamlEmitter, Scala3Emitter, TsEmitter}
import tautic.runtime.WebServer
import tautic.tooling.ProjectTooling

class WebAppSuite extends FunSuite {

  private val searchPaths = ProjectTooling.resolveSearchPaths(Paths.get("."), Some(Paths.get("stdlib").toAbsolutePath))

  test("WebServer serves VerifiedWebApp.taut over real HTTP with state transitions and 401 auth enforcement") {
    val running = WebServer
      .start(Paths.get("examples/VerifiedWebApp.taut"), searchPaths, port = 0, strict = true)
      .fold(err => fail(s"Failed to start WebServer: $err"), identity)

    val client = HttpClient.newHttpClient()

    def send(method: String, path: String, body: String = ""): HttpResponse[String] = {
      val builder = HttpRequest.newBuilder().uri(URI.create(s"${running.url}$path"))
      method match {
        case "POST" => builder.POST(HttpRequest.BodyPublishers.ofString(body))
        case _      => builder.GET()
      }
      client.send(builder.build(), HttpResponse.BodyHandlers.ofString())
    }

    try {
      // 1. Home page renders HTML
      val home1 = send("GET", "/")
      assertEquals(home1.statusCode(), 200)
      assert(home1.body().contains("<h1>Tautic Verified Task Board</h1>"), s"Unexpected HTML: ${home1.body()}")
      assert(home1.body().contains("Tasks: 0 / 100"))

      // 2. Unauthenticated POST /api/tasks is rejected with 401
      val unauth = send("POST", "/api/tasks", "Should Fail")
      assertEquals(unauth.statusCode(), 401)

      // 3. State was NOT mutated
      val st0 = send("GET", "/api/state")
      assertEquals(st0.statusCode(), 200)
      assertEquals(st0.body(), """{"loggedIn":false,"taskCount":0,"lastTask":""}""")

      // 4. Login succeeds
      val login = send("POST", "/api/login")
      assertEquals(login.statusCode(), 200)
      assert(login.body().contains(""""loggedIn":true"""))

      // 5. Authenticated POST /api/tasks succeeds with 201 Created
      val created = send("POST", "/api/tasks", "Ship Tautic Web")
      assertEquals(created.statusCode(), 201)
      assertEquals(created.body(), """{"loggedIn":true,"taskCount":1,"lastTask":"Ship Tautic Web"}""")

      // 6. Home page reflects updated verified state
      val home2 = send("GET", "/")
      assertEquals(home2.statusCode(), 200)
      assert(home2.body().contains("Tasks: 1 / 100"))
      assert(home2.body().contains("Last task: Ship Tautic Web"))

      // 7. Logout & 404 check
      val logout = send("POST", "/api/logout")
      assertEquals(logout.statusCode(), 200)
      assert(logout.body().contains(""""loggedIn":false"""))
      assertEquals(send("GET", "/unknown").statusCode(), 404)
    } finally {
      running.stop()
    }
  }

  test("extracts VerifiedWebApp to all 5 targets with complete 0-byte temporal logic erasure") {
    val env = Elaborator
      .checkFile(Paths.get("examples/VerifiedWebApp.taut"), ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)

    val extracted = Erasure
      .extract(env, Erasure.ExtractionOptions(moduleName = "ExtractedWebApp", requireAxiomFree = true, requireTotal = true))
      .fold(err => fail(err), identity)

    val scalaCode = Scala3Emitter.emit(extracted)
    val tsCode = TsEmitter.emit(extracted)
    val jsCode = JsEmitter.emit(extracted)
    val hsCode = HaskellEmitter.emit(extracted)
    val mlCode = OCamlEmitter.emit(extracted)

    for ((lang, code) <- scala.List("Scala 3" -> scalaCode, "TS" -> tsCode, "JS" -> jsCode, "Haskell" -> hsCode, "OCaml" -> mlCode)) {
      assert(!code.contains("alwaysValidForAllSessions"), s"$lang must erase universal safety proof")
      assert(!code.contains("neverReturns5xxInAnySession"), s"$lang must erase universal response safety proof")
      assert(!code.contains("authProtocolUntilVerified"), s"$lang must erase LTL Until proof")
      assert(!code.contains("taskCreationLivenessEventuallyVerified"), s"$lang must erase LTL Eventually proof")
    }
    assert(scalaCode.contains("def handleRequest"))
    assert(tsCode.contains("export function handleRequest"))
    assert(jsCode.contains("export function handleRequest"))
  }
}
