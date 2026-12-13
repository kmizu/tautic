package tautic.web

import java.net.URI
import java.net.http.{HttpClient, HttpRequest, HttpResponse}
import java.nio.file.Paths
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, HaskellEmitter, JsEmitter, OCamlEmitter, Scala3Emitter, TsEmitter}
import tautic.runtime.WebServer
import tautic.tooling.ProjectTooling

class BusinessAppsSuite extends FunSuite {

  private val searchPaths = ProjectTooling.resolveSearchPaths(Paths.get("."), Some(Paths.get("stdlib").toAbsolutePath))
  private val client = HttpClient.newHttpClient()

  private def send(baseUrl: String, method: String, path: String, body: String = ""): HttpResponse[String] = {
    val builder = HttpRequest.newBuilder().uri(URI.create(s"$baseUrl$path"))
    method match {
      case "POST" => builder.POST(HttpRequest.BodyPublishers.ofString(body))
      case _      => builder.GET()
    }
    client.send(builder.build(), HttpResponse.BodyHandlers.ofString())
  }

  test("1. VerifiedEcommerceApp live HTTP: reserve, block unpaid ship, pay, refund, block double-refund, ship") {
    val running = WebServer
      .start(Paths.get("examples/VerifiedEcommerceApp.taut"), searchPaths, port = 0, strict = true)
      .fold(err => fail(err), identity)
    try {
      val home = send(running.url, "GET", "/")
      assertEquals(home.statusCode(), 200)
      assert(home.body().contains("Tautic Verified E-Commerce Ledger"))
      assert(home.body().contains("""action="/api/reserve""""))

      // Reserve -> stock=9, reserved=1
      val r1 = send(running.url, "POST", "/api/reserve")
      assertEquals(r1.statusCode(), 200)
      assert(r1.body().contains(""""status":"Reserved","stock":9,"reserved":1,"shipped":0"""))

      // Illegal ship before payment -> 400!
      assertEquals(send(running.url, "POST", "/api/ship").statusCode(), 400)

      // Pay -> wallet=8500, revenue=1500
      val r2 = send(running.url, "POST", "/api/pay")
      assertEquals(r2.statusCode(), 200)
      assert(r2.body().contains(""""status":"Paid"""") && r2.body().contains(""""customerWallet":8500,"storeRevenue":1500"""))

      // Refund -> stock=10, reserved=0, wallet=10000, revenue=0
      val r3 = send(running.url, "POST", "/api/refund")
      assertEquals(r3.statusCode(), 200)
      assert(r3.body().contains(""""status":"Refunded","stock":10,"reserved":0,"shipped":0,"customerWallet":10000,"storeRevenue":0"""))

      // Double-refund blocked -> 400!
      assertEquals(send(running.url, "POST", "/api/refund").statusCode(), 400)

      // Start new order -> reserve -> pay -> ship
      assertEquals(send(running.url, "POST", "/api/new").statusCode(), 200)
      assertEquals(send(running.url, "POST", "/api/reserve").statusCode(), 200)
      assertEquals(send(running.url, "POST", "/api/pay").statusCode(), 200)
      val shipped = send(running.url, "POST", "/api/ship")
      assertEquals(shipped.statusCode(), 200)
      assert(shipped.body().contains(""""status":"Shipped","stock":9,"reserved":0,"shipped":1,"customerWallet":8500,"storeRevenue":1500"""))
    } finally {
      running.stop()
    }
  }

  test("2. VerifiedEscrowApp live HTTP: double-entry conservation, escrow hold/release/cancel, block double-release") {
    val running = WebServer
      .start(Paths.get("examples/VerifiedEscrowApp.taut"), searchPaths, port = 0, strict = true)
      .fold(err => fail(err), identity)
    try {
      val home = send(running.url, "GET", "/")
      assertEquals(home.statusCode(), 200)
      assert(home.body().contains("Tautic Verified Double-Entry Bank & Escrow"))

      // Direct transfer A -> B (10,000)
      val t1 = send(running.url, "POST", "/api/transfer")
      assertEquals(t1.statusCode(), 200)
      assert(t1.body().contains(""""balA":90000,"balB":10000,"escrow":0"""))

      // Hold in escrow (10,000)
      val h1 = send(running.url, "POST", "/api/escrow/hold")
      assertEquals(h1.statusCode(), 200)
      assert(h1.body().contains(""""balA":80000,"balB":10000,"escrow":10000,"status":"Held""""))

      // Release escrow -> B
      val rel = send(running.url, "POST", "/api/escrow/release")
      assertEquals(rel.statusCode(), 200)
      assert(rel.body().contains(""""balA":80000,"balB":20000,"escrow":0,"status":"Released","dailyTransferred":20000"""))

      // Double-release blocked -> 400!
      assertEquals(send(running.url, "POST", "/api/escrow/release").statusCode(), 400)

      // Reset -> hold -> cancel returns funds to A
      assertEquals(send(running.url, "POST", "/api/escrow/reset").statusCode(), 200)
      assertEquals(send(running.url, "POST", "/api/escrow/hold").statusCode(), 200)
      val cancel = send(running.url, "POST", "/api/escrow/cancel")
      assertEquals(cancel.statusCode(), 200)
      assert(cancel.body().contains(""""balA":80000,"balB":20000,"escrow":0,"status":"Cancelled""""))
    } finally {
      running.stop()
    }
  }

  test("3. VerifiedBookingApp live HTTP: seat conservation, confirm, cancel with 20% fee & exact 4000 refund") {
    val running = WebServer
      .start(Paths.get("examples/VerifiedBookingApp.taut"), searchPaths, port = 0, strict = true)
      .fold(err => fail(err), identity)
    try {
      val home = send(running.url, "GET", "/")
      assertEquals(home.statusCode(), 200)
      assert(home.body().contains("Tautic Verified Concert Seat Booking"))

      // No implicit reservation or request ID is assigned to a bodyless POST.
      assertEquals(send(running.url, "POST", "/api/hold").statusCode(), 400)

      // Hold seat -> available=49, held=1
      val h = send(running.url, "POST", "/api/hold", "booking=1&request=1")
      assertEquals(h.statusCode(), 200)
      assert(h.body().contains(""""available":49,"held":1,"confirmed":0"""))

      // Confirm seat -> 201 Created, confirmed=1, customer=95000, venue=5000
      val c = send(running.url, "POST", "/api/confirm", "booking=1&request=2")
      assertEquals(c.statusCode(), 201)
      assert(c.body().contains(""""available":49,"held":0,"confirmed":1,"customerBalance":95000,"venueRevenue":5000"""))

      // Cancel confirmed -> available=50, confirmed=0, customer=99000, venue=1000 (exact 1000 fee!)
      val x = send(running.url, "POST", "/api/cancel", "booking=1&request=3")
      assertEquals(x.statusCode(), 200)
      assert(x.body().contains(""""available":50,"held":0,"confirmed":0,"customerBalance":99000,"venueRevenue":1000"""))
    } finally {
      running.stop()
    }
  }

  test("all 3 verified business Web apps extract to 5 languages with 0-byte invariant erasure") {
    val apps = List(
      ("examples/VerifiedEcommerceApp.taut", "alwaysConservesInventoryAndMoney"),
      ("examples/VerifiedEscrowApp.taut", "alwaysConservesDoubleEntry"),
      ("examples/VerifiedBookingApp.taut", "alwaysNoDoubleBooking")
    )
    for ((file, propName) <- apps) {
      val env = Elaborator
        .checkFile(Paths.get(file), ElabEnv(searchPaths = searchPaths))
        .fold(d => fail(d.formatHuman()), identity)
      val extracted = Erasure
        .extract(env, Erasure.ExtractionOptions("ExtractedBizApp", requireAxiomFree = true, requireTotal = true))
        .fold(err => fail(err), identity)
      for (code <- List(Scala3Emitter.emit(extracted), TsEmitter.emit(extracted), JsEmitter.emit(extracted), HaskellEmitter.emit(extracted), OCamlEmitter.emit(extracted))) {
        assert(!code.contains(propName), s"$file extraction must erase $propName")
      }
    }
  }
}
