package tautic.lsp

import java.io.{ByteArrayInputStream, ByteArrayOutputStream}
import java.nio.charset.StandardCharsets
import java.nio.file.Paths
import munit.FunSuite
import tautic.tooling.ProjectTooling
import tautic.util.Json

class LspServerSuite extends FunSuite {

  private val searchPaths = ProjectTooling.resolveSearchPaths(Paths.get("."), Some(Paths.get("stdlib").toAbsolutePath))

  private def encodeFrame(json: Json): Array[Byte] = {
    val body = json.compact.getBytes(StandardCharsets.UTF_8)
    val header = s"Content-Length: ${body.length}\r\n\r\n".getBytes(StandardCharsets.US_ASCII)
    header ++ body
  }

  private def decodeAllFrames(bytes: Array[Byte]): List[Json] = {
    val out = List.newBuilder[Json]
    var idx = 0
    while (idx < bytes.length) {
      // Find \r\n\r\n in raw bytes
      var headerEnd = -1
      var i = idx
      while (i + 3 < bytes.length && headerEnd < 0) {
        if (bytes(i) == '\r' && bytes(i + 1) == '\n' && bytes(i + 2) == '\r' && bytes(i + 3) == '\n') {
          headerEnd = i
        }
        i += 1
      }
      if (headerEnd < 0) return out.result()
      val header = new String(bytes.slice(idx, headerEnd), StandardCharsets.US_ASCII)
      val len = header
        .linesIterator
        .find(_.toLowerCase.startsWith("content-length:"))
        .map(_.substring("content-length:".length).trim.toInt)
        .getOrElse(0)
      val bodyStart = headerEnd + 4
      val bodyStr = new String(bytes.slice(bodyStart, bodyStart + len), StandardCharsets.UTF_8)
      Json.parse(bodyStr).foreach(out += _)
      idx = bodyStart + len
    }
    out.result()
  }

  test("LSP server handles initialize, diagnostics (error & ?hole), hover, symbols, completions, and shutdown over stdio") {
    val uri = "file:///demo/Sample.taut"
    val validWithHole =
      """import Prelude.*
        |import MachineInt.*
        |
        |def addSafe(x: Int32): Int32
        |  requires (x.value <= 100z) = {
        |  i32Add(x, i32(1z))
        |}
        |
        |property demoHole(a: BigInt, h: 0z <= a): 0z <= a + 1z = ?finish
        |""".stripMargin

    val brokenOverflow =
      """import Prelude.*
        |import MachineInt.*
        |def boom: Int32 = { i32Add(i32Max, i32One) }
        |""".stripMargin

    val requests = List(
      Json.obj("jsonrpc" -> Json.Str("2.0"), "id" -> Json.Num(1), "method" -> Json.Str("initialize"), "params" -> Json.obj()),
      Json.obj("jsonrpc" -> Json.Str("2.0"), "method" -> Json.Str("initialized"), "params" -> Json.obj()),
      Json.obj(
        "jsonrpc" -> Json.Str("2.0"),
        "method" -> Json.Str("textDocument/didOpen"),
        "params" -> Json.obj(
          "textDocument" -> Json.obj("uri" -> Json.Str(uri), "languageId" -> Json.Str("tautic"), "version" -> Json.Num(1), "text" -> Json.Str(validWithHole))
        )
      ),
      // Hover over `addSafe` (line 3, col 5)
      Json.obj(
        "jsonrpc" -> Json.Str("2.0"),
        "id" -> Json.Num(2),
        "method" -> Json.Str("textDocument/hover"),
        "params" -> Json.obj(
          "textDocument" -> Json.obj("uri" -> Json.Str(uri)),
          "position" -> Json.obj("line" -> Json.Num(3), "character" -> Json.Num(5))
        )
      ),
      // Hover over `?finish`
      Json.obj(
        "jsonrpc" -> Json.Str("2.0"),
        "id" -> Json.Num(3),
        "method" -> Json.Str("textDocument/hover"),
        "params" -> Json.obj(
          "textDocument" -> Json.obj("uri" -> Json.Str(uri)),
          "position" -> Json.obj("line" -> Json.Num(8), "character" -> Json.Num(validWithHole.linesIterator.drop(8).next().indexOf("?finish") + 1))
        )
      ),
      // Document symbols
      Json.obj(
        "jsonrpc" -> Json.Str("2.0"),
        "id" -> Json.Num(4),
        "method" -> Json.Str("textDocument/documentSymbol"),
        "params" -> Json.obj("textDocument" -> Json.obj("uri" -> Json.Str(uri)))
      ),
      // Completions
      Json.obj(
        "jsonrpc" -> Json.Str("2.0"),
        "id" -> Json.Num(5),
        "method" -> Json.Str("textDocument/completion"),
        "params" -> Json.obj("textDocument" -> Json.obj("uri" -> Json.Str(uri)))
      ),
      // Change document to introduce an Int32 overflow error
      Json.obj(
        "jsonrpc" -> Json.Str("2.0"),
        "method" -> Json.Str("textDocument/didChange"),
        "params" -> Json.obj(
          "textDocument" -> Json.obj("uri" -> Json.Str(uri), "version" -> Json.Num(2)),
          "contentChanges" -> Json.Arr(List(Json.obj("text" -> Json.Str(brokenOverflow))))
        )
      ),
      Json.obj("jsonrpc" -> Json.Str("2.0"), "id" -> Json.Num(6), "method" -> Json.Str("shutdown"), "params" -> Json.obj()),
      Json.obj("jsonrpc" -> Json.Str("2.0"), "method" -> Json.Str("exit"), "params" -> Json.obj())
    )

    val inBytes = requests.flatMap(encodeFrame).toArray
    val outStream = new ByteArrayOutputStream()
    new LspServer(searchPaths).runStdio(new ByteArrayInputStream(inBytes), outStream)

    val responses = decodeAllFrames(outStream.toByteArray)
    // Expect: init(1), publishDiag(hole), hover(2), hover(3), docSym(4), completion(5), publishDiag(E066), shutdown(6) = 8 messages
    assertEquals(responses.length, 8, s"Unexpected LSP responses:\n${responses.map(_.pretty).mkString("\n---\n")}")

    // 1. Initialize capabilities
    val initResp = responses(0)
    assertEquals(initResp.field("result").flatMap(_.field("serverInfo")).flatMap(_.field("name")).flatMap(_.asString), Some("tautic-lsp"))

    // 2. Hole diagnostic published
    val holeDiags = responses(1).field("params").flatMap(_.field("diagnostics")).flatMap(_.asArr).getOrElse(Nil)
    assertEquals(holeDiags.length, 1)
    assertEquals(holeDiags.head.field("code").flatMap(_.asString), Some("HOLE"))

    // 3. Hover on `addSafe` returns verified type
    val hoverFn = responses(2).field("result").flatMap(_.field("contents")).flatMap(_.field("value")).flatMap(_.asString).getOrElse("")
    assert(hoverFn.contains("def addSafe"), s"Expected def addSafe hover, got: $hoverFn")

    // 4. Hover on `?finish` returns goal + tactics
    val hoverHole = responses(3).field("result").flatMap(_.field("contents")).flatMap(_.field("value")).flatMap(_.asString).getOrElse("")
    assert(hoverHole.contains("Suggested tactics"), s"Expected hole tactic suggestions, got: $hoverHole")

    // 5. Document symbols list `addSafe` and `demoHole`
    val symNames = responses(4).field("result").flatMap(_.asArr).getOrElse(Nil).flatMap(_.field("name").flatMap(_.asString))
    assert(symNames.contains("addSafe") && symNames.contains("demoHole"), s"Missing symbols: $symNames")

    // 6. Completions include tactics and verified defs
    val compLabels = responses(5).field("result").flatMap(_.field("items")).flatMap(_.asArr).getOrElse(Nil).flatMap(_.field("label").flatMap(_.asString))
    assert(List("bigIntToString", "strToBigInt", "strIsBigInt", "bigIntMod").forall(compLabels.contains))
    assert(compLabels.contains("BigInt") && !compLabels.contains("Z"))
    assert(compLabels.contains("omega") && compLabels.contains("requires") && compLabels.contains("addSafe"))

    // 7. Overflow edit triggers E066 error diagnostic
    val errDiags = responses(6).field("params").flatMap(_.field("diagnostics")).flatMap(_.asArr).getOrElse(Nil)
    assertEquals(errDiags.length, 1)
    assertEquals(errDiags.head.field("code").flatMap(_.asString), Some("E066"))
    assertEquals(errDiags.head.field("severity").flatMap(_.asInt), Some(1))
  }

  test("diagnostics publish every independent error in the open file") {
    val server = new LspServer(searchPaths)
    server.handleMessage(Json.obj("method" -> Json.Str("initialize"), "id" -> Json.Num(1), "params" -> Json.obj()))
    def lines(text: String): List[Int] = {
      val (out, _) = server.handleMessage(Json.obj("method" -> Json.Str("textDocument/didOpen"), "params" -> Json.obj(
        "textDocument" -> Json.obj("uri" -> Json.Str("file:///demo/Many.taut"), "version" -> Json.Num(1), "text" -> Json.Str(text)))))
      for {
        message <- out
        item <- message.field("params").flatMap(_.field("diagnostics")).flatMap(_.asArr).getOrElse(Nil)
        line <- item.field("range").flatMap(_.field("start")).flatMap(_.field("line")).flatMap(_.asInt)
      } yield line
    }
    assertEquals(lines("def a: BigInt = { missing }\ndef b: BigInt = { a }\ndef c: BigInt = { absent }\n"), List(0, 2))
    assertEquals(lines("def a: BigInt = 1z\ndef b: BigInt = { 1z }\ndef c: BigInt = 2z\n"), List(0, 2))
  }

  test("formatting, hover and completion handle private names and import aliases") {
    val server = new LspServer(searchPaths)
    val uri = "file:///demo/Names.taut"
    def request(method: String, extra: (String, Json)*): Json = {
      val doc = "textDocument" -> Json.obj("uri" -> Json.Str(uri))
      val (out, _) = server.handleMessage(Json.obj("method" -> Json.Str(method), "id" -> Json.Num(1), "params" -> Json.Obj(doc :: extra.toList)))
      out.flatMap(_.field("result")).head
    }
    server.handleMessage(Json.obj("method" -> Json.Str("initialize"), "id" -> Json.Num(1), "params" -> Json.obj()))
    val text = "import BigUInt as N\nprivate def secret(x:BigInt): BigInt = { x }\ndef open: BigInt = { add(1, 2) }\n"
    val (published, _) = server.handleMessage(Json.obj("method" -> Json.Str("textDocument/didOpen"), "params" -> Json.obj(
      "textDocument" -> Json.obj("uri" -> Json.Str(uri), "version" -> Json.Num(1), "text" -> Json.Str(text)))))
    assert(published.exists(_.compact.contains("Write 'N.add'")), published.toString)

    val fixed = text.replace("add(1, 2)", "secret(1z)")
    server.handleMessage(Json.obj("method" -> Json.Str("textDocument/didChange"), "params" -> Json.obj(
      "textDocument" -> Json.obj("uri" -> Json.Str(uri), "version" -> Json.Num(2)),
      "contentChanges" -> Json.arr(Json.obj("text" -> Json.Str(fixed))))))
    val hover = request("textDocument/hover", "position" -> Json.obj("line" -> Json.Num(2), "character" -> Json.Num(23)))
    assert(hover.compact.contains("def secret : "), hover.compact)
    val labels = request("textDocument/completion", "position" -> Json.obj("line" -> Json.Num(2), "character" -> Json.Num(23))).compact
    assert(labels.contains("\"secret\"") && !labels.contains("$private"), labels.take(300))
    val edit = request("textDocument/formatting").compact
    assert(edit.contains("secret(x: BigInt)"), edit)
  }
}
