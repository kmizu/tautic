package tautic.lsp

import java.nio.file.Files
import munit.FunSuite
import tautic.util.Json

class LiveImportsSuite extends FunSuite {
  private val server = new LspServer(Nil)
  private def doc(uri: String) = Json.obj("uri" -> Json.Str(uri))
  private def send(method: String, params: Json): List[Json] =
    server.handleMessage(Json.obj("id" -> Json.Num(1), "method" -> Json.Str(method), "params" -> params))._1
  private def edit(uri: String, text: String) =
    send("textDocument/didChange", Json.obj("textDocument" -> doc(uri),
      "contentChanges" -> Json.arr(Json.obj("text" -> Json.Str(text)))))
  private def close(uri: String) = send("textDocument/didClose", Json.obj("textDocument" -> doc(uri)))
  private def signature(uri: String, prefix: String, suffix: String = ""): Json = {
    edit(uri, prefix + suffix)
    send("textDocument/signatureHelp", Json.obj("textDocument" -> doc(uri),
      "position" -> Json.obj("line" -> Json.Num(prefix.count(_ == '\n')),
        "character" -> Json.Num(prefix.length - prefix.lastIndexOf('\n') - 1)))).head.field("result").get
  }

  test("signature help tracks nested calls and incomplete argument lists") {
    val uri = "file:///Calls.taut"
    val header = "def pick[A](x: A, y: A): A = { x }\r\ndef main = { "
    val prefix = header + "pick[BigInt](pick(1z, 2z), "
    val result = signature(uri, prefix, "3z) }")
    assertEquals(result.field("activeParameter"), Some(Json.Num(1)))
    assertEquals(signature(uri, prefix), result)
    assertEquals(signature(uri, header + "pick(\"a,b\", /* , */ ").field("activeParameter"), Some(Json.Num(1)))
    assertEquals(signature(uri, header + "pick([1, 2], pick(").field("activeParameter"), Some(Json.Num(0)))
    assertEquals(signature(uri, header + "pick(1, 2)"), Json.Null)
    assertEquals(signature(uri, header + "pick(1, 2, "), Json.Null)
    assertEquals(signature(uri, "def pick(", "x: BigInt) = { x }"), Json.Null)
    close(uri)
  }

  test("unfinished calls use the open imported signature without writing changes") {
    val dir = Files.createTempDirectory("Signature ")
    val file = dir.resolve("Maths.taut")
    val uri = dir.resolve("User.taut").toUri.toString
    val lib = file.toUri.toString
    try {
      edit(lib, "object Maths { export def add(first: BigInt, second: BigInt): BigInt = { first + second } }")
      val result = signature(uri, "import Maths.*\ndef value = { add(1z, ")
      assertEquals(result.field("signatures").flatMap(_.asArr).flatMap(_.headOption).flatMap(_.field("label")),
        Some(Json.Str("add(first: BigInt, second: BigInt): BigInt")))
      assert(!Files.exists(file))
    } finally {
      close(uri)
      close(lib)
      Files.delete(dir)
    }
  }
  private def diagnostics(results: List[Json], uri: String): List[Json] =
    results.flatMap(_.field("params")).find(_.field("uri").contains(Json.Str(uri)))
      .flatMap(_.field("diagnostics")).flatMap(_.asArr).getOrElse(fail(s"No diagnostics for $uri"))
  private def query(method: String, uri: String) =
    send(method, Json.obj("textDocument" -> doc(uri))).head.field("result").get

  test("unsaved transitive imports update syntax, checking and completion, then revert on close") {
    val dir = Files.createTempDirectory("Tautic overlays ")
    val lib = dir.resolve("Arithmetic.taut")
    val middle = dir.resolve("Bridge.taut")
    val a = lib.toUri.toString
    val b = middle.toUri.toString
    val c = dir.resolve("Client.taut").toUri.toString
    val unrelated = dir.resolve("Unrelated.taut").toUri.toString
    val old = "object Arithmetic { def old: BigInt = { 1z } }"
    val op = "export def plus(x: BigInt, y: BigInt): BigInt = { x + y }"
    try {
      Files.writeString(lib, old)
      Files.writeString(middle, "import Arithmetic.*\nexport { plus }")
      edit(unrelated, "def plain: BigInt = { 2z }")
      assert(diagnostics(edit(c, "import Bridge.*\ndef total: BigInt = { plus(1z, 2z) }"), c).nonEmpty)
      val added = edit(a, s"object Arithmetic { $op }")
      assertEquals(added.size, 2)
      assertEquals(diagnostics(added, c), Nil, added.map(_.compact).mkString("\n"))
      assert(query("tautic/surface", a).compact.contains("plus"))
      assert(query("textDocument/completion", c).field("items").flatMap(_.asArr).get.exists(_.field("label").contains(Json.Str("plus"))))
      val broken = edit(a, "object Arithmetic {\n\n  def broken: BigInt = { missing }\n}")
      assert(diagnostics(broken, c).nonEmpty)
      assertEquals(diagnostics(edit(a, s"object Arithmetic { $op }"), c), Nil)
      assert(diagnostics(close(a), c).nonEmpty)
      assert(!query("textDocument/completion", c).field("items").flatMap(_.asArr).get.exists(_.field("label").contains(Json.Str("plus"))))
      assertEquals(Files.readString(lib), old)
      assertEquals(diagnostics(edit(b, s"object Bridge { $op }"), c), Nil)
      assert(diagnostics(close(b), c).nonEmpty)
    } finally {
      close(c)
      close(unrelated)
      Files.deleteIfExists(middle)
      Files.deleteIfExists(lib)
      Files.deleteIfExists(dir)
    }
  }

  test("missing module, virtual creation, error site, repair and external changes") {
    val dir = Files.createTempDirectory("Tautic missing ")
    val lib = dir.resolve("Lib.taut")
    val a = lib.toUri.toString
    val c = dir.resolve("Client.taut").toUri.toString
    def changed = send("workspace/didChangeWatchedFiles",
      Json.obj("changes" -> Json.arr(Json.obj("uri" -> Json.Str(a), "type" -> Json.Num(2)))))
    val good = "object Lib { export def answer: BigInt = { 42z } }"
    try {
      assert(diagnostics(edit(c, "import Lib.*\ndef total: BigInt = { answer }"), c).nonEmpty)
      assertEquals(diagnostics(edit(a, good), c), Nil)
      assert(!Files.exists(lib))
      val err = diagnostics(edit(a, "object Lib {\n\n export def answer: BigInt = { unknownName } }"), c).head
      assert(err.field("message").get.asString.get.contains("Lib.taut:3"))
      assertEquals(err.field("relatedInformation"), None)
      assertEquals(err.field("range").get.field("start").get.field("line"), Some(Json.Num(0)))
      assert(diagnostics(close(a), c).nonEmpty)
      Files.writeString(lib, good)
      assertEquals(diagnostics(changed, c), Nil)
      edit(a, good)
      Files.writeString(lib, "object Lib {}")
      assertEquals(changed, Nil)
      assert(diagnostics(close(a), c).nonEmpty)
    } finally {
      close(c)
      Files.deleteIfExists(lib)
      Files.deleteIfExists(dir)
    }
  }

  test("versioned diagnostics link through a closed bridge to the current unsaved source") {
    val dir = Files.createTempDirectory("Tautic diagnostic ")
    val bridge = dir.resolve("Bridge.taut")
    val lib = dir.resolve("Lib.taut").toUri.toString
    val client = dir.resolve("Client.taut").toUri.toString
    def update(uri: String, v: Int, text: String) =
      send("textDocument/didChange", Json.obj(
        "textDocument" -> Json.obj("uri" -> Json.Str(uri), "version" -> Json.Num(v)),
        "contentChanges" -> Json.arr(Json.obj("text" -> Json.Str(text)))))
    try {
      Files.writeString(bridge, "import Lib.*\nexport { answer }")
      send("initialize", Json.obj("capabilities" -> Json.obj("textDocument" -> Json.obj(
        "publishDiagnostics" -> Json.obj("relatedInformation" -> Json.Bool(true),
          "versionSupport" -> Json.Bool(true))))))
      update(lib, 1, "object Lib { export def answer: BigInt = { 42z } }")
      update(client, 7, "\nimport Bridge.*\ndef total: BigInt = { answer }")
      val bad = "object Lib {\n\n export def answer: BigInt = { unknownName } }"
      val results = update(lib, 3, bad)
      val err = diagnostics(results, client).head
      val related = err.field("relatedInformation").get.asArr.get.head.field("location").get
      assertEquals(related.field("uri"), Some(Json.Str(lib)))
      assertEquals(related.field("range"), diagnostics(results, lib).head.field("range"))
      assertEquals(err.field("range").get.field("start").get.field("line"), Some(Json.Num(1)))
      val versions = results.flatMap(_.field("params")).map(p =>
        p.field("uri").get.asString.get -> p.field("version").get.asInt.get).toMap
      assertEquals(versions, Map(lib -> 3, client -> 7))
      assertEquals(update(lib, 2, ""), Nil)
      assertEquals(update(lib, 3, ""), Nil)
      assertEquals(diagnostics(update(lib, 4, "object Lib { export def answer: BigInt = { 42z } }"), client), Nil)
    } finally {
      close(client)
      close(lib)
      send("initialize", Json.obj())
      Files.deleteIfExists(bridge)
      Files.deleteIfExists(dir)
    }
  }

  test("workspace and document symbols share precise token ranges, use unsaved text and drop deleted files") {
    val dir = Files.createTempDirectory("Tautic symbols ")
    val file = dir.resolve("Shapes.taut")
    val target = Files.createDirectories(dir.resolve("target")).resolve("Shapes.taut")
    val uri = file.toUri.toString
    val text = "object Shapes {\n  enum Color { case Red, Green }\n  def greenValue = { 1 }\n}"
    def symbols(q: String) = send("workspace/symbol", Json.obj("query" -> Json.Str(q))).head
      .field("result").get.asArr.get
    try {
      send("initialize", Json.obj("rootUri" -> Json.Str(dir.toUri.toString)))
      Files.writeString(file, text)
      Files.writeString(target, text)
      assertEquals(symbols("GREEN").map(_.field("name")), List(Some(Json.Str("Green")), Some(Json.Str("greenValue"))))
      val green = symbols("Shapes.Color.Green").head
      assertEquals(green.field("containerName"), Some(Json.Str("Shapes.Color")))
      assertEquals(green.field("location").get.field("uri"), Some(Json.Str(uri)))
      edit(uri, text.replace("greenValue", "blueValue"))
      assertEquals(symbols("greenValue"), Nil)
      val location = symbols("blueValue").head.field("location").get
      val outline = query("textDocument/documentSymbol", uri).asArr.get.head
      val fun = outline.field("children").get.asArr.get.last
      assertEquals(fun.field("selectionRange"), location.field("range"))
      val start = location.field("range").get.field("start").get
      assertEquals(start.field("character"), Some(Json.Num(6)))
      close(uri)
      assertEquals(symbols("greenValue").size, 1)
      Files.writeString(file, text.replace("greenValue", "otherValue"))
      assertEquals(symbols("greenValue"), Nil)
      Files.delete(file)
      assertEquals(symbols("otherValue"), Nil)
      List(target, target.getParent, dir).foreach(Files.delete(_))
      assertEquals(symbols("Shapes"), Nil)
    } finally {
      List(file, target, target.getParent, dir).foreach(Files.deleteIfExists(_))
    }
  }
}
