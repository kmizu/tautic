package tautic.lsp

import java.nio.file.Files
import munit.FunSuite
import tautic.util.Json

class DefinitionSuite extends FunSuite {
  private val server = new LspServer(Nil)
  private val uri = "file:///Demo.taut"
  private def doc(u: String) = Json.obj("uri" -> Json.Str(u))
  private def request(method: String, params: Json): Json =
    server.handleMessage(Json.obj("method" -> Json.Str(method), "id" -> Json.Num(1),
      "params" -> params))._1.head
  private def edit(text: String, u: String = uri): Unit = {
    request("textDocument/didChange", Json.obj("textDocument" -> doc(u),
      "contentChanges" -> Json.arr(Json.obj("text" -> Json.Str(text)))))
    ()
  }
  private def pos(line: Int, col: Int) =
    Json.obj("line" -> Json.Num(line), "character" -> Json.Num(col))
  private def at(line: Int, col: Int, u: String = uri) =
    request("textDocument/definition", Json.obj("textDocument" -> doc(u),
      "position" -> pos(line, col))).field("result").get
  private def location(line: Int, col: Int, size: Int, u: String = uri) =
    Json.obj("uri" -> Json.Str(u), "range" -> Json.obj(
      "start" -> pos(line, col), "end" -> pos(line, col + size)))

  private def references(line: Int, col: Int, include: Boolean, u: String = uri) =
    request("textDocument/references", Json.obj("textDocument" -> doc(u), "position" -> pos(line, col),
      "context" -> Json.obj("includeDeclaration" -> Json.Bool(include))))
      .field("result").flatMap(_.asArr).get

  test("references and highlights respect shadowing and update after edits") {
    val source = List("object Demo {", "def n = { 1 }", "def a = { n }", "def b(n: BigInt) = { n }",
      "def c = { val n = n; n }", "// n", "}").mkString("\n")
    edit(source)
    val uses = List(location(2, 10, 1), location(4, 18, 1))
    assertEquals(references(1, 4, false), uses)
    assertEquals(references(2, 10, true), location(1, 4, 1) :: uses)
    assertEquals(references(4, 14, false), List(location(4, 21, 1)))
    val highlights = request("textDocument/documentHighlight",
      Json.obj("textDocument" -> doc(uri), "position" -> pos(4, 21))).field("result").get
    assertEquals(highlights.asArr.get.length, 2)
    edit(source.replace("def a = { n }", "def a = { 2 }"))
    assertEquals(references(1, 4, false), uses.tail)
  }

  test("UTF-16 positions, parameters, shadowing and non-code text") {
    val use = "def use = { /* 😀 */ answer }"
    edit(List("object Demo {", "def answer = { 1 }", use,
      "def f(answer: BigInt) = { answer }", "def s = { \"answer\" }",
      "// answer", "def g = { val answer = 2; answer }", "}").mkString("\r\n"))
    assertEquals(at(2, use.indexOf("answer")), location(1, 4, 6))
    assertEquals(at(3, 27), location(3, 6, 6))
    assertEquals(at(4, 13), Json.Null)
    assertEquals(at(5, 4), Json.Null)
    assertEquals(at(6, 27), location(6, 14, 6))
  }

  test("refinement binders shadow parameters only inside their predicate") {
    val line = "def positive(x: BigUInt): { x: BigUInt | Lt(0, x) } = { x }"
    edit(line)
    val parameter = line.indexOf("x:")
    val inner = line.lastIndexOf("x:")
    val use = line.indexOf("x)")
    val body = line.lastIndexOf("x")
    assertEquals(at(0, use), location(0, inner, 1))
    assertEquals(at(0, body), location(0, parameter, 1))
    assertEquals(references(0, parameter, false), List(location(0, body, 1)))
    assertEquals(references(0, inner, false), List(location(0, use, 1)))
    val nested = "def accept(p: { x: BigUInt | Lt(0, x) }): BigUInt = { 0 }"
    edit(nested)
    assertEquals(at(0, nested.indexOf("x)")), location(0, nested.indexOf("x:"), 1))
  }

  test("disk imports, and unsaved dependency edits") {
    val dir = Files.createTempDirectory("Tautic definitions ")
    val lib = dir.resolve("Ops.taut")
    val client = dir.resolve("Client.taut").toUri.toString
    val target = lib.toUri.toString
    val op = "export def plus(x: BigInt, y: BigInt): BigInt = { x + y }"
    val source = s"object Ops {\n$op\n}"
    try {
      Files.writeString(lib, source)
      edit("import Ops.*\ndef test: BigInt = { plus(1z, 2z) }\ndef call: BigInt = { plus(1z, 2z) }", client)
      assertEquals(at(0, 8, client), location(0, 7, 3, target))
      assertEquals(at(1, 23, client), location(1, op.indexOf("plus"), 4, target))
      assertEquals(at(2, 22, client), location(1, op.indexOf("plus"), 4, target))
      edit("\n" + source, target)
      assertEquals(at(2, 22, client), location(2, op.indexOf("plus"), 4, target))
      val used = references(2, op.indexOf("plus"), false, target)
      assert(used.contains(location(1, 21, 4, client)))
      assert(used.contains(location(2, 21, 4, client)))
      edit("object Ops {}", target)
      assertEquals(at(2, 22, client), Json.Null)
    } finally {
      Files.deleteIfExists(lib)
      Files.deleteIfExists(dir)
    }
  }

  test("workspace references include closed consumers and rename checks edits without writing files") {
    val dir = Files.createTempDirectory("Tautic workspace ")
    val lib = dir.resolve("Lib.taut")
    val client = dir.resolve("Client.taut")
    val generated = Files.createDirectories(dir.resolve("target")).resolve("Generated.taut")
    val unrelated = dir.resolve("Other.taut")
    val source = "object Lib { export def inc(n: BigInt): BigInt = { n + 1z } }"
    val use = "import Lib.*\ndef answer: BigInt = { inc(1z) }\ndef shadow(inc: BigInt): BigInt = { inc }\n// inc"
    val u = lib.toUri.toString
    val v = client.toUri.toString
    def rename(to: String) = request("textDocument/rename", Json.obj("textDocument" -> doc(u),
      "position" -> pos(0, source.indexOf("inc")), "newName" -> Json.Str(to)))
    try {
      Files.writeString(lib, source)
      Files.writeString(client, use)
      Files.writeString(generated, use)
      Files.writeString(unrelated, "def inc = { 2 } def test = { inc }")
      request("initialize", Json.obj("workspaceFolders" -> Json.arr(doc(dir.toUri.toString))))
      edit(source, u)
      val col = source.indexOf("inc")
      assertEquals(references(0, col, false, u), List(location(1, 23, 3, v)))
      val prepared = request("textDocument/prepareRename", Json.obj("textDocument" -> doc(u),
        "position" -> pos(0, col)))
      assertEquals(prepared.field("result"), location(0, col, 3, u).field("range"))
      Files.writeString(unrelated, "module Broken { // inc in a comment\n }")
      val good = rename("increment")
      val changes = good.field("result").flatMap(_.field("changes")).getOrElse(fail(good.pretty))
      for (file <- List(u, v)) {
        val edits = changes.field(file).flatMap(_.asArr).get
        assertEquals(edits.size, 1)
        assertEquals(edits.head.field("newText"), Some(Json.Str("increment")))
      }
      assertEquals(changes.field(unrelated.toUri.toString), None)
      assertEquals(Files.readString(client), use)
      assertEquals(Files.readString(lib), source)
      for (bad <- List("object", "n", "answer", "two words", "inc", "_"))
        assert(rename(bad).field("error").isDefined, bad)
      Files.writeString(client, "import Lib.*\ndef increment: BigInt = { 42z }")
      assert(rename("increment").field("error").isDefined)
      Files.writeString(client, "import Lib.*\ndef bad: BigInt = { inc(missing) }")
      assert(rename("increment").field("error").isDefined)
      edit("import Lib.*\ndef answer: BigInt = { 42z }", v)
      assertEquals(references(0, col, false, u), Nil)
      assert(rename("increment").field("result").isDefined)
    } finally {
      List(lib, client, unrelated, generated, generated.getParent, dir).foreach(Files.deleteIfExists(_))
    }
  }

  test("rename covers types, constructors, values and names inside interpolated strings") {
    val dir = Files.createTempDirectory("Tautic types ")
    val lib = dir.resolve("Shapes.taut")
    val client = dir.resolve("Client.taut")
    val u = lib.toUri.toString
    val source = List("object Shapes {", "  export enum Shape { case Round(r: BigInt) case Flat }", "  export case class Box(side: BigInt)",
      "  val unit: Box = Box(1z)", "  export def size(s: Shape): BigInt = { s match { case Shape.Round(r) => r case Flat => 0z } }", "}").mkString("\n")
    val use = "import Shapes.*\ndef area(b: Box): String = { val a = b.side\n s\"é ${a} \\n ${size(Shape.Round(a))}\" }"
    val session = new LspServer(List(java.nio.file.Path.of("stdlib").toAbsolutePath))
    def ask(method: String, params: Json) = session.handleMessage(Json.obj("method" -> Json.Str(method), "id" -> Json.Num(1), "params" -> params))._1.head
    def renamed(at: String, to: String): Map[String, String] = {
      val offset = source.indexOf(at)
      val before = source.take(offset)
      val answer = ask("textDocument/rename", Json.obj("textDocument" -> doc(u), "newName" -> Json.Str(to),
        "position" -> pos(before.count(_ == '\n'), offset - before.lastIndexOf('\n') - 1)))
      val changes = answer.field("result").flatMap(_.field("changes")).getOrElse(fail(answer.pretty))
      Map(u -> source, client.toUri.toString -> use).map { (file, text) =>
        val lines = text.split("\n", -1)
        for (e <- changes.field(file).flatMap(_.asArr).getOrElse(Nil).reverse.sortBy(e => -e.field("range").get.field("start").get.field("character").get.asInt.get)) {
          val (from, until) = (e.field("range").get.field("start").get, e.field("range").get.field("end").get)
          val row = from.field("line").get.asInt.get
          lines(row) = lines(row).patch(from.field("character").get.asInt.get, to, until.field("character").get.asInt.get - from.field("character").get.asInt.get)
        }
        file -> lines.mkString("\n")
      }
    }
    try {
      Files.writeString(lib, source)
      Files.writeString(client, use)
      ask("initialize", Json.obj("rootUri" -> Json.Str(dir.toUri.toString)))
      ask("textDocument/didOpen", Json.obj("textDocument" -> Json.obj("uri" -> Json.Str(u), "text" -> Json.Str(source))))
      for ((name, to) <- List("Shape {" -> "Figure", "Round" -> "Circle", "Box" -> "Square", "unit" -> "one", "size" -> "extent")) {
        val word = name.takeWhile(_.isLetter)
        def all(text: String) = text.replaceAll("\\b" + word + "\\b", to)
        assertEquals(renamed(name, to), Map(u -> all(source), client.toUri.toString -> all(use)), name)
      }
    } finally List(lib, client, dir).foreach(Files.deleteIfExists(_))
  }

  test("versioned rename edits just the local binding, preserving its initializer and outer parameter") {
    val dir = Files.createTempDirectory("scope")
    val file = dir.resolve("Scoped.taut")
    val u = file.toUri.toString
    val text = "def f(x: BigInt): BigInt = { val x = x + 1z; x }"
    val inner = text.indexOf("x =")
    val last = text.lastIndexOf("x")
    try {
      Files.writeString(file, text)
      request("initialize", Json.obj("rootUri" -> Json.Str(dir.toUri.toString),
        "capabilities" -> Json.obj("workspace" -> Json.obj("workspaceEdit" ->
          Json.obj("documentChanges" -> Json.Bool(true))))))
      request("textDocument/didOpen", Json.obj("textDocument" -> Json.obj(
        "uri" -> Json.Str(u), "version" -> Json.Num(17), "text" -> Json.Str(text))))
      def renameAt(col: Int) = request("textDocument/rename", Json.obj(
        "textDocument" -> doc(u), "position" -> pos(0, col), "newName" -> Json.Str("next")))
      def positions(col: Int): Set[Int] = {
        val answer = renameAt(col)
        val files = answer.field("result").flatMap(_.field("documentChanges"))
          .flatMap(_.asArr).getOrElse(fail(answer.pretty))
        assertEquals(files.size, 1)
        assertEquals(files.head.field("textDocument").flatMap(_.field("version")), Some(Json.Num(17)))
        files.head.field("edits").get.asArr.get.map(_.field("range").get.field("start").get
          .field("character").get.asInt.get).toSet
      }
      assertEquals(positions(last), Set(inner, last))
      assertEquals(positions(6), Set(6, text.indexOf("x +")))
    } finally {
      Files.deleteIfExists(file)
      Files.deleteIfExists(dir)
    }
  }

  test("checked refinement rename leaves the function argument and body unchanged") {
    val dir = Files.createTempDirectory("refinement")
    val file = dir.resolve("Positive.taut")
    val u = file.toUri.toString
    val line = "def positive(x: BigUInt): { x: BigUInt | Lt(0, x) } = { refine(x + 1) }"
    val text = "import Prelude.*\nimport BigUInt.*\nimport WellFounded.*\n" + line
    val session = new LspServer(List(java.nio.file.Path.of("stdlib").toAbsolutePath))
    def call(method: String, params: Json) = session.handleMessage(Json.obj(
      "method" -> Json.Str(method), "id" -> Json.Num(1), "params" -> params))._1.head
    try {
      Files.writeString(file, text)
      call("initialize", Json.obj("rootUri" -> Json.Str(dir.toUri.toString)))
      val opened = call("textDocument/didOpen", Json.obj("textDocument" ->
        Json.obj("uri" -> Json.Str(u), "text" -> Json.Str(text))))
      assertEquals(opened.field("params").flatMap(_.field("diagnostics")), Some(Json.arr()))
      val answer = call("textDocument/rename", Json.obj("textDocument" -> doc(u),
        "position" -> pos(3, line.indexOf("x)")), "newName" -> Json.Str("value")))
      val edits = answer.field("result").flatMap(_.field("changes")).flatMap(_.field(u))
        .flatMap(_.asArr).getOrElse(fail(answer.pretty))
      assertEquals(edits.map(_.field("range").get.field("start").get).toSet,
        Set(pos(3, line.lastIndexOf("x:")), pos(3, line.indexOf("x)"))))
      assertEquals(Files.readString(file), text)
    } finally {
      Files.deleteIfExists(file)
      Files.deleteIfExists(dir)
    }
  }
}
