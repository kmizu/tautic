package tautic.lsp

import java.nio.file.Path
import munit.FunSuite
import tautic.util.Json

class OwnershipViewSuite extends FunSuite {
  private val uri = "file:///Owners.taut"
  private val doc = "textDocument" -> Json.obj("uri" -> Json.Str(uri))
  private val everything = "range" -> Json.obj("start" -> Json.obj("line" -> Json.Num(0), "character" -> Json.Num(0)),
    "end" -> Json.obj("line" -> Json.Num(99), "character" -> Json.Num(0)))
  private val source =
    """object Owners {
      |  import List.*
      |  def label(name: String, times: BigInt): String = { "item: " ++ name }
      |  def twice(name: String): Pair[String, String] = { Pair(name, name) }
      |  def apply(f: BigInt => String, n: BigInt): String = { f(n) }
      |  property same(name: String): twice(name) === Pair(name, name) = by { refl }
      |}""".stripMargin

  private def text(j: Json, field: String) = j.field(field).flatMap(_.asString).getOrElse("")
  private final class Session(options: Json = Json.obj()) {
    val server = new LspServer(List(Path.of("stdlib").toAbsolutePath))
    def send(method: String, params: (String, Json)*): List[Json] =
      server.handleMessage(Json.obj("method" -> Json.Str(method), "id" -> Json.Num(1), "params" -> Json.Obj(params.toList)))._1
    send("initialize", "initializationOptions" -> options)
    def diagnostics(messages: List[Json]): List[Json] =
      messages.flatMap(_.field("params")).flatMap(_.field("diagnostics")).flatMap(_.asArr).flatten
    def open(source: String): List[Json] = diagnostics(send("textDocument/didOpen",
      "textDocument" -> Json.obj("uri" -> Json.Str(uri), "text" -> Json.Str(source))))
    def list(method: String): List[Json] = send(method, doc, everything).head.field("result").flatMap(_.asArr).get
    def hints: List[(Int, String)] = list("textDocument/inlayHint").filter(h => Set("own", "borrow", "once")(text(h, "label")))
      .map(h => h.field("position").flatMap(_.field("line")).flatMap(_.asInt).get -> text(h, "label"))
  }

  test("parameters show how they are passed, except copies and written modes") {
    val session = new Session
    session.open(source)
    assertEquals(session.hints, List(2 -> "borrow", 3 -> "own", 4 -> "once"))
    val hover = session.send("textDocument/hover", doc,
      "position" -> Json.obj("line" -> Json.Num(2), "character" -> Json.Num(7))).head.compact
    assert(hover.contains("`borrow name`, `copy times`"), hover)

    val written = java.nio.file.Files.readString(Path.of("examples/QuickOwnership.taut"))
    session.open(written)
    val lines = written.linesIterator.toVector
    assert(session.hints.nonEmpty)
    session.hints.foreach((line, _) => assert(!lines(line).contains("own first") && !lines(line).contains("borrow text"), lines(line)))
  }

  test("a quick fix inserts the clone that removes the error") {
    val session = new Session
    val List(error) = session.open(source): @unchecked
    assertEquals(text(error, "code"), "E120")
    assertEquals(error.field("severity"), Some(Json.Num(3)))
    val List(fix) = session.list("textDocument/codeAction"): @unchecked
    val edit = fix.field("edit").flatMap(_.field("changes")).flatMap(_.field(uri)).flatMap(_.asArr).get.head
    val column = edit.field("range").flatMap(_.field("start")).flatMap(_.field("character")).flatMap(_.asInt).get
    val lines = source.split("\n")
    lines(3) = lines(3).patch(column, text(edit, "newText"), 0)
    assert(lines(3).contains("Pair(name, name.clone)"), lines(3))
    assertEquals(session.open(lines.mkString("\n")), Nil)
  }

  test("settings change the severity and turn the display off") {
    def options(diagnostics: String, hints: Boolean) =
      Json.obj("ownership" -> Json.obj("diagnostics" -> Json.Str(diagnostics), "hints" -> Json.Bool(hints)))
    val session = new Session(options("error", hints = false))
    assertEquals(session.open(source).flatMap(_.field("severity")), List(Json.Num(1)))
    assertEquals(session.hints, Nil)
    val changed = session.send("workspace/didChangeConfiguration", "settings" -> Json.obj("tautic" -> options("off", hints = true)))
    assertEquals(session.diagnostics(changed), Nil)
    assertEquals(session.hints.size, 3)
    assertEquals(session.list("textDocument/codeAction"), Nil)
  }

  test("marks appear once the document is complete and stay while it is edited") {
    val session = new Session
    assert(session.open(source.replace("\"item: \" ++ name", "?todo")).forall(text(_, "code") == "HOLE"))
    assertEquals(session.hints, Nil)
    session.open(source)
    val marks = session.hints
    session.open(source.replace("++ name", "++ missing"))
    assertEquals(session.hints, marks)
    session.open(source.replace("++ name }", "++\n name."))
    assertEquals(session.hints, List(2 -> "borrow", 4 -> "own", 5 -> "once"))
  }
}
