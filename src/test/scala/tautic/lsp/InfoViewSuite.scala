package tautic.lsp

import java.nio.file.Paths
import munit.FunSuite
import tautic.util.Json

class InfoViewSuite extends FunSuite {
  private val server = new LspServer(List(Paths.get("stdlib").toAbsolutePath))
  private val doc = Json.obj("uri" -> Json.Str("file:///InfoView.taut"))
  private def send(method: String, params: Json) = server.handleMessage(Json.obj(
    "id" -> Json.Num(1), "method" -> Json.Str(method), "params" -> params
  ))._1
  private def change(body: String) = {
    val text = s"""import Prelude.*
                  |property both(P: Prop, Q: Prop, hp: P, hq: Q): Q and P = by {
                  |  split
                  |  $body
                  |}
                  |""".stripMargin
    send("textDocument/didChange", Json.obj("textDocument" -> doc,
      "contentChanges" -> Json.arr(Json.obj("text" -> Json.Str(text)))))
  }
  private def at(line: Int, col: Int, method: String = "tautic/infoview") =
    send(method, Json.obj("textDocument" -> doc,
      "position" -> Json.obj("line" -> Json.Num(line), "character" -> Json.Num(col))))
      .head.field("result").get
  private def goals(view: Json) = view.field("goals").flatMap(_.asArr).getOrElse(fail(view.pretty))

  test("real tactic states at UTF-16 cursor boundaries, including whitespace, hover and hints") {
    val diagnostics = change("exact(hq)\n  exact(hp)")
    assertEquals(diagnostics.head.field("params").flatMap(_.field("diagnostics")), Some(Json.arr()))
    val before = at(2, 2)
    assertEquals(goals(before).length, 1)
    assertEquals(before.field("remaining"), Some(Json.Num(2)))
    val split = at(2, 7)
    assertEquals(goals(split).map(_.field("target")), List(Some(Json.Str("Q")), Some(Json.Str("P"))))
    assert(goals(split).head.field("hypotheses").get.compact.contains("hq"))
    assertEquals(goals(at(3, 11)).length, 1)
    assertEquals(goals(at(5, 0)).length, 0)
    assert(at(3, 3, "textDocument/hover").compact.contains("Tautic InfoView"))
    val hints = send("textDocument/inlayHint", Json.obj("textDocument" -> doc)).head.field("result").get
    assertEquals(hints.asArr.get.length, 3)
    assert(hints.compact.contains("2 open"))
    assert(hints.compact.contains("hq : Q"))
  }

  test("keep the failing proof state, replace it on edit, and clear on close") {
    change("refl")
    val bad = at(3, 3)
    assertEquals(goals(bad).length, 2)
    assert(bad.field("diagnostic").flatMap(_.asString).exists(_.contains("T011")), bad.pretty)
    assert(at(3, 3, "textDocument/hover").compact.contains("Failed tactic"))
    change("exact(hq)")
    assertEquals(goals(at(4, 0)).length, 1)
    assert(at(4, 0).compact.contains("E020"))
    change("?todo\n  exact(hp)")
    assert(at(3, 3).compact.contains("Hole"))
    val actions = fixes(3, 3)
    assert(actions.nonEmpty)
    assert(!actions.head.compact.contains("by {"))
    assertEquals(fixes(2, 3), Nil)
    assertEquals(at(5, 0).field("provisional"), Some(Json.Bool(true)))
    send("textDocument/didClose", Json.obj("textDocument" -> doc))
    assertEquals(at(3, 3), Json.Null)
  }

  private def fixes(line: Int, col: Int): List[Json] = {
    val pos = Json.obj("line" -> Json.Num(line), "character" -> Json.Num(col))
    send("textDocument/codeAction", Json.obj("textDocument" -> doc,
      "range" -> Json.obj("start" -> pos, "end" -> pos))).head.field("result").flatMap(_.asArr).get
  }

  test("legacy declaration quick fix replaces just the keyword under the cursor") {
    send("textDocument/didChange", Json.obj("textDocument" -> doc,
      "contentChanges" -> Json.arr(Json.obj("text" -> Json.Str("// module\n  module Demo {}")))))
    assertEquals(fixes(0, 4), Nil)
    assertEquals(fixes(1, 10), Nil)
    val changes = fixes(1, 3).head.field("edit").get.field("changes").get
    val edit = changes.field(doc.field("uri").get.asString.get).get.asArr.get.head
    assertEquals(edit.field("newText"), Some(Json.Str("object")))
    def pos(col: Int) = Json.obj("line" -> Json.Num(1), "character" -> Json.Num(col))
    assertEquals(edit.field("range"), Some(Json.obj("start" -> pos(2), "end" -> pos(8))))
  }

  test("term holes use a by block, empty proofs still show context") {
    def edit(text: String) = send("textDocument/didChange", Json.obj("textDocument" -> doc,
      "contentChanges" -> Json.arr(Json.obj("text" -> Json.Str(text)))))
    val prefix = "import Prelude.*\nproperty keep(P: Prop, h: P): P = "
    val col = prefix.split("\n").last.length
    edit(prefix + "?answer")
    assert(fixes(1, col).head.compact.contains("by {"))
    edit(prefix + "by { }")
    assertEquals(goals(at(1, col + 4)).length, 1)
    assert(at(1, col + 4).compact.contains("E020"))
  }
}
