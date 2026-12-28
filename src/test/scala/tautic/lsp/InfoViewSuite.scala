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
    val tree = before.field("derivation").flatMap(_.asArr).get
    assertEquals(tree.map(_.field("parent").flatMap(_.asInt).get), List(-1, 0, 0))
    assertEquals(tree.map(_.field("rule").flatMap(_.asString).get), List("split", "exact hq", "exact hp"))
    assertEquals(at(4, 3).field("selected"), Some(Json.Num(2)))
    assert(at(2, 2, "textDocument/hover").compact.contains("─"))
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
    assert(bad.field("derivation").get.compact.contains("failed"))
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
    assertEquals(actions.head.field("isPreferred"), Some(Json.Bool(true)))
    assert(!actions.head.compact.contains("by {"))
    assertEquals(fixes(2, 3), Nil)
    assertEquals(at(5, 0).field("provisional"), Some(Json.Bool(true)))
    send("textDocument/didClose", Json.obj("textDocument" -> doc))
    assertEquals(at(3, 3), Json.Null)
  }

  test("case branches belong to their actual parent, even for identical conclusions") {
    val text = """import Prelude.*
                 |property testBranches(b: Bool): b === b = by {
                 |  cases(b) {
                 |    case True => { refl }
                 |    case False => { refl }
                 |  }
                 |}
                 |""".stripMargin
    send("textDocument/didChange", Json.obj("textDocument" -> doc,
      "contentChanges" -> Json.arr(Json.obj("text" -> Json.Str(text)))))
    val v = at(4, 21)
    val tree = v.field("derivation").flatMap(_.asArr).get
    assertEquals(tree.map(_.field("parent").flatMap(_.asInt).get), List(-1, 0, 0))
    assertEquals(tree.map(_.field("rule").flatMap(_.asString).get), List("cases", "refl", "refl"))
    assertEquals(v.field("selected"), Some(Json.Num(2)))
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

  test("a quick fix writes the present names of the library in the whole file") {
    val text = "import Nat.*\ndef f(n: Nat): BigInt = { natToBigInt(n) }\ndef g(n: Nat): String = { s\"${natToBigInt(n)}\" }\n"
    send("textDocument/didChange", Json.obj("textDocument" -> doc, "contentChanges" -> Json.arr(Json.obj("text" -> Json.Str(text)))))
    val List(fix) = fixes(1, 10): @unchecked
    val edits = fix.field("edit").get.field("changes").get.field(doc.field("uri").get.asString.get).get.asArr.get
    val lines = text.split("\n")
    def at(e: Json, side: String, part: String) = e.field("range").get.field(side).get.field(part).get.asInt.get
    val changed = edits.sortBy(e => (at(e, "start", "line"), at(e, "start", "character"))).foldRight(lines.toVector) { (e, ls) =>
      ls.updated(at(e, "start", "line"),
        ls(at(e, "start", "line")).patch(at(e, "start", "character"), e.field("newText").get.asString.get, at(e, "end", "character") - at(e, "start", "character")))
    }
    assertEquals(changed.toList, List("import BigUInt.*", "def f(n: BigUInt): BigInt = { bigUIntToBigInt(n) }",
      "def g(n: BigUInt): String = { s\"${bigUIntToBigInt(n)}\" }"))
    assertEquals(fixes(1, 4), Nil)
  }

  test("term holes use a by block, empty proofs still show context") {
    def edit(text: String) = send("textDocument/didChange", Json.obj("textDocument" -> doc,
      "contentChanges" -> Json.arr(Json.obj("text" -> Json.Str(text)))))
    val prefix = "import Prelude.*\nproperty keep(P: Prop, h: P): P = "
    val col = prefix.split("\n").last.length
    edit(prefix + "?answer")
    val first = fixes(1, col).head
    assert(first.compact.contains("by {"))
    assertEquals(first.field("isPreferred"), Some(Json.Bool(true)))
    edit(prefix + "by { }")
    assertEquals(goals(at(1, col + 4)).length, 1)
    assert(at(1, col + 4).compact.contains("E020"))
  }

  test("a preferred edit targets one versioned hole and leaves the other open") {
    val session = new LspServer(Nil)
    def request(method: String, params: Json) = session.handleMessage(Json.obj(
      "id" -> Json.Num(1), "method" -> Json.Str(method), "params" -> params))._1.head
    request("initialize", Json.obj("capabilities" -> Json.obj("workspace" -> Json.obj(
      "workspaceEdit" -> Json.obj("documentChanges" -> Json.Bool(true))))))
    val prefix = "property keep(P: Prop, h: P): P = "
    val later = "\nproperty other(Q: Prop): Q = ?unprovable"
    def edit(text: String, version: Int) = request("textDocument/didChange", Json.obj(
      "textDocument" -> Json.obj("uri" -> doc.field("uri").get, "version" -> Json.Num(version)),
      "contentChanges" -> Json.arr(Json.obj("text" -> Json.Str(text)))))
    def actions(line: Int, col: Int, kind: String = "quickfix") = {
      val p = Json.obj("line" -> Json.Num(line), "character" -> Json.Num(col))
      request("textDocument/codeAction", Json.obj("textDocument" -> doc,
        "context" -> Json.obj("only" -> Json.arr(Json.Str(kind))),
        "range" -> Json.obj("start" -> p, "end" -> p))).field("result").get.asArr.get
    }
    edit(prefix + "?todo" + later, 8)
    assertEquals(actions(0, prefix.length, "refactor"), Nil)
    val choices = actions(0, prefix.length)
    assertEquals(choices.count(_.field("isPreferred").contains(Json.Bool(true))), 1)
    val change = choices.head.field("edit").get.field("documentChanges").get.asArr.get.head
    assertEquals(change.field("textDocument").get.field("version"), Some(Json.Num(8)))
    val replacement = change.field("edits").get.asArr.get.head.field("newText").get.asString.get
    val result = edit(prefix + replacement + later, 9)
    val diagnostics = result.field("params").get.field("diagnostics").get.asArr.get
    assertEquals(diagnostics.length, 1)
    assert(diagnostics.head.compact.contains("?unprovable"))
    val impossible = actions(1, later.tail.indexOf('?'))
    assert(impossible.nonEmpty)
    assert(!impossible.exists(_.field("isPreferred").contains(Json.Bool(true))))
  }
}
