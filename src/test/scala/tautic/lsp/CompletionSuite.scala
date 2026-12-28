package tautic.lsp

import java.nio.file.{Files, Path}
import munit.FunSuite
import tautic.util.Json

class CompletionSuite extends FunSuite {
  private val stdlib = List(Path.of("stdlib").toAbsolutePath)
  private val uri = "file:///Demo.taut"
  private val types =
    """object Demo {
      |  import List.*
      |  import String.*
      |
      |  // Someone with an account.
      |  case class User(name: String, age: BigInt)
      |  enum Shape {
      |    case Circle(radius: BigInt)
      |    case Square(side: BigInt)
      |    case Empty
      |  }
      |""".stripMargin

  private final class Session(snippets: Boolean = false) {
    private val server = new LspServer(stdlib)
    def request(method: String, params: Json): Json =
      server.handleMessage(Json.obj("method" -> Json.Str(method), "id" -> Json.Num(1), "params" -> params))._1.head.field("result").get
    if (snippets) request("initialize", Json.obj("capabilities" -> Json.obj("textDocument" -> Json.obj("completion" ->
      Json.obj("completionItem" -> Json.obj("snippetSupport" -> Json.Bool(true)))))))

    /** Opens `source` without the `|` and asks at its position. */
    def ask(method: String, source: String): Json = {
      val at = source.indexOf('|')
      val before = source.take(at)
      server.handleMessage(Json.obj("method" -> Json.Str("textDocument/didOpen"), "params" -> Json.obj("textDocument" ->
        Json.obj("uri" -> Json.Str(uri), "text" -> Json.Str(before + source.drop(at + 1))))))
      request(method, Json.obj("textDocument" -> Json.obj("uri" -> Json.Str(uri)), "position" -> Json.obj(
        "line" -> Json.Num(before.count(_ == '\n')), "character" -> Json.Num(at - before.lastIndexOf('\n') - 1))))
    }
    def items(source: String): List[Json] = ask("textDocument/completion", source).field("items").flatMap(_.asArr).get
      .sortBy(i => text(i, "sortText"))
  }
  private def text(item: Json, field: String): String = item.field(field).flatMap(_.asString).getOrElse("")
  private def labels(items: List[Json]): List[String] = items.map(text(_, "label"))
  private val session = new Session

  test("a dot offers the fields and functions of the type before it") {
    val fields = session.items(types + "  def f(user: User): String = { user.| }\n}")
    assertEquals(labels(fields).take(2), List("age", "name"))
    assertEquals(text(fields.head, "detail"), "age: BigInt")
    assert(!labels(fields).contains("trim"))
    val chain = labels(session.items(types + "  def f(user: User): String = { user.name.trim.| }\n}"))
    assert(chain.contains("startsWith") && chain.contains("htmlEscape"), chain.toString)
    assert(!chain.contains("reverse"))
    val list = session.items(types + "  def f(users: List[User]): BigUInt = { users.re| }\n}")
    assertEquals(list.find(text(_, "label") == "map").map(text(_, "detail")), Some("map(transform: User => B): List[B]"))
    assert(labels(list).contains("reverse"))
    val methods = session.items("object A {\n  import Prelude.*\n  import List.*\n  import Sequence.*\n  def f(xs: List[BigInt]): BigInt = { xs.| }\n}")
    assertEquals(methods.find(text(_, "label") == "sum").map(text(_, "detail")), Some("listSum(xs: List[BigInt]): BigInt"))
    assertEquals(labels(methods).count(_ == "take"), 1)
  }

  test("unfinished code, strings, proofs and statements of properties know their types") {
    for (code <- List(
        "  def f(users: List[User]): List[String] = {\n    val names = users.map { user => user.|\n",
        "  def f(user: User): Bool = { if (user.|",
        "  def f(user: User): String = { s\"hello ${user.|}\" }\n}",
        "  def f(user: User): String = { s\"hello ${user.|",
        "  def bad(x: BigInt): String = { x }\n  def broken = { 1 + }\n  def f(user: User): String = { user.| }\n}",
        "  property same(user: User): user.| === user.name = by { refl }\n}",
        "  def f(user: User): String = { user.| }\n  def g(",
        "  def f: String = {\n    val user = User(\"a\", 1)\n    val old = user.|\n    \"b\"\n  }\n}",
        "  def f = {\n    val user = User(\"a\", 1)\n    user.|\n    user.name\n  }\n}")) {
      val found = labels(session.items(types + code))
      assertEquals(found.take(2), List("age", "name"), code + found)
    }
    val local = labels(session.items(types + "  def f: String = {\n    val limit = 1\n    val next = |\n    \"b\"\n  }\n}"))
    assert(local.contains("limit"), local.toString)
    assertEquals(session.items(types + "  // user.|\n}"), Nil)
    assertEquals(session.items(types + "  def f: String = { \"user.|\" }\n}"), Nil)
  }

  test("a match offers the constructors that are missing") {
    val source = types + "  def area(shape: Shape): BigInt = {\n    shape match {\n      case Shape.Circle(r) => r\n      case |\n    }\n  }\n}"
    assertEquals(labels(session.items(source)), List("Shape.Empty", "Shape.Square(side)"))
    assertEquals(labels(session.items(source.replace("case |", "case Shape.|"))), List("Empty", "Square(side)"))
    val all = new Session(snippets = true).items(source).find(text(_, "label") == "all remaining cases").get
    assertEquals(text(all, "insertText"), "Shape.Square(side) => ${1:?}\ncase Shape.Empty => ${2:?}")
  }

  test("values of the expected type come first and types come first in signatures") {
    val source = types + "  def f(title: String, count: BigInt): BigInt = {\n    val size = 1\n    | }\n}"
    assertEquals(labels(session.items(source)).take(3), List("count", "size", "title"))
    val signature = session.items(types + "  def f(shape: |): BigInt = { 0 }\n}")
    assert(labels(signature).take(40).contains("Shape"))
    assert(labels(session.items(types + "  |\n}")).contains("case class"))
    val tactics = labels(session.items(types + "  property p(a: BigInt): a === a = by { | }\n}"))
    assert(tactics.contains("omega") && !tactics.contains("def"))
    assertEquals(labels(session.items(types + "  property p(a: BigInt, known: a === 1): a === 1 = by { exact(|) }\n}")).head, "known")
  }

  test("snippets, comments, module names and names that need an import") {
    val editor = new Session(snippets = true)
    val map = editor.items(types + "  def f(users: List[User]): BigUInt = { users.| }\n}").find(text(_, "label") == "map").get
    assertEquals(text(map, "insertText"), "map { ${1:x} => $0 }")
    val user = editor.items(types + "  def f: BigInt = { Us| }\n}").find(text(_, "label") == "User").get
    val resolved = editor.request("completionItem/resolve", user)
    assertEquals(resolved.field("documentation").map(text(_, "value")), Some("Someone with an account."))
    assert(labels(editor.items("import Lis|")).contains("List"))
    assert(labels(editor.items("import List.{ma|}")).contains("mapListItems"))
    val sort = editor.items(types.replace("  import List", "  import BigUInt.*\n  import List") + "  def f: List[BigUInt] = { insertionS| }\n}").find(text(_, "label") == "insertionSort").get
    val edit = sort.field("additionalTextEdits").flatMap(_.asArr).get.head
    assertEquals(text(edit, "newText"), "import Sorting.*\n  ")
    assertEquals(edit.field("range").flatMap(_.field("start")).flatMap(_.field("line")), Some(Json.Num(3)))
  }

  test("completion follows an edit in an imported file") {
    val dir = Files.createTempDirectory("Tautic completion ")
    val lib = dir.resolve("Lib.taut")
    val client = dir.resolve("Client.taut").toUri.toString
    val server = new LspServer(stdlib)
    def send(method: String, params: Json) = server.handleMessage(Json.obj("method" -> Json.Str(method), "id" -> Json.Num(1), "params" -> params))._1
    def open(u: String, source: String) = send("textDocument/didOpen", Json.obj("textDocument" -> Json.obj("uri" -> Json.Str(u), "text" -> Json.Str(source))))
    val source = "import Lib.*\ndef f(p: Point): BigInt = { p. }"
    def found = send("textDocument/completion", Json.obj("textDocument" -> Json.obj("uri" -> Json.Str(client)),
      "position" -> Json.obj("line" -> Json.Num(1), "character" -> Json.Num(30)))).head.compact
    try {
      Files.writeString(lib, "object Lib { export case class Point(x: BigInt) }")
      open(client, source)
      assert(found.contains("\"x\""))
      open(lib.toUri.toString, "object Lib { export case class Point(left: BigInt) }")
      assert(found.contains("\"left\"") && !found.contains("\"x\""))
      Files.writeString(lib, "object Lib { export case class Point(top: BigInt) }")
      send("textDocument/didClose", Json.obj("textDocument" -> Json.obj("uri" -> Json.Str(lib.toUri.toString))))
      assert(found.contains("\"top\""))
    } finally {
      Files.deleteIfExists(lib)
      Files.deleteIfExists(dir)
    }
  }

  test("hover shows the type of local values, fields and the comment of a declaration") {
    def hover(source: String) = session.ask("textDocument/hover", types + source).compact
    assert(hover("  def f(user: User): String = { val a = user\n    |a.name }\n}").contains("a: User"))
    assert(hover("  def f(user: User): String = { user.na|me }\n}").contains("name: String"))
    assert(hover("  // Doubles a number.\n  def twice(n: BigInt): BigInt = { n + n }\n  def f: BigInt = { twi|ce(2) }\n}").contains("Doubles a number."))
  }

  test("types inside a mutual block complete and lead to their declarations") {
    val source = "object M {\n  import List.*\n  mutual {\n    enum Tree[Item] { case Node(value: It|em, below: Forest[Item]) }\n    case class Forest[Item](trees: List[Tree[Item]])\n  }\n}"
    assert(labels(session.items(source)).contains("Item"))
    val target = session.ask("textDocument/definition", source.replace("It|em", "Item").replace("below: For", "below: For|"))
    assertEquals(target.field("range").flatMap(_.field("start")).flatMap(_.field("line")), Some(Json.Num(4)))
  }
}
