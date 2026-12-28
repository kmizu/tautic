package tautic.ai

import java.nio.file.{Files, Path}
import munit.FunSuite
import tautic.util.Json

class McpServerSuite extends FunSuite {
  private val server = new McpServer(new AgentTools(Some(Path.of("stdlib"))), "1.2.3")
  private val current = """"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}"""

  private def send(line: String): Json = server.handleLine(line).getOrElse(fail(s"No reply to $line"))
  private def at(json: Json, path: String*): Json =
    path.foldLeft(json)((j, key) => j.field(key).getOrElse(fail(s"No $key in ${j.compact}")))
  private def errorCode(line: String): Int = at(send(line), "error", "code").asInt.get

  private def call(tool: String, arguments: (String, Json)*): String = {
    val request = Json.obj("jsonrpc" -> Json.Str("2.0"), "id" -> Json.Num(1), "method" -> Json.Str("tools/call"),
      "params" -> Json.obj("name" -> Json.Str(tool), "arguments" -> Json.Obj(arguments.toList)))
    at(at(send(request.compact), "result", "content").asArr.get.head, "text").asString.get
  }
  private def source(text: String) = "source" -> Json.Str(text)

  test("an initialize handshake keeps a known version and offers the newest one otherwise") {
    def open(version: String) = at(send(
      s"""{"jsonrpc":"2.0","id":"a","method":"initialize","params":{"protocolVersion":"$version","capabilities":{}}}"""), "result")
    assertEquals(at(open("2025-06-18"), "protocolVersion"), Json.Str("2025-06-18"))
    assertEquals(at(open("1999-01-01"), "protocolVersion"), Json.Str("2025-11-25"))
    assertEquals(at(open("2025-11-25"), "serverInfo", "version"), Json.Str("1.2.3"))
    assertEquals(server.handleLine("""{"jsonrpc":"2.0","method":"notifications/initialized"}"""), None)
    assertEquals(at(send("""{"jsonrpc":"2.0","id":2,"method":"ping"}"""), "result"), Json.obj())
  }

  test("the stateless revision works without a handshake") {
    val found = send(s"""{"jsonrpc":"2.0","id":"d","method":"server/discover","params":{$current}}""")
    assertEquals(at(found, "id"), Json.Str("d"))
    assertEquals(at(found, "result", "supportedVersions"), Json.arr(Json.Str("2026-07-28")))
    val list = at(send(s"""{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{$current}}"""), "result")
    assertEquals(at(list, "resultType"), Json.Str("complete"))
    assertEquals(at(list, "cacheScope"), Json.Str("public"))
    assert(at(list, "ttlMs").asInt.exists(_ > 0))
    assertEquals(at(list, "_meta", "io.modelcontextprotocol/serverInfo", "name"), Json.Str("tautic"))
    val answer = send(s"""{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"check","arguments":{"source":"#eval 1z"},$current}}""")
    assertEquals(at(answer, "result", "resultType"), Json.Str("complete"))
    assertEquals(at(answer, "result", "isError"), Json.Bool(false))
  }

  test("protocol errors use the codes of the specification") {
    assertEquals(errorCode("{oops"), -32700)
    assertEquals(errorCode("""{"jsonrpc":"2.0","id":1,"method":"x\u00zz"}"""), -32700)
    assertEquals(errorCode("[]"), -32600)
    assertEquals(errorCode("""{"jsonrpc":"2.0","id":null,"method":"ping"}"""), -32600)
    assertEquals(errorCode("""{"jsonrpc":"2.0","id":1,"method":"nothing"}"""), -32601)
    assertEquals(errorCode("""{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"nothing"}}"""), -32602)
    assertEquals(errorCode(s"""{"jsonrpc":"2.0","id":1,"method":"ping","params":{$current}}"""), -32601)
    val old = send("""{"jsonrpc":"2.0","id":1,"method":"tools/list","params":{"_meta":{"io.modelcontextprotocol/protocolVersion":"1900-01-01"}}}""")
    assertEquals(at(old, "error", "code"), Json.Num(-32022))
    assertEquals(at(old, "error", "data", "requested"), Json.Str("1900-01-01"))
    assertEquals(errorCode(
      """{"jsonrpc":"2.0","id":1,"method":"tools/list","params":{"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28"}}}"""), -32602)
  }

  test("the tool definitions stay small") {
    val list = at(send("""{"jsonrpc":"2.0","id":1,"method":"tools/list"}"""), "result")
    val names = at(list, "tools").asArr.get.map(at(_, "name").asString.get)
    assertEquals(names, List("check", "prove", "run", "search", "guide"))
    assert(list.compact.length < 4500, list.compact.length)
  }

  test("check reports independent errors together, evaluation results and goals") {
    val broken = call("check", source("def a: BigInt = { \"x\" }\ndef b: String = { 1z }"))
    assert(broken.startsWith("2 error(s)"), broken)
    assert(broken.contains("Draft.taut:2:"), broken)
    assertEquals(call("check", source("#eval 6z * 7z")), "OK: verified without axioms\n1: #eval 42z")
    val open = call("check", source("import Prelude.*\nimport BigUInt.*\nproperty p(a: BigUInt, b: BigUInt): a + b === b + a = by { ?go }"))
    assert(open.startsWith("INCOMPLETE: 1 hole(s)"), open)
    assert(open.contains("⊢ a + b === b + a") && open.contains("try:") && open.contains("omega"), open)
    val unproved = call("check", source("import Prelude.*\nproperty p: 1z === 2z = by { sorry }"))
    assert(unproved.startsWith("OK, but not fully proved"), unproved)
  }

  test("check reads files, their neighbours and drafts of them") {
    val dir = Files.createTempDirectory("tautic-mcp")
    Files.writeString(dir.resolve("Base.taut"), "def base: BigInt = { 20z }")
    val file = Files.writeString(dir.resolve("Use.taut"), "import Base.*\n#eval base + 1z")
    val path = "path" -> Json.Str(file.toString)
    assert(call("check", path).contains("#eval 21z"))
    assert(call("check", path, source("import Base.*\n#eval base + 2z")).contains("#eval 22z"))
    assert(call("check", path, "native" -> Json.Bool(true)).contains("OK: ownership"))
    assert(call("search", "query" -> Json.Str("base"), path).contains("import Base.*\n  def base: BigInt"))
    assert(call("check", "path" -> Json.Str("missing.taut")).startsWith("File not found"))
    assert(call("check").startsWith("Give `path` or `source`"))
  }

  test("prove returns the first accepted attempt or where each one stopped") {
    val statement = "statement" -> Json.Str("forall (a: BigUInt, b: BigUInt) => a + b === b + a")
    def attempts(scripts: String*) = "attempts" -> Json.Arr(scripts.toList.map(Json.Str(_)))
    assertEquals(call("prove", statement, attempts("refl", "intros(a, b)\narith")),
      "PROVED by attempt 2\nby {\n  intros(a, b)\n  arith\n}")
    val failed = call("prove", statement, attempts("intros(a, b); refl", "nonsense("))
    assert(failed.startsWith("NOT PROVED\n[1] failed at `refl`"), failed)
    assert(failed.contains("⊢ a + b === b + a") && failed.contains("[2] syntax error"), failed)
    assert(call("prove", statement, attempts("sorry")).startsWith("NOT PROVED"), "sorry is not a proof")
  }

  test("prove works in a file with unfinished parts") {
    val draft =
      """object Draft {
        |  import Prelude.*
        |  def next(x: BigInt): BigInt = { x + 1z }
        |  property later(x: BigInt): next(x) === x + 1z = by { ?todo }
        |  property wrong(x: BigInt): next(x) === x = by { refl }
        |}""".stripMargin
    def ask(statement: String) = call("prove", "statement" -> Json.Str(statement), "attempts" -> Json.arr(Json.Str("refl")), source(draft))
    val proved = ask("next(1z) === 2z")
    assert(proved.startsWith("PROVED by attempt 1") && proved.endsWith("with errors at line 4, 5)"), proved)
    // An unproved property is no premise for another proof.
    assert(call("prove", "statement" -> Json.Str("next(1z) === 1z"), "attempts" -> Json.arr(Json.Str("exact(wrong(1z))")), source(draft))
      .contains("Undefined identifier 'wrong'"))
    assert(call("prove", "statement" -> Json.Str("1z === 1z"), source("import Missing.*")).startsWith("1 error(s)"))
  }

  test("errors name what was meant") {
    def check(text: String) = call("check", source("import Prelude.*\n" + text))
    assert(check("def f(xs: List[BigInt]): BigInt = { 0z }").contains("Add 'import List.*' for 'List'"))
    assert(check("enum Act { case Deposit(n: BigInt) }\n#eval Act.deposit(1z)").contains("Did you mean: Deposit?"))
    assert(check("enum Act { case Up }\ndef f(a: Act): BigInt = { a match { case Act.Down => 1z } }").contains("Constructors: Up"))
    assert(check("property p: 1z === 1z = by { refl; omega }").contains("The proof is complete before this tactic"))
    assert(call("search", "module" -> Json.Str("String"), "query" -> Json.Str("strContains")).startsWith("Not in String, but:"))
  }

  test("a case class matches by its own name") {
    val program =
      """import Prelude.*
        |case class Run(value: BigInt, extra: BigInt)
        |def total(r: Option[Run]): BigInt = {
        |  r match {
        |    case Some(Run(0z, extra)) => extra
        |    case Some(Run(value, _)) => value
        |    case None => 0z
        |  }
        |}
        |#eval total(Some(Run(0z, 5z))) + total(Some(Run(7z, 1z)))""".stripMargin
    assertEquals(call("check", source(program)), "OK: verified without axioms\n10: #eval 12z")
  }

  test("prove searches alone and refutes false statements") {
    def ask(text: String) = call("prove", "statement" -> Json.Str(text))
    assertEquals(ask("forall (x: BigUInt) => x + 0 === x"), "PROVED\n= verify")
    assert(ask("forall (x: BigInt) => (x <= 0z) === true").startsWith("FALSE."))
    assertEquals(ask("forall (a: BigInt, b: BigInt) => a * b === b * a"), "PROVED\n= verify")
    val open = ask("forall (a: BigInt, b: BigInt) => (a + b) % 1 === a % 1")
    assert(open.startsWith("NOT PROVED automatically") && open.contains("⊢ (a + b) % 1z === a % 1z"), open)
    assert(ask("forall (x: Missing) => x === x").startsWith("The statement is not valid"))
  }

  test("run has no side effects and ends") {
    val dir = Files.createTempDirectory("tautic-mcp")
    Files.writeString(dir.resolve("in.txt"), "real")
    val program =
      """import Prelude.*
        |import List.*
        |import AppIO.*
        |def main: AppIO[Unit] = {
        |  do {
        |    name <- readLine
        |    old <- readFile("DIR/in.txt")
        |    done <- writeFile("DIR/out.txt", name)
        |    back <- readFile("DIR/out.txt")
        |    printLine(old match { case None => "none" case Some(t) => t })
        |    printLine(back match { case None => "none" case Some(t) => t })
        |  }
        |}""".stripMargin.replace("DIR", dir.toString.replace('\\', '/'))
    val answer = call("run", source(program), "stdin" -> Json.Str("typed\n"))
    assert(answer.startsWith("real\ntyped\n"), answer)
    assert(answer.contains("--- would write") && !Files.exists(dir.resolve("out.txt")), answer)

    val endless = "import Prelude.*\nimport AppIO.*\npartial def main: AppIO[Unit] = { do { printLine(\"again\") main } }"
    val stopped = call("run", source(endless))
    assert(stopped.contains("Stopped after 8000 characters"), stopped.takeRight(200))
  }

  test("search finds declarations as they are written") {
    val found = call("search", "query" -> Json.Str("reverse length"))
    assert(found.startsWith("import List.*\n  property lengthReverse[Element]("), found)
    assert(call("search", "query" -> Json.Str("strSlice"), "limit" -> Json.Num(1)).startsWith("built in, no import"))
    assert(call("search").startsWith("Modules: "))
    assert(call("search", "module" -> Json.Str("AppIO"), "query" -> Json.Str("AppWorld args"))
      .contains("case class AppWorld(args: List[String], stdin: List[String], stdout: List[String])"))
    assert(call("search", "query" -> Json.Str("no such thing here")).startsWith("Nothing matches"))
  }
}
