package tautic.syntax

import java.nio.file.{Files, Path}
import munit.FunSuite
import scala.sys.process.*
import tautic.ai.{AgentTools, McpServer}
import tautic.backend.{CompileBackend, NativeCompiler}
import tautic.elab.*
import tautic.extract.{Erasure, TsEmitter}
import tautic.lsp.LspServer
import tautic.util.Json
import tautic.verify.{GraphCheckMode, GraphChecker}

/** A project may give its declarations the names that the standard library uses. */
class SharedNamesSuite extends FunSuite {
  // The first test compiles a JAR and a native program, which takes over 30 seconds on a busy Windows machine.
  override val munitTimeout = scala.concurrent.duration.Duration(2, "min")
  private val stdlib = List(Path.of("stdlib").toAbsolutePath)
  private val dir = FunFixture[Path](_ => Files.createTempDirectory("tautic-names"), d =>
    Files.walk(d).sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.delete(p)))

  private def write(d: Path, module: String, body: String): Path =
    Files.writeString(d.resolve(s"$module.taut"), s"object $module {\n$body\n}\n")
  private def problems(file: Path, paths: List[Path] = stdlib): List[String] =
    Elaborator.checkFileAll(file, ElabEnv(searchPaths = paths)).fold(_.map(d => LocalNames.readable(d).formatHuman()), _ => Nil)
  private def checked(file: Path): ElabEnv =
    Elaborator.checkFile(file, ElabEnv(searchPaths = stdlib)).fold(d => fail(d.formatHuman()), identity)

  private val util =
    """  import Prelude.*
      |  enum Tree {
      |    case Leaf
      |    case Node(left: Tree, right: Tree)
      |  }
      |  def length(s: String): BigInt = { s.length + 100z }
      |  def size(t: Tree): BigInt = { t match { case Leaf => 1z  case Node(l, r) => size(l) + size(r) } }""".stripMargin
  private val program =
    """  import Prelude.*
      |  import List.*
      |  import Tree.*
      |  import Util.*
      |  import Sorting.*
      |  def map(x: BigInt): BigInt = { x + length("abc") + Util.length("x") }
      |  property mapZero: map(0z) === 204z = { refl }
      |  def both(xs: List[BigUInt]): BigUInt = { List.length(List.map(x => x + 1n, xs)) }
      |  property three: both([1n, 2n, 3n]) === 3n = { refl }
      |  def main: String = { s"${map(1z) + size(Tree.Node(Tree.Leaf, Tree.Leaf))}" }""".stripMargin.replaceAll("(\\d)n", "$1")

  dir.test("names of the project come first, and a module in front reaches the library") { d =>
    write(d, "Util", util)
    val file = write(d, "Main", program)
    assertEquals(problems(file), Nil)
    NativeCompiler.compile(file, stdlib, d.resolve("out"), CompileBackend.Jvm, true, true, false) match {
      case Left(e) => fail(e)
      case Right(r) => assertEquals(Process(Seq("java", "-jar", r.outputPath.toString)).!!.trim, "207")
    }
    if (NativeCompiler.detect(List(List("clang"))).isDefined) {
      val r = NativeCompiler.compile(file, stdlib, d.resolve("native"), CompileBackend.Llvm, true, true, false).fold(fail(_), identity)
      assertEquals(Process(Seq(r.outputPath.toString)).!!.trim, "207")
    }
  }

  dir.test("types, traits, contracts, recursion and private names work under a shared name") { d =>
    val file = write(d, "Main",
      """  import Prelude.*
        |  import List.*
        |  import Algebra.*
        |  import Sorting.*
        |  import Effect.*
        |  import Aggregate.*
        |  case class Summary(total: BigInt, name: String)
        |  trait Monoid[A: Type] { def zero: A  def join(a: A, b: A): A }
        |  given sums: Monoid[BigInt] { def zero: BigInt = { 0z }  def join(a: BigInt, b: BigInt): BigInt = { a + b } }
        |  mutual {
        |    def isEven(n: BigUInt): Bool = { n match { case Zero => true  case Succ(m) => isOdd(m) } }
        |    def isOdd(n: BigUInt): Bool = { n match { case Zero => false  case Succ(m) => isEven(m) } }
        |  }
        |  def insert(x: BigInt, xs: List[BigInt]): List[BigInt] = {
        |    xs match { case Nil => [x]  case Cons(h, t) => if (x <= h) { x :: xs } else { h :: insert(x, t) } }
        |  }
        |  def clamp(x: BigInt): BigInt
        |    requires (0z <= x)
        |    ensures (0z <= result) = { x }
        |  property clamped(x: BigInt, h: 0z <= x): 0z <= clamp(x) = { clamp_ensures(x, h) }
        |  private def reverse(n: BigInt): BigInt = { 0z - n }
        |  def update(s: Summary): Summary = { s.copy(total = s.total + Monoid.join(1z, reverse(2z))) }
        |  property updated: update(Summary(1z, "a")).total === 0z = { refl }""".stripMargin)
    assertEquals(problems(file), Nil)
  }

  dir.test("a new declaration in the library does not change a program") { d =>
    val library = Files.createDirectory(d.resolve("stdlib"))
    for (f <- List("Prelude", "BigUInt", "List")) Files.copy(stdlib.head.resolve(s"$f.taut"), library.resolve(s"$f.taut"))
    val root = Files.createDirectory(d.resolve("app"))
    write(root, "Helper", "  import Prelude.*\n  def freshName(x: BigInt): BigInt = { x + 1z }")
    val file = write(root, "Main", "  import List.*\n  import Helper.*\n  import Prelude.*\n  def Extra: BigInt = { 1z }\n  property ok: freshName(Extra) === 2z = { refl }")
    val own = write(root, "Later", "  import Prelude.*\n  import Queue.*\n  import List.*\n  property ok: here === 1z = { refl }")
    write(root, "Queue", "  import Prelude.*\n  def here: BigInt = { 1z }")
    assertEquals(problems(file, List(library)) ++ problems(own, List(library)), Nil)
    val list = library.resolve("List.taut")
    val text = Files.readString(list)
    Files.writeString(library.resolve("Queue.taut"), "object Queue {\n  import Prelude.*\n  def fromLibrary: BigInt = { 5z }\n}\n")
    Files.writeString(list, text.take(text.lastIndexOf('}')).replaceFirst("import ", "import Queue.*\n  import ") +
      "  def freshName(s: String): String = { s }\n  def Extra: String = { \"\" }\n  def usesQueue: BigInt = { fromLibrary }\n}\n")
    assertEquals(problems(file, List(library)) ++ problems(own, List(library)), Nil)
  }

  dir.test("a module that declares a core type replaces that part of the library") { d =>
    val alone = """  enum Bool { case False  case True }
      |  enum BigUInt { case Zero  case Succ(pred: BigUInt) }
      |  def add(a: BigUInt, b: BigUInt): BigUInt = { a match { case BigUInt.Zero => b  case BigUInt.Succ(p) => BigUInt.Succ(add(p, b)) } }
      |  def pick(b: Bool): BigUInt = { if (b) { 2 } else { 1 + 2 } }""".stripMargin
    assertEquals(problems(write(d, "Alone", alone)), Nil)
    val both = problems(write(d, "Both", "  import Prelude.*\n" + alone))
    assert(both.exists(m => m.contains("K001") && m.contains("'Bool'")), both)
  }

  dir.test("messages, generated code and tools use the written names") { d =>
    write(d, "Util", util)
    write(d, "Bridge", "  import Tree.*\n  import Prelude.*\n  def use(t: Tree[BigInt]): BigInt = { 1z }")
    val wrong = problems(write(d, "Wrong", "  import Bridge.*\n  import Util.*\n  def f: BigInt = { use(Tree.Leaf) }"))
    assert(wrong.exists(m => m.contains("Tree (of this project)") && !m.contains("$")), wrong)

    def generated(file: Path): String =
      TsEmitter.emit(Erasure.extract(checked(file)).fold(fail(_), identity))
    val alone = generated(d.resolve("Util.taut"))
    assert(alone.contains("export function length(s: string)") && !alone.contains("own"), alone)
    val both = generated(write(d, "Main", program))
    assert(both.contains("export function length_own(s: string)") && both.contains("export function length<"), both)

    val server = new LspServer(stdlib)
    val file = write(d, "Edited", "  import List.*\n  import Util.*\n  def f: BigInt = { length(\"a\") }\n  def g(t: Tree): BigInt = { t.size }")
    val uri = Json.Str(file.toUri.toString)
    server.handleMessage(Json.obj("method" -> Json.Str("textDocument/didOpen"), "params" -> Json.obj("textDocument" ->
      Json.obj("uri" -> uri, "text" -> Json.Str(Files.readString(file))))))
    def ask(method: String, line: Int, col: Int): String = LocalNames.written(server.handleMessage(Json.obj("method" -> Json.Str(method), "id" -> Json.Num(1),
      "params" -> Json.obj("textDocument" -> Json.obj("uri" -> uri), "position" -> Json.obj("line" -> Json.Num(line), "character" -> Json.Num(col)))))._1.head.compact)
    val hover = ask("textDocument/hover", 3, 22)
    assert(hover.contains("length") && hover.contains("String") && !hover.contains("List["), hover)
    val target = ask("textDocument/definition", 3, 22)
    assert(target.contains("Util.taut"), target)
    val offered = ask("textDocument/completion", 3, 24)
    assert(offered.contains("\"label\":\"length\"") && !offered.contains("$own"), offered)

    val mcp = new McpServer(new AgentTools(Some(stdlib.head)), "1")
    val request = Json.obj("jsonrpc" -> Json.Str("2.0"), "id" -> Json.Num(1), "method" -> Json.Str("tools/call"), "params" -> Json.obj(
      "name" -> Json.Str("prove"), "arguments" -> Json.obj("path" -> Json.Str(d.resolve("Util.taut").toString),
        "statement" -> Json.Str("length(\"abc\") === 103z"), "attempts" -> Json.arr(Json.Str("unfold(length)\nrefl"), Json.Str("refl")))))
    val answer = mcp.handleLine(request.compact).get.compact
    assert(answer.contains("PROVED by attempt"), answer)
  }

  test("later sources of a session see the names of earlier ones") {
    val session = new tautic.ai.ProofSession(stdlib)
    def load(source: String): Json = session.handleRequest(Json.obj("method" -> Json.Str("loadSource"),
      "params" -> Json.obj("source" -> Json.Str(source))))
    for (source <- List("import Prelude.*\nimport List.*", "def length(s: String): BigInt = { 7z }",
        "property same: length(\"a\") === 7z = { refl }", "import List.*\nproperty library: List.length([1]) === 1 = { refl }"))
      assertEquals(load(source).field("ok"), Some(Json.Bool(true)), source)
    val value = session.handleRequest(Json.obj("method" -> Json.Str("eval"), "params" -> Json.obj("expr" -> Json.Str("length(\"b\")"))))
    assert(value.compact.contains("7z"), value.compact)
  }

  dir.test("the model checker finds a machine and its predicate under a shared name") { d =>
    val file = write(d, "Main",
      """  import Prelude.*
        |  import List.*
        |  machine Queue {
        |    state { size: BigInt = 0z }
        |    invariant { 0z <= size }
        |    action push { state.copy(size = size + 1z) }
        |  }
        |  def member(q: Queue): Bool = { q.size == 2z }""".stripMargin)
    val mode = GraphCheckMode.named("reach", Some("member")).fold(fail(_), identity)
    val report = GraphChecker.checkMachine(checked(file), Some("Queue"), mode, maxDepth = 3)
    assert(report.exists(_.passed), report.toString)
  }
}
