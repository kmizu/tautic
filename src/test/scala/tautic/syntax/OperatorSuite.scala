package tautic.syntax

import java.nio.file.{Files, Path}
import munit.FunSuite
import tautic.ai.ProofSession
import tautic.elab.{ElabEnv, Elaborator}
import tautic.lsp.LspServer
import tautic.util.{Diagnostic, Json}

class OperatorSuite extends FunSuite {
  private val paths = List(Path.of("."), Path.of("stdlib"))
  private def good[A](res: Either[Diagnostic, A]): A = res.fold(d => fail(d.formatHuman()), identity)
  private def checked(src: String) = good(Elaborator.checkSource("Check.taut", src, ElabEnv(searchPaths = paths)))
  private def reject(src: String, code: String): Unit =
    assertEquals(Parser.parseFile("Op.taut", src).left.toOption.map(_.code), Some(code), src)
  private def workspace(body: Path => Unit): Unit = {
    val dir = Files.createTempDirectory("tautic-ops-")
    try body(dir)
    finally {
      val stream = Files.walk(dir)
      try stream.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p))
      finally stream.close()
    }
  }

  test("checked operators are functions, including generic calls, proofs and negation") {
    checked("""import Prelude.*
      |prefix(78) def twice(n: BigInt): BigInt = { n + n }
      |infix(55, none) def divides(a: BigInt, b: BigInt): Prop = { b % a === 0 }
      |infix(32, right) def pick[A](a: A, b: A): A = { a }
      |prefix(70) def same[A](x: A): A = { x }
      |property direct: 3z divides twice 6z = by { refl }
      |property applied: divides(3z, twice(6z)) = by { refl }
      |property implicit: (same 1z pick 2z) === 1z = by { refl }
      |property explicit: same[BigInt](3z) === 3z = by { refl }
      |def neg(x: BigInt, y: BigInt, h: not x === y): not(x === y) = { h }
      |def logic[A: Prop, B: Prop](p: not A and B): and(not(A), B) = { p }
      |def nested[A: Prop, B: Prop, C: Prop](p: A and B and C): (A and B) and C = { p }
      |property proof: not False = by { intro(h) exact(h) }
      |property cmp: (1z < 2z) and (2z < 3z) = by { split refl refl }
      |""".stripMargin)
    assert(Elaborator.checkSource("Wrong.taut", "import Prelude.* property lie: not True = by { refl }",
      ElabEnv(searchPaths = paths)).isLeft)
  }

  test("priority boundaries, associativity, built-in ties and explicit grouping") {
    val defs = """import Prelude.*
      |infix(70, left) def minus(a: BigInt, b: BigInt): BigInt = { a - b }
      |infix(70, right) def back(a: BigInt, b: BigInt): BigInt = { a - b }
      |infix(55, none) def once(a: BigInt, b: BigInt): BigInt = { a + b }
      |prefix(99) def inc(x: BigInt): BigInt = { x + 1 }
      |prefix(1) def low(x: BigInt): BigInt = { x + x }
      |""".stripMargin
    checked(defs + """property leftAssoc: 8z minus 3z minus 1z === 4z = by { refl }
      |property rightAssoc: 8z back 3z back 1z === 6z = by { refl }
      |property tight: inc strToBigInt("4") * 2z === 10z = by { refl }
      |property weak: (low 2z + 1z) === 6z = by { refl }
      |property grouped: (1z once 2z) once 3z === 6z = by { refl }
      |property mixed: (8z back 3z) minus 1z === 4z = by { refl }
      |""".stripMargin)
    for (expr <- List("1 once 2 once 3", "1 minus 2 back 3", "1 back 2 + 3", "1 < 2 == 3",
        "1 === 2 !== 3", "1 once 2 |> inc"))
      reject(defs + "def bad = { " + expr + " }", "P087")
    for (attr <- List("prefix(0)", "prefix(100)", "infix(12, up)", "infix(21)", "prefix(-1)"))
      reject(attr + " def bad(x: BigInt): BigInt = { x }", "P083")
    for (src <- List("prefix(10) def f[A](x: A,y: A) = { x }", "infix(1, left) def f[A](x: A) = { x }",
        "prefix(1) def f = { 1 }")) reject(src, "P084")
  }

  test("header ignores balanced bodies, records names, and supports use before declaration") {
    val src = """object Demo {
      |  def example = { 1z plus 2z }
      |  infix(70, left) def plus(a: BigInt, b: BigInt): BigInt = { a + b }
      |  def text = { "prefix(0) def nope { " }
      |  // infix(20, none) def fake
      |  mutual { prefix(77) def ident[A](x: A): A = { x } }
      |}""".stripMargin
    val h = good(SurfaceHeader.extract("Demo.taut", src))
    assertEquals(h.operators.map(_.name), List("plus", "ident"))
    assertEquals(h.declarations, List("example","plus","text","ident"))
    good(Parser.parseFile("Demo.taut", src))
    checked("""import Prelude.*
      |property result: 2z plus 3z === 8z = by { refl }
      |infix(70, left) def plus(x: BigInt, y: BigInt): BigInt = { x + twice y }
      |prefix(75) def twice(x: BigInt): BigInt = { x + x }""".stripMargin)
    val broken = src.replace("a + b", "a +")
    assertEquals(good(SurfaceHeader.extract("Demo.taut", broken)).operators.map(_.name), List("plus","ident"))
    assert(Parser.parseFile("Demo.taut", broken).isLeft)
  }

  test("imports need headers only, cache recovers, implementation edits recheck but reuse the caller's tree") {
    workspace { dir =>
      val dep = dir.resolve("Arithmetic.taut")
      val file = dir.resolve("Client.taut")
      val cache = dir.resolve("interfaces")
      val src = "import Prelude.* import Arithmetic.* property checkValue: 1z plus 2z * 3z === 7z = by { refl }"
      Files.writeString(file, src)
      def change(body: String, prec: Int = 70) = Files.writeString(dep,
        s"object Arithmetic { infix($prec, left) def plus(a: BigInt,b: BigInt): BigInt = { $body } }")
      def surface = good(SurfaceModules.resolve(file.toString, src, paths, cache = cache))
      def tree = good(surface.parse())
      def verify = Elaborator.checkFile(file, ElabEnv(searchPaths = paths))
      change("a + b")
      val original = tree
      good(verify)
      val index = cache.resolve("Arithmetic.tauti")
      Files.writeString(index, "broken")
      assert(tree eq original)
      assert(Json.parse(Files.readString(index)).isRight)
      change("a - b")
      assert(tree eq original)
      assert(verify.isLeft)
      change("a +")
      assert(tree eq original)
      assert(verify.isLeft)
      change("a + b", 85)
      assert(!(tree eq original))
      assert(verify.isLeft)
    }
  }

  test("selective imports, diamond, conflict and cycle diagnostics") {
    workspace { dir =>
      def put(n: String, body: String) = Files.writeString(dir.resolve(n + ".taut"), s"object $n { $body }")
      val base = "prefix(77) def twice(n: BigInt): BigInt = { n + n }"
      put("A", base)
      put("B", "import A.*")
      put("C", "import A.*")
      def load(s: String) = SurfaceModules.resolve("Client.taut",s,List(dir),cache = dir.resolve("idx"))
      assertEquals(good(load("import B.* import C.*")).visible.keySet, Set("twice"))
      assert(good(load("import B.{other}")).visible.isEmpty)
      put("D", base)
      assertEquals(load("import D.* import A.twice").left.toOption.map(_.code), Some("P085"))
      put("A", "import C.*")
      assertEquals(load("import B.*").left.toOption.map(_.code), Some("P086"))
    }
  }

  test("symbolic operators use one alphabetic definition for calls, proofs and operator syntax") {
    checked("""import Prelude.*
      |property before: 1z<+>2z**3z === 7z = by { refl }
      |infix(70, left) def <+> alias plus(a: BigInt, b: BigInt): BigInt = { a + b }
      |infix(80, left) def ** alias times(a: BigInt, b: BigInt): BigInt = { a * b }
      |prefix(90) def ¬ alias neg(x: BigInt): BigInt = { 0z - x }
      |prefix(90) def 🔹 alias same[A](x: A): A = { x }
      |infix(70, left) def *** alias sub(a: BigInt, b: BigInt): BigInt = { a - b }
      |property test: 2z<+>¬3z === plus(2z,neg(3z)) = by { refl }
      |property longest: 7z***2z**3z === 1z = by { refl }
      |property comment: 🔹2z<+>/* + */-1z === 1z = by { refl }
      |property call: <+>(1z,2z) === (1z plus 2z) = by { refl }
      |property compact: 1z+-2z === -1z = by { refl }
      |property str: "¬<+>" === "¬<+>" = by { refl }
      |""".stripMargin)
    for (name <- List("⊕", "⊕ alias _", "⊕ alias α", "+ alias add", "=> alias bind", "=== alias eq"))
      reject(s"infix(70, left) def $name(x: BigInt,y: BigInt) = { x }", "P088")
    reject("def wrong = { 1z ⊕ 2z }", "P089")
    reject("prefix(88) def ¬ alias neg(x: BigInt,y: BigInt) = { x }", "P084")
    reject("infix(50, none) def ⊕ alias add(x: BigInt,y: BigInt) = { x } def bad = { 1⊕2⊕3 }", "P087")
  }

  test("erased code uses alphabetic names on every target") {
    import tautic.extract.*
    val env = good(Elaborator.checkFile(Path.of("examples/Symbols.taut"), ElabEnv(searchPaths = paths)))
    val m = Erasure.extract(env).fold(e => fail(e), identity)
    for (src <- List(Scala3Emitter.emit(m), JsEmitter.emit(m), TsEmitter.emit(m),
        HaskellEmitter.emit(m), OCamlEmitter.emit(m), tautic.backend.CNativeEmitter.emit(m))) {
      assert(List("times", "plus", "negate").forall(src.contains))
      assert(!List("⊗", "<+>", "−").exists(src.contains))
    }
  }

  test("aliases survive imports and caching, conflict by either spelling and invalidate changed syntax") {
    workspace { dir =>
      def put(m: String, sym: String, alias: String) = Files.writeString(dir.resolve(m + ".taut"),
        s"object $m { infix(70, left) def $sym alias $alias(a: BigInt,b: BigInt): BigInt = { a + b } }")
      put("Ops", "⊕", "add")
      val file = dir.resolve("Client.taut")
      def load(s: String) = SurfaceModules.resolve(file.toString, s, paths, cache = dir.resolve("idx"))
      for (selector <- List("*", "add", "⊕", "{⊕}", "{add}")) {
        val src = s"import Prelude.* import Ops.$selector property ok: 1z⊕2z === add(1z,2z) = by { refl }"
        assertEquals(good(load(src)).visible("add$own$").symbol, Some("⊕"))
        good(Elaborator.checkSource(file.toString, src, ElabEnv(searchPaths = paths)))
      }
      val client = "import Ops.* def result = { 1z⊕2z }"
      good(good(load(client)).parse())
      put("Others", "⊕", "sum")
      assertEquals(load("import Others.* import Ops.*").left.toOption.map(_.code), Some("P085"))
      put("Others", "⊗", "add")
      assertEquals(load("import Others.* import Ops.*").left.toOption.map(_.code), Some("P085"))
      put("Ops", "⊗", "add")
      assertEquals(good(load(client)).parse().left.toOption.map(_.code), Some("P089"))
    }
  }

  test("AI and LSP use the same surface including unsaved source and expression sessions") {
    val src = "import Prelude.* prefix(71) def ⊛ alias twice(n: BigInt): BigInt = { n + n }"
    val session = new ProofSession(paths)
    def ask(m: String, params: Json) = session.handleRequest(Json.obj("method" -> Json.Str(m), "params" -> params))
    val params = Json.obj("file" -> Json.Str("Buffer.taut"), "source" -> Json.Str(src))
    val api = ask("surface", params).field("result").get
    assert(session.environment.operators.isEmpty)
    assertEquals(ask("loadSource", params).field("ok"), Some(Json.Bool(true)))
    assert(ask("eval", Json.obj("expr" -> Json.Str("twice 4z"))).compact.contains("8"))
    assert(ask("eval", Json.obj("expr" -> Json.Str("⊛4z"))).compact.contains("8"))
    val lsp = new LspServer(paths)
    def message(method: String, buffer: String = src) = lsp.handleMessage(Json.obj("method" -> Json.Str(method),
      "id" -> Json.Num(1), "params" -> Json.obj("textDocument" -> Json.obj(
        "uri" -> Json.Str("file:///Buffer.taut"), "text" -> Json.Str(buffer)))))._1.head
    message("textDocument/didOpen", src.replace("n + n", "n +"))
    assertEquals(message("tautic/surface").field("result"), Some(api))
    assert(message("textDocument/completion").compact.contains("prefix 71"))
    assert(message("textDocument/completion").compact.contains("⊛"))
    val edited = src + " def useTwice = { ⊛4z }"
    message("textDocument/didOpen", edited)
    val hover = lsp.handleMessage(Json.obj("method" -> Json.Str("textDocument/hover"), "id" -> Json.Num(2),
      "params" -> Json.obj("textDocument" -> Json.obj("uri" -> Json.Str("file:///Buffer.taut")),
        "position" -> Json.obj("line" -> Json.Num(0), "character" -> Json.Num(edited.lastIndexOf("⊛"))))))
    assert(hover._1.head.compact.contains("⊛ alias twice"))
  }
}
