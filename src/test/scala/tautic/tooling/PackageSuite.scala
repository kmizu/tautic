package tautic.tooling

import java.nio.file.{Files, Path}
import scala.sys.process.*
import munit.FunSuite
import tautic.backend.{CompileBackend, NativeCompiler}
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.Erasure
import tautic.lsp.LspServer
import tautic.own.OwnershipReport
import tautic.runtime.{Runner, RuntimeHost}
import tautic.syntax.Packages
import tautic.util.Json

class PackageSuite extends FunSuite {
  private val stdlib = List(Path.of("stdlib").toAbsolutePath)

  private val shapes = Map(
    "Util" -> """object Util {
      |  import Prelude.*
      |  import List.*
      |  enum Color { case Red; case Blue }
      |  case class Box[A](size: BigInt, item: A)
      |  def size[A](b: Box[A]): BigInt = { b.size }
      |  def grow[A](b: Box[A], more: BigInt): Box[A] = { b.copy(size = b.size + more) }
      |  def combine(a: BigInt, b: BigInt): BigInt = { a + b + 100z }
      |  private def secret: BigInt = { 7z }
      |  def reveal: BigInt = { secret }
      |  infix(60, left) def <+> alias join(a: BigInt, b: BigInt): BigInt = { a * 10z + b }
      |  def positive(n: BigInt): BigInt
      |    requires (0z <= n)
      |    ensures (r => 0z <= r) = { n }
      |  property sizeGrow(b: Box[BigInt]): size(grow(b, 1z)) === b.size + 1z = by { reflexivity }
      |}""".stripMargin,
    "Shape" -> """object Shape {
      |  import Prelude.*
      |  import Util.*
      |  enum Shape { case Circle(r: BigInt); case Rect(a: BigInt, b: BigInt) }
      |  def area(s: Shape): BigInt = { s match { case Circle(r) => r * r * 3z  case Rect(a, b) => combine(a, b) } }
      |  def left(s: Shape): BigInt = { area(s) }
      |  def paint(c: Color): String = { c match { case Red => "red"  case Blue => "blue" } }
      |}""".stripMargin)

  private val dir = FunFixture[Path](_ => Files.createTempDirectory("tautic-packages").toRealPath(), delete)
  private def delete(d: Path): Unit = {
    val all = Files.walk(d)
    try all.sorted(java.util.Comparator.reverseOrder()).forEach { p => p.toFile.setWritable(true); Files.delete(p) } finally all.close()
  }

  private def project(root: Path, manifest: String, files: Map[String, String]): Path = {
    Files.createDirectories(root.resolve("src"))
    Files.writeString(root.resolve("tautic.toml"), s"[project]\nname = \"${root.getFileName}\"\n$manifest\n")
    files.foreach((n, s) => Files.writeString(root.resolve("src").resolve(s"$n.taut"), s))
    root
  }
  private def main(root: Path): Path = root.resolve("src").resolve("Main.taut")
  private def errors(file: Path): List[String] =
    Elaborator.checkFileAll(file, ElabEnv(searchPaths = stdlib)).fold(_.map(d => d.message + d.hint.fold("")(" / " + _)), _ => Nil)
  private def ok(file: Path): ElabEnv =
    Elaborator.checkFile(file, ElabEnv(searchPaths = stdlib)).fold(d => fail(d.formatHuman()), identity)
  private def fails(file: Path, parts: String*): Unit = {
    val found = errors(file)
    assert(parts.forall(p => found.exists(_.contains(p))), found)
  }

  private def app(d: Path): Path = {
    project(d.resolve("shapes"), "", shapes)
    project(d.resolve("app"), "[dependencies]\nshapes = { path = \"../shapes\" }", Map(
      "Helper" -> """object Helper {
        |  import shapes.Util.*
        |  def help: BigInt = { size(Box(5z, 1z)) + (1z <+> 2z) }
        |  property kept(n: BigInt, h: 0z <= n): 0z <= positive(n) = { positive_ensures(n, h) }
        |}""".stripMargin,
      "Main" -> """object Main {
        |  import Prelude.*
        |  import BigUInt.*
        |  import String.*
        |  import shapes.Shape.*
        |  import shapes.Util as U
        |  import Helper.*
        |
        |  enum Color { case Red; case Green }
        |  def combine(a: BigInt, b: BigInt): BigInt = { a + b }
        |  def mine(c: Color): String = { c match { case Red => "r"  case Green => "g" } }
        |  property swap(a: Prop, b: Prop, x: a, y: b): b and a = by { split  exact(y)  exact(x) }
        |  property same: area(Circle(2z)) === 12z = by { reflexivity }
        |  def main: String = {
        |    val b = U.Box(3z, "x")
        |    val c = U.grow(b, 4z)
        |    s"${area(Shape.Rect(1z, 2z))} ${combine(1z, 2z)} ${U.combine(1z, 2z)} ${c.size} ${U.size(c)} ${U.reveal} ${mine(Red)} ${paint(U.Color.Blue)} ${U.join(1z, 2z)} ${Circle(1z).area} ${help}"
        |  }
        |}""".stripMargin))
  }
  private val printed = "103 3 103 7 7 7 r blue 12 3 17"

  dir.test("a package keeps its names apart from those of the project") { d =>
    val file = main(app(d))
    ok(file)
    val out = new StringBuilder
    val host = RuntimeHost.live(Nil).copy(print = s => out ++= s, printLine = s => out ++= s + "\n")
    Runner.runFile(file, stdlib, host, true, true).fold(fail(_), identity)
    assertEquals(out.result().trim, printed)
    assert(OwnershipReport.of(file, stdlib).isRight)
  }

  dir.test("compiled programs agree about names from packages") { d =>
    val file = main(app(d))
    NativeCompiler.compile(file, stdlib, d.resolve("out"), CompileBackend.Jvm, true, true, false) match {
      case Left(e) => fail(e)
      case Right(r) => assertEquals(Process(Seq("java", "-jar", r.outputPath.toString)).!!.trim, printed)
    }
    if (NativeCompiler.detect(List(List("clang"))).isDefined) {
      val r = NativeCompiler.compile(file, stdlib, d.resolve("native"), CompileBackend.Llvm, true, true, false).fold(fail(_), identity)
      assertEquals(Process(Seq(r.outputPath.toString)).!!.trim, printed)
    }
  }

  dir.test("only imported names are visible, and an unclear name needs its module") { d =>
    val root = app(d)
    project(d.resolve("other"), "", Map("Util" -> "object Util {\n  def reveal: BigInt = { 1z }\n  def only: BigInt = { 2z }\n}"))
    def edit(body: String): Path = main(project(root, "[dependencies]\nshapes = { path = \"../shapes\" }\nother = { path = \"../other\" }", Map("Main" -> body)))
    fails(edit("import shapes.Shape.*\ndef a: BigInt = { reveal }"), "Undefined identifier 'reveal'")
    fails(edit("import shapes.Util.{size}\ndef a: BigInt = { reveal }"), "Undefined identifier 'reveal'")
    fails(edit("import shapes.Util.*\ndef a: BigInt = { secret }"), "Undefined identifier 'secret'")
    fails(edit("import shapes.Util as U\ndef a: BigInt = { reveal }"), "Write 'U.reveal'")
    fails(edit("import shapes.Util.*\nimport other.Util.*\ndef a: BigInt = { reveal }"), "Ambiguous identifier 'reveal' / shapes.Util and other.Util declare it")
    fails(edit("import missing.Util.*"), "Unknown package 'missing'")
    fails(edit("import shapes.Nothing.*"), "Package 'shapes' has no module 'Nothing'")
    ok(edit("import shapes.Util.*\nimport other.Util as O\ndef a: BigInt = { reveal + O.reveal + O.only }"))
    ok(edit("import shapes.Util.*\nimport other.Util.*\ndef reveal: BigInt = { 3z }\nproperty own: reveal === 3z = by { reflexivity }"))
    // The project may have a module with the same name.
    project(root, "[dependencies]\nshapes = { path = \"../shapes\" }", Map("Util" -> "def reveal: BigInt = { 9z }"))
    ok(edit("import Util.*\nimport shapes.Shape.*\nproperty own: reveal === 9z = by { reflexivity }"))
  }

  dir.test("a package cannot use modules of the project or undeclared packages") { d =>
    project(d.resolve("p"), "", Map("Api" -> "import Local.*\ndef api: BigInt = { local }"))
    val root = project(d.resolve("app"), "[dependencies]\np = { path = \"../p\" }",
      Map("Local" -> "def local: BigInt = { 1z }", "Main" -> "import p.Api.*\ndef a: BigInt = { api }"))
    fails(main(root), "Cannot find module 'Local'")
    project(d.resolve("p"), "", Map("Api" -> "import q.Api.*"))
    fails(main(root), "Add it to [dependencies] in the tautic.toml of 'p'")
  }

  test("[dependencies] is read strictly") {
    def read(line: String) = PackageStore.dependencies(s"[project]\nname = \"x\"\n[dependencies]\n$line\n[extract]\nout = \"y\"")
    val hash = "0123456789" * 4
    assertEquals(read("a = { git = \"https://example.com/a#b\", tag = 'v1.2.3' } # note"),
      Right(List("a" -> Source.Tag("https://example.com/a#b", "v1.2.3"))))
    assertEquals(read(s"a = { rev = \"$hash\", git = \"git@example.com:a/b\" }"), Right(List("a" -> Source.Commit("git@example.com:a/b", hash))))
    for ((line, part) <- List(
        "A = { path = \"a\" }" -> "must start with a lowercase letter", "a = \"1.0\"" -> "Expected {",
        "a = { git = \"https://x/a\" }" -> "Expected git with tag", "a = { git = \"https://x/a\", tag = \"main\" }" -> "is not a version",
        "a = { git = \"https://x/a\", rev = \"abc\" }" -> "full commit hash", "a = { git = \"ext::sh -c id\", tag = \"v1.0.0\" }" -> "Unsupported address",
        "a = { git = \"--upload-pack=id\", tag = \"v1.0.0\" }" -> "Unsupported address",
        "a = { path = \"a\" }\na = { path = \"b\" }" -> "Duplicate dependency", "a = { path = a }" -> "Cannot read"))
      assert(read(line).left.exists(e => e.contains(part) && e.contains("tautic.toml:")), read(line))
  }

  // ---------------------------------------------------------------- Git

  private def git(at: Path, args: String*): String =
    Process(Seq("git", "-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false", "-c", "tag.gpgsign=false") ++ args, at.toFile).!!
  private def release(root: Path, tag: String): Unit = {
    if (!Files.exists(root.resolve(".git"))) git(root, "init", "--quiet")
    git(root, "add", "-A")
    git(root, "commit", "--quiet", "-m", tag)
    git(root, "tag", tag)
  }
  private def url(p: Path) = "file://" + (if (p.toString.startsWith("/")) "" else "/") + p.toString.replace('\\', '/')
  private def answer(n: Int) = Map("Api" -> s"def answer: BigInt = { ${n}z }")
  private def value(root: Path, n: Int): Unit =
    ok(main(project(root, Files.readString(root.resolve("tautic.toml")).linesIterator.drop(2).mkString("\n"),
      Map("Main" -> s"import Prelude.*\nimport base.Api.*\nproperty p: answer === ${n}z = by { reflexivity }"))))
  /** Downloads go to a directory of the test. */
  private def stored[A](d: Path)(body: => A): A = PackageStore.at.withValue(Some(d.resolve("store")))(body)
  private def good[A](e: Either[String, A]): A = e.fold(fail(_), identity)
  private def why(e: Either[String, Any], part: String): Unit = assert(e.left.exists(_.contains(part)), e)

  dir.test("fetch chooses versions, locks them and detects changes") { d =>
    assume(NativeCompiler.detect(List(List("git"))).isDefined, "requires git")
    stored(d) {
      val base = project(d.resolve("base"), "", answer(1))
      release(base, "v1.0.0")
      project(base, "", answer(2)); release(base, "v1.1.0")
      project(base, "", answer(3)); release(base, "v2.0.0")
      val wrap = project(d.resolve("wrap"), s"[dependencies]\nbase = { git = \"${url(base)}\", tag = \"v1.1.0\" }", Map("Wrap" -> "def wrapped: BigInt = { 0z }"))
      release(wrap, "v0.3.0")
      val root = project(d.resolve("app"), "", Map("Main" -> ""))
      assertEquals(good(PackageStore.add(root, url(base), None, Some("v1.0.0"), None)).map(_.label), List("base v1.0.0"))
      value(root, 1)
      // The dependency asks for a higher version.
      assertEquals(good(PackageStore.add(root, url(wrap), None, None, None)).map(_.label), List("base v1.1.0", "wrap v0.3.0"))
      value(root, 2)
      val lock = Files.readString(root.resolve("tautic.lock"))
      good(PackageStore.fetch(root))
      assertEquals(Files.readString(root.resolve("tautic.lock")), lock)

      val manifest = Files.readString(root.resolve("tautic.toml"))
      why(PackageStore.add(root, url(base), None, Some("v2.0.0"), None), "this project needs")
      assertEquals(Files.readString(root.resolve("tautic.toml")), manifest)

      // A changed download is an error, and fetch restores it.
      val copy = Files.list(d.resolve("store")).toArray.map(_.asInstanceOf[Path]).filter(p =>
        p.getFileName.toString.startsWith("base")).find(p => Files.readString(p.resolve("src/Api.taut")).contains("2z")).get
      Files.writeString(copy.resolve("src/Api.taut"), "def answer: BigInt = { 7z }")
      PackageStore.forget()
      fails(main(root), "were changed")
      good(PackageStore.fetch(root))
      value(root, 2)

      // The tag now names another commit.
      delete(copy)
      PackageStore.forget()
      fails(main(root), "Run tautic fetch")
      git(base, "tag", "--force", "v1.1.0", "v2.0.0")
      why(PackageStore.fetch(root), "moved from commit")

      // The project can replace a package by a directory.
      assertEquals(good(PackageStore.add(root, "../base", None, None, None)).map(_.name), List("wrap"))
      value(root, 3)
      why(PackageStore.add(root, url(d.resolve("none")), None, Some("v1.0.0"), None), "git fetch failed")
    }
  }

  dir.test("a download has the bytes of the repository on every system") { d =>
    assume(NativeCompiler.detect(List(List("git"))).isDefined, "requires git")
    stored(d) {
      val p = project(d.resolve("p"), "", answer(1))
      Files.writeString(p.resolve(".gitattributes"), "* text=auto\n")
      release(p, "v1.0.0")
      val root = project(d.resolve("app"), "", Map("Main" -> ""))
      // Git for Windows converts line endings unless it is told not to.
      val hash = good(PackageStore.add(root, url(p), None, None, None)).head.sha256
      assertEquals(hash, PackageStore.digest(p))
    }
  }

  dir.test("a downloaded package cannot name directories of this computer") { d =>
    assume(NativeCompiler.detect(List(List("git"))).isDefined, "requires git")
    stored(d) {
      project(d.resolve("secret"), "", answer(1))
      val p = project(d.resolve("p"), "[dependencies]\nsecret = { path = \"../../secret\" }", answer(2))
      release(p, "v1.0.0")
      why(PackageStore.add(project(d.resolve("app"), "", Map("Main" -> "")), url(p), None, None, None), "by path")
    }
  }

  dir.test("the editor completes and finds names of packages") { d =>
    val root = app(d)
    val text = "object Main {\n  import shapes.Util as U\n  import shapes.Shape.*\n  def f(s: Shape): BigInt = { area(s) + U.re }\n  def g(s: Shape): BigInt = { s. }\n}"
    val server = new LspServer(stdlib)
    val uri = Json.Str(main(root).toUri.toString)
    server.handleMessage(Json.obj("method" -> Json.Str("textDocument/didOpen"), "params" -> Json.obj("textDocument" -> Json.obj("uri" -> uri, "text" -> Json.Str(text)))))
    def ask(method: String, line: Int, after: String): Json = server.handleMessage(Json.obj("method" -> Json.Str(method), "id" -> Json.Num(1),
      "params" -> Json.obj("textDocument" -> Json.obj("uri" -> uri), "position" -> Json.obj("line" -> Json.Num(line),
        "character" -> Json.Num(text.linesIterator.toList(line).indexOf(after) + after.length)))))._1.head.field("result").get
    def labels(line: Int, after: String) = ask("textDocument/completion", line, after).field("items").flatMap(_.asArr).get.flatMap(_.field("label").flatMap(_.asString))
    assert(labels(3, "U.").contains("reveal"), labels(3, "U."))
    val methods = labels(4, "{ s.")
    assert(methods.contains("area") && !methods.exists(_.contains("$")), methods)
    val qualified = text.replace("U.re }", "U.combine(1z, 2z) }").replace("s. }", "s.area }")
    server.handleMessage(Json.obj("method" -> Json.Str("textDocument/didChange"), "params" -> Json.obj("textDocument" -> Json.obj("uri" -> uri),
      "contentChanges" -> Json.arr(Json.obj("text" -> Json.Str(qualified))))))
    val target = ask("textDocument/definition", 3, "{ ar").compact
    assert(target.contains("Shape.taut") && target.contains("\"line\":4"), target)
    def at(line: Int, col: Int, method: String) = server.handleMessage(Json.obj("method" -> Json.Str(method), "id" -> Json.Num(2),
      "params" -> Json.obj("textDocument" -> Json.obj("uri" -> uri), "position" -> Json.obj("line" -> Json.Num(line), "character" -> Json.Num(col)))))._1.head.compact
    val col = qualified.linesIterator.toList(3).indexOf("combine")
    assert(at(3, col, "textDocument/definition").contains("Util.taut"), at(3, col, "textDocument/definition"))
    val hover = at(3, col, "textDocument/hover")
    assert(hover.contains("def combine") && !hover.contains("$"), hover)
  }

  dir.test("a project or package can need a newer Tautic") { d =>
    val hello = Map("Main" -> "object Main {\n  import Prelude.*\n  def one: BigInt = { 1z }\n}")
    val current = project(d.resolve("current"), s"tautic = \"${tautic.Main.Version.takeWhile(_ != '-')}\"", hello)
    ok(main(current))
    val newer = project(d.resolve("newer"), "tautic = \"999.0.0\"", hello)
    val problem = Elaborator.checkFile(main(newer), ElabEnv(searchPaths = stdlib)).left.toOption.get
    assertEquals(problem.code, "E131")
    assert(problem.message.contains("'newer'") && problem.message.contains("needs Tautic 999.0.0 or later"), problem.message)
    assert(PackageStore.fetch(newer).left.exists(_.contains("needs Tautic 999.0.0")))

    val user = project(d.resolve("user"), "[dependencies]\nnewer = { path = \"../newer\" }",
      Map("Main" -> "object Main {\n  import Prelude.*\n  import newer.Main as N\n  def two: BigInt = { N.one }\n}"))
    assert(errors(main(user)).head.contains("needs Tautic 999.0.0"), errors(main(user)).toString)

    val unclear = project(d.resolve("unclear"), "tautic = \"newest\"", hello)
    assert(errors(main(unclear)).head.contains("must be a version"), errors(main(unclear)).toString)
  }

  test("versions of Tautic are compared as numbers") {
    def outdated(wanted: String, current: String) =
      PackageStore.outdated(ProjectConfig(tautic = Some(wanted)), Path.of("p"), current).isDefined
    assert(!outdated("0.9.0", "0.10.0"))
    assert(outdated("0.10.0", "0.9.9"))
    assert(!outdated("0.2.0", "0.2.0-SNAPSHOT"))
    assert(!outdated("0.2.0", "1.0.0"))
  }

  test("a file outside a project has no packages") {
    assertEquals(PackageStore.of(Path.of("stdlib", "BigUInt.taut").toAbsolutePath).sources, Packages.none.sources)
  }
}
