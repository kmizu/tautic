package tautic.backend

import java.nio.file.{Files, Paths}
import java.nio.charset.StandardCharsets.UTF_8
import java.util.concurrent.TimeUnit
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{Runner, RuntimeHost}

class ResourceOwnershipSuite extends FunSuite {
  override val munitTimeout = 120.seconds
  private val paths = List(Paths.get("."), Paths.get("stdlib"), Paths.get("examples"))
  private val env = ElabEnv(searchPaths = paths)
  private val source = Paths.get("examples/OwnedFiles.taut")
  private lazy val library = Elaborator.checkFile(Paths.get("stdlib/Resources.taut"), env)
    .fold(d => fail(d.formatHuman()), identity)

  test("multiple independent moves and simultaneous loans across module boundaries") {
    val api = Elaborator.checkFile(Paths.get("examples/MultiOwnership.taut"), env)
      .fold(d => fail(d.formatHuman()), identity)
    def client(call: String) = Elaborator.checkSource("Client.taut",
      """import MultiOwnership.*
        |def client(a: String, b: String, c: String): String = {
        |  withOwners(a, b, c, (x: String, y: String, z: String) => {
        |    val winner = """.stripMargin + call + """
        |    discard(z)
        |    release(winner)
        |  }) }""".stripMargin, api)
    client("choose(move(x), move(y), borrow(z), 3z)").fold(d => fail(d.formatHuman()), identity)
    for (call <- List(
      "choose(move(x), move(x), borrow(z), 3z)",
      "choose(move(x), move(y), borrow(x), 3z)",
      "choose(borrow(x), move(y), borrow(z), 3z)",
      "choose(move(x), move(y), z, 3z)",
      "choose(move(x), move(y), borrow(z), strLen(x))",
      "choose(move(x), move(y), borrow(z), 3z)\nval again = move(y)"))
      assertEquals(client(call).left.toOption.map(_.code), Some("E095"), call)
    val wrapper = """def relay(x: String, y: String, z: String): String =
      |  { MultiOwnership.select(x, y, z, 2z) }
      |""".stripMargin
    for (body <- List("relay(x, x, z)", "{ val a = x\nrelay(x, a, z) }",
        "{ val a = x\nval out = relay(x, y, z)\na }", "{ val f = relay\nf(x,y,z) }")) {
      val code = wrapper + "def bad(x: String, y: String, z: String): String = { " + body + " }"
      assertEquals(Elaborator.checkSource("Indirect.taut", code, api).left.toOption.map(_.code), Some("E095"), code)
    }
    val defs = List(
      "@owned(a,b) def bad(a: String,b: String): String = { release(a) }",
      "@owned(a) @borrowed(a) def bad(a: String): String = { release(a) }",
      "@owned(a) @borrowed(b) def bad(a: String,b: String): String = { discard(b)\nrelease(a) }",
      "@owned(a,b) def bad(a: String,b: String): String = { discard(b)\ndiscard(b)\nrelease(a) }",
      "@borrowed(a,b) def bad(a: String,b: String): BigInt = { val leak = b\nstrLen(a) }",
      "@owned(b) def bad(a: String): String = { release(a) }")
    defs.foreach(s => assertEquals(Elaborator.checkSource("Bad.taut", s, api).left.toOption.map(_.code), Some("E095"), s))
  }

  test("release returns products without duplicating or abandoning an owner") {
    val source = """import Prelude.*
      |@owned(a,b)
      |def swap(a: String, b: BigInt): Pair[BigInt,String] = { release(b,a) }
      |def client(x: String, y: BigInt): Pair[BigInt,String] =
      |  { withOwners(x, y, (a: String, b: BigInt) => {
      |    val pair = swap(move(a), move(b))
      |    release(pair)
      |  }) }
      |property swapped: client("x", 3z) === Pair.Mk(3z, "x") = by { refl }
      |""".stripMargin
    Elaborator.checkSource("Swap.taut", source, env).fold(d => fail(d.formatHuman()), identity)
    for (bad <- List("release(b,b)", "release(a)", "release(a,b,a)")) {
      val s = source.replace("release(b,a)", bad)
      assertEquals(Elaborator.checkSource("Swap.taut", s, env).left.toOption.map(_.code), Some("E095"))
    }
  }

  test("transitive aliases, closure captures, branches and uses after leaving a region") {
    def check(s: String) = Elaborator.checkSource("Alias.taut",
      """import Prelude.*
        |val base = "global"
        |val indirect = base
        |def id(s: String): String = { s }
        |def client(x: String, y: String, flag: Bool): String = {
        |  val a = x
        |  val b = id(a)
        |""".stripMargin + s + "\n}", env)
    val enter = "withOwner(b, (v: String) => release(v))"
    for (s <- List(
      "withOwner(x, (v: String) => { val z = b\nrelease(v) })",
      "withOwner(b, (v: String) => { val z = x\nrelease(v) })",
      "val f = (u: String) => x\nwithOwner(a, (v: String) => { val z = f(y)\nrelease(v) })",
      "val held = if (flag) x else y\nwithOwner(held, (v: String) => { val z = a\nrelease(v) })",
      "withOwners(a, b, (p: String, q: String) => { discard(p)\nrelease(q) })",
      "withOwner(indirect, (v: String) => { val z = base\nrelease(v) })",
      "val ret = " + enter + "\na",
      "val ret = if (flag) " + enter + " else y\nx",
      "val f = (z: String) => " + enter + "\nf(y)"))
      assertEquals(check(s).left.toOption.map(_.code), Some("E095"), s)
    for (s <- List("val ret = " + enter + "\nret",
      "val ret = " + enter + "\ny",
      "if (flag) " + enter + " else " + enter,
      "val n = strLen(x)\nwithOwner(b, (v: String) => { val k = n\nrelease(v) })"))
      check(s).fold(d => fail(d.formatHuman()), identity)
  }

  test("group indices forbid collisions with any sibling and reject forged and noncanonical keys") {
    def check(s: String) = Elaborator.checkSource("Claims.taut", s, library)
    def group(a: String, b: String): String =
      s"""def test: Group([$a,$b]) =
         |  { Group.Add([$a], [$b], Job.Skip($a, [], Job.Done("a")),
         |    Group.Add([$b], [], Job.Skip($b, [], Job.Done("b")), Group.Empty, refl), refl) }""".stripMargin
    val read = """Claim.Read("source")"""
    val own = """Claim.Own("source")"""
    for ((a,b) <- List((read,read),(read,"Claim.Input"),(own,"""Claim.Own("other")""")))
      check(group(a,b)).fold(d => fail(d.formatHuman()), identity)
    for ((a,b) <- List((read,own),(own,read),(own,own),("Claim.Input","Claim.Input"),("Claim.Output","Claim.Output"),
      (own, """Claim.Own("sou" ++ "rce")""")))
      assert(check(group(a,b)).isLeft, group(a,b))
    for (bad <- List("", ".", "..", "./source", "../s", "SOURCE", "a.", "a:b", ".tautic-tmp", "nul.txt", "com1", "lpt8.data", "x" * 65))
      assert(check(group("Claim.Own(\"" + bad + "\")", read)).isLeft, bad)
    assert(check("""def hidden: Job([]) = { Job.Save("x", "data", [], (ok: Bool) => Job.Done("")) }""").isLeft)
    assert(check("""def lie: Job([Claim.Read("x")]) = { Job.Save("x", "data", [], (ok: Bool) => Job.Done("")) }""").isLeft)
    assert(check("""def lie: Job([Claim.Own("x")]) = { Job.Save("y", "data", [], (ok: Bool) => Job.Done("")) }""").isLeft)
    val triple = """def a: Claim = { Claim.Own("a") }
      |def b: Claim = { Claim.Read("b") }
      |def c: Claim = { Claim.Read("c") }
      |def tail: Group([b,c]) = { Group.Add([b], [c], Job.Skip(b, [], Job.Done("")),
      |  Group.Add([c], [], Job.Skip(c, [], Job.Done("")), Group.Empty, refl), refl) }
      |def all: Group([a,b,c]) = { Group.Add([a], [b,c], Job.Skip(a, [], Job.Done("")), tail, refl) }
      |""".stripMargin
    check(triple).fold(d => fail(d.formatHuman()), identity)
    assert(check(triple.replace("Read(\"c\")", "Read(\"a\")")).isLeft)
    val demo = Files.readString(source)
    val duplicate = demo.replace("\"b.txt\"", "\"a.txt\"").split("  property sharedInput").head + "}"
    val error = check(duplicate).left.toOption.getOrElse(fail("duplicate writer was accepted"))
    assertEquals(error.code, "E058")
    assert(error.message.contains("""AccessCheck.Conflict(Claim.Own("a.txt"), Claim.Own("a.txt"))"""))
  }

  test("two jobs share a read, publish distinct files and join on all runtimes") {
    val checked = Elaborator.checkFile(source, env).fold(d => fail(d.formatHuman()), identity)
    val dir = Files.createTempDirectory("owned-files")
    val text = "input-あ😀\n" * 20000
    try {
      val in = Files.writeString(dir.resolve("input.txt"), text)
      def verify(): Unit = for (name <- List("a.txt", "b.txt")) {
        val file = dir.resolve(name)
        assertEquals(Files.readString(file), text)
        Files.delete(file)
      }
      val host = RuntimeHost.live(Nil).copy(
        readFile = p => Some(Files.readString(dir.resolve(p))),
        replaceFile = (p,c) => { Files.writeString(dir.resolve(p), c); true },
        printLine = _ => ())
      Runner.runEnv(checked.kernelEnv, host).fold(e => fail(e), identity)
      verify()
      for (b <- List(CompileBackend.Jvm, CompileBackend.Native)
          if b == CompileBackend.Jvm || NativeCompiler.detectCCompiler().isDefined) {
        val exe = NativeCompiler.compile(source, paths, dir.resolve("copy"), b).fold(e => fail(e), identity).outputPath
        val cmd = if (b == CompileBackend.Jvm) List("java", "-jar", exe.toString) else List(exe.toString)
        val proc = new ProcessBuilder(cmd*).directory(dir.toFile).start()
        try {
          assert(proc.waitFor(20, TimeUnit.SECONDS))
          assertEquals(proc.exitValue(), 0, new String(proc.getErrorStream.readAllBytes(), UTF_8))
          assertEquals(new String(proc.getInputStream.readAllBytes(), UTF_8).trim, "copied")
          verify()
        } finally if (proc.isAlive) proc.destroyForcibly().waitFor()
      }
      Files.delete(in)
    } finally {
      val files = Files.list(dir)
      try files.forEach(p => Files.deleteIfExists(p)) finally files.close()
      Files.deleteIfExists(dir)
    }
  }
}
