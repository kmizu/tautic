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
      for (b <- StandaloneBackends.all) {
        val exe = NativeCompiler.compile(source, paths, dir.resolve("copy"), b).fold(e => fail(e), identity).outputPath
        val cmd = List(exe.toString)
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
