package tautic.runtime

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.backend.{LlvmCompiler, NativeCompiler}
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.{NbE, Value}

class FastDefinitionsSuite extends FunSuite {
  override val munitTimeout: Duration = 3.minutes

  private val paths = List(Path.of("."), Path.of("stdlib"))
  private val program = Path.of("src/test/resources/HashTalk.taut")

  private def output(env: ElabEnv, natives: NbE.Natives): String = {
    val out = new StringBuilder
    var result: Either[String, String] = Left("no result")
    val host = RuntimeHost(Nil, () => "", s => out.append(s), s => out.append(s).append('\n'), _ => None, (_, _) => false)
    val work = new Thread(null, () => result = Runner.runEnv(env.kernelEnv, host, natives = natives), "large-stack", 1L << 29)
    work.start()
    work.join()
    result.fold(e => fail(e), _ => out.result())
  }

  private def execute(command: String*): String = {
    val p = new ProcessBuilder(command*).redirectError(ProcessBuilder.Redirect.INHERIT).start()
    val out = new String(p.getInputStream.readAllBytes(), UTF_8)
    assertEquals(p.waitFor(), 0)
    out.replace("\r\n", "\n")
  }

  test("digests computed with Java are those of the definitions") {
    val env = Elaborator.checkFile(program, ElabEnv(searchPaths = paths)).fold(d => fail(d.formatHuman()), identity)
    val natives = FastDefinitions.evaluator(env)
    assertEquals(natives.keySet, Set("sha256", "hmacSha256", "pbkdf2Sha256", "pbkdf2More"))
    val slow = output(env, Map.empty)
    assertEquals(slow.linesIterator.size, 38)
    assertEquals(output(env, natives), slow)

    val dir = Files.createTempDirectory("tautic-hash")
    try {
      assume(LlvmCompiler.clang.isRight, "requires clang")
      val app = NativeCompiler.compile(program, paths, dir.resolve("app")).fold(e => fail(e), _.outputPath)
      assertEquals(execute(app.toString), slow)
    } finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p)) finally files.close()
    }
  }

  private def check(source: String, dir: Path = Path.of(".")): ElabEnv =
    Elaborator.checkSource(dir.resolve("Own.taut").toString, source, ElabEnv(searchPaths = paths)).fold(d => fail(d.formatHuman()), identity)

  private val own =
    """import Prelude.*
      |import List.*
      |@ground
      |export def sha256(own bytes: List[BigInt]): List[BigInt] = { 7z :: bytes }
      |""".stripMargin

  private def assertKept(env: ElabEnv, name: String = "sha256$own$"): Unit = {
    assert(env.kernelEnv.defs(name).groundOnly)
    assertEquals(FastDefinitions.evaluator(env).keySet, Set.empty[String])
    assertEquals(FastDefinitions.names(env), Set.empty[String])
  }

  test("a function of the program with the same name is kept") {
    assertKept(check(own))
    assertKept(check(s"object Hash {\n$own}\n"))
  }

  test("a file of the program with the name of a library file is kept") {
    val dir = Files.createTempDirectory("tautic-hash")
    val hash = dir.resolve("Hash.taut")
    val bits = dir.resolve("Bits.taut")
    try {
      Files.writeString(hash, s"object Hash {\n$own}\n")
      assertKept(check("import Hash.*", dir))
      Files.delete(hash)
      Files.copy(Path.of("stdlib/Bits.taut"), bits)
      // Here only Bits is the program's: this sha256 is that of the library.
      assertKept(check("import Bits.*\nimport Hash.*", dir), "sha256")
    } finally {
      Files.deleteIfExists(hash)
      Files.deleteIfExists(bits)
      Files.delete(dir)
    }
  }

  test("checking a proof uses the definition, also after a run") {
    val env = check("""import Prelude.*
                      |import AppIO.*
                      |@ground
                      |def answer(n: BigInt): BigInt = { n + 1 }
                      |def main: AppIO[Unit] = { printLine(bigIntToString(answer(41))) }""".stripMargin)
    // This table gives a wrong answer on purpose.
    val wrong: NbE.Natives = Map("answer" -> (_ => Some(Value.VZLit(0))))
    assertEquals(output(env, wrong), "0\n")
    assertEquals(output(env, Map.empty), "42\n")
    def claim(result: String) =
      Elaborator.checkSource("Claim.taut", s"property claim: Eq[BigInt](answer(41), $result) = { refl }", env)
    claim("42").left.foreach(d => fail(d.formatHuman()))
    assert(claim("0").isLeft)
  }
}
