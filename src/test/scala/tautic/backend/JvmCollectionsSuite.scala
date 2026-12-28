package tautic.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import java.util.jar.JarFile
import scala.concurrent.duration.*
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.runtime.{Runner, RuntimeHost}

class JvmCollectionsSuite extends FunSuite {
  override val munitTimeout: Duration = 5.minutes

  private val paths = List(Path.of("."), Path.of("stdlib"))
  private val resources = Path.of("src/test/resources")

  /** What the evaluator prints, which works on lists. */
  private def reference(file: Path): String = {
    val out = new StringBuilder
    var result: Either[String, String] = Left("no result")
    val host = RuntimeHost(Nil, () => "", s => out.append(s), s => out.append(s).append('\n'), _ => None, (_, _) => false)
    val worker = new Thread(null, () => {
      val env = Elaborator.checkFile(file, ElabEnv(searchPaths = paths)).fold(d => throw new AssertionError(d.formatHuman()), identity)
      result = Runner.runEnv(env.kernelEnv, host)
    }, "large-stack", 1L << 29)
    worker.start()
    worker.join()
    val value = result.fold(e => fail(e), identity)
    if (out.isEmpty) value + "\n" else out.result()
  }

  /** The output of the JAR, and whether the JAR contains a class of the runtime. */
  private def run(file: Path, dir: Path, helper: String = "OrderedMap"): (String, Boolean) = {
    val path = NativeCompiler.compile(file, paths, dir.resolve("app"), CompileBackend.Jvm).fold(e => fail(e), _.outputPath)
    val p = new ProcessBuilder("java", "-jar", path.toString).redirectErrorStream(true).start()
    val out = new String(p.getInputStream.readAllBytes(), UTF_8)
    assertEquals(p.waitFor(), 0, out.take(2000))
    val jar = new JarFile(path.toFile)
    try (out.replace("\r\n", "\n"), jar.getEntry(s"tautic/runtime/$helper.class") != null) finally jar.close()
  }

  private def withDir(body: Path => Unit): Unit = {
    val dir = Files.createTempDirectory("tautic-jar")
    try body(dir)
    finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p)) finally files.close()
    }
  }

  test("arrays and dictionaries in a JAR match their definitions, also in old versions") {
    withDir { dir =>
      for (name <- List("LlvmCollections", "FlagWalk", "AlterWalk", "FoldWalk", "JarCollections")) {
        val file = resources.resolve(s"$name.taut")
        assertEquals(run(file, dir), (reference(file), true), name)
      }
    }
  }

  test("bytes in a JAR match their definitions, also in old versions") {
    withDir { dir =>
      for (name <- List("ByteWalk", "JarBytes")) {
        val file = resources.resolve(s"$name.taut")
        assertEquals(run(file, dir, "PackedBytes"), (reference(file), true), name)
      }
      // A program that builds bytes with the constructor can store any numbers in them.
      val file = Files.writeString(dir.resolve("Inside.taut"),
        """import Prelude.*
          |import List.*
          |import Bytes.*
          |import AppIO.*
          |def main: AppIO[Unit] = { printLine(bigIntToString(bytesGet(bytesConcat(Bytes([300z]), textBytes("a")), 0))) }
          |""".stripMargin)
      assertEquals(run(file, dir, "PackedBytes"), ("300\n", false))
    }
  }

  test("a program that uses the constructor of a dictionary keeps the list") {
    withDir { dir =>
      val file = dir.resolve("Twice.taut")
      Files.writeString(file,
        """import Prelude.*
          |import List.*
          |import Dict.*
          |import AppIO.*
          |def twice: Dict[BigInt] = { Dict[BigInt]([Pair.Mk("a", 1z), Pair.Mk("a", 2z)]) }
          |def main: AppIO[Unit] = { printLine(bigIntToString(dictSize(dictPut(twice, "a", 3z)))) }
          |""".stripMargin)
      assertEquals(run(file, dir), ("2\n", false))
    }
  }

  test("a dictionary of the program with the name of the library's keeps its definitions") {
    withDir { dir =>
      Files.writeString(dir.resolve("Dict.taut"),
        """object Dict {
          |  import Prelude.*
          |  import List.*
          |  case class Dict[V](entries: List[Pair[String, V]])
          |  def dictEmpty[V]: Dict[V] = { Dict[V]([]) }
          |  def dictSize[V](d: Dict[V]): BigInt = { 7z }
          |}
          |""".stripMargin)
      val file = dir.resolve("Own.taut")
      Files.writeString(file,
        """import Prelude.*
          |import Dict.*
          |import AppIO.*
          |def main: AppIO[Unit] = { printLine(bigIntToString(dictSize(dictEmpty[BigInt]))) }
          |""".stripMargin)
      assertEquals(run(file, dir), ("7\n", false))
    }
  }
}
