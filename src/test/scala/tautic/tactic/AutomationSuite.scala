package tautic.tactic

import java.nio.file.{Files, Path}
import scala.jdk.CollectionConverters.*

/** The expectations of `bench/automation`: what `verify` proves, what it cannot prove yet and what it refutes. */
class AutomationSuite extends munit.FunSuite {
  private val folder = Path.of("bench/automation")

  private def check(file: Path, expected: String): Unit = {
    val results = AutomationBench.measure(file, None, 60000)
    assert(results.nonEmpty)
    assertEquals(results.filter(_.result != expected).map(r => s"${r.place}: ${r.result} ${r.error}"), Nil)
  }

  for (file <- Files.list(folder.resolve("tasks")).iterator.asScala.toList.sorted)
    test(s"verify proves ${file.getFileName}") { check(file, "ok") }

  for ((name, expected) <- List("Open" -> "T030", "Wrong" -> "E090"))
    test(s"verify answers $expected in $name") {
      val copy = Files.createTempDirectory("automation").resolve(s"$name.taut")
      check(Files.copy(folder.resolve(s"$name.taut.txt"), copy), expected)
    }
}
