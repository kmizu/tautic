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

  test("verify only uses properties that the file can name") {
    val folder = Files.createTempDirectory("automation")
    def lemma(word: String) =
      s"""import Prelude.*
         |import BigUInt.*
         |import List.*
         |export def snoc[A](xs: List[A], x: A): List[A] = { xs match { case [] => [x] case y :: rest => y :: snoc(rest, x) } }
         |export def rev[A](xs: List[A]): List[A] = { xs match { case [] => [] case x :: rest => snoc(rev(rest), x) } }
         |${word}property revSnoc[A](xs: List[A], x: A): rev(snoc(xs, x)) === x :: rev(xs) = verify
         |property own[A](xs: List[A]): rev(rev(xs)) === xs = verify
         |""".stripMargin
    for ((word, expected) <- List("export " -> "ok", "" -> "T030")) {
      Files.writeString(folder.resolve("Reverse.taut"), lemma(word))
      val use = Files.writeString(folder.resolve("Use.taut"),
        """import Prelude.*
          |import List.*
          |import Reverse.*
          |property twice[A](xs: List[A]): rev(rev(xs)) === xs = verify
          |""".stripMargin)
      check(use, expected)
    }
  }
}
