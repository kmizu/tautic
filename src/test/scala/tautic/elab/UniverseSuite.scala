package tautic.elab

import java.nio.file.{Files, Path}
import munit.FunSuite
import scala.jdk.CollectionConverters.*
import tautic.util.Diagnostic

class UniverseSuite extends FunSuite {
  override val munitTimeout = scala.concurrent.duration.Duration(5, "min")

  private val library = Path.of("stdlib")
  private val env = ElabEnv(searchPaths = List(library))

  private def check(source: String) = Elaborator.checkSource("test.taut", "import Prelude.*\nimport List.*\n" + source, env)
  private def accepts(source: String): ElabEnv = check(source).fold(d => fail(d.formatHuman()), identity)
  private def rejects(source: String): Diagnostic = check(source).left.toOption.getOrElse(fail(s"accepted: $source"))

  test("the example has no axioms, and the copies stay out of the names it declares") {
    val checked = Elaborator.checkFile(Path.of("examples", "Universes.taut"), env).fold(d => fail(d.formatHuman()), identity)
    assertEquals(checked.kernelEnv.allAxiomsUsed, Set.empty[String])
    assert(checked.kernelEnv.contains("List^1"))
    assertEquals(checked.declared.declOrder.filter(Universes.isCopy), Nil)
  }

  test("the library also holds one universe higher") {
    // These use one name both with a type that is raised and with one that is not.
    val mixed = Set("serialChildren", "serialSchedule", "dynamicPool",
      // Actions on sockets beside actions with the state of the server.
      "httpStart", "httpStartTls", "closeClient", "sendSome", "feedClient", "stepClient", "acceptClient", "serveClient",
      "serveSockets", "closeSockets", "httpRound", "httpRoundTurns", "takeTurn", "answersNow", "httpInParts", "httpStop", "httpServe", "httpServeTurns", "dbTransaction", "dbThen", "dbMap", "dbSteps", "dbGrowing", "dbLoop", "dbFold", "sqliteCall",
      "fetchStep", "runFetches", "httpSendEach", "withStatement", "sqliteEnd", "sqliteTransaction")
    // An axiom holds only where it is declared, so what uses one stays there too.
    val classical = Set("Classical.taut", "Quotient.taut", "Rational.taut")
    val files = Files.list(library).iterator.asScala
      .filter(f => f.toString.endsWith(".taut") && !classical(f.getFileName.toString)).toList.sorted
    val problems = files.flatMap { file =>
      val checked = Elaborator.checkFile(file, env).fold(d => fail(d.formatHuman()), identity)
      checked.declared.declOrder.filterNot(n => checked.kernelEnv.axioms.contains(n) || mixed(n)).flatMap { name =>
        Universes.copy(checked, name, 1).left.toOption.map(reason => s"${file.getFileName} $name: $reason")
      }
    }
    assertEquals(problems, Nil)
  }

  test("each use gets the lowest level that fits") {
    val checked = accepts("""def id[A](x: A): A = { x }
      |def small: Bool = { id(true) }
      |def types: List[Type] = { id([id(Bool), BigInt]) }
      |def larger: List[Type1] = { id([Type, List[Type]]) }""".stripMargin)
    assertEquals(checked.kernelEnv.defs.keySet.filter(_.startsWith("id")), Set("id", "id^1", "id^2"))
  }

  test("tactics prove equations between types") {
    accepts("""property swap(a: Type, b: Type, h: a === b): b === a = by { symmetry; exact(h) }
      |property chain(a: Type, b: Type, c: Type, h: a === b, k: b === c): a === c = by { trans(b); exact(h); exact(k) }
      |property chained(a: Type, b: Type, c: Type, h: a === b, k: b === c): a === c = { trans(h, k) }
      |property inside(a: Type, b: Type, h: a === b): List[a] === List[b] = { cong(t => List[t], h) }
      |property end(xs: List[Type]): xs ++ [] === xs = by {
      |  induction(xs) {
      |    case Nil => refl
      |    case Cons(head, tail, ih) => { simp; rewrite(ih); refl }
      |  }
      |}""".stripMargin)
  }

  test("a type without a written universe lives in the lowest one that holds its fields") {
    val checked = accepts("case class Box(content: Type)\nenum Shelf { case Mk(boxes: List[Box]) }")
    assertEquals(checked.kernelEnv.inductives("Shelf").sort.toString, "Type1")
    assertEquals(rejects("enum Box: Type { case Mk(content: Type) }").code, "K005")
  }

  test("a universe never contains itself") {
    rejects("def all: Type = { Type }")
    rejects("def types: Type = { List[Type] }")
    rejects("def loop: List[Type] = { [List[Type]] }")
    rejects("case class Box(content: Type)\ndef boxed: Box = { Box(Box) }")
  }

  test("an axiom holds only for the universe where it was declared") {
    val error = rejects("axiom choice[A: Type](x: A): A\ndef one: Type = { choice(Bool) }")
    assert(error.hint.exists(_.contains("'choice' is an axiom")), error.formatHuman())
    rejects("axiom choice[A: Type](x: A): A\ndef twice[A](x: A): A = { choice(x) }\ndef one: Type = { twice(Bool) }")
  }

  test("a mismatch between universes says what the copy is") {
    val error = rejects("def f(xs: List[BigInt]): List[Type] = { xs }")
    assertEquals(error.code, "E042")
    assert(error.hint.exists(_.contains("'List^1' is 'List' for types in a larger universe")), error.formatHuman())
  }

  test("tactics that need an equality in a larger universe make it") {
    accepts("""def isAny(xs: List[Type]): Bool = { xs match { case Nil => true  case Cons(h, t) => true } }
      |property split(f: Bool => List[Type], b: Bool): isAny(f(b)) === true = by { auto_cases }
      |property named(f: Bool => List[Type], b: Bool): isAny(f(b)) === true = by { cases(f(b), h) { case Nil => refl  case Cons(x, y) => refl } }
      |property head(a: Type, b: Type, h: [a] === [b]): a === b = by { injection(h, e)  exact(e) }
      |property apply1(f: Type => Bool, a: Type, b: Type, h: a === b): f(a) === f(b) = by { congr  exact(h) }""".stripMargin)
  }

  test("an opaque function is copied together with its ensures") {
    val checked = accepts("@opaque\ndef same[A](x: A): A ensures (r => r === x) = { x }")
    val copied = Universes.copy(checked, "same_ensures", 1).fold(fail(_), identity)
    assert(copied.kernelEnv.contains("same_ensures^1"))
    assert(!copied.kernelEnv.defs("same^1").transparent)
  }
}
