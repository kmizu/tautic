package tautic.syntax

import java.nio.file.{Files, Path}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}

/** Keeps docs/REFERENCE.md and the compiler in agreement. */
class SpecificationSuite extends FunSuite {
  private def read(path: String): String = Files.readString(Path.of(path)).replace("\r\n", "\n")
  private val page = read("docs/REFERENCE.md")
  private val env = ElabEnv(searchPaths = List(tautic.platform.Path.of("stdlib")))

  private def check(source: String) = Elaborator.checkSource("Spec.taut", source, env)

  /** The rows of the table that follows the comment `table: name`, without its heading. */
  private def rows(name: String): List[List[String]] =
    page.split(s"<!-- table: $name -->\n", 2)(1).linesIterator.takeWhile(_.startsWith("|")).drop(2)
      .map(_.stripPrefix("| ").stripSuffix(" |").split(" \\| ").toList).toList
  private def code(cell: String): List[String] = "`([^`]+)`".r.findAllMatchIn(cell).map(_.group(1).replace("\\|", "|")).toList

  test("the reserved words are those of the lexer") {
    val written = rows("reserved").flatMap(r => code(r(1)))
    assertEquals(written.sorted, Lexer.Keywords.keys.toList.sorted)
  }

  test("a contextual word remains a name") {
    val words = rows("contextual").flatMap(r => code(r(1)))
    assert(words.size > 15)
    for (word <- words) {
      val source = s"import Prelude.*\ndef f($word: BigInt): BigInt = { val x = $word\n  x + $word }\ndef $word(n: BigInt): BigInt = { n }\n"
      assert(check(source).isRight, s"$word: ${check(source)}")
    }
  }

  test("the operators have the levels and the grouping of the parser") {
    val written = for (List(level, operators, grouping) <- rows("operators"); op <- code(operators)) yield (op, level.toInt, grouping)
    assertEquals(written.toSet, Parser.builtins.values.map(b => (b.name, b.power, b.assoc)).toSet)
  }

  test("the annotations are those that the parser accepts") {
    assertEquals(rows("annotations").flatMap(r => code(r.head)).map(_.stripPrefix("@").takeWhile(_ != '(')).toSet, Parser.annotationNames)
  }

  test("the directives exist, and no others") {
    val written = rows("directives").map(r => code(r.head).head.stripPrefix("#").takeWhile(_ != ' ')).toSet
    val known = "(?m)^    case \"([a-z_]+)\"".r.findAllMatchIn(
      read("src/main/scala/tautic/elab/Elaborator.scala").split("private def elaborateDirective", 2)(1)
        .split("Unknown directive", 2)(0)).map(_.group(1)).toSet
    assertEquals(written, known)
  }

  test("the tactics are those of the parser") {
    val written = rows("tactics").flatMap(r => code(r(1))).toSet
    val parser = read("src/main/scala/tautic/syntax/Parser.scala").split("private def parseAtomicTacticStmt", 2)(1)
      .split("Unknown tactic", 2)(0)
    val known = "(?m)^          case (\"[^=]*\") =>".r.findAllMatchIn(parser)
      .flatMap(m => "\"([A-Za-z_]+)\"".r.findAllMatchIn(m.group(1)).map(_.group(1))).toSet
    assertEquals(written, known)
  }

  // Other pages also show parts of programs.
  for (file <- List("LANGUAGE", "REFERENCE", "OWNERSHIP").map(n => s"docs/$n.md")) test(s"the complete examples of $file are accepted") {
    for (block <- "(?ms)^(```|~~~)tautic\n(.*?)^\\1".r.findAllMatchIn(read(file)).map(_.group(2)))
      check(block).left.foreach(d => fail(s"${d.formatHuman(Some(block))}\n$block"))
  }

  test("an annotation without an effect is an error") {
    def codes(source: String) = check("import Prelude.*\n" + source).left.toOption.map(_.code)
    assertEquals(codes("@smip\nproperty p: 1z === 1z = by { refl }\n"), Some("P095"))
    assertEquals(codes("@simp\naxiom p: 1z === 1z\n"), Some("P095"))
    assertEquals(codes("@simp\nenum Color { case Red }\n"), Some("P095"))
    assertEquals(codes("mutual {\n  @opaqe\n  def f(n: BigInt): BigInt = { n }\n}\n"), Some("P095"))
    assertEquals(codes("@noextract\nenum Color { case Red }\n"), None)
  }

  test("a list of names gives each name once") {
    def codes(source: String) = check("import Prelude.*\n" + source).left.toOption.map(_.code)
    assertEquals(codes("def f(n: BigInt, n: BigInt): BigInt = { n }\n"), Some("P096"))
    assertEquals(codes("def f(n: BigInt)(n: BigInt): BigInt = { n }\n"), Some("P096"))
    assertEquals(codes("case class Point(x: BigInt, x: BigInt)\n"), Some("P096"))
    assertEquals(codes("def f(p: Pair[BigInt, BigInt]): BigInt = { p match { case Pair.Mk(a, a) => a } }\n"), Some("P096"))
    assertEquals(codes("def f(p: Pair[BigInt, BigInt], _: BigInt)(_: BigInt): BigInt = { p match { case Pair.Mk(_, _) => 1 } }\n"), None)
    assertEquals(codes("def f(g: (String, String) => BigInt): BigInt = { g(\"\", \"\") }\n"), None)
  }

  test("a selector brings in only the listed names of the module") {
    assert(check("import BigUInt.{BigUInt, add}\ndef f(n: BigUInt): BigUInt = { BigUInt.mul(add(n, 1), n) }\n").isRight)
    val hidden = check("import BigUInt.{BigUInt, add}\ndef f(n: BigUInt): BigUInt = { mul(n, n) }\n").left.toOption.get
    assertEquals(hidden.hint, Some("Write 'BigUInt.mul', or add it to the import"))
    assert(check("import BigUInt.{BigUInt, add}\ndef f(mul: BigUInt): BigUInt = { mul }\n").isRight)
    // List imports BigUInt, but does not export it again.
    val beyond = check("import List.*\ndef f(n: BigUInt): BigUInt = { n }\n").left.toOption.get
    assertEquals(beyond.hint, Some("Add 'import BigUInt.*'"))
    assert(check("import Option.*\nimport Prelude.{Option}\ndef f(o: Option[BigInt]): BigInt = { o match { case Some(n) => n case None => 0 } }\n").isRight)
    val unknown = check("import BigUInt.{nothing}\n").left.toOption.get
    assertEquals(unknown.message, "Module 'BigUInt' has no public name 'nothing'")
  }

  test("a directive about an unknown name is an error") {
    def codes(source: String) = check("import Prelude.*\n" + source).left.toOption.map(_.code)
    assertEquals(codes("#axioms nothing\n"), Some("E061"))
    assertEquals(codes("#print nothing\n"), Some("E061"))
    assertEquals(codes("#axioms Pair\n"), Some("E031"))
    val axiom = check("import Prelude.*\naxiom magic: 1z === 1z\n#axioms magic\n").toOption.get
    assertEquals(axiom.directives.last.output, "'magic' is an axiom")
  }
}
