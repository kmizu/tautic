package tautic.elab

import java.nio.file.{Files, Path}
import munit.FunSuite
import scala.jdk.CollectionConverters.*
import tautic.extract.Erasure
import tautic.kernel.KernelEnv
import tautic.tooling.{ProjectConfig, ProjectTooling}

class ClassicalSuite extends FunSuite {
  private val library = Path.of("stdlib")
  private val env = ElabEnv(searchPaths = List(library))

  private def kernel(source: String): KernelEnv =
    Elaborator.checkSource("test.taut", source, env).fold(d => fail(d.formatHuman()), _.kernelEnv)

  private val classical = kernel("import Quotient.*")

  test("a strict check accepts the classical axioms only when it is told to") {
    val axioms = List("choice", "funext", "propext")
    assertEquals(AxiomPolicy.rejected(classical, strict = true, classical = false), axioms)
    assertEquals(AxiomPolicy.rejected(classical, strict = true, classical = true), Nil)
    assertEquals(AxiomPolicy.rejected(classical, strict = false, classical = false), Nil)
  }

  test("an axiom with the name of a classical one but another statement is rejected") {
    val fake = kernel("import Prelude.*\naxiom choice[A: Type](P: A => Prop): { x: A | P(x) }")
    assertEquals(AxiomPolicy.rejected(fake, strict = true, classical = true), List("choice (of this project)"))
    val ownTypes = kernel("""enum Exists[Domain: Type, Predicate: Domain => Prop]: Prop { case Intro(anything: Domain => Domain) }
      |enum Subset[Domain: Type, Predicate: Domain => Prop]: Type { case Mk(value: Domain, proof: Predicate(value)) }
      |enum Eq[A: Type, left: A](right: A): Prop { case Refl: Eq[A, left](left) }
      |axiom choice[A: Type](P: A => Prop, some: Exists[A, P]): Subset[A, P]""".stripMargin)
    assertEquals(AxiomPolicy.rejected(ownTypes, strict = true, classical = true), List("choice"))
    assert(AxiomPolicy.rejected(kernel("import Prelude.*\nimport Classical.*\naxiom more: False"), strict = true, classical = true) == List("more"))
  }

  test("only the classical modules of the library use axioms") {
    val files = Files.list(library)
    val found = try files.iterator.asScala.filter(_.toString.endsWith(".taut")).filter { file =>
      Files.readAllLines(file).asScala.exists(line => line.trim.startsWith("export axiom ") || line.contains("import Classical") || line.contains("import Quotient"))
    }.map(_.getFileName.toString).toSet finally files.close()
    assertEquals(found, Set("Classical.taut", "Quotient.taut", "Rational.taut"))
  }

  test("a project allows the classical axioms in its manifest") {
    assert(ProjectTooling.parseToml("[project]\nclassical = true").classical)
    assert(!ProjectConfig().classical)
    val file = library.resolve("Classical.taut")
    assert(!ProjectTooling.checkOne(file, List(library), strict = true).ok)
    assert(ProjectTooling.checkOne(file, List(library), strict = true, classical = true).ok)
  }

  test("cases and injection take a term whose type arguments are inferred") {
    kernel("""import Prelude.*
      |def either(P: Prop): Bool => Prop = { b => (b === true) \/ P }
      |property use[A: Type](P: A => Prop, x: A, h: P(x)): P(x) = { h }
      |property split(P: Prop, h: either(P)(true)): (true === true) \/ P = by {
      |  cases(use(either(P), true, h)) {
      |    case Inl(same) => { left; exact(same) }
      |    case Inr(p) => { right; exact(p) }
      |  }
      |}""".stripMargin)
  }

  test("a function on a quotient agrees with the function on its values") {
    kernel("""import Prelude.*
      |import Quotient.*
      |import BigUInt.*
      |property agrees(s: Setoid[BigUInt], f: BigUInt => Bool, ok: forall (x: BigUInt) => forall (y: BigUInt) => s.same(x, y) => f(x) === f(y),
      |  a: BigUInt, b: BigUInt, h: s.same(a, b)): lift(s, f, ok, quotient(s, a)) === f(b) = by {
      |  trans(f(a))
      |  exact(liftOf(s, f, ok, a))
      |  exact(ok(a, b, h))
      |}""".stripMargin)
  }

  test("a program can use classical proofs, but not the values of the axioms") {
    def extract(main: String) = Erasure.extract(Elaborator.checkSource("test.taut",
      s"import Prelude.*\nimport Classical.*\nimport Quotient.*\nimport BigUInt.*\n$main", env).fold(d => fail(d.formatHuman()), identity))
    val proofOnly = extract("""property stable(P: Prop, h: ~~P): P = { byContradiction(P, h) }
      |def main: BigUInt = { 3 + 4 }""".stripMargin)
    assert(proofOnly.isRight)
    val computed = extract("def main: BigUInt = { choose((n: BigUInt) => n === 3, Exists.Intro(3, refl)) }")
    assertEquals(computed.left.toOption,
      Some("'main' cannot run, because 'choose' computes with an axiom: no value is known for the axiom 'choice'"))
  }
}
