package tautic.effects

import java.nio.file.{Files, Paths}
import scala.collection.mutable
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, HaskellEmitter, JsEmitter, OCamlEmitter, Scala3Emitter, TsEmitter}
import tautic.kernel.{NbE, Term, Value}
import tautic.runtime.{Runner, RuntimeHost}
import tautic.tooling.ProjectTooling

class EffectsSuite extends FunSuite {

  private val searchPaths = ProjectTooling.resolveSearchPaths(Paths.get("."), Some(Paths.get("stdlib").toAbsolutePath))
  private val baseEnv = ElabEnv(searchPaths = searchPaths)

  test("additive effect syntax `T + E!`, `T + (E1, E2)!`, `T + ()!` verifies 100% axiom-free") {
    val src =
      """import Prelude.*
        |import Effect.*
        |
        |def pureEff: BigInt + ()! = { pure[Pure, BigInt](42z) }
        |def onlyConsole: Unit + Console! = { printLine[Console]("hi") }
        |def twoEffs: Unit + (Console, FileSys)! = { do {
        |  printLine[EffAdd[Console, FileSys]]("writing")
        |  val _ <- writeFile[EffAdd[Console, FileSys]]("a.txt", "hello")
        |  pure[EffAdd[Console, FileSys], Unit](Unit.Mk)
        |} }
        |""".stripMargin

    val res = Elaborator.checkSource("AdditiveEffects.taut", src, baseEnv)
    assert(res.isRight, s"Expected valid effect code, got: $res")
    assertEquals(res.toOption.get.kernelEnv.allAxiomsUsed, Set.empty[String])
  }

  test("least-privilege capability safety: missing effects are rejected at compile time (E066)") {
    val cases = List(
      "FileSys-in-Console" ->
        """import Prelude.*
          |import Effect.*
          |def illegalWrite: Bool + Console! = { writeFile[Console]("secret.txt", "pwned") }
          |""".stripMargin,
      "Console-in-FileSys" ->
        """import Prelude.*
          |import Effect.*
          |def illegalPrint: Unit + FileSys! = { printLine[FileSys]("nope") }
          |""".stripMargin,
      "Fail-in-Console" ->
        """import Prelude.*
          |import Effect.*
          |def illegalRaise: Unit + Console! = { raise[Console, Unit]("boom") }
          |""".stripMargin,
      "Invalid-SubRow-Lift" ->
        """import Prelude.*
          |import Effect.*
          |def f: Option[String] + FileSys! = { readFile[FileSys]("a.txt") }
          |def badLift: Option[String] + Console! = { liftEff[FileSys, Console, Option[String]](f) }
          |""".stripMargin
    )

    for ((label, src) <- cases) {
      val res = Elaborator.checkSource(s"$label.taut", src, baseEnv)
      assert(res.isLeft, s"Expected $label to be rejected at compile time")
      assertEquals(res.left.toOption.get.code, "E066", s"Expected E066 for $label, got: ${res.left.toOption.get}")
    }
  }

  test("Runner executes VerifiedEffects.taut live and reports unhandled Fail cleanly") {
    val stdout = mutable.ListBuffer.empty[String]
    val host = RuntimeHost(
      args = List("Tautic"),
      readLine = () => "",
      print = s => stdout += s,
      printLine = s => stdout += s,
      readFile = _ => None,
      writeFile = (_, _) => false
    )
    val res = Runner.runFile(Paths.get("examples/VerifiedEffects.taut"), searchPaths, host, strict = true)
    assert(res.isRight, s"VerifiedEffects live run failed: $res")
    assertEquals(stdout.toList, List("=== Tautic Effects ===", "Hello, Tautic!"))

    // Unhandled Fail effect returns a clean Left error message
    val tmpDir = Files.createTempDirectory("tautic-eff-fail")
    val failFile = tmpDir.resolve("FailApp.taut")
    Files.writeString(
      failFile,
      """import Prelude.*
        |import Effect.*
        |def main: Unit + Fail! = { raise[Fail, Unit]("disk full") }
        |""".stripMargin
    )
    val failRes = Runner.runFile(failFile, searchPaths, host, strict = true)
    assert(failRes.isLeft, "Unhandled Fail must return Left")
    assert(failRes.left.toOption.get.contains("disk full"), s"Unexpected error: $failRes")
  }

  test("extracts VerifiedEffects to all 5 targets with complete 0-byte HasEff / SubRow erasure") {
    val env = Elaborator
      .checkFile(Paths.get("examples/VerifiedEffects.taut"), baseEnv)
      .fold(d => fail(d.formatHuman()), identity)

    val extracted = Erasure
      .extract(env, Erasure.ExtractionOptions(moduleName = "ExtractedEffects", requireAxiomFree = true, requireTotal = true))
      .fold(err => fail(err), identity)

    val scalaCode = Scala3Emitter.emit(extracted)
    val tsCode = TsEmitter.emit(extracted)
    val jsCode = JsEmitter.emit(extracted)
    val hsCode = HaskellEmitter.emit(extracted)
    val mlCode = OCamlEmitter.emit(extracted)

    for ((lang, code) <- scala.List("Scala 3" -> scalaCode, "TS" -> tsCode, "JS" -> jsCode, "Haskell" -> hsCode, "OCaml" -> mlCode)) {
      assert(!code.contains("HasEff"), s"$lang must erase HasEff Prop")
      assert(!code.contains("SubRow"), s"$lang must erase SubRow Prop")
      assert(!code.contains("saveAndLoadRoundTripVerified"), s"$lang must erase verified properties")
    }
    assert(scalaCode.contains("def saveAndLoadReport"))
    assert(tsCode.contains("export function saveAndLoadReport"))
    assert(jsCode.contains("export function saveAndLoadReport"))
  }

  test("simulating twice as many prints costs roughly twice the evaluation steps") {
    val src =
      """import Prelude.*
        |import List.*
        |import Effect.*
        |def output(n: BigUInt): Unit + Console! = {
        |  n match {
        |    case BigUInt.Zero => pure[Console, Unit](Unit.Mk)
        |    case BigUInt.Succ(rest) => do {
        |      printLine[Console]("line")
        |      output(rest)
        |    }
        |  }
        |}
        |def bench(n: BigUInt): List[String] = { runEffect[Console, Unit](output(n), emptyWorld).world.stdout }
        |""".stripMargin
    val k = Elaborator.checkSource("Output.taut", src, baseEnv).fold(d => fail(d.formatHuman()), _.kernelEnv)
    def steps(n: Int): Int = {
      val fuel = new NbE.Fuel(1000000)
      val count = (1 to n).foldLeft[Value](Value.VCtor("BigUInt", "Zero", Nil)) { (v, _) =>
        Value.VCtor("BigUInt", "Succ", List(v))
      }
      var result = NbE.applyValue(k, NbE.evaluate(k, Nil, Term.Const("bench"), fuel), count, fuel)
      for (_ <- 1 to n) result match {
        case Value.VCtor("List", "Cons", List(_, Value.VStrLit("line"), tail)) => result = tail
        case _ => fail("Missing output")
      }
      assertEquals(result, Value.VCtor("List", "Nil", List(Value.VStrType)))
      1000000 - fuel.remaining
    }
    val small = steps(16)
    val large = steps(32)
    assert(large <= 2.2 * small, s"16 prints cost $small steps, 32 cost $large")
  }
}
