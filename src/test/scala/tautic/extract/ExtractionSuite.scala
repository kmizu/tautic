package tautic.extract

import java.nio.file.Paths
import munit.FunSuite
import tautic.backend.{LlvmCompiler, StandaloneBackends}
import tautic.elab.{ElabEnv, Elaborator}

class ExtractionSuite extends FunSuite {

  private val searchPaths = List(Paths.get("."), Paths.get("stdlib"))
  private val programPaths = List(Paths.get("examples").toAbsolutePath, Paths.get("stdlib").toAbsolutePath)

  test("erases every Prop of Sorting.taut") {
    val env = Elaborator
      .checkFile(Paths.get("stdlib", "Sorting.taut"), ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)

    val extracted = Erasure
      .extract(env, Erasure.ExtractionOptions(moduleName = "VerifiedSorting", requireAxiomFree = true))
      .fold(err => fail(err), identity)

    assert(extracted.manifest.isAxiomFree)
    assert(extracted.manifest.erasedPropositions.contains("Eq"))
    assert(extracted.manifest.erasedPropositions.contains("Le"))
    assert(extracted.manifest.erasedPropositions.contains("False"))
    assert(extracted.manifest.verifiedProperties.contains("lengthInsertionSort"))
    assert(extracted.manifest.extractedFunctions.contains("insertionSort"))
    assert(extracted.manifest.extractedFunctions.contains("sortWithLengthProof"))

    val names = Erased.names(extracted)
    assert(!names.contains("Eq"), "Eq must be erased")
    assert(!names.contains("Le"), "Le must be erased")
    assert(!names.contains("lengthInsertionSort"), "Properties must be erased")
    assert(names.contains("insertionSort"))
    assert(names.contains("BigUInt"))
    assert(names.contains("List"))


  }

  test("Vec, Tree and the verified sorting compile and run") {
    assume(LlvmCompiler.clang.isRight, "requires clang")
    val program =
      """import Prelude.*
        |import BigUInt.*
        |import List.*
        |import String.*
        |import Vec.*
        |import Tree.*
        |import Sorting.*
        |def shown(own items: List[BigUInt]): String = { strJoin(",", items.map { n => bigIntToString(bigUIntToBigInt(n)) }) }
        |def main: String = {
        |  val sorted = insertionSort([4, 1, 3, 0, 2])
        |  val verified = sortVerified([5, 2, 4, 1, 3]) match { case Subset.Mk(v, _) => v }
        |  val vec: Vec[BigUInt](2) = Vec.Cons(1, 42, Vec.Cons(0, 99, Vec.Nil))
        |  val tree: Tree[BigUInt] = Tree.Node(Tree.Node(Tree.Leaf, 1, Tree.Leaf), 2, Tree.Node(Tree.Leaf, 3, Tree.Leaf))
        |  s"sum=${add(7, 5)};prod=${mul(4, 6)};sorted=${shown(sorted)};verified=${shown(verified)};vHead=${vecHead(1, vec)};tree=${shown(flatten(mirror(tree)))}"
        |}""".stripMargin
    assertEquals(StandaloneBackends.output(program, programPaths), "sum=12;prod=24;sorted=0,1,2,3,4;verified=1,2,3,4,5;vHead=42;tree=3,2,1")
  }

  test("end-to-end: extracts mutual recursion, well-founded divBigUInt/gcd/quickSort (Acc erased), and partial collatzSteps and runs") {
    val env = Elaborator
      .checkFile(Paths.get("examples", "AdvancedRecursion.taut"), ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)

    // requireTotal=true rejects files with partial defs
    val totalRejected = Erasure.extract(env, Erasure.ExtractionOptions("StrictTotal", requireAxiomFree = true, requireTotal = true))
    assert(totalRejected.isLeft, "requireTotal must reject partial functions")

    // requireAxiomFree=true extracts cleanly while transparently reporting partialFunctions in manifest
    val extracted = Erasure
      .extract(env, Erasure.ExtractionOptions("ExtractedAdvanced", requireAxiomFree = true))
      .fold(err => fail(err), identity)

    assert(extracted.manifest.isAxiomFree)
    assertEquals(extracted.manifest.partialFunctions, List("collatzSteps"))
    assert(!extracted.manifest.isTotal)
    assert(extracted.manifest.erasedPropositions.contains("Acc"))

    val code = Erased.text(extracted)
    val names = Erased.names(extracted)
    assert(!names.contains("Acc"), "Acc must be completely erased")
    assert(!names.contains("natWf"), "natWf must be completely erased")
    assert(!code.contains("_wfCurMeasure"), "Dead Acc index let-bindings must be eliminated")
    assert(names.contains("quickSort"))
    assert(names.contains("gcd"))
    assert(names.contains("isEven"))
    assert(names.contains("collatzSteps"))

    assume(LlvmCompiler.clang.isRight, "requires clang")
    val program =
      """import Prelude.*
        |import BigUInt.*
        |import List.*
        |import String.*
        |import AdvancedRecursion.*
        |def shown(own items: List[BigUInt]): String = { strJoin(",", items.map { n => bigIntToString(bigUIntToBigInt(n)) }) }
        |partial def main: String = {
        |  s"ev=${isEven(10)};od=${isOdd(11)};d=${divBigUInt(17, 5)};m=${modBigUInt(17, 5)};g=${gcd(48, 18)};qs=${shown(quickSort([5, 1, 4, 2, 3]))};lg=${log2Floor(16)};col=${collatzSteps(6)}"
        |}""".stripMargin
    assertEquals(StandaloneBackends.output(program, programPaths), "ev=true;od=true;d=3;m=2;g=6;qs=1,2,3,4,5;lg=4;col=8")
  }

  test("extracts VerifiedIO and runs it with an interpreter") {
    val env = Elaborator
      .checkFile(Paths.get("examples/VerifiedIO.taut"), ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)

    val extracted = Erasure
      .extract(
        env,
        Erasure.ExtractionOptions(moduleName = "ExtractedVerifiedIO", requireAxiomFree = true, requireTotal = true)
      )
      .fold(err => fail(err), identity)

    assert(extracted.manifest.isAxiomFree)
    assert(extracted.manifest.isTotal)
    assert(extracted.manifest.erasedPropositions.contains("Le"))
    assert(extracted.manifest.verifiedProperties.contains("depositWithCapPreservesInvariant"))
    assert(extracted.manifest.verifiedProperties.contains("readSortAndPrintOutputIsVerified"))
    assert(extracted.manifest.verifiedProperties.contains("withdrawSafeSuccessSpec"))

    val code = Erased.text(extracted)
    val names = Erased.names(extracted)

    // Complete erasure of all IO proof specifications (HoareIO, IOEquiv, Sorted, properties)
    assert(!code.contains("HoareIO"), "must erase HoareIO")
    assert(!code.contains("IOEquiv"), "must erase IOEquiv")
    assert(!names.contains("Sorted"), "must erase Sorted")
    assert(!code.contains("depositWithCapPreservesInvariant"), "must erase Hoare invariant property")
    assert(!code.contains("readSortAndPrintOutputIsVerified"), "must erase IO sorting property")
    assert(!code.contains("withdrawSafeSuccessSpec"), "must erase withdraw spec property")

    assert(names.contains("IO"))
    assert(names.contains("Eff"))

    assume(LlvmCompiler.clang.isRight, "requires clang")
    val program =
      """import Prelude.*
        |import BigUInt.*
        |import List.*
        |import String.*
        |import IO.*
        |import VerifiedIO.*
        |def number(n: BigUInt): String = { bigIntToString(bigUIntToBigInt(n)) }
        |def shown(own items: List[BigUInt]): String = { strJoin(",", items.map(number)) }
        |def yes(b: Bool): String = { if (b) "true" else "false" }
        |// Runs the effects against an input, a store and a list of printed numbers.
        |def drive[A](own prog: IO[A], own input: List[BigUInt], store: BigUInt, own printed: List[BigUInt], show: A => String): String = {
        |  prog match {
        |    case IO.Pure(v) => s"${show(v)}/${shown(reverse(printed))}/${store}"
        |    case IO.PrintBigUInt(v, next) => drive(next, input, store, v :: printed, show)
        |    case IO.ReadBigUInt(k) => input match {
        |      case [] => drive(k(0), [], store, printed, show)
        |      case n :: rest => drive(k(n), rest, store, printed, show)
        |    }
        |    case IO.GetState(k) => drive(k(store), input, store, printed, show)
        |    case IO.PutState(s, next) => drive(next, input, s, printed, show)
        |  }
        |}
        |def main: String = {
        |  strJoin(";", [
        |    drive(readAndPrintSum, [10, 32, 99], 5, [], number),
        |    drive(withdrawSafe(18), [], 50, [], yes),
        |    drive(withdrawSafe(40), [], 32, [], yes),
        |    drive(depositWithCap(50), [10], 32, [], yes),
        |    drive(depositWithCap(50), [20], 42, [], yes),
        |    drive(readSortAndPrint(5), [4, 1, 5, 2, 3], 0, [], xs => shown(xs.clone))])
        |}""".stripMargin
    assertEquals(StandaloneBackends.output(program, programPaths), "42/42/5;true/1/32;false/0/32;true/42/42;false/42/42;1,2,3,4,5/1,2,3,4,5/0")
  }

  test("extracts VerifiedContracts (requires/ensures/assert/refinement/Int/Map) with 0-byte contract erasure and runs") {
    val env = Elaborator
      .checkFile(Paths.get("examples/VerifiedContracts.taut"), ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)

    val extracted = Erasure
      .extract(
        env,
        Erasure.ExtractionOptions(moduleName = "ExtractedContracts", requireAxiomFree = true, requireTotal = true)
      )
      .fold(err => fail(err), identity)

    assert(extracted.manifest.isAxiomFree)
    assert(extracted.manifest.isTotal)
    assert(extracted.manifest.verifiedProperties.contains("clamp_ensures"))
    assert(extracted.manifest.verifiedProperties.contains("applyDoubleBonus_ensures"))
    assert(extracted.manifest.verifiedProperties.contains("setAccount_ensures"))

    val code = Erased.text(extracted)

    // Complete 0-byte erasure of all requires params, asserts, and ensures properties
    assert(!code.contains("_req_"), "must erase requires preconditions")
    assert(!code.contains("_assert_"), "must erase inline assertions")
    assert(!code.contains("clamp_ensures"), "must erase ensures properties")
    assert(!code.contains("applyDoubleBonus_ensures"), "must erase ensures properties")
    assert(!code.contains("setAccount_ensures"), "must erase ensures properties")

    val nat = ExtractedType.TInd("BigUInt", Nil)
    assertEquals(extracted.defDecls.find(_.name == "addBonus").map(d => (d.valueParams, d.returnType)),
      Some((List("score" -> nat, "bonus" -> nat), nat)))

    assume(LlvmCompiler.clang.isRight, "requires clang")
    val program =
      """import Prelude.*
        |import BigUInt.*
        |import Int.*
        |import Map.*
        |import String.*
        |import VerifiedContracts.*
        |def optional(own n: Option[BigUInt]): String = { n match { case Option.None => "None" case Option.Some(v) => s"Some(${v})" } }
        |def main: String = {
        |  val bounded = boundedValue(25, 10) match { case Subset.Mk(v, _) => v }
        |  val delta = netDelta(10, 15) match { case Int.Pos(n) => s"${n}" case Int.NegSucc(n) => s"-${BigUInt.Succ(n)}" }
        |  val open = setAccount(mapEmpty[BigUInt], 7, 500)
        |  val before = optional(mapGet(open, 7))
        |  val after = optional(mapGet(closeAccount(open, 7), 7))
        |  s"c=${clamp(25, 10)};b=${applyDoubleBonus(100, 5)};bv=${bounded};nd=${delta};g1=${before};g2=${after}"
        |}""".stripMargin
    assertEquals(StandaloneBackends.output(program, programPaths), "c=10;b=106;bv=10;nd=-5;g1=Some(500);g2=None")
  }

  test("extracts VerifiedMachineInt, erases all range proofs, and runs") {
    val env = Elaborator
      .checkFile(Paths.get("examples/VerifiedMachineInt.taut"), ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)

    val extracted = Erasure
      .extract(
        env,
        Erasure.ExtractionOptions(moduleName = "ExtractedMachineInt", requireAxiomFree = true, requireTotal = true)
      )
      .fold(err => fail(err), identity)

    assert(extracted.manifest.isAxiomFree)
    assert(extracted.manifest.isTotal)

    val code = Erased.text(extracted)

    // Complete 0-byte erasure of range invariants, contract proofs, and Farkas certificates
    assert(!code.contains("InInt32"), "must erase InInt32 Prop")
    assert(!code.contains("InInt64"), "must erase InInt64 Prop")
    assert(!code.contains("InUInt32"), "must erase InUInt32 Prop")
    assert(!code.contains("_req_"), "must erase requires precondition proofs")
    assert(!code.contains("ZFarkas"), "must erase ZFarkas certificates")
    assert(!code.contains("signedLinearInequality"), "must erase verified properties")

    assertEquals(extracted.dataDecls.find(_.name == "Int32").map(_.constructors.map(_.fields)), Some(List(List("value" -> ExtractedType.TZ))))

    assume(LlvmCompiler.clang.isRight, "requires clang")
    val program =
      """import Prelude.*
        |import String.*
        |import MachineInt.*
        |import VerifiedMachineInt.*
        |def main: String = {
        |  val checked = demoCheckedOverflow match { case Option.None => "None" case Option.Some(v) => s"Some(${v.value})" }
        |  s"w=${demoWrapMaxPlusOne.value};s=${demoSaturateMaxPlusTen.value};c=${checked};p=${demoAddPrices.value};wd=${demoWithdraw.value};sm=${demoSumI32MaxAsI64.value};u=${demoU32Wrap.value};n=${demoSafeNarrow.value}"
        |}""".stripMargin
    assertEquals(StandaloneBackends.output(program, programPaths), "w=-2147483648;s=2147483647;c=None;p=1000000;wd=7500000000;sm=4294967294;u=0;n=42")
  }
}
