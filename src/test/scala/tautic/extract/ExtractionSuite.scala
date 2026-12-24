package tautic.extract

import java.nio.file.{Files, Paths}
import munit.FunSuite
import tautic.elab.{ElabEnv, Elaborator}

class ExtractionSuite extends FunSuite {

  private val searchPaths = List(Paths.get("."), Paths.get("stdlib"))

  test("extracts verified Sorting.taut to Scala 3 and TypeScript with complete Prop erasure") {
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

    val scalaCode = Scala3Emitter.emit(extracted)
    // Verify Prop types and properties do NOT appear in extracted Scala 3 code
    assert(!scalaCode.contains("enum Eq"), "Eq must be erased")
    assert(!scalaCode.contains("enum Le"), "Le must be erased")
    assert(!scalaCode.contains("def lengthInsertionSort"), "Properties must be erased")
    assert(scalaCode.contains("def insertionSort"))
    assert(scalaCode.contains("enum Nat"))
    assert(scalaCode.contains("enum List"))

    val tsCode = TsEmitter.emit(extracted)
    assert(tsCode.contains("export function insertionSort"))
    assert(!tsCode.contains("lengthInsertionSort"))

    val jsCode = JsEmitter.emit(extracted)
    assert(jsCode.contains("export function insertionSort"))
    assert(jsCode.contains("export function sortVerified"))
    assert(!jsCode.contains("insertionSortIsSorted"))
  }

  test("end-to-end: compiles extracted Vec, Tree, and verified Sorting to Scala 3 and executes on JVM") {
    val combinedSource =
      """
        |import Prelude.*
        |import Nat.*
        |import List.*
        |import Vec.*
        |import Tree.*
        |import Sorting.*
      """.stripMargin

    val env = Elaborator
      .checkSource("CombinedApp.taut", combinedSource, ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)

    val extracted = Erasure
      .extract(env, Erasure.ExtractionOptions(moduleName = "VerifiedSuite", requireAxiomFree = true))
      .fold(err => fail(err), identity)

    val scalaCode = Scala3Emitter.emit(extracted)

    // Append a verification driver running extracted add, mul, vecHead, tree mirror/flatten, and sortVerified!
    val driverCode =
      s"""$scalaCode
         |
         |object ExtractionRunner {
         |  import VerifiedSuite.*
         |
         |  def toNat(n: Int): Nat = if (n <= 0) Nat.Zero else Nat.Succ(toNat(n - 1))
         |  def fromNat(n: Nat): Int = n match {
         |    case Nat.Zero => 0
         |    case Nat.Succ(p) => 1 + fromNat(p)
         |  }
         |  def toList(xs: scala.List[Int]): List[Nat] =
         |    xs.foldRight[List[Nat]](List.Nil[Nat]())((x, acc) => List.Cons[Nat](toNat(x), acc))
         |  def fromList(xs: List[Nat]): scala.List[Int] = xs match {
         |    case List.Nil() => scala.Nil
         |    case List.Cons(h, t) => fromNat(h) :: fromList(t)
         |  }
         |
         |  def main(args: Array[String]): scala.Unit = {
         |    val sum = fromNat(add(toNat(7), toNat(5)))
         |    val prod = fromNat(mul(toNat(4), toNat(6)))
         |    val sorted = fromList(insertionSort(toList(scala.List(4, 1, 3, 0, 2))))
         |    val verifiedRes = sortVerified(toList(scala.List(5, 2, 4, 1, 3))) match {
         |      case Subset.Mk(v) => fromList(v)
         |    }
         |    val vec = Vec.Cons[Nat](toNat(1), toNat(42), Vec.Cons[Nat](toNat(0), toNat(99), Vec.Nil[Nat]()))
         |    val vHead = fromNat(vecHead[Nat](toNat(1), vec))
         |    val tree = Tree.Node[Nat](Tree.Node[Nat](Tree.Leaf[Nat](), toNat(1), Tree.Leaf[Nat]()), toNat(2), Tree.Node[Nat](Tree.Leaf[Nat](), toNat(3), Tree.Leaf[Nat]()))
         |    val mirroredFlat = fromList(flatten[Nat](mirror[Nat](tree)))
         |    println(s"sum=$$sum;prod=$$prod;sorted=$${sorted.mkString(",")};verified=$${verifiedRes.mkString(",")};vHead=$$vHead;tree=$${mirroredFlat.mkString(",")}")
         |  }
         |}
         |""".stripMargin

    val tempDir = Files.createTempDirectory("tautic-extract-test")
    val srcFile = tempDir.resolve("VerifiedSuite.scala")
    val outClasses = tempDir.resolve("classes")
    Files.createDirectories(outClasses)
    Files.writeString(srcFile, driverCode)

    val testClasspath = System.getProperty("java.class.path")
    val compileProc = new ProcessBuilder(
      "java", "-cp", testClasspath, "dotty.tools.dotc.Main",
      "-classpath", testClasspath,
      "-d", outClasses.toString,
      srcFile.toString
    ).redirectErrorStream(true).start()
    val compileOut = new String(compileProc.getInputStream.readAllBytes())
    val compileCode = compileProc.waitFor()
    assertEquals(compileCode, 0, s"Extracted Scala 3 code failed to compile!\nCode:\n$driverCode\nCompiler output:\n$compileOut")

    val runCp = s"${outClasses.toString}${java.io.File.pathSeparator}$testClasspath"
    val runProc = new ProcessBuilder("java", "-cp", runCp, "ExtractionRunner")
      .redirectErrorStream(true)
      .start()
    val runOut = new String(runProc.getInputStream.readAllBytes()).trim
    val runCode = runProc.waitFor()
    assertEquals(runCode, 0, s"Extracted JVM execution failed:\n$runOut")
    assert(
      runOut.contains("sum=12;prod=24;sorted=0,1,2,3,4;verified=1,2,3,4,5;vHead=42;tree=3,2,1"),
      s"Unexpected runtime output: $runOut"
    )
  }

  test("end-to-end: extracts mutual recursion, well-founded divNat/gcd/quickSort (Acc erased), and partial collatzSteps to Scala 3 and executes on JVM") {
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

    val scalaCode = Scala3Emitter.emit(extracted)
    assert(!scalaCode.contains("enum Acc"), "Acc must be completely erased")
    assert(!scalaCode.contains("def natWf"), "natWf must be completely erased")
    assert(!scalaCode.contains("_wfCurMeasure"), "Dead Acc index let-bindings must be eliminated")
    assert(scalaCode.contains("def quickSort"))
    assert(scalaCode.contains("def gcd"))
    assert(scalaCode.contains("def isEven"))
    assert(scalaCode.contains("def collatzSteps"))

    val tsCode = TsEmitter.emit(extracted)
    assert(tsCode.contains("export function quickSort"))
    assert(tsCode.contains("export function gcd"))
    assert(tsCode.contains("export function collatzSteps"))

    val driverCode =
      s"""$scalaCode
         |
         |object AdvancedRunner {
         |  import ExtractedAdvanced.*
         |
         |  def toNat(n: Int): Nat = if (n <= 0) Nat.Zero else Nat.Succ(toNat(n - 1))
         |  def fromNat(n: Nat): Int = n match {
         |    case Nat.Zero => 0
         |    case Nat.Succ(p) => 1 + fromNat(p)
         |  }
         |  def fromBool(b: Bool): Boolean = b match {
         |    case Bool.True => true
         |    case Bool.False => false
         |  }
         |  def toList(xs: scala.List[Int]): List[Nat] =
         |    xs.foldRight[List[Nat]](List.Nil[Nat]())((x, acc) => List.Cons[Nat](toNat(x), acc))
         |  def fromList(xs: List[Nat]): scala.List[Int] = xs match {
         |    case List.Nil() => scala.Nil
         |    case List.Cons(h, t) => fromNat(h) :: fromList(t)
         |  }
         |
         |  def main(args: Array[String]): scala.Unit = {
         |    val ev = fromBool(isEven(toNat(10)))
         |    val od = fromBool(isOdd(toNat(11)))
         |    val d = fromNat(divNat(toNat(17), toNat(5)))
         |    val m = fromNat(modNat(toNat(17), toNat(5)))
         |    val g = fromNat(gcd(toNat(48), toNat(18)))
         |    val qs = fromList(quickSort(toList(scala.List(5, 1, 4, 2, 3))))
         |    val lg = fromNat(log2Floor(toNat(16)))
         |    val col = fromNat(collatzSteps(toNat(6)))
         |    println(s"ev=$$ev;od=$$od;d=$$d;m=$$m;g=$$g;qs=$${qs.mkString(",")};lg=$$lg;col=$$col")
         |  }
         |}
         |""".stripMargin

    val tempDir = Files.createTempDirectory("tautic-advanced-extract")
    val srcFile = tempDir.resolve("ExtractedAdvanced.scala")
    val outClasses = tempDir.resolve("classes")
    Files.createDirectories(outClasses)
    Files.writeString(srcFile, driverCode)

    val testClasspath = System.getProperty("java.class.path")
    val compileProc = new ProcessBuilder(
      "java", "-cp", testClasspath, "dotty.tools.dotc.Main",
      "-classpath", testClasspath,
      "-d", outClasses.toString,
      srcFile.toString
    ).redirectErrorStream(true).start()
    val compileOut = new String(compileProc.getInputStream.readAllBytes())
    val compileCode = compileProc.waitFor()
    assertEquals(compileCode, 0, s"Extracted Advanced Scala 3 failed to compile!\nCode:\n$driverCode\nOutput:\n$compileOut")

    val runCp = s"${outClasses.toString}${java.io.File.pathSeparator}$testClasspath"
    val runProc = new ProcessBuilder("java", "-cp", runCp, "AdvancedRunner")
      .redirectErrorStream(true)
      .start()
    val runOut = new String(runProc.getInputStream.readAllBytes()).trim
    val runCode = runProc.waitFor()
    assertEquals(runCode, 0, s"Extracted Advanced JVM execution failed:\n$runOut")
    assert(
      runOut.contains("ev=true;od=true;d=3;m=2;g=6;qs=1,2,3,4,5;lg=4;col=8"),
      s"Unexpected runtime output: $runOut"
    )
  }

  private def hasBalancedParens(code: String): Boolean = {
    var depth = 0
    var inStr = false
    var escaped = false
    var i = 0
    while (i < code.length) {
      val ch = code.charAt(i)
      if (inStr) {
        if (escaped) escaped = false
        else if (ch == '\\') escaped = true
        else if (ch == '"') inStr = false
      } else {
        if (ch == '"') inStr = true
        else if (ch == '(') depth += 1
        else if (ch == ')') {
          depth -= 1
          if (depth < 0) return false
        }
      }
      i += 1
    }
    depth == 0 && !inStr
  }

  test("extracts verified Sorting, Vec, mutual recursion, and well-founded algorithms to clean Haskell and OCaml") {
    val combinedSource =
      """
        |import Prelude.*
        |import Nat.*
        |import List.*
        |import Vec.*
        |import Tree.*
        |import Sorting.*
        |import WellFounded.*
        |
        |enum FnBox: Type {
        |  case Mk(callback: Nat => Nat)
        |}
        |
        |mutual {
        |  def isEvenCheck(n: Nat): Bool = {
        |    n match {
        |      case Nat.Zero => true
        |      case Nat.Succ(p) => isOddCheck(p)
        |    }
        |  }
        |  def isOddCheck(n: Nat): Bool = {
        |    n match {
        |      case Nat.Zero => false
        |      case Nat.Succ(p) => isEvenCheck(p)
        |    }
        |  }
        |}
        |
        |def keywordSafe(data: Nat, where: Nat, mod: Nat, fun: Nat): Nat = {
        |  add(add(data, where), add(mod, fun))
        |}
      """.stripMargin

    val env = Elaborator
      .checkSource("FunctionalTargets.taut", combinedSource, ElabEnv(searchPaths = searchPaths))
      .fold(d => fail(d.formatHuman()), identity)

    val extracted = Erasure
      .extract(env, Erasure.ExtractionOptions(moduleName = "VerifiedFunctional", requireAxiomFree = true, requireTotal = true))
      .fold(err => fail(err), identity)

    // --- Haskell assertions ---
    val hsCode = HaskellEmitter.emit(extracted)
    assert(hasBalancedParens(hsCode), s"Unbalanced parens in Haskell output:\n$hsCode")
    assert(hsCode.contains("{-# LANGUAGE NoImplicitPrelude #-}"))
    assert(hsCode.contains("module VerifiedFunctional where"))
    assert(hsCode.contains("import qualified Prelude as P"))
    assert(hsCode.contains("data Nat\n  = Nat_Zero\n  | Nat_Succ Nat\n  deriving (P.Eq, P.Show)"))
    assert(hsCode.contains("List_Nil") && hsCode.contains("Vec_Nil"), "List and Vec constructors must be clash-free")
    assert(hsCode.contains("Pair_Mk") && hsCode.contains("Subset_Mk"), "Pair and Subset constructors must be clash-free")
    // Higher-order ADT must omit deriving (P.Eq, P.Show)
    assert(hsCode.contains("data FnBox\n  = FnBox_Mk (Nat -> Nat)\n\n"), s"FnBox must omit deriving:\n$hsCode")
    assert(hsCode.contains("insertionSort :: List Nat -> List Nat"))
    assert(hsCode.contains("quickSort :: List Nat -> List Nat"))
    assert(hsCode.contains("gcd :: Nat -> Nat -> Nat"))
    assert(hsCode.contains("vecHead :: Nat -> Vec element -> element"))
    assert(hsCode.contains("P.error \"Tautic unreachable:"))
    assert(hsCode.contains("keywordSafe data_ where_ mod fun ="))
    // Complete Prop erasure
    assert(!hsCode.contains("data Eq\n") && !hsCode.contains("data Acc"))
    assert(!hsCode.contains("insertionSortIsSorted"))
    assert(!hsCode.contains("natWf"))

    // --- OCaml assertions ---
    val mlCode = OCamlEmitter.emit(extracted)
    assert(hasBalancedParens(mlCode), s"Unbalanced parens in OCaml output:\n$mlCode")
    assert(mlCode.contains("type nat =\n  | Nat_Zero\n  | Nat_Succ of nat"))
    assert(mlCode.contains("type ('first, 'second) pair =\n  | Pair_Mk of 'first * 'second"))
    assert(mlCode.contains("type 'element vec =\n  | Vec_Nil\n  | Vec_Cons of nat * 'element * 'element vec"))
    assert(mlCode.contains("type fnBox =\n  | FnBox_Mk of (nat -> nat)"))
    // Mutual recursion grouped as `let rec ... and ...`
    assert(mlCode.contains("let rec isEvenCheck (n : nat) : bool ="), s"Missing mutual let rec:\n$mlCode")
    assert(mlCode.contains("and isOddCheck (n : nat) : bool ="), s"Missing mutual `and`:\n$mlCode")
    // Zero-arg unreachable `absurd` is thunked over Stdlib.unit so module load never crashes
    assert(mlCode.contains("let absurd (() : Stdlib.unit) : 'result ="), s"absurd must be thunked in OCaml:\n$mlCode")
    assert(mlCode.contains("let rec insertionSort (items : nat list) : nat list ="))
    assert(mlCode.contains("let rec quickSort_wf (items : nat list) : nat list ="))
    assert(mlCode.contains("let quickSort (items : nat list) : nat list ="))
    assert(mlCode.contains("let rec gcd_wf (left : nat) (right : nat) : nat ="))
    assert(mlCode.contains("let gcd (left : nat) (right : nat) : nat ="))
    assert(mlCode.contains("failwith \"Tautic unreachable:"))
    assert(mlCode.contains("let keywordSafe (data : nat) (where : nat) (mod_ : nat) (fun_ : nat) : nat ="))
    // Complete Prop erasure
    assert(!mlCode.contains("type acc") && !mlCode.contains("type eq"))
    assert(!mlCode.contains("insertionSortIsSorted"))
    assert(!mlCode.contains("natWf"))
  }

  test("extracts VerifiedIO to all 5 targets and executes real-runtime IO interpreter on JVM") {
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

    val scalaCode = Scala3Emitter.emit(extracted)
    val tsCode = TsEmitter.emit(extracted)
    val jsCode = JsEmitter.emit(extracted)
    val hsCode = HaskellEmitter.emit(extracted)
    val mlCode = OCamlEmitter.emit(extracted)

    // Complete erasure of all IO proof specifications (HoareIO, IOEquiv, Sorted, properties) across all 5 targets
    for ((lang, code) <- scala.List("Scala 3" -> scalaCode, "TS" -> tsCode, "JS" -> jsCode, "Haskell" -> hsCode, "OCaml" -> mlCode)) {
      assert(!code.contains("HoareIO"), s"$lang must erase HoareIO")
      assert(!code.contains("IOEquiv"), s"$lang must erase IOEquiv")
      assert(!code.contains("def Sorted") && !code.contains("function Sorted") && !code.contains("Sorted ::"), s"$lang must erase Sorted")
      assert(!code.contains("depositWithCapPreservesInvariant"), s"$lang must erase Hoare invariant property")
      assert(!code.contains("readSortAndPrintOutputIsVerified"), s"$lang must erase IO sorting property")
      assert(!code.contains("withdrawSafeSuccessSpec"), s"$lang must erase withdraw spec property")
    }

    assert(scalaCode.contains("enum IO[Result]"))
    assert(scalaCode.contains("enum Eff[Req, Resp, Result]"))
    assert(tsCode.contains("export function readSortAndPrint"))
    assert(jsCode.contains("export function withdrawSafe"))
    assert(hasBalancedParens(hsCode), s"Unbalanced parens in Haskell VerifiedIO output:\n$hsCode")
    assert(hsCode.contains("data IO result\n  = IO_Pure result"), s"Missing Haskell IO ADT:\n$hsCode")
    assert(hasBalancedParens(mlCode), s"Unbalanced parens in OCaml VerifiedIO output:\n$mlCode")
    assert(mlCode.contains("let rec bind"), s"Missing OCaml bind:\n$mlCode")

    // Compile extracted Scala 3 code + a tiny real-world IO runtime interpreter and run on JVM!
    val driverCode =
      s"""$scalaCode
         |
         |object RealIORunner {
         |  import ExtractedVerifiedIO.*
         |
         |  def toNat(n: Int): Nat = if (n <= 0) Nat.Zero else Nat.Succ(toNat(n - 1))
         |  def fromNat(n: Nat): Int = n match {
         |    case Nat.Zero => 0
         |    case Nat.Succ(p) => 1 + fromNat(p)
         |  }
         |  def fromBool(b: Bool): Boolean = b match {
         |    case Bool.True => true
         |    case Bool.False => false
         |  }
         |  def fromList(xs: List[Nat]): scala.List[Int] = xs match {
         |    case List.Nil() => scala.Nil
         |    case List.Cons(h, t) => fromNat(h) :: fromList(t)
         |  }
         |
         |  /**
         |   * Real-world imperative runtime interpreter for Tautic's verified `IO[A]` effect tree.
         |   * Connects pure verified programs to real input streams, output sinks, and mutable state.
         |   */
         |  def runRealIO[A](
         |    prog: IO[A],
         |    stdin: Iterator[Int],
         |    stdout: scala.collection.mutable.ListBuffer[Int],
         |    getStore: () => Int,
         |    putStore: Int => scala.Unit
         |  ): A = {
         |    var cur: IO[A] = prog
         |    while (true) {
         |      cur match {
         |        case IO.Pure(v) => return v
         |        case IO.PrintNat(v, next) =>
         |          stdout += fromNat(v)
         |          cur = next
         |        case IO.ReadNat(k) =>
         |          val nextIn = if (stdin.hasNext) stdin.next() else 0
         |          cur = k(toNat(nextIn))
         |        case IO.GetState(k) =>
         |          cur = k(toNat(getStore()))
         |        case IO.PutState(s, next) =>
         |          putStore(fromNat(s))
         |          cur = next
         |      }
         |    }
         |    throw new AssertionError("unreachable")
         |  }
         |
         |  def main(args: Array[String]): scala.Unit = {
         |    // 1. Interactive adder
         |    val out1 = scala.collection.mutable.ListBuffer.empty[Int]
         |    var st1 = 5
         |    val sumRes = fromNat(runRealIO(readAndPrintSum, Iterator(10, 32, 99), out1, () => st1, s => st1 = s))
         |
         |    // 2. Bank account safe withdraw (success + rejection)
         |    val out2 = scala.collection.mutable.ListBuffer.empty[Int]
         |    var balance = 50
         |    val w1 = fromBool(runRealIO(withdrawSafe(toNat(18)), Iterator.empty, out2, () => balance, s => balance = s))
         |    val w2 = fromBool(runRealIO(withdrawSafe(toNat(40)), Iterator.empty, out2, () => balance, s => balance = s))
         |
         |    // 3. Capped deposit (accepted + rejected at cap=50)
         |    val out3 = scala.collection.mutable.ListBuffer.empty[Int]
         |    val d1 = fromBool(runRealIO(depositWithCap(toNat(50)), Iterator(10), out3, () => balance, s => balance = s))
         |    val d2 = fromBool(runRealIO(depositWithCap(toNat(50)), Iterator(20), out3, () => balance, s => balance = s))
         |
         |    // 4. Verified IO sorting pipeline
         |    val out4 = scala.collection.mutable.ListBuffer.empty[Int]
         |    var st4 = 0
         |    val sortedRes = fromList(runRealIO(readSortAndPrint(toNat(5)), Iterator(4, 1, 5, 2, 3), out4, () => st4, s => st4 = s))
         |
         |    println(
         |      s"sum=$$sumRes/out1=$${out1.mkString(",")};w=$$w1,$$w2/out2=$${out2.mkString(",")};d=$$d1,$$d2/bal=$$balance/out3=$${out3.mkString(",")};sort=$${sortedRes.mkString(",")}/out4=$${out4.mkString(",")}"
         |    )
         |  }
         |}
         |""".stripMargin

    val tempDir = Files.createTempDirectory("tautic-verified-io")
    val srcFile = tempDir.resolve("ExtractedVerifiedIO.scala")
    val outClasses = tempDir.resolve("classes")
    Files.createDirectories(outClasses)
    Files.writeString(srcFile, driverCode)

    val testClasspath = System.getProperty("java.class.path")
    val compileProc = new ProcessBuilder(
      "java", "-cp", testClasspath, "dotty.tools.dotc.Main",
      "-classpath", testClasspath,
      "-d", outClasses.toString,
      srcFile.toString
    ).redirectErrorStream(true).start()
    val compileOut = new String(compileProc.getInputStream.readAllBytes())
    val compileCode = compileProc.waitFor()
    assertEquals(compileCode, 0, s"Extracted VerifiedIO Scala 3 failed to compile!\nCode:\n$driverCode\nOutput:\n$compileOut")

    val runCp = s"${outClasses.toString}${java.io.File.pathSeparator}$testClasspath"
    val runProc = new ProcessBuilder("java", "-cp", runCp, "RealIORunner")
      .redirectErrorStream(true)
      .start()
    val runOut = new String(runProc.getInputStream.readAllBytes()).trim
    val runCode = runProc.waitFor()
    assertEquals(runCode, 0, s"Extracted VerifiedIO JVM execution failed:\n$runOut")
    assert(
      runOut.contains("sum=42/out1=42;w=true,false/out2=1,0;d=true,false/bal=42/out3=42,42;sort=1,2,3,4,5/out4=1,2,3,4,5"),
      s"Unexpected real-IO runtime output: $runOut"
    )
  }

  test("extracts VerifiedContracts (requires/ensures/assert/refinement/Int/Map) to all 5 targets with 0-byte contract erasure and runs on JVM") {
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

    val scalaCode = Scala3Emitter.emit(extracted)
    val tsCode = TsEmitter.emit(extracted)
    val jsCode = JsEmitter.emit(extracted)
    val hsCode = HaskellEmitter.emit(extracted)
    val mlCode = OCamlEmitter.emit(extracted)

    // Complete 0-byte erasure of all requires params, asserts, and ensures properties across all 5 targets!
    for ((lang, code) <- scala.List("Scala 3" -> scalaCode, "TS" -> tsCode, "JS" -> jsCode, "Haskell" -> hsCode, "OCaml" -> mlCode)) {
      assert(!code.contains("_req_"), s"$lang must erase requires preconditions")
      assert(!code.contains("_assert_"), s"$lang must erase inline assertions")
      assert(!code.contains("clamp_ensures"), s"$lang must erase ensures properties")
      assert(!code.contains("applyDoubleBonus_ensures"), s"$lang must erase ensures properties")
      assert(!code.contains("setAccount_ensures"), s"$lang must erase ensures properties")
    }

    assert(scalaCode.contains("def addBonus(score: Nat, bonus: Nat): Nat"), s"addBonus must have clean 2-arg erased signature:\n$scalaCode")
    assert(hasBalancedParens(hsCode), s"Unbalanced parens in Haskell Contracts output:\n$hsCode")
    assert(hasBalancedParens(mlCode), s"Unbalanced parens in OCaml Contracts output:\n$mlCode")

    val driverCode =
      s"""$scalaCode
         |
         |object ContractsRunner {
         |  import ExtractedContracts.*
         |
         |  def toNat(n: scala.Int): Nat = if (n <= 0) Nat.Zero else Nat.Succ(toNat(n - 1))
         |  def fromNat(n: Nat): scala.Int = n match {
         |    case Nat.Zero => 0
         |    case Nat.Succ(p) => 1 + fromNat(p)
         |  }
         |  def fromInt(i: Int): scala.Int = i match {
         |    case Int.Pos(m) => fromNat(m)
         |    case Int.NegSucc(p) => -(fromNat(p) + 1)
         |  }
         |  def fromOptNat(o: Option[Nat]): String = o match {
         |    case Option.None() => "None"
         |    case Option.Some(v) => s"Some($${fromNat(v)})"
         |  }
         |
         |  def main(args: Array[String]): scala.Unit = {
         |    val c = fromNat(clamp(toNat(25), toNat(10)))
         |    val b = fromNat(applyDoubleBonus(toNat(100), toNat(5)))
         |    val bv = fromNat(boundedValue(toNat(25), toNat(10)) match { case Subset.Mk(v) => v })
         |    val nd = fromInt(netDelta(toNat(10), toNat(15)))
         |    val led1 = setAccount(mapEmpty[Nat], toNat(7), toNat(500))
         |    val g1 = fromOptNat(mapGet[Nat](led1, toNat(7)))
         |    val led2 = closeAccount(led1, toNat(7))
         |    val g2 = fromOptNat(mapGet[Nat](led2, toNat(7)))
         |    println(s"c=$$c;b=$$b;bv=$$bv;nd=$$nd;g1=$$g1;g2=$$g2")
         |  }
         |}
         |""".stripMargin

    val tempDir = Files.createTempDirectory("tautic-verified-contracts")
    val srcFile = tempDir.resolve("ExtractedContracts.scala")
    val outClasses = tempDir.resolve("classes")
    Files.createDirectories(outClasses)
    Files.writeString(srcFile, driverCode)

    val testClasspath = System.getProperty("java.class.path")
    val compileProc = new ProcessBuilder(
      "java", "-cp", testClasspath, "dotty.tools.dotc.Main",
      "-classpath", testClasspath,
      "-d", outClasses.toString,
      srcFile.toString
    ).redirectErrorStream(true).start()
    val compileOut = new String(compileProc.getInputStream.readAllBytes())
    val compileCode = compileProc.waitFor()
    assertEquals(compileCode, 0, s"Extracted Contracts Scala 3 failed to compile!\nCode:\n$driverCode\nOutput:\n$compileOut")

    val runCp = s"${outClasses.toString}${java.io.File.pathSeparator}$testClasspath"
    val runProc = new ProcessBuilder("java", "-cp", runCp, "ContractsRunner")
      .redirectErrorStream(true)
      .start()
    val runOut = new String(runProc.getInputStream.readAllBytes()).trim
    val runCode = runProc.waitFor()
    assertEquals(runCode, 0, s"Extracted Contracts JVM execution failed:\n$runOut")
    assert(
      runOut.contains("c=10;b=106;bv=10;nd=-5;g1=Some(500);g2=None"),
      s"Unexpected contracts runtime output: $runOut"
    )
  }

  test("extracts VerifiedMachineInt to all 5 targets, erases all range proofs, and executes on JVM") {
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

    val scalaCode = Scala3Emitter.emit(extracted)
    val tsCode = TsEmitter.emit(extracted)
    val jsCode = JsEmitter.emit(extracted)
    val hsCode = HaskellEmitter.emit(extracted)
    val mlCode = OCamlEmitter.emit(extracted)

    // Complete 0-byte erasure of range invariants, contract proofs, and Farkas certificates across all 5 targets
    for ((lang, code) <- scala.List("Scala 3" -> scalaCode, "TS" -> tsCode, "JS" -> jsCode, "Haskell" -> hsCode, "OCaml" -> mlCode)) {
      assert(!code.contains("InInt32"), s"$lang must erase InInt32 Prop")
      assert(!code.contains("InInt64"), s"$lang must erase InInt64 Prop")
      assert(!code.contains("InUInt32"), s"$lang must erase InUInt32 Prop")
      assert(!code.contains("_req_"), s"$lang must erase requires precondition proofs")
      assert(!code.contains("ZFarkas"), s"$lang must erase ZFarkas certificates")
      assert(!code.contains("signedLinearInequality"), s"$lang must erase verified properties")
    }

    assert(scalaCode.contains("final case class Int32(value: scala.BigInt)"), s"Int32 should erase inRange proof field:\n$scalaCode")
    assert(tsCode.contains("bigint"), s"TS must use bigint for BigInt")
    assert(jsCode.contains("2147483647n"), s"JS must emit BigInt literals")
    assert(hasBalancedParens(hsCode), s"Unbalanced parens in Haskell MachineInt output:\n$hsCode")
    assert(hsCode.contains("P.Integer"), s"Haskell must use P.Integer for BigInt")
    assert(hasBalancedParens(mlCode), s"Unbalanced parens in OCaml MachineInt output:\n$mlCode")
    assert(mlCode.contains("Stdlib.Int64.t"), s"OCaml must use Stdlib.Int64.t for BigInt")

    // Compile extracted Scala 3 code and execute on JVM to verify real runtime results!
    val driverCode =
      s"""$scalaCode
         |
         |object MachineIntRunner {
         |  import ExtractedMachineInt.*
         |
         |  def main(args: Array[String]): scala.Unit = {
         |    val w = demoWrapMaxPlusOne.value
         |    val s = demoSaturateMaxPlusTen.value
         |    val c = demoCheckedOverflow match {
         |      case Option.None() => "None"
         |      case Option.Some(v) => s"Some($${v.value})"
         |    }
         |    val p = demoAddPrices.value
         |    val wd = demoWithdraw.value
         |    val sm = demoSumI32MaxAsI64.value
         |    val u = demoU32Wrap.value
         |    val n = demoSafeNarrow.value
         |    println(s"w=$$w;s=$$s;c=$$c;p=$$p;wd=$$wd;sm=$$sm;u=$$u;n=$$n")
         |  }
         |}
         |""".stripMargin

    val tempDir = Files.createTempDirectory("tautic-verified-machine-int")
    val srcFile = tempDir.resolve("ExtractedMachineInt.scala")
    val outClasses = tempDir.resolve("classes")
    Files.createDirectories(outClasses)
    Files.writeString(srcFile, driverCode)

    val testClasspath = System.getProperty("java.class.path")
    val compileProc = new ProcessBuilder(
      "java", "-cp", testClasspath, "dotty.tools.dotc.Main",
      "-classpath", testClasspath,
      "-d", outClasses.toString,
      srcFile.toString
    ).redirectErrorStream(true).start()
    val compileOut = new String(compileProc.getInputStream.readAllBytes())
    val compileCode = compileProc.waitFor()
    assertEquals(compileCode, 0, s"Extracted MachineInt Scala 3 failed to compile!\nCode:\n$driverCode\nOutput:\n$compileOut")

    val runCp = s"${outClasses.toString}${java.io.File.pathSeparator}$testClasspath"
    val runProc = new ProcessBuilder("java", "-cp", runCp, "MachineIntRunner")
      .redirectErrorStream(true)
      .start()
    val runOut = new String(runProc.getInputStream.readAllBytes()).trim
    val runCode = runProc.waitFor()
    assertEquals(runCode, 0, s"Extracted MachineInt JVM execution failed:\n$runOut")
    assert(
      runOut.contains("w=-2147483648;s=2147483647;c=None;p=1000000;wd=7500000000;sm=4294967294;u=0;n=42"),
      s"Unexpected MachineInt runtime output: $runOut"
    )
  }

  test("JavaScript calls definitions without parameters and passes functions of two parameters") {
    val source =
      """object B {
        |  import Prelude.*
        |  import List.*
        |  import String.*
        |  def help: BigInt = { 5z }
        |  def twice(n: BigInt): BigInt = { n + n }
        |  def weigh(a: BigInt, b: BigInt): BigInt = { a * 10z + b }
        |  def apply2(f: (BigInt, BigInt) => BigInt): BigInt = { f(1z, 2z) }
        |  def adder(n: BigInt): BigInt => BigInt = { (m: BigInt) => n + m }
        |  def next: BigInt => BigInt = { (m: BigInt) => m + 1z }
        |  def main: String = {
        |    val k = help + 1z
        |    s"${help} ${k} ${twice(help)} ${apply2(weigh)} ${adder(3z)(4z)} ${next(6z)} ${apply2((x, y) => weigh(y, x))}"
        |  }
        |}""".stripMargin
    val env = Elaborator.checkSource("B.taut", source, ElabEnv(searchPaths = searchPaths)).fold(d => fail(d.formatHuman()), identity)
    val code = JsEmitter.emit(Erasure.extract(env, Erasure.ExtractionOptions(moduleName = "B")).fold(fail(_), identity))
    assertEquals(runJs(code), "5 6 10 12 7 7 21")
  }

  private def runJs(code: String): String = {
    assume(tautic.backend.NativeCompiler.detect(List(List("node"))).isDefined, "requires node")
    val file = Files.createTempDirectory("tautic-js").resolve("b.mjs")
    Files.writeString(file, code + "\nconsole.log(main());\n")
    scala.sys.process.Process(Seq("node", file.toString)).!!.trim
  }

  test("JavaScript reads fields under their own names and leaves the names of JavaScript free") {
    val source =
      """object N {
        |  import Prelude.*
        |  import List.*
        |  import String.*
        |  enum Array[A] { case Of(items: List[A], new: BigInt, tag: String) }
        |  def total(xs: List[BigInt]): BigInt = { xs match { case Nil => 0z case Cons(first, rest) => first + total(rest) } }
        |  def delete(function: Array[BigInt]): BigInt = {
        |    function match { case Of(default, n, _) => { val n = n + 1z  total(default) * n } }
        |  }
        |  def main: String = { s"${delete(Of([1z, 2z, 3z], 9z, "t"))} ${strLen("héllo")}" }
        |}""".stripMargin
    val env = Elaborator.checkSource("N.taut", source, ElabEnv(searchPaths = searchPaths)).fold(d => fail(d.formatHuman()), identity)
    val module = Erasure.extract(env, Erasure.ExtractionOptions(moduleName = "N")).fold(fail(_), identity)
    assertEquals(runJs(JsEmitter.emit(module)), "60 5")
  }

  test("nested and mutual types run in JavaScript") {
    val file = Paths.get("examples", "NestedTypes.taut")
    val env = Elaborator.checkFile(file, ElabEnv(searchPaths = searchPaths)).fold(d => fail(d.formatHuman()), identity)
    val module = Erasure.extract(env, Erasure.ExtractionOptions(moduleName = "T")).fold(fail(_), identity)
    assertEquals(runJs(JsEmitter.emit(module)), "size 4, eval 42")
  }
}
