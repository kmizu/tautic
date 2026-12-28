package tautic.elab

import java.nio.file.{Files, Paths}
import munit.FunSuite
import scala.jdk.CollectionConverters.*
import scala.util.Using

class StdlibSuite extends FunSuite {

  private val searchPaths = List(Paths.get("."), Paths.get("stdlib"))

  private def checkStdlibFile(fileName: String): ElabEnv = {
    val path = Paths.get("stdlib", fileName)
    val source = java.nio.file.Files.readString(path)
    Elaborator.checkFile(path, ElabEnv(searchPaths = searchPaths)) match {
      case Left(diag) =>
        fail(s"Stdlib file '$fileName' failed verification:\n${diag.formatHuman(Some(source))}")
      case Right(env) =>
        assertEquals(env.kernelEnv.allAxiomsUsed, Set.empty[String], s"'$fileName' must be 100% axiom-free")
        env
    }
  }

  test("Prelude.taut verifies 100% axiom-free") {
    val env = checkStdlibFile("Prelude.taut")
    assert(env.kernelEnv.defs.contains("andComm"))
    assert(env.kernelEnv.defs.contains("orComm"))
    assert(env.kernelEnv.defs.contains("trueIsNotFalse"))
  }

  test("Mathematics exports total, axiom-free proofs") {
    for ((file, names) <- List(
      "Algebra.taut" -> List("unitUnique", "groupCancelLeft", "invInv", "inverseProduct", "ringMulZero",
        "ringMulNeg", "fieldCancel", "fieldZeroProduct", "fieldInverseUnique"),
      "FiniteSum.taut" -> List("sumRangeSteps", "sumRangeAdd", "sumRangeScale", "gauss", "sumOdds", "sumSquares", "sumCubes"),
      "Divisibility.taut" -> List("dvdTrans", "dvdAdd", "dvdLinearCombination"),
      "Diagonal.taut" -> List("lawvere", "cantorDiagonal", "cantor")
    )) {
      val env = checkStdlibFile(file)
      assert(env.holes.isEmpty)
      assert(env.kernelEnv.allPartialDefs.isEmpty)
      for (name <- names) assert(env.kernelEnv.defs(name).isProperty, name)
    }
  }

  test("BigUInt.taut verifies all arithmetic properties 100% axiom-free") {
    val env = checkStdlibFile("BigUInt.taut")
    for (thm <- List("addZeroRight", "addComm", "addAssoc", "mulZeroRight", "mulComm", "mulAssoc", "bleTotal", "zeroNotSucc", "succInjective")) {
      assert(env.kernelEnv.defs.contains(thm), s"Missing property $thm")
      assertEquals(env.kernelEnv.defs(thm).axiomsUsed, Set.empty[String])
    }
  }

  test("List.taut verifies all list properties 100% axiom-free") {
    val env = checkStdlibFile("List.taut")
    for (thm <- List("appendNilRight", "appendAssoc", "lengthAppend", "lengthReverse", "reverseAppend", "reverseReverse", "mapFusion")) {
      assert(env.kernelEnv.defs.contains(thm), s"Missing property $thm")
      assertEquals(env.kernelEnv.defs(thm).axiomsUsed, Set.empty[String])
    }
  }

  test("Vec.taut verifies length-indexed vectors and safe total vecHead 100% axiom-free") {
    val env = checkStdlibFile("Vec.taut")
    assert(env.kernelEnv.defs.contains("vecHead"))
    assert(env.kernelEnv.defs.contains("vecAppend"))
    assert(env.kernelEnv.defs.contains("vecMap"))
  }

  test("Sorting.taut verifies full insertion sort correctness (Sorted + count permutation + length) 100% axiom-free") {
    val env = checkStdlibFile("Sorting.taut")
    for (thm <- List("lengthInsert", "lengthInsertionSort", "countInsert", "countInsertionSort", "insertPreservesSorted", "insertionSortIsSorted", "sortVerified")) {
      assert(env.kernelEnv.defs.contains(thm), s"Missing declaration $thm")
      assertEquals(env.kernelEnv.defs(thm).axiomsUsed, Set.empty[String])
    }
  }

  test("Tree.taut verifies binary tree mirror, size, and flatten properties 100% axiom-free") {
    val env = checkStdlibFile("Tree.taut")
    for (thm <- List("mirrorMirror", "sizeMirror", "lengthFlatten", "flattenMirror")) {
      assert(env.kernelEnv.defs.contains(thm), s"Missing property $thm")
      assertEquals(env.kernelEnv.defs(thm).axiomsUsed, Set.empty[String])
    }
  }

  test("Option.taut verifies functor and monad laws 100% axiom-free") {
    val env = checkStdlibFile("Option.taut")
    for (thm <- List("optionMapId", "optionMapCompose", "optionFlatMapLeftId", "optionFlatMapRightId", "optionFlatMapAssoc")) {
      assert(env.kernelEnv.defs.contains(thm), s"Missing property $thm")
      assertEquals(env.kernelEnv.defs(thm).axiomsUsed, Set.empty[String])
    }
  }

  test("Queue.taut verifies amortized two-stack functional queue 100% axiom-free") {
    val env = checkStdlibFile("Queue.taut")
    for (thm <- List("toListEmpty", "toListEnqueue", "queueSizeEnqueue", "dequeueEmpty")) {
      assert(env.kernelEnv.defs.contains(thm), s"Missing property $thm")
      assertEquals(env.kernelEnv.defs(thm).axiomsUsed, Set.empty[String])
    }
  }

  test("WellFounded.taut verifies 0-axiom Acc, bigUIntWf, divBigUInt, modBigUInt, gcd, and quickSort totally") {
    val env = checkStdlibFile("WellFounded.taut")
    assertEquals(env.kernelEnv.allPartialDefs, Set.empty[String], "WellFounded.taut must be 100% total")
    assert(env.kernelEnv.inductives("Acc").isSubsingleton, "Acc must be recognized as a CIC subsingleton")
    for (sym <- List("bigUIntWf", "bigUIntStrongInd", "subLtSelf", "halfLtSelf", "lengthFilterLe", "divBigUInt", "modBigUInt", "gcd", "quickSort")) {
      assert(env.kernelEnv.defs.contains(sym), s"Missing well-founded symbol $sym")
      assertEquals(env.kernelEnv.defs(sym).axiomsUsed, Set.empty[String])
    }
  }

  test("IO.taut verifies 0-axiom Free Monad IO, higher-order induction, monad laws, and HoareIO") {
    val env = checkStdlibFile("IO.taut")
    assertEquals(env.kernelEnv.allPartialDefs, Set.empty[String], "IO.taut must be 100% total")
    for (sym <- List("runIOBind", "ioLeftId", "ioRightId", "ioAssoc", "runIOPrintList", "runIOReadN", "hoarePure", "hoareBind", "hoareConseq")) {
      assert(env.kernelEnv.defs.contains(sym), s"Missing IO property $sym")
      assertEquals(env.kernelEnv.defs(sym).axiomsUsed, Set.empty[String])
    }
  }

  test("Int.taut verifies 0-axiom canonical signed integers and algebraic properties") {
    val env = checkStdlibFile("Int.taut")
    assertEquals(env.kernelEnv.allPartialDefs, Set.empty[String], "Int.taut must be 100% total")
    for (sym <- List("intNegNeg", "intAddZeroLeft", "intAddZeroRight", "intAddNegSelf", "intSubSelf", "intAddComm")) {
      assert(env.kernelEnv.defs.contains(sym), s"Missing Int property $sym")
      assertEquals(env.kernelEnv.defs(sym).axiomsUsed, Set.empty[String])
    }
  }

  test("Map.taut verifies 0-axiom key-value Map select-update properties") {
    val env = checkStdlibFile("Map.taut")
    assertEquals(env.kernelEnv.allPartialDefs, Set.empty[String], "Map.taut must be 100% total")
    for (sym <- List("mapGetEmpty", "mapGetPutSame", "mapGetPutOther", "mapContainsPutSame", "mapGetRemoveSame", "mapGetRemoveOther")) {
      assert(env.kernelEnv.defs.contains(sym), s"Missing Map property $sym")
      assertEquals(env.kernelEnv.defs(sym).axiomsUsed, Set.empty[String])
    }
  }

  test("MachineInt.taut verifies 0-axiom Int32, Int64, UInt32, UInt64 and overflow-safe ops") {
    val env = checkStdlibFile("MachineInt.taut")
    assertEquals(env.kernelEnv.allPartialDefs, Set.empty[String], "MachineInt.taut must be 100% total")
    for (sym <- List("i32Add", "i32CheckedAdd", "i32SaturatingAdd", "i32WrappingAdd", "i64Add", "i64WrappingAdd", "u32Add", "u32WrappingAdd", "u64Add", "i32ToI64", "i64ToI32")) {
      assert(env.kernelEnv.defs.contains(sym), s"Missing MachineInt symbol $sym")
      assertEquals(env.kernelEnv.defs(sym).axiomsUsed, Set.empty[String])
    }
  }

  test("String.taut and AppIO.taut verify 0-axiom string utilities and real-world runnable AppIO") {
    val strEnv = checkStdlibFile("String.taut")
    assertEquals(strEnv.kernelEnv.allPartialDefs, Set.empty[String], "String.taut must be 100% total")
    for (sym <- List("parseBigInt", "strJoin", "strRepeat", "helloLenIs5", "parseValidInt")) {
      assert(strEnv.kernelEnv.defs.contains(sym), s"Missing String symbol $sym")
    }
    val appEnv = checkStdlibFile("AppIO.taut")
    assertEquals(appEnv.kernelEnv.allPartialDefs, Set.empty[String], "AppIO.taut must be 100% total")
    for (sym <- List("printLine", "readLine", "readFile", "writeFile", "getArgs", "bind", "runAppIO", "appIOLeftId")) {
      assert(appEnv.kernelEnv.defs.contains(sym), s"Missing AppIO symbol $sym")
    }
    val effEnv = checkStdlibFile("Effect.taut")
    assertEquals(effEnv.kernelEnv.allPartialDefs, Set.empty[String], "Effect.taut must be 100% total")
    for (sym <- List("printLine", "readFile", "writeFile", "raise", "liftEff", "handleFail", "runEffect", "fsWriteThenRead")) {
      assert(effEnv.kernelEnv.defs.contains(sym), s"Missing Effect symbol $sym")
    }
    val webEnv = checkStdlibFile("Web.taut")
    assertEquals(webEnv.kernelEnv.allPartialDefs, Set.empty[String], "Web.taut must be 100% total")
    val tempEnv = checkStdlibFile("Temporal.taut")
    assertEquals(tempEnv.kernelEnv.allPartialDefs, Set.empty[String], "Temporal.taut must be 100% total")
    for (sym <- List("Always", "Eventually", "Until", "Next", "safetyAlways", "responseSafety")) {
      assert(tempEnv.kernelEnv.defs.contains(sym), s"Missing Temporal symbol $sym")
    }
    val verifyEnv = checkStdlibFile("Verify.taut")
    assertEquals(verifyEnv.kernelEnv.allPartialDefs, Set.empty[String], "Verify.taut must be 100% total")
    for (sym <- List("foldLeft", "ForallList", "foldInvariant", "foldInvariantSimple", "sumBigInt", "sumBigIntNonNeg", "forallListMap", "forallListFilter", "forallListAppend")) {
      assert(verifyEnv.kernelEnv.defs.contains(sym), s"Missing Verify symbol $sym")
    }
    val resEnv = checkStdlibFile("Result.taut")
    assertEquals(resEnv.kernelEnv.allPartialDefs, Set.empty[String], "Result.taut must be 100% total")
    for (sym <- List("resMap", "resFlatMap", "resMapId", "resLeftId", "resRightId", "resAssoc")) {
      assert(resEnv.kernelEnv.defs.contains(sym), s"Missing Result symbol $sym")
    }
    val smEnv = checkStdlibFile("StrMap.taut")
    assertEquals(smEnv.kernelEnv.allPartialDefs, Set.empty[String], "StrMap.taut must be 100% total")
    for (sym <- List("strMapPut", "strMapGet", "strMapGetEmpty", "strMapGetPutSame", "strMapGetPutOther", "strMapGetRemoveSame")) {
      assert(smEnv.kernelEnv.defs.contains(sym), s"Missing StrMap symbol $sym")
    }
    val jsonEnv = checkStdlibFile("Json.taut")
    assertEquals(jsonEnv.kernelEnv.allPartialDefs, Set.empty[String], "Json.taut must be 100% total")
    for (sym <- List("jsonEncode", "jsonParse", "jGetStr", "jGetInt", "jGetObjConsSame", "jsonRoundTripObject", "jsonRoundTripArray")) {
      assert(jsonEnv.kernelEnv.defs.contains(sym), s"Missing Json symbol $sym")
    }
  }

  // Give each example its own timeout and report, including newly added modules.
  private val examples = Using.resource(Files.newDirectoryStream(Paths.get("examples"), "*.taut")) {
    _.iterator().asScala.filter(p => Files.isRegularFile(p)).toList.sortBy(_.getFileName.toString)
  }
  require(examples.nonEmpty, "No Tautic examples found")
  for (path <- examples) {
    val example = path.getFileName.toString
    // These use classical logic.
    val allowed = if (Set("ClassicalLogic.taut", "Numbers.taut")(example)) Set("funext", "propext", "choice") else Set.empty[String]
    test(s"$example verifies without unexpected axioms") {
      Elaborator.checkFile(path, ElabEnv(searchPaths = searchPaths)) match {
        case Left(diag) =>
          fail(s"Example '$example' failed verification:\n${diag.formatHuman(Some(Files.readString(path)))}")
        case Right(env) =>
          assertEquals(env.kernelEnv.allAxiomsUsed, allowed, s"Example '$example' uses other axioms")
      }
    }
  }
}
