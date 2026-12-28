package tautic.ai

import java.nio.file.Path
import scala.util.boundary
import scala.util.boundary.break
import tautic.elab.{ElabEnv, Elaborator, HoleInfo}
import tautic.kernel.*
import tautic.syntax.{SurfaceExpr, TacticStmt}
import tautic.tactic.{ProofGoal, ProofState, Tactics}
import tautic.util.{Diagnostic, Json, Span}

final case class HoleSynthResult(
  name: String,
  span: Span,
  status: String, // "VERIFIED", "REFUTED", "UNPROVED"
  synthesizedExpr: Option[String],   // e.g. "verify" or "verify { induct(xs) }"
  synthesizedTactic: Option[String], // e.g. "auto_verify" or "induct(xs) <;> auto_verify"
  counterexample: Option[Counterexample],
  diagnosis: Option[Json]
) {
  def toJson: Json = Json.obj(
    "name" -> Json.Str(name),
    "span" -> span.toJson,
    "status" -> Json.Str(status),
    "synthesizedTactic" -> synthesizedExpr.map(Json.Str(_)).getOrElse(Json.Null),
    "inlineTactic" -> synthesizedTactic.map(Json.Str(_)).getOrElse(Json.Null),
    "counterexample" -> counterexample.map(_.toJson).getOrElse(Json.Null),
    "diagnosis" -> diagnosis.getOrElse(Json.Null)
  )
}

final case class SynthReport(
  results: List[HoleSynthResult],
  patchedSource: Option[String],
  patchedCount: Int,
  verifiedAfterPatch: Boolean,
  patchError: Option[String]
) {
  def toJson: Json = Json.obj(
    "ok" -> Json.Bool(true),
    "patchedCount" -> Json.Num(patchedCount),
    "verifiedAfterPatch" -> Json.Bool(verifiedAfterPatch),
    "patchError" -> patchError.map(Json.Str(_)).getOrElse(Json.Null),
    "results" -> Json.Arr(results.map(_.toJson))
  )
}

/**
 * Multi-strategy proof hole synthesizer and verified in-place source patcher.
 * Powers `tautic synth <file> [--write] [--json]` and ProofSession `synthHoles`.
 */
object HoleSynthesizer {

  def synthesizeSource(
    fileName: String,
    source: String,
    searchPaths: List[Path],
    strict: Boolean = true
  ): Either[Diagnostic, SynthReport] = {
    val initialEnv = ElabEnv(searchPaths = searchPaths, holeCollectionMode = true)
    Elaborator.checkSource(fileName, source, initialEnv).map { env =>
      val results = env.holes.zipWithIndex.map { case (h, idx) =>
        synthesizeOne(env, h, idx)
      }
      val verifiedHoles = results.filter(_.status == "VERIFIED")
      if (verifiedHoles.isEmpty) {
        SynthReport(results, None, 0, verifiedAfterPatch = false, patchError = None)
      } else {
        val (patched, count) = applyPatches(source, verifiedHoles)
        if (count == 0) {
          SynthReport(results, None, 0, verifiedAfterPatch = false, patchError = None)
        } else {
          // Re-verify the patched file through the Trusted Kernel!
          val hasRemainingHoles = results.exists(_.status != "VERIFIED")
          val recheckEnv = ElabEnv(searchPaths = searchPaths, holeCollectionMode = hasRemainingHoles)
          Elaborator.checkSource(fileName, patched, recheckEnv) match {
            case Left(diag) =>
              SynthReport(results, Some(patched), count, verifiedAfterPatch = false, patchError = Some(s"${diag.code}: ${diag.message}"))
            case Right(checked) =>
              if (strict && checked.kernelEnv.allAxiomsUsed.nonEmpty) {
                SynthReport(
                  results,
                  Some(patched),
                  count,
                  verifiedAfterPatch = false,
                  patchError = Some(s"Strict mode violation: axioms used: ${tautic.syntax.LocalNames.shown(checked.kernelEnv.allAxiomsUsed).mkString(", ")}")
                )
              } else {
                SynthReport(results, Some(patched), count, verifiedAfterPatch = true, patchError = None)
              }
          }
        }
      }
    }
  }

  private def synthesizeOne(env: ElabEnv, h: HoleInfo, idx: Int): HoleSynthResult = boundary {
    val holeName = h.name.getOrElse(s"hole_$idx")
    val goal = ProofGoal(idx, holeName, h.localCtx, h.expectedType)

    // Strategy 1: direct `auto_verify`
    Tactics.tryAutoVerify(env, h.localCtx, h.expectedType, h.span) match {
      case Right(_) =>
        break(HoleSynthResult(holeName, h.span, "VERIFIED", Some("verify"), Some("auto_verify"), None, None))
      case Left(_) => ()
    }

    // Strategy 2: explicit smart induction on any recursive inductive variable in scope
    val indVars = h.localCtx.entries.flatMap { entry =>
      val (hd, _) = Term.splitApps(NbE.normalize(env.kernelEnv, h.localCtx, entry.ty))
      hd match {
        case Term.Ind(indName) =>
          env.kernelEnv.inductives.get(indName).filter { ind =>
            ind.numIndices == 0 && ind.sort != Sort.Prop && ind.name != "Bool" &&
              ind.constructors.exists(c => c.fields.exists(f => Term.mentionsInd(f.ty, indName)))
          }.map(_ => entry.name)
        case _ => None
      }
    }.distinct.take(4)

    for (vName <- indVars) {
      val initState = ProofState.initial(h.localCtx, h.expectedType, label = holeName)
      val script = List(
        TacticStmt.SmartInduction(SurfaceExpr.VarExpr(vName, h.span), h.span),
        TacticStmt.AllGoals(List(TacticStmt.AutoVerify(Nil, None, h.span)), h.span)
      )
      Tactics.runScript(env, initState, script) match {
        case Right((_, st)) if st.isSolved =>
          break(
            HoleSynthResult(
              holeName,
              h.span,
              "VERIFIED",
              Some(s"verify { induct($vName) }"),
              Some(s"induct($vName) <;> auto_verify"),
              None,
              None
            )
          )
        case _ => ()
      }
    }

    // Strategy 3: Falsify with CounterexampleFinder or diagnose
    CounterexampleFinder.falsify(env.kernelEnv, h.localCtx, h.expectedType) match {
      case Some(ce) =>
        HoleSynthResult(holeName, h.span, "REFUTED", None, None, Some(ce), None)
      case None =>
        HoleSynthResult(holeName, h.span, "UNPROVED", None, None, None, Some(AiDiagnostics.diagnoseGoal(env, goal)))
    }
  }

  private def lineColToOffset(source: String, line: Int, col: Int): Option[Int] = {
    if (line < 1 || col < 1) return None
    var curLine = 1
    var idx = 0
    val len = source.length
    while (curLine < line && idx < len) {
      if (source.charAt(idx) == '\n') curLine += 1
      idx += 1
    }
    if (curLine != line) return None
    val target = idx + (col - 1)
    if (target < 0 || target > len) None else Some(target)
  }

  private def expandSurroundingByBlock(source: String, startOff: Int, endOff: Int): Option[(Int, Int)] = {
    // Check if the hole is the sole token inside `by { ... }`
    var left = startOff - 1
    while (left >= 0 && source.charAt(left).isWhitespace) left -= 1
    if (left < 0 || source.charAt(left) != '{') return None
    left -= 1
    while (left >= 0 && source.charAt(left).isWhitespace) left -= 1
    if (left < 1 || source.substring(left - 1, left + 1) != "by") return None
    val byStart = left - 1
    if (byStart > 0 && (source.charAt(byStart - 1).isLetterOrDigit || source.charAt(byStart - 1) == '_')) return None

    var right = endOff
    while (right < source.length && source.charAt(right).isWhitespace) right += 1
    if (right >= source.length || source.charAt(right) != '}') return None
    Some((byStart, right + 1))
  }

  private def applyPatches(source: String, verified: List[HoleSynthResult]): (String, Int) = {
    val edits = verified.flatMap { r =>
      for {
        sOff <- lineColToOffset(source, r.span.start.line, r.span.start.col)
        eOff <- lineColToOffset(source, r.span.end.line, r.span.end.col)
        if eOff > sOff
      } yield {
        expandSurroundingByBlock(source, sOff, eOff) match {
          case Some((byS, byE)) =>
            (byS, byE, r.synthesizedExpr.getOrElse("verify"))
          case None =>
            (sOff, eOff, r.synthesizedTactic.getOrElse("auto_verify"))
        }
      }
    }

    // Sort descending by startOffset and drop overlapping edits
    val sorted = edits.sortBy(-_._1)
    var cur = source
    var lastStart = Int.MaxValue
    var applied = 0
    for ((s, e, rep) <- sorted) {
      if (e <= lastStart) {
        cur = cur.substring(0, s) + rep + cur.substring(e)
        lastStart = s
        applied += 1
      }
    }
    (cur, applied)
  }
}
