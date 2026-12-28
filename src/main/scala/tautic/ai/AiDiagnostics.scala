package tautic.ai

import tautic.elab.ElabEnv
import tautic.kernel.*
import tautic.tactic.{ProofGoal, ProofSearch}
import tautic.util.Json

/**
 * Compact, structured diagnostics & AST diff helpers built specifically for AI agents.
 * Prevents multi-kilobyte Pretty-print walls and pinpoints exact subterm mismatches and stuck scrutinees.
 */
object AiDiagnostics {

  def compactShow(term: Term, names: List[String], maxChars: Int = 360): String = {
    val full = Pretty.show(term, names)
    if (full.length <= maxChars) full
    else full.take(maxChars - 3) + "..."
  }

  /** Locate the smallest subterm pair `(expectedSub, foundSub)` where two terms diverge. */
  def minimalDiff(expected: Term, found: Term, names: List[String]): Option[(String, String)] = {
    if (Term.alphaEq(expected, found)) return None
    (expected, found) match {
      case (Term.App(f1, a1), Term.App(f2, a2)) =>
        minimalDiff(f1, f2, names).orElse(minimalDiff(a1, a2, names)).orElse(
          Some((compactShow(expected, names, 160), compactShow(found, names, 160)))
        )
      case (Term.ZOp(op1, as1), Term.ZOp(op2, as2)) if op1 == op2 && as1.length == as2.length =>
        as1.zip(as2).iterator.flatMap { case (a, b) => minimalDiff(a, b, names) }.nextOption().orElse(
          Some((compactShow(expected, names, 160), compactShow(found, names, 160)))
        )
      case (Term.StrOp(op1, as1), Term.StrOp(op2, as2)) if op1 == op2 && as1.length == as2.length =>
        as1.zip(as2).iterator.flatMap { case (a, b) => minimalDiff(a, b, names) }.nextOption().orElse(
          Some((compactShow(expected, names, 160), compactShow(found, names, 160)))
        )
      case (Term.Pi(n, d1, c1), Term.Pi(_, d2, c2)) =>
        minimalDiff(d1, d2, names).orElse(minimalDiff(c1, c2, n :: names)).orElse(
          Some((compactShow(expected, names, 160), compactShow(found, names, 160)))
        )
      case (Term.Lam(n, d1, b1), Term.Lam(_, d2, b2)) =>
        minimalDiff(d1, d2, names).orElse(minimalDiff(b1, b2, n :: names)).orElse(
          Some((compactShow(expected, names, 160), compactShow(found, names, 160)))
        )
      case (Term.Match(i1, _, _, s1, br1), Term.Match(i2, _, _, s2, br2)) if i1 == i2 && br1.length == br2.length =>
        minimalDiff(s1, s2, names).orElse {
          br1.zip(br2).iterator.flatMap { case (b1, b2) =>
            minimalDiff(b1.body, b2.body, b1.fieldNames.reverse ++ names)
          }.nextOption()
        }.orElse(
          Some((compactShow(expected, names, 160), compactShow(found, names, 160)))
        )
      case _ =>
        Some((compactShow(expected, names, 160), compactShow(found, names, 160)))
    }
  }

  /** Collect human/AI-readable descriptions of stuck `Match` scrutinees or opaque calls in a term. */
  def collectStuckTerms(kernelEnv: KernelEnv, term: Term, names: List[String], maxItems: Int = 6): List[String] = {
    val found = scala.collection.mutable.LinkedHashSet.empty[String]
    def walk(t: Term, bindNames: List[String]): Unit = {
      if (found.size >= maxItems) return
      t match {
        case Term.Match(_, _, _, scrut, _) =>
          walk(scrut, bindNames)
          found += compactShow(scrut, bindNames, 100)
        case Term.App(f, a) =>
          Term.splitApps(t) match {
            case (Term.Const(c), _) if kernelEnv.defs.get(c).exists(d => d.groundOnly || !d.transparent) =>
              found += s"contract:$c(...)"
            case _ =>
              walk(f, bindNames)
              walk(a, bindNames)
          }
        case Term.ZOp(_, args)   => args.foreach(walk(_, bindNames))
        case Term.StrOp(_, args) => args.foreach(walk(_, bindNames))
        case Term.Pi(n, d, c)    => walk(d, bindNames); walk(c, n :: bindNames)
        case Term.Lam(n, d, b)   => walk(d, bindNames); walk(b, n :: bindNames)
        case Term.Let(n, ty, v, b) => walk(ty, bindNames); walk(v, bindNames); walk(b, n :: bindNames)
        case _                   => ()
      }
    }
    walk(term, names)
    found.toList
  }

  /** `searched` says that `verify` has failed on the goal and that no counterexample was found. */
  def diagnoseGoal(env: ElabEnv, goal: ProofGoal, searched: Boolean = false): Json = {
    val normTarget =
      try NbE.normalize(env.kernelEnv, goal.localCtx, goal.targetType)
      catch { case _: Throwable => goal.targetType }
    val counterexample = if (searched) None else CounterexampleFinder.falsify(env.kernelEnv, goal.localCtx, goal.targetType)
    val stuck = collectStuckTerms(env.kernelEnv, normTarget, goal.localCtx.names)
    val suggestions = ProofSearch.suggest(env, goal, searched).map(_.toJson)
    val status = if (counterexample.isDefined) "REFUTED" else "UNPROVED"
    Json.obj(
      "status" -> Json.Str(status),
      "goalId" -> Json.Num(goal.goalId),
      "label" -> Json.Str(goal.label),
      "goalShape" -> Json.Str(goal.goalShape(env.kernelEnv)),
      "target" -> Json.Str(compactShow(normTarget, goal.localCtx.names, 360)),
      "stuckOn" -> Json.Arr(stuck.map(Json.Str(_))),
      "counterexample" -> counterexample.map(_.toJson).getOrElse(Json.Null),
      "suggestions" -> Json.Arr(suggestions)
    )
  }
}
