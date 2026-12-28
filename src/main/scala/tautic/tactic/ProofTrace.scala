package tautic.tactic

import scala.collection.mutable.ArrayBuffer
import tautic.elab.ElabEnv
import tautic.syntax.{SurfaceExpr, TacticStmt}
import tautic.util.{Diagnostic, Span}

/** Optional, per-buffer observation of source tactics. */
final class ProofTrace(val file: String) {
  import ProofTrace.*
  private val blocks = ArrayBuffer.empty[Block]
  private var active: Option[Block] = None

  private[tactic] def recordChildren(block: Option[Block], id: Int, goals: List[ProofGoal]): Unit =
    block.orElse(active).foreach(_.outputs(id) = goals.map(_.goalId))

  private[tactic] def within[A](b: Option[Block])(run: => A): A = {
    val outer = active
    active = b.orElse(outer)
    try run finally active = outer
  }

  private val termHoles = ArrayBuffer.empty[(Span, Snapshot)]

  def recordHole(span: Span, env: ElabEnv, state: ProofState): Unit =
    if (span.file == file) termHoles += ((span, snapshot(env, state)))

  def holes: Vector[(Span, Snapshot)] = termHoles.toVector

  def begin(scope: Span, env: ElabEnv, state: ProofState, inside: Option[Block]): Option[Block] = {
    Option.when(scope.file == file) {
      val parent = inside.orElse(active)
      val block = new Block(scope, snapshot(env, state), parent)
      parent.foreach(_.nested += block)
      blocks += block
      block
    }
  }

  def entries: Vector[Block] = blocks.toVector

  /** Returns an action that forgets everything recorded after this call. */
  def mark(): () => Unit = {
    val (blockCount, holeCount) = (blocks.size, termHoles.size)
    () => {
      blocks.takeInPlace(blockCount)
      termHoles.takeInPlace(holeCount)
    }
  }
}

object ProofTrace {
  final case class Snapshot(env: ElabEnv, state: ProofState) {
    def goals: List[ProofGoal] = state.openGoals
    def provisional: Boolean = state.usedSorry
  }
  def snapshot(env: ElabEnv, state: ProofState): Snapshot =
    Snapshot(env.copy(proofTrace = None), state)

  private def head(e: SurfaceExpr): String = e match {
    case SurfaceExpr.VarExpr(n, _) => " " + n
    case SurfaceExpr.CallExpr(f, _, _) => head(f)
    case SurfaceExpr.TypeAppExpr(f, _, _) => head(f)
    case SurfaceExpr.UsingExpr(f, _, _) => head(f)
    case _ => ""
  }
  private def label(t: TacticStmt): String = t match {
    case TacticStmt.Intro(ns, _) => "intro " + ns.mkString(", ")
    case TacticStmt.Exact(e, _) => "exact" + head(e)
    case TacticStmt.Apply(e, _) => "apply" + head(e)
    case TacticStmt.Refine(e, _) => "refine" + head(e)
    case TacticStmt.Rewrite(es, _, _, _) => "rewrite" + es.map(head).mkString
    case TacticStmt.LeftBranch(_) => "left"
    case TacticStmt.RightBranch(_) => "right"
    case TacticStmt.ExistsWitness(_, _) => "exists"
    case TacticStmt.Hole(_, _) => "?"
    case _ => t.productPrefix.head.toLower.toString + t.productPrefix.tail
  }
  final case class Step(span: Span, before: Snapshot, after: Either[Diagnostic, Snapshot],
                        rule: String, branches: List[Block], outputs: Map[Int, List[Int]], stmt: TacticStmt) {
    /** What the tactic did to the proof. */
    def moves: List[Refinement] = after.toOption.toList.flatMap(_.state.movesSince(before.state))
  }
  final class Block(val span: Span, val initial: Snapshot, val parent: Option[Block]) {
    private[tactic] val nested = ArrayBuffer.empty[Block]
    private[tactic] val outputs = scala.collection.mutable.Map.empty[Int, List[Int]]
    val steps = ArrayBuffer.empty[Step]
    def record(stmt: TacticStmt, result: Either[Diagnostic, (ElabEnv, ProofState)]): Unit = {
      val before = steps.lastOption.flatMap(_.after.toOption).getOrElse(initial)
      steps += Step(stmt.span, before, result.map((env, state) => snapshot(env, state)),
        label(stmt), nested.toList, outputs.toMap, stmt)
      nested.clear()
      outputs.clear()
    }
  }
}
