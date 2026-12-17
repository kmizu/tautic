package tautic.tactic

import scala.collection.mutable.ArrayBuffer
import tautic.elab.ElabEnv
import tautic.util.{Diagnostic, Span}

/** Optional, per-buffer observation of source tactics. Never retain reconstruction closures. */
final class ProofTrace(val file: String) {
  import ProofTrace.*
  private val blocks = ArrayBuffer.empty[Block]

  private val termHoles = ArrayBuffer.empty[(Span, Snapshot)]

  def recordHole(span: Span, env: ElabEnv, state: ProofState): Unit =
    if (span.file == file) termHoles += ((span, snapshot(env, state)))

  def holes: Vector[(Span, Snapshot)] = termHoles.toVector

  def begin(scope: Span, env: ElabEnv, state: ProofState): Option[Block] = {
    Option.when(scope.file == file) {
      val block = new Block(scope, snapshot(env, state))
      blocks += block
      block
    }
  }

  def entries: Vector[Block] = blocks.toVector
}

object ProofTrace {
  final case class Snapshot(env: ElabEnv, goals: List[ProofGoal], provisional: Boolean)
  def snapshot(env: ElabEnv, state: ProofState): Snapshot =
    Snapshot(env.copy(proofTrace = None), state.openGoals, state.usedSorry)

  final case class Step(span: Span, before: Snapshot, after: Either[Diagnostic, Snapshot])
  final class Block(val span: Span, val initial: Snapshot) {
    val steps = ArrayBuffer.empty[Step]
    def record(span: Span, result: Either[Diagnostic, (ElabEnv, ProofState)]): Unit = {
      val before = steps.lastOption.flatMap(_.after.toOption).getOrElse(initial)
      steps += Step(span, before, result.map((env, state) => snapshot(env, state)))
    }
  }
}
