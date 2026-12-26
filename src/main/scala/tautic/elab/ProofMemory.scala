package tautic.elab

import scala.util.control.ControlThrowable
import tautic.kernel.Term

/**
 * Remembers which properties of imported files were proved before.
 *
 * `history` stands for everything that was read so far, in order. The elaborator is deterministic, so the same
 * history leads to the same declarations. A property is recalled only if its statement is the same as well.
 */
trait ProofMemory {
  /** The history after reading `text` for the module `key`. */
  def read(history: String, key: String, text: String): String
  /** The axioms of the property at `offset`, if it was proved with this history. */
  def recall(history: String, offset: Int, statement: Term): Option[Set[String]]
  def remember(history: String, offset: Int, statement: Term, axioms: Set[String]): Unit
}

object ProofMemory {
  /** The state for one place in the program. Only imported files are remembered. */
  final case class At(memory: ProofMemory, history: String = "", imported: Boolean = false) {
    def enter(key: String, text: String): At = At(memory, memory.read(history, key, text), imported = true)
    def recall(offset: Int, statement: Term): Option[Set[String]] =
      if (imported) memory.recall(history, offset, statement) else None
    // A proof with `sorry` also reports a hole, so it has to run every time.
    def remember(offset: Int, statement: Term, axioms: Set[String]): Unit =
      if (imported && !axioms.exists(_.startsWith("$"))) memory.remember(history, offset, statement, axioms)
  }

  /** Thrown when the proof itself is needed and not only the fact. The check has to run again without the memory. */
  object ProofNeeded extends ControlThrowable
}
