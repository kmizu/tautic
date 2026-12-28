package tautic.tactic

import java.util.IdentityHashMap
import scala.collection.mutable
import tautic.kernel.Term

/**
 * Numbers for terms. Two terms have the same number if they differ only in the names of bound variables, so comparing
 * them costs nothing once they are in the table, and a term with `n` parts takes time in proportion to `n` to add.
 */
private[tactic] final class TermTable {
  import TermTable.*

  private val numbers = mutable.HashMap.empty[Node, Int]
  private val nodes = mutable.ArrayBuffer.empty[Node]
  private val terms = mutable.ArrayBuffer.empty[Term]
  private val known = new IdentityHashMap[Term, Integer]

  def term(n: Int): Term = terms(n)
  def node(n: Int): Node = nodes(n)

  def number(t: Term): Int = {
    val before = known.get(t)
    if (before != null) before.intValue
    else {
      val node = Node(label(t), parts(t).map(number))
      val n = numbers.getOrElseUpdate(node, {
        nodes += node
        terms += t
        nodes.length - 1
      })
      known.put(t, n)
      n
    }
  }
}

private[tactic] object TermTable {
  /** A term without its parts, and the numbers of the parts. */
  final case class Node(label: Any, parts: List[Int]) {
    override val hashCode: Int = label.hashCode * 31 + parts.hashCode
  }

  /** The parts of a term, in the order in which `Matching.children` visits them. */
  def parts(t: Term): List[Term] = {
    val out = List.newBuilder[Term]
    Matching.children(t)((c, _) => out += c)
    out.result()
  }

  private def label(t: Term): Any = t match {
    case Term.App(_, _) => "App"
    case Term.Pi(_, _, _) => "Pi"
    case Term.Lam(_, _, _) => "Lam"
    case Term.Let(_, _, _, _) => "Let"
    case Term.Match(ind, ps, _, _, brs) => ("Match", ind, ps.length, brs.map(b => (b.ctorName, b.arity)))
    case Term.Fix(_, at, _, _) => ("Fix", at)
    case Term.MutualFix(ds, i) => ("MutualFix", i, ds.map(_.recArgIdx))
    case Term.ZOp(op, _) => op
    case Term.StrOp(op, _) => op
    case Term.ZFarkas(_, w1, w2) => ("ZFarkas", w1.map(_.weight), w2.map(_.weight))
    case leaf => leaf
  }
}
