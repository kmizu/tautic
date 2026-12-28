package tautic.util

/** Source positions of the nodes of a program, from core terms to the code given to a backend.
  *
  * The kernel's terms have no positions, so this is a table on the side, keyed by identity.
  * It never changes what is accepted. A node without an entry belongs to the closest node
  * around it that has one. */
final class Positions {
  private val spans = java.util.IdentityHashMap[AnyRef, Span]()

  def apply(node: AnyRef): Option[Span] = Option(spans.get(node)).filterNot(_ eq Span.synthetic)

  /** The first, innermost position wins. A node shared by unrelated places has none. */
  def record(node: AnyRef, span: Span): Unit = if (span ne Span.synthetic) {
    val old = spans.putIfAbsent(node, span)
    if (old != null && !(old.file == span.file && span.start.offset <= old.start.offset && old.end.offset <= span.end.offset))
      spans.put(node, Span.synthetic)
  }

  /** The same positions in a table of its own. */
  private[tautic] def snapshot: Positions = {
    val result = new Positions
    result.spans.putAll(spans)
    result
  }

  def copy(from: AnyRef, to: AnyRef): Unit = if (from ne to) apply(from).foreach(spans.putIfAbsent(to, _))
}
