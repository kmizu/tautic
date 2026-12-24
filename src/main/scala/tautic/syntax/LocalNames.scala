package tautic.syntax

import tautic.util.Diagnostic

/** Names that one file spells differently from the global environment.
  *
  * A private declaration gets a global name that no source text can spell, so other files
  * neither see it nor collide with it. An import alias is another spelling of its module.
  */
private[tautic] final case class LocalNames(owner: String, hidden: Set[String], aliases: Map[String, String]) {
  import TokenKind.*

  def isEmpty: Boolean = hidden.isEmpty && aliases.isEmpty
  def global(name: String): String = if (hidden(name)) LocalNames.global(name, owner) else name

  def resolve(tokens: Vector[Token]): Vector[Token] =
    if (isEmpty) tokens
    else tokens.indices.iterator.map { i =>
      def kind(j: Int): TokenKind = if (j >= 0 && j < tokens.length) tokens(j).kind else Eof
      val token = tokens(i)
      token.kind match {
        case Ident(n) if kind(i - 1) != Dot && kind(i + 1) == Dot && aliases.contains(n) =>
          token.copy(kind = Ident(aliases(n)))
        // `x.size` may be a field of an imported type. `x.size(y)` calls a function.
        case Ident(n) if hidden(n) && (kind(i - 1) != Dot || kind(i + 1) == LParen || kind(i - 2) == Ident(owner)) =>
          token.copy(kind = Ident(global(n)))
        case _ => token
      }
    }.toVector
}

object LocalNames {
  private[tautic] val none = LocalNames("", Set.empty, Map.empty)
  private val Marker = "$private$"

  private def global(name: String, owner: String): String =
    name + Marker + owner.map(c => if (c.isLetterOrDigit) c else '_')

  def isPrivate(name: String): Boolean = name.contains(Marker)

  /** The source spelling, also inside a longer text such as a goal. */
  def readable(text: String): String = {
    // Without a regular expression, since the browser build lacks Unicode classes.
    val at = text.indexOf(Marker)
    if (at < 0) text
    else text.take(at) + readable(text.drop(at + Marker.length).dropWhile(c => c.isLetterOrDigit || c == '_'))
  }

  def readable(d: Diagnostic): Diagnostic =
    d.copy(message = readable(d.message), hint = d.hint.map(readable), expected = d.expected.map(readable),
      found = d.found.map(readable))
}
