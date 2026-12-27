package tautic.lsp

private[tautic] object Comments {
  /** The line comments directly above line `line` (from 0), below any blank line. Annotations may stand between. */
  def above(text: String, line: Int): Option[String] = {
    val lines = text.linesIterator.take(line).toVector.reverseIterator.map(_.trim)
      .dropWhile(l => l.startsWith("@")).takeWhile(_.startsWith("//")).toList.reverse
      .map(_.dropWhile(_ == '/').trim).filterNot(l => l.nonEmpty && l.forall(c => "=-*#".contains(c)))
    Option.when(lines.exists(_.nonEmpty))(lines.mkString("\n").trim)
  }
}
