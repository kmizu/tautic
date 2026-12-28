package tautic.syntax

/** The operators of the language. A file cannot add to them, so it can be parsed without its imports. */
private[syntax] object SymbolOperators {
  import TokenKind.*

  val builtins: Map[String, TokenKind] = Map(
    "===" -> EqEqEq, "!==" -> BangEqEq, "=>" -> FatArrow, "->" -> ThinArrow, "<-" -> LeftArrow,
    "==" -> EqEq, "!=" -> BangEq, "<=" -> LtEq, ">=" -> GtEq, "/\\" -> LogicAnd, "\\/" -> LogicOr,
    "&&" -> AmpAmp, "||" -> PipePipe, "|>" -> PipeGt, "::" -> ColonColon, "++" -> PlusPlus,
    "|" -> Pipe, ":" -> Colon, "=" -> Eq, "<" -> Lt, ">" -> Gt, "+" -> Plus, "-" -> Minus,
    "*" -> Star, "/" -> Slash, "%" -> Percent, "!" -> Bang, "~" -> Tilde, "?" -> Hole(None),
    "∧" -> Ident("and"), "∨" -> Ident("or"), "¬" -> Ident("not"), "∀" -> KwForall, "∃" -> KwExists,
    "→" -> FatArrow, "≤" -> LtEq, "≥" -> GtEq, "≠" -> BangEqEq
  )
  private val longestFirst = builtins.toList.sortBy(-_._1.length)

  def isChar(cp: Int): Boolean =
    if (cp < 128) "!#$%&*+-/:<=>?@\\^|~".indexOf(cp) >= 0
    else Character.getType(cp) match {
      case Character.MATH_SYMBOL | Character.OTHER_SYMBOL | Character.CURRENCY_SYMBOL |
           Character.MODIFIER_SYMBOL => true
      case _ => false
    }

  /** The longest operator at `offset`. */
  def at(source: String, offset: Int): Option[(String, TokenKind)] =
    longestFirst.find(p => source.startsWith(p._1, offset))
}
