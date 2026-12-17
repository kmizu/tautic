package tautic.syntax

import tautic.util.{Diagnostic, Span}

/** A run is opaque to the header pass. Its meaning depends on the imports of the caller. */
private[syntax] object SymbolOperators {
  import TokenKind.*

  val builtins: Map[String, TokenKind] = Map(
    "===" -> EqEqEq, "!==" -> BangEqEq, "=>" -> FatArrow, "->" -> ThinArrow, "<-" -> LeftArrow,
    "==" -> EqEq, "!=" -> BangEq, "<=" -> LtEq, ">=" -> GtEq, "/\\" -> LogicAnd, "\\/" -> LogicOr,
    "&&" -> AmpAmp, "||" -> PipePipe, "|>" -> PipeGt, "::" -> ColonColon, "++" -> PlusPlus,
    "|" -> Pipe, ":" -> Colon, "=" -> Eq, "<" -> Lt, ">" -> Gt, "+" -> Plus, "-" -> Minus,
    "*" -> Star, "/" -> Slash, "%" -> Percent, "!" -> Bang, "~" -> Tilde, "?" -> Hole(None)
  )

  def isChar(cp: Int): Boolean =
    if (cp < 128) "!#$%&*+-/:<=>?@\\^|~".indexOf(cp) >= 0
    else Character.getType(cp) match {
      case Character.MATH_SYMBOL | Character.OTHER_SYMBOL | Character.CURRENCY_SYMBOL |
           Character.MODIFIER_SYMBOL => true
      case _ => false
    }

  def resolve(tokens: Vector[Token], ops: Map[String, Operator]): Either[Diagnostic, Vector[Token]] = {
    if (!tokens.exists(_.kind.isInstanceOf[Symbols])) return Right(tokens)
    val custom = ops.valuesIterator.flatMap(op => op.symbol.map(_ -> SymbolRef(op.name)))
    val byStart = (builtins.iterator ++ custom).toList.groupBy(_._1.head)
      .view.mapValues(_.sortBy(p => -p._1.length)).toMap
    val out = Vector.newBuilder[Token]
    val it = tokens.iterator
    while (it.hasNext) {
      val token = it.next()
      token.kind match {
        case Symbols(run) =>
          val start = token.span.start
          def pos(i: Int) = start.copy(col = start.col + i, offset = start.offset + i)
          def span(i: Int, j: Int) = Span(token.span.file, pos(i), pos(j))
          var i = 0
          while (i < run.length) {
            byStart.getOrElse(run(i), Nil).find(p => run.startsWith(p._1, i)) match {
              case Some((name, kind)) =>
                out += Token(kind, span(i, i + name.length))
                i += name.length
              case None =>
                val end = i + Character.charCount(run.codePointAt(i))
                return Left(Diagnostic(Diagnostic.Severity.Error, "P089",
                  s"Unknown operator in '$run'. Declare it with prefix or infix, or import it", span(i, end)))
            }
          }
        case _ => out += token
      }
    }
    Right(out.result())
  }
}
