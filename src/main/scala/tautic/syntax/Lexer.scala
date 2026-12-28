package tautic.syntax

import tautic.util.{Diagnostic, Pos, Span}

/**
 * Completely whitespace- and indentation-insensitive lexer for Tautic's
 * Scala 3 brace-delimited syntax.
 */
object Lexer {

  private[tautic] val Keywords: Map[String, TokenKind] = Map(
    "object"    -> TokenKind.KwObject,
    "import"    -> TokenKind.KwImport,
    "enum"      -> TokenKind.KwEnum,
    "case"      -> TokenKind.KwCase,
    "class"     -> TokenKind.KwClass,
    "def"            -> TokenKind.KwDef,
    "partial"        -> TokenKind.KwPartial,
    "mutual"         -> TokenKind.KwMutual,
    "termination_by" -> TokenKind.KwTerminationBy,
    "decreasing_by"  -> TokenKind.KwDecreasingBy,
    "val"            -> TokenKind.KwVal,
    "property"   -> TokenKind.KwProperty,
    "spec"     -> TokenKind.KwSpec,
    "axiom"     -> TokenKind.KwAxiom,
    "match"     -> TokenKind.KwMatch,
    "if"        -> TokenKind.KwIf,
    "else"      -> TokenKind.KwElse,
    "by"        -> TokenKind.KwBy,
    "calc"      -> TokenKind.KwCalc,
    "forall"    -> TokenKind.KwForall,
    "exists"    -> TokenKind.KwExists,
    "returning" -> TokenKind.KwReturning,
    "sorry"     -> TokenKind.KwSorry,
    "true"      -> TokenKind.KwTrue,
    "false"     -> TokenKind.KwFalse,
    "Prop"      -> TokenKind.KwProp,
    "Type"      -> TokenKind.KwType
  )

  def tokenize(file: String, source: String): Either[Diagnostic, Vector[Token]] = {
    val tokens = Vector.newBuilder[Token]
    val length = source.length
    var offset = 0
    var line = 1
    var col = 1

    def currentPos: Pos = Pos(line, col, offset)

    def advance(): Char = {
      val ch = source.charAt(offset)
      offset += 1
      if (ch == '\n') {
        line += 1
        col = 1
      } else {
        col += 1
      }
      ch
    }

    def peek(delta: Int = 0): Char =
      if (offset + delta < length) source.charAt(offset + delta) else '\u0000'

    def matches(str: String): Boolean =
      source.startsWith(str, offset)

    def skipWhitespaceAndComments(): Either[Diagnostic, Unit] = {
      var continuing = true
      while (continuing && offset < length) {
        val ch = peek()
        if (ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n') {
          advance()
        } else if (matches("//")) {
          while (offset < length && peek() != '\n') advance()
        } else if (matches("/*")) {
          val commentStart = currentPos
          advance(); advance()
          var nesting = 1
          while (offset < length && nesting > 0) {
            if (matches("/*")) {
              advance(); advance(); nesting += 1
            } else if (matches("*/")) {
              advance(); advance(); nesting -= 1
            } else {
              advance()
            }
          }
          if (nesting > 0) {
            return Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                "L001",
                "Unterminated block comment",
                Span(file, commentStart, currentPos)
              )
            )
          }
        } else {
          continuing = false
        }
      }
      Right(())
    }

    def isIdentStart(ch: Char): Boolean = ch.isLetter || ch == '_'
    def isIdentPart(ch: Char): Boolean = ch.isLetterOrDigit || ch == '_' || ch == '\''

    def startsNamedToken: Boolean = "?#@".contains(peek()) && isIdentStart(peek(1))

    def readSymbols(): TokenKind = {
      val from = offset
      def consumeSymbol(): Unit = {
        if (Character.charCount(source.codePointAt(offset)) == 2) advance()
        advance()
      }
      consumeSymbol()
      // Preserve adjacent comments, tactics and named holes (x+?h). Repeated
      // sigils such as ?? and @@ can still be operators immediately before x.
      while (offset < length && SymbolOperators.isChar(source.codePointAt(offset)) &&
          !matches("//") && !matches("/*") && !matches("<;>") &&
          !(startsNamedToken && source.charAt(offset - 1) != peek())) consumeSymbol()
      val run = source.substring(from, offset)
      SymbolOperators.builtins.getOrElse(run, TokenKind.Symbols(run))
    }

    while (offset < length) {
      skipWhitespaceAndComments() match {
        case Left(err) => return Left(err)
        case Right(()) => ()
      }
      if (offset < length) {
        val startPos = currentPos
        val ch = peek()

        val kindOpt: Either[Diagnostic, TokenKind] =
          if (matches("<;>")) { advance(); advance(); advance(); Right(TokenKind.SeqAll) }
          else if (SymbolOperators.isChar(source.codePointAt(offset)) && !startsNamedToken)
            Right(readSymbols())
          else if (ch == '(') { advance(); Right(TokenKind.LParen) }
          else if (ch == ')') { advance(); Right(TokenKind.RParen) }
          else if (ch == '{') { advance(); Right(TokenKind.LBrace) }
          else if (ch == '}') { advance(); Right(TokenKind.RBrace) }
          else if (ch == '[') { advance(); Right(TokenKind.LBracket) }
          else if (ch == ']') { advance(); Right(TokenKind.RBracket) }
          else if (ch == ',') { advance(); Right(TokenKind.Comma) }
          else if (ch == ';') { advance(); Right(TokenKind.Semi) }
          else if (ch == '.') { advance(); Right(TokenKind.Dot) }
          else if (ch == 's' && offset + 1 < length && source.charAt(offset + 1) == '"') {
            advance() // consume 's'
            advance() // consume '"'
            val sb = new StringBuilder
            var closed = false
            var braceDepth = 0
            var errOpt: Option[Diagnostic] = None
            while (offset < length && !closed && errOpt.isEmpty) {
              val c = advance()
              if (c == '"' && braceDepth == 0) {
                closed = true
              } else if (c == '\\' && braceDepth == 0) {
                if (offset >= length) {
                  errOpt = Some(Diagnostic(Diagnostic.Severity.Error, "L006", "Unterminated escape sequence in interpolated string", Span(file, startPos, currentPos)))
                } else {
                  advance() match {
                    case 'n'  => sb.append('\n')
                    case 'r'  => sb.append('\r')
                    case 't'  => sb.append('\t')
                    case '\\' => sb.append('\\')
                    case '"'  => sb.append('"')
                    case '$'  => sb.append("$$")
                    case other =>
                      errOpt = Some(Diagnostic(Diagnostic.Severity.Error, "L006", s"Unknown string escape '\\$other'", Span(file, startPos, currentPos)))
                  }
                }
              } else if (c == '$' && braceDepth == 0 && offset < length && peek() == '{') {
                sb.append(c)
                sb.append(advance()) // '{'
                braceDepth = 1
              } else if (c == '{' && braceDepth > 0) {
                braceDepth += 1
                sb.append(c)
              } else if (c == '}' && braceDepth > 0) {
                braceDepth -= 1
                sb.append(c)
              } else if (c == '\n' && braceDepth == 0) {
                errOpt = Some(Diagnostic(Diagnostic.Severity.Error, "L006", "Unterminated interpolated string literal", Span(file, startPos, currentPos)))
              } else {
                sb.append(c)
              }
            }
            errOpt match {
              case Some(err) => Left(err)
              case None if !closed =>
                Left(Diagnostic(Diagnostic.Severity.Error, "L006", "Unterminated interpolated string literal", Span(file, startPos, currentPos)))
              case None =>
                Right(TokenKind.InterpStr(sb.toString))
            }
          } else if (ch == '"') {
            advance()
            val sb = new StringBuilder
            var closed = false
            var errOpt: Option[Diagnostic] = None
            while (offset < length && !closed && errOpt.isEmpty) {
              val c = advance()
              if (c == '"') {
                closed = true
              } else if (c == '\\') {
                if (offset >= length) {
                  errOpt = Some(Diagnostic(Diagnostic.Severity.Error, "L006", "Unterminated escape sequence in string literal", Span(file, startPos, currentPos)))
                } else {
                  advance() match {
                    case 'n'  => sb.append('\n')
                    case 'r'  => sb.append('\r')
                    case 't'  => sb.append('\t')
                    case '\\' => sb.append('\\')
                    case '"'  => sb.append('"')
                    case other =>
                      errOpt = Some(Diagnostic(Diagnostic.Severity.Error, "L006", s"Unknown string escape '\\$other'", Span(file, startPos, currentPos)))
                  }
                }
              } else if (c == '\n') {
                errOpt = Some(Diagnostic(Diagnostic.Severity.Error, "L006", "Unterminated string literal", Span(file, startPos, currentPos)))
              } else {
                sb.append(c)
              }
            }
            errOpt match {
              case Some(err) => Left(err)
              case None if !closed =>
                Left(Diagnostic(Diagnostic.Severity.Error, "L006", "Unterminated string literal", Span(file, startPos, currentPos)))
              case None =>
                Right(TokenKind.StrLit(sb.toString))
            }
          } else if (ch == '?') {
            advance()
            if (offset < length && isIdentStart(peek())) {
              val sb = new StringBuilder
              while (offset < length && isIdentPart(peek())) sb.append(advance())
              Right(TokenKind.Hole(Some(sb.toString)))
            } else {
              Right(TokenKind.Hole(None))
            }
          } else if (ch == '#') {
            advance()
            val sb = new StringBuilder
            while (offset < length && isIdentPart(peek())) sb.append(advance())
            if (sb.isEmpty) {
              Left(Diagnostic(Diagnostic.Severity.Error, "L002", "Expected directive name after '#'", Span(file, startPos, currentPos)))
            } else {
              Right(TokenKind.Directive(sb.toString))
            }
          } else if (ch == '@') {
            advance()
            val sb = new StringBuilder
            while (offset < length && isIdentPart(peek())) sb.append(advance())
            if (sb.isEmpty) {
              Left(Diagnostic(Diagnostic.Severity.Error, "L003", "Expected annotation name after '@'", Span(file, startPos, currentPos)))
            } else {
              Right(TokenKind.Annotation(sb.toString))
            }
          } else if (ch.isDigit) {
            val sb = new StringBuilder
            while (offset < length && (peek().isDigit || peek() == '_')) {
              val c = advance()
              if (c != '_') sb.append(c)
            }
            val isZSuffix =
              offset < length && (peek() == 'z' || peek() == 'Z') &&
                (offset + 1 >= length || !isIdentPart(source.charAt(offset + 1)))
            if (peek() == '.' && offset + 1 < length && source.charAt(offset + 1).isDigit) {
              advance()
              var power = 0
              while (offset < length && (peek().isDigit || peek() == '_')) {
                val c = advance()
                if (c != '_') { sb.append(c); power -= 1 }
              }
              val sign = if (peek() == 'e' && (peek(1) == '-' || peek(1) == '+')) 1 else 0
              if (peek() == 'e' && peek(1 + sign).isDigit) {
                advance()
                val negative = sign == 1 && advance() == '-'
                val exponent = new StringBuilder
                while (offset < length && peek().isDigit) exponent.append(advance())
                val n = BigInt(exponent.toString).min(100000).toInt
                power += (if (negative) -n else n)
              }
              Right(TokenKind.FloatLit(BigInt(sb.toString), power))
            } else if (isZSuffix) {
              advance()
              Right(TokenKind.ZLit(BigInt(sb.toString)))
            } else {
              sb.toString.toIntOption match {
                case Some(num) => Right(TokenKind.IntLit(num))
                case None      => Right(TokenKind.LargeLit(BigInt(sb.toString)))
              }
            }
          } else if (isIdentStart(ch)) {
            val sb = new StringBuilder
            while (offset < length && isIdentPart(peek())) sb.append(advance())
            val word = sb.toString
            if (word == "_") {
              Right(TokenKind.Underscore)
            } else if (word.startsWith("Type") && word.length > 4 && word.substring(4).forall(_.isDigit)) {
              word.substring(4).toIntOption match {
                case Some(level) => Right(TokenKind.TypeLevel(level))
                case None => Right(TokenKind.Ident(word))
              }
            } else {
              Right(Keywords.getOrElse(word, TokenKind.Ident(word)))
            }
          } else {
            advance()
            Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                "L005",
                s"Unexpected character '$ch'",
                Span(file, startPos, currentPos)
              )
            )
          }

        kindOpt match {
          case Left(err)   => return Left(err)
          case Right(kind) => tokens += Token(kind, Span(file, startPos, currentPos))
        }
      }
    }

    val eofPos = currentPos
    tokens += Token(TokenKind.Eof, Span(file, eofPos, eofPos))
    Right(tokens.result())
  }
}
