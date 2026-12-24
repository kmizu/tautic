package tautic.tooling

import scala.collection.mutable
import tautic.syntax.{Lexer, Token, TokenKind}
import tautic.util.{Diagnostic, Span}

/** Formats a source file without a parser.
  *
  * Line breaks and comments stay where the author put them. Indentation follows the
  * brackets, two spaces for each line that opens one. A line that the author indented
  * further than the one it belongs to, such as the body of a `case`, gets two more.
  * Spacing changes only where it cannot affect how the tokens are read.
  */
object Formatter {
  import TokenKind.*

  private enum Piece {
    case Code(kind: TokenKind)
    case Comment
  }
  private final case class Item(piece: Piece, text: String, start: Int, end: Int)
  /** `outer` is the indentation of the closing bracket and `lines` the new indentation for
    * each original one inside. */
  private final class Frame(val outer: Int) {
    val lines = mutable.Map.empty[Int, Int]
    private val levels = mutable.Stack.empty[Int]
    def indent(original: Int): Int = {
      while (levels.nonEmpty && levels.top >= original) levels.pop()
      levels.push(original)
      outer + 2 * levels.size
    }
  }

  def format(file: String, source: String): Either[Diagnostic, String] =
    Lexer.tokenize(file, source).flatMap { tokens =>
      val result = layout(source, tokens)
      // The rules above should never change a token. Refuse to write the file if one did.
      Lexer.tokenize(file, result) match {
        case Right(after) if shape(tokens) == shape(after) => Right(result)
        case _ => Left(Diagnostic(Diagnostic.Severity.Error, "F001",
          "Formatting would change the meaning of this file. It was left as it is", Span.synthetic))
      }
    }

  /** What the parser can observe: tokens, line breaks and whether brackets touch a name before them. */
  private def shape(tokens: Vector[Token]): Vector[(TokenKind, Boolean, Boolean)] =
    tokens.indices.toVector.map { i =>
      val before = if (i == 0) None else Some(tokens(i - 1).span.end)
      val named = i > 0 && (tokens(i - 1).kind match {
        case Ident(_) | Symbols(_) | RParen | RBracket => true
        case _ => false
      })
      val opens = tokens(i).kind match { case LParen | LBracket | LBrace => true; case _ => false }
      (tokens(i).kind, tokens(i).kind != Eof && before.exists(_.line < tokens(i).span.start.line),
        opens && named && before.exists(_.offset == tokens(i).span.start.offset))
    }

  private def layout(source: String, tokens: Vector[Token]): String = {
    val newline = if (source.contains("\r\n")) "\r\n" else "\n"
    val out = new StringBuilder
    val top = new Frame(-2)
    val frames = mutable.Stack(top)
    var lineIndent = 0
    var lineOriginal = 0
    var previous = Option.empty[Item]

    def width(offset: Int): Int = {
      val from = source.lastIndexOf('\n', offset - 1) + 1
      source.substring(from, offset).map(c => if (c == '\t') 2 else 1).sum
    }

    val pieces = items(source, tokens)
    val closings = closingIndents(source, pieces, width)
    for ((item, index) <- pieces.zipWithIndex) {
      val gap = source.substring(previous.fold(0)(_.end), item.start)
      val breaks = gap.count(_ == '\n')
      val closes = item.piece match {
        case Piece.Code(RParen | RBracket | RBrace) => true
        case _ => false
      }
      if (previous.isEmpty || breaks > 0) {
        if (previous.nonEmpty) out.append(newline * math.min(breaks, 2))
        val frame = frames.top
        lineOriginal = width(item.start)
        lineIndent =
          if (closes) math.max(0, frame.outer)
          else frame.indent(lineOriginal)
        // A line such as `} else {` belongs to the statement around the bracket it closes.
        (if (closes && frames.size > 1) frames(1) else frame).lines(lineOriginal) = lineIndent
        out.append(" " * lineIndent)
      } else out.append(space(previous.get, item, gap))
      out.append(item.text)
      item.piece match {
        case Piece.Code(LParen | LBracket | LBrace) =>
          // A signature may continue on a deeper line than the one its body closes on.
          val outer = closings.get(index).filter(_ < lineOriginal).flatMap(frames.top.lines.get)
          frames.push(new Frame(outer.getOrElse(lineIndent)))
        case _ if closes && frames.size > 1 => frames.pop()
        case _ => ()
      }
      previous = Some(item)
    }
    if (out.nonEmpty) out.append(newline)
    out.toString
  }

  /** The original indentation of each closing bracket that starts a line, by its opening bracket. */
  private def closingIndents(source: String, pieces: Vector[Item], width: Int => Int): Map[Int, Int] = {
    val open = mutable.Stack.empty[Int]
    val out = Map.newBuilder[Int, Int]
    for ((item, i) <- pieces.zipWithIndex) item.piece match {
      case Piece.Code(LParen | LBracket | LBrace) => open.push(i)
      case Piece.Code(RParen | RBracket | RBrace) if open.nonEmpty =>
        val start = open.pop()
        if (i > 0 && source.substring(pieces(i - 1).end, item.start).contains('\n')) out += start -> width(item.start)
      case _ => ()
    }
    out.result()
  }

  private def space(left: Item, right: Item, gap: String): String = (left.piece, right.piece) match {
    // Authors align trailing comments.
    case (_, Piece.Comment) => if (gap.isEmpty) " " else gap.replace("\t", "  ")
    case (Piece.Comment, _) => if (gap.isEmpty) "" else " "
    case (Piece.Code(l), Piece.Code(r)) => (l, r) match {
      case (LParen | LBracket, _) => ""
      case (_, Comma | Semi | RParen | RBracket) => ""
      case (Comma | Semi, _) => " "
      case (LBrace, RBrace) => gap.take(1)
      case (LBrace, _) | (_, RBrace) => " "
      case (_, FatArrow | ThinArrow | LeftArrow | Eq | EqEqEq | BangEqEq | EqEq | BangEq | AmpAmp | PipePipe | PlusPlus) => " "
      case (FatArrow | ThinArrow | LeftArrow | Eq | EqEqEq | BangEqEq | EqEq | BangEq | AmpAmp | PipePipe | PlusPlus, _) => " "
      case (Ident(_) | RParen | RBracket, Colon) => ""
      case (Colon, _) => " "
      // `case A   =>` columns are handled above. Elsewhere one space is enough.
      case _ => if (gap.isEmpty) "" else " "
    }
  }

  /** Tokens and the comments between them, in order, with their source text. */
  private def items(source: String, tokens: Vector[Token]): Vector[Item] = {
    val out = Vector.newBuilder[Item]
    def comments(from: Int, until: Int): Unit = {
      var i = from
      while (i < until) {
        if (source.startsWith("//", i)) {
          val end = source.indexOf('\n', i) match { case -1 => until; case n => math.min(n, until) }
          val text = source.substring(i, end).stripTrailing
          out += Item(Piece.Comment, text, i, i + text.length)
          i = end
        } else if (source.startsWith("/*", i)) {
          val start = i
          var depth = 0
          while ({
            if (source.startsWith("/*", i)) { depth += 1; i += 2 }
            else if (source.startsWith("*/", i)) { depth -= 1; i += 2 }
            else i += 1
            depth > 0
          }) ()
          out += Item(Piece.Comment, source.substring(start, i), start, i)
        } else i += 1
      }
    }
    var at = 0
    for (t <- tokens) {
      comments(at, t.span.start.offset)
      if (t.kind != Eof)
        out += Item(Piece.Code(t.kind), source.substring(t.span.start.offset, t.span.end.offset), t.span.start.offset, t.span.end.offset)
      at = t.span.end.offset
    }
    out.result()
  }
}
