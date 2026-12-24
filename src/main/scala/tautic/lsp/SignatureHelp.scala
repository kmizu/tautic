package tautic.lsp

import tautic.syntax.*
import tautic.syntax.TokenKind.*
import tautic.util.Json

private[lsp] final case class Signature(name: String, params: List[String], result: Option[String]) {
  def label: String = name + params.mkString("(", ", ", ")") + result.fold("")(": " + _)
  /** Without empty parentheses, which a call does not have either. */
  def spelling: String = if (params.isEmpty) name + result.fold("")(": " + _) else label
  def json(active: Int): Json = {
    Json.obj("signatures" -> Json.arr(Json.obj("label" -> Json.Str(label),
      "parameters" -> Json.Arr(params.map(p => Json.obj("label" -> Json.Str(p)))))),
      "activeSignature" -> Json.Num(0), "activeParameter" -> Json.Num(active))
  }
}

private[lsp] object SignatureHelp {
  private final case class Frame(close: TokenKind, index: Int, var commas: Int = 0)

  def apply(file: String, text: String, line: Int, col: Int, current: Option[Definitions],
            recover: String => Option[Definitions]): Option[Json] = {
    if (line < 0 || col < 0) return None
    var start = 0
    var row = 0
    while (row < line) {
      start = text.indexOf('\n', start) + 1
      if (start == 0) return None
      row += 1
    }
    val end = text.indexOf('\n', start)
    if (col > (if (end < 0) text.length else end) - start) return None
    val prefix = text.take(start + col)
    Lexer.tokenize(file, prefix).toOption.flatMap { ts =>
      var stack = List.empty[Frame]
      val generic = scala.collection.mutable.Map.empty[Int, Int]
      ts.indices.foreach { i =>
        ts(i).kind match {
          case LParen => stack = Frame(RParen, i) :: stack
          case LBracket => stack = Frame(RBracket, i) :: stack
          case LBrace => stack = Frame(RBrace, i) :: stack
          case Comma => stack.headOption.foreach(_.commas += 1)
          case close @ (RParen | RBracket | RBrace) =>
            stack match {
              case f :: rest if f.close == close =>
                if (close == RBracket) generic(i) = f.index
                stack = rest
              case _ => stack = Nil
            }
          case _ => ()
        }
      }
      stack.find(_.close == RParen).flatMap { frame =>
        val index = generic.getOrElse(frame.index - 1, frame.index) - 1
        val declaration = ts.lift(index - 1).exists(t =>
          Set(KwDef, KwProperty, KwCase, KwClass, KwAxiom).contains(t.kind))
        ts.lift(index).filter(t => !declaration && t.kind.isInstanceOf[Ident]).flatMap { token =>
          val at = token.span.start
          val definitions = current.orElse {
            // Only for signature lookup. Replace incomplete arguments and close the outer scopes.
            val suffix = stack.dropWhile(_ != frame).map(_.close match {
              case RParen => ")"
              case RBracket => "]"
              case _ => "}"
            }).mkString
            recover(prefix.take(ts(frame.index).span.end.offset) + "?" + suffix)
          }
          definitions.flatMap(_.signature(at.line - 1, at.col - 1))
            .filter(_.params.size > frame.commas).map(_.json(frame.commas))
        }
      }
    }
  }
}
