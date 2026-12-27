package tautic.syntax

import scala.collection.mutable
import scala.util.boundary
import scala.util.boundary.break
import tautic.util.{Diagnostic, Json, Span}

/** Only syntax is exported. No types, checked terms or verification results. */
final case class Operator(name: String, fixity: String, precedence: Int, associativity: String,
                          origin: String, span: Span, symbol: Option[String] = None) {
  def arity: Int = if (fixity == "prefix") 1 else 2
  def json: Json = Json.Obj(List(
    "name" -> Json.Str(name), "fixity" -> Json.Str(fixity),
    "precedence" -> Json.Num(precedence), "associativity" -> Json.Str(associativity),
    "arity" -> Json.Num(arity), "origin" -> Json.Str(origin)
  ) ++ symbol.toList.map(s => "symbol" -> Json.Str(s)))
}

final case class HeaderImport(module: String, only: Option[List[String]], span: Span, alias: Option[String] = None)
final case class ModuleHeader(module: String, imports: List[HeaderImport],
                              declarations: List[String], operators: List[Operator],
                              hidden: Set[String] = Set.empty) {
  private[syntax] def fields: List[(String, Json)] = List(
    "module" -> Json.Str(module),
    "imports" -> Json.Arr(imports.map(i => Json.Str(i.module))),
    "declarations" -> Json.Arr(declarations.map(Json.Str(_))),
    "operators" -> Json.Arr(operators.map(_.json))
  )
  def json: Json = Json.Obj(fields)
}

object SurfaceHeader {
  import TokenKind.*

  /** Whether `first.second` after `import` names a module of a package. */
  private[syntax] def packaged(first: String, second: String): Boolean =
    Packages.validName(first) && second.headOption.exists(_.isUpper)

  def extract(file: String, source: String): Either[Diagnostic, ModuleHeader] =
    Lexer.tokenize(file, source).flatMap(scan(file, _))

  /** The tokens of signatures, contracts and bodies remain opaque until the second pass. */
  private[syntax] def scan(file: String, tokens: Vector[Token]): Either[Diagnostic, ModuleHeader] = boundary {
    val end = tokens.size - 1
    def kind(i: Int): TokenKind = tokens(i.min(end)).kind
    def error(i: Int, message: String, code: String = "P083"): Nothing =
      break(Left(Diagnostic(Diagnostic.Severity.Error, code, message, tokens(i.min(end)).span)))
    def name(i: Int): String = kind(i) match {
      case Ident(n) => n
      case _ => error(i, "Expected an identifier")
    }
    // Record matching token indices once. Comments and quoted braces are already lexed.
    val close = Array.fill(end + 1)(-1)
    val stack = mutable.Stack.empty[(Int, TokenKind)]
    for (i <- 0 until end) kind(i) match {
      case LParen => stack.push((i, RParen))
      case LBracket => stack.push((i, RBracket))
      case LBrace => stack.push((i, RBrace))
      case RParen | RBracket | RBrace =>
        if (stack.isEmpty || stack.top._2 != kind(i)) error(i, "Unmatched closing delimiter", "P001")
        close(stack.pop()._1) = i
      case _ => ()
    }
    if (stack.nonEmpty) error(stack.top._1, s"Unclosed delimiter, expected ${stack.top._2}", "P001")

    val imports = List.newBuilder[HeaderImport]
    val declarations = List.newBuilder[String]
    val operators = mutable.LinkedHashMap.empty[String, Operator]
    val hidden = mutable.Set.empty[String]
    var module = file.replace('\\', '/').split('/').lastOption.getOrElse(file).stripSuffix(".taut")

    def operator(i: Int, fixity: String): Int = {
      val prefix = fixity == "prefix"
      val precedence = kind(i + 2) match {
        case IntLit(n) if n >= 1 && n <= 99 => n
        case _ => error(i + 2, "Operator precedence must be an integer from 1 to 99")
      }
      val assoc = if (prefix) "none" else kind(i + 4) match {
        case Ident(a @ ("left" | "right" | "none")) if kind(i + 3) == Comma => a
        case _ => error(i + 4, "Expected infix associativity: left, right or none")
      }
      val after = i + (if (prefix) 4 else 6)
      if (close(i + 1) != after - 1 || kind(after) != KwDef)
        error(i, "Expected prefix(prec) def or infix(prec, assoc) def")
      val (n, symbol, params) = kind(after + 1) match {
        case Ident(id) => (id, None, after + 2)
        case Symbols(s) =>
          (kind(after + 2), kind(after + 3)) match {
            case (Ident("alias"), Ident(id)) if id.matches("[A-Za-z][A-Za-z0-9_]*") =>
              (id, Some(s), after + 4)
            case _ => error(after + 2, s"Operator '$s' requires an alphabetic alias, e.g. def $s alias combine(...)", "P088")
          }
        case _ => error(after + 1, "Expected an operator name. Built-in operators and delimiters are reserved", "P088")
      }
      val op = Operator(n, fixity, precedence, assoc, module, tokens(i).span, symbol)
      if (operators.contains(n)) error(i, s"Duplicate operator '$n' (first at ${operators(n).span})", "P085")
      symbol.foreach { s =>
        if (operators.values.exists(_.symbol.contains(s))) error(i, s"Duplicate operator '$s'", "P085")
      }
      var j = params
      if (kind(j) == LBracket) j = close(j) + 1
      var count = 0
      while (kind(j) == LParen) {
        val stop = close(j)
        j += 1
        var first = true
        while (j < stop) {
          if (first) count += 1
          first = kind(j) == Comma
          j = if (close(j) >= 0) close(j) + 1 else j + 1
        }
        j = stop + 1
      }
      if (count != op.arity)
        error(after + 1, s"$fixity def $n requires exactly ${op.arity} value parameter(s), found $count", "P084")
      operators(n) = op
      declarations += n
      j
    }

    def scanRange(from: Int, until: Int): Unit = {
      var i = from
      while (i < until) {
        kind(i) match {
          case Ident("module") if kind(i + 1).isInstanceOf[Ident] && kind(i + 2) == LBrace =>
            error(i, "The 'module' declaration was removed. Replace 'module' with 'object'.", "P090")
          case KwObject if kind(i + 2) == LBrace =>
            module = name(i + 1)
            scanRange(i + 3, close(i + 2))
            i = close(i + 2) + 1
          case KwMutual if kind(i + 1) == LBrace =>
            scanRange(i + 2, close(i + 1))
            i = close(i + 1) + 1
          case KwImport =>
            val start = i
            val first = name(i + 1)
            val target = (kind(i + 2), kind(i + 3)) match {
              case (Dot, Ident(m)) if packaged(first, m) =>
                i += 2
                s"$first.$m"
              case _ => first
            }
            i += 2
            val alias = (kind(i), kind(i + 1)) match {
              case (Ident("as"), Ident(n)) if n.head.isUpper => i += 2; Some(n)
              case (Ident("as"), _) => error(i + 1, "Expected a capitalized name after 'as'", "P006")
              case _ => None
            }
            val only = if (alias.nonEmpty || kind(i) != Dot) None else {
              i += 1
              kind(i) match {
                case Star => i += 1; None
                case LBrace =>
                  val stop = close(i)
                  val names = List.newBuilder[String]
                  i += 1
                  while (i < stop) {
                    names += (kind(i) match { case Symbols(s) => s; case _ => name(i) })
                    i += 1
                    if (i < stop && kind(i) != Comma) error(i, "Expected ',' in import", "P006")
                    if (kind(i) == Comma) i += 1
                  }
                  i += 1
                  Some(names.result())
                case Ident(n) => i += 1; Some(List(n))
                case Symbols(n) => i += 1; Some(List(n))
                case _ => error(i, "Expected import selector", "P006")
              }
            }
            imports += HeaderImport(target, only, tokens(start).span, alias)
          case Ident(f @ ("prefix" | "infix")) if kind(i + 1) == LParen && kind(close(i + 1) + 1) == KwDef =>
            i = operator(i, f)
          case KwEnum | KwClass | KwDef | KwProperty | KwSpec | KwVal | KwAxiom | Ident("machine" | "trait" | "given")
              if kind(i + 1).isInstanceOf[Ident] =>
            // `partial` may stand between `private` and `def`.
            val before = if (i > 0 && kind(i - 1) == KwPartial) i - 2 else i - 1
            if (before >= 0 && kind(before) == Ident("private")) hidden += name(i + 1)
            else declarations += name(i + 1)
            i += 2
          case Ident("foreign") if kind(i + 1).isInstanceOf[StrLit] && kind(i + 2) == Ident("type") =>
            declarations += name(i + 3)
            i += 4
          case _ => i = if (close(i) >= 0) close(i) + 1 else i + 1
        }
      }
    }
    scanRange(0, end)
    val header = ModuleHeader(module, imports.result(), declarations.result(), operators.values.toList, hidden.toSet)
    val aliases = header.imports.filter(_.alias.nonEmpty)
    for (imp <- aliases; n <- imp.alias) {
      if (header.declarations.contains(n) || n == module ||
          aliases.exists(o => o.alias.contains(n) && o.module != imp.module))
        break(Left(Diagnostic(Diagnostic.Severity.Error, "P097", s"The import alias '$n' already names something else in this file", imp.span)))
    }
    Right(header)
  }
}
