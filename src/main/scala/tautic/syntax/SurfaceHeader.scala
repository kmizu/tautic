package tautic.syntax

import scala.collection.mutable
import scala.util.boundary
import scala.util.boundary.break
import tautic.util.{Diagnostic, Json, Span}

final case class HeaderImport(module: String, only: Option[List[String]], span: Span, alias: Option[String] = None)
final case class ModuleHeader(module: String, imports: List[HeaderImport],
                              declarations: List[String],
                              exports: Set[String] = Set.empty,
                              reexports: List[(String, Span)] = Nil) {
  /** The declarations that other files can name. */
  def offered: List[String] = declarations.filter(exports)
  private[syntax] def fields: List[(String, Json)] = List(
    "module" -> Json.Str(module),
    "imports" -> Json.Arr(imports.map(i => Json.Str(i.module))),
    "declarations" -> Json.Arr(declarations.map(Json.Str(_)))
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
    val exports = mutable.Set.empty[String]
    val reexports = List.newBuilder[(String, Span)]
    var module = file.replace('\\', '/').split('/').lastOption.getOrElse(file).stripSuffix(".taut")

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
                    names += name(i)
                    i += 1
                    if (i < stop && kind(i) != Comma) error(i, "Expected ',' in import", "P006")
                    if (kind(i) == Comma) i += 1
                  }
                  i += 1
                  Some(names.result())
                case Ident(n) => i += 1; Some(List(n))
                case _ => error(i, "Expected import selector", "P006")
              }
            }
            imports += HeaderImport(target, only, tokens(start).span, alias)
          case Ident("prefix" | "infix") if kind(i + 1) == LParen && kind(close(i + 1) + 1) == KwDef =>
            error(i, "A file cannot declare operators. Write a function, and call it as f(a, b) or, with '@method(f)', as a.f(b). " +
              "'@method(plus)' makes '+' work for its type, and minus, times, div and mod do the same for '-', '*', '/' and '%'")
          case KwEnum | KwClass | KwDef | KwProperty | KwSpec | KwVal | KwAxiom | Ident("machine" | "trait" | "given")
              if kind(i + 1).isInstanceOf[Ident] =>
            // `partial`, `case` or `foreign "library"` may stand between `export` and the declaration.
            def at(j: Int) = if (j >= 0) kind(j) else Eof
            val before = at(i - 1) match {
              case KwPartial | KwCase => i - 2
              case StrLit(_) if at(i - 2) == Ident("foreign") => i - 3
              case _ => i - 1
            }
            if (at(before) == Ident("export")) exports += name(i + 1)
            declarations += name(i + 1)
            i += 2
          case Ident("export") if kind(i + 1) == LBrace =>
            for (j <- i + 2 until close(i + 1)) kind(j) match {
              case Comma => ()
              case _ => reexports += name(j) -> tokens(j).span
            }
            i = close(i + 1) + 1
          case Ident("foreign") if kind(i + 1).isInstanceOf[StrLit] && kind(i + 2) == Ident("type") =>
            if (i > 0 && kind(i - 1) == Ident("export")) exports += name(i + 3)
            declarations += name(i + 3)
            i += 4
          case _ => i = if (close(i) >= 0) close(i) + 1 else i + 1
        }
      }
    }
    scanRange(0, end)
    val header = ModuleHeader(module, imports.result(), declarations.result(), exports.toSet, reexports.result())
    val aliases = header.imports.filter(_.alias.nonEmpty)
    for (imp <- aliases; n <- imp.alias) {
      if (header.declarations.contains(n) || n == module ||
          aliases.exists(o => o.alias.contains(n) && o.module != imp.module))
        break(Left(Diagnostic(Diagnostic.Severity.Error, "P097", s"The import alias '$n' already names something else in this file", imp.span)))
    }
    Right(header)
  }
}
