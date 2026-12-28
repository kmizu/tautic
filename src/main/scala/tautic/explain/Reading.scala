package tautic.explain

import tautic.syntax.{SurfaceExpr, TopDecl}
import tautic.syntax.SurfaceExpr.*

/** The language of the sentences. It follows the comments of the file, so that nobody has to choose one. */
enum Lang { case Ja, En }

object Lang {
  def of(text: String): Lang =
    if (text.exists(c => c >= '\u3040' && c <= '\u30ff')) Ja
    else if (List("LC_ALL", "LC_MESSAGES", "LANG").flatMap(sys.env.get).find(_.nonEmpty).exists(_.startsWith("ja"))) Ja
    else En
}

/** Fixed English wording for the statement of a property. `Japanese` has its own. No search and no guess is involved, so a
  * sentence always has the same parts as the statement. Anything without wording stays code. */
final class Reading(source: String, values: Map[String, String] = Map.empty) {
  def code(e: SurfaceExpr): String = e match {
    case VarExpr(n, _) => values.getOrElse(n, n)
    case ZLitExpr(v, _) => v.toString
    case LargeLitExpr(v, _) => v.toString
    case IntLitExpr(v, _) => v.toString
    case BoolLitExpr(v, _) => v.toString
    case CallExpr(f, args, _) => code(f) + args.map(code).mkString("(", ", ", ")")
    case SelectExpr(r, m, _) => atom(r) + "." + m
    case UnaryOpExpr(op, a, _) => op + atom(a)
    case BinaryOpExpr(op, a, b, _) => s"${atom(a)} ${symbol(op)} ${atom(b)}"
    case _ => source.slice(e.span.start.offset, e.span.end.offset).split("\\s+").mkString(" ")
  }

  private def atom(e: SurfaceExpr): String = e match {
    case _: BinaryOpExpr => "(" + code(e) + ")"
    case _ => code(e)
  }

  private def symbol(op: String) = op match {
    case "<=" => "≤"
    case ">=" => "≥"
    case "===" | "==" => "="
    case "!=" => "≠"
    case o => o
  }

  def sentence(e: SurfaceExpr): String = e match {
    case BinaryOpExpr("===" | "==", a, BoolLitExpr(true, _), _) => sentence(a)
    case BinaryOpExpr("===" | "==", a, BoolLitExpr(false, _), _) => a match {
      case BinaryOpExpr("<" | "<=" | ">" | ">=", l, r, _) => s"${code(l)} ${opposite(a)} ${code(r)}"
      case _: BinaryOpExpr => s"not (${sentence(a)})"
      case _ => s"${code(a)} is false"
    }
    case BinaryOpExpr("||", a, b, _) => s"${part(a)} or ${part(b)}"
    case BinaryOpExpr("&&", a, b, _) => s"${part(a)} and ${part(b)}"
    case BinaryOpExpr("===" | "==", a, b, _) => s"${code(a)} equals ${code(b)}"
    case _: CallExpr => s"${code(e)} is true"
    case _ => code(e)
  }

  private def part(e: SurfaceExpr) = e match {
    case BinaryOpExpr("||" | "&&", _, _, _) => "(" + sentence(e) + ")"
    case _ => sentence(e)
  }

  private def opposite(e: SurfaceExpr) = e match {
    case BinaryOpExpr("<", _, _, _) => "≥"
    case BinaryOpExpr("<=", _, _, _) => ">"
    case BinaryOpExpr(">", _, _, _) => "≤"
    case _ => "<"
  }

  def statement(p: TopDecl.DefDecl): String = {
    val premises = Reading.premises(p).map(sentence)
    val claim = p.returnType.fold("?")(sentence)
    if (premises.isEmpty) s"Always: $claim"
    else s"Whenever ${premises.mkString(", ")}: $claim"
  }

  /** The statement at the values of a counterexample. */
  def failure(p: TopDecl.DefDecl): String = {
    val premises = Reading.premises(p).map(sentence)
    val claim = p.returnType.fold("?")(sentence)
    (if (premises.isEmpty) "" else premises.mkString("", ", ", ", but ")) + s"this does not hold: $claim"
  }
}

object Reading {
  /** The parameters that state a condition and not a value. */
  def premises(p: TopDecl.DefDecl): List[SurfaceExpr] = p.valueParams.flatMap(_.typeAnnotation).collect {
    case e @ (_: BinaryOpExpr | _: UnaryOpExpr | _: ExistsExpr) => e
  }
}
