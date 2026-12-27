package tautic.explain

import tautic.syntax.{SurfaceExpr, TopDecl}
import tautic.syntax.SurfaceExpr.*

/** Everyday Japanese for statements, made by fixed rules. The words of the subject come from what
  * the author already wrote: a comment that asks a question above a function that returns Bool,
  * and names such as `aStart` and `aEnd`. Without them the names in the code are used.
  *
  * @param questions the question that each function answers, by name
  * @param names     the variables in scope
  */
final class Japanese(code: SurfaceExpr => String, questions: Map[String, String], names: Set[String]) {
  import Japanese.*

  private def point(e: SurfaceExpr): Option[Point] = e match {
    case VarExpr(n, _) => Japanese.point(n).filter(p => names(p.partner))
    case _ => None
  }

  /** A clause that can stand before なら. */
  def clause(e: SurfaceExpr): String = e match {
    case BinaryOpExpr("===" | "==", a, BoolLitExpr(b, _), _) => a match {
      case CallExpr(VarExpr(f, _), _, _) => answer(f, b)
      case BinaryOpExpr(op, l, r, _) if Opposite.contains(op) => compare(if (b) op else Opposite(op), l, r)
      case _ if b => clause(a)
      case _ => s"「${clause(a)}」ではない"
    }
    case BinaryOpExpr(op, l, r, _) if Opposite.contains(op) => compare(op, l, r)
    case BinaryOpExpr("||", _, _, _) => parts("||", e).map(p => s"「${clause(p)}」").mkString("か")
    case BinaryOpExpr("&&", _, _, _) => parts("&&", e).map(p => s"「${clause(p)}」").mkString("と") + "の両方"
    case BinaryOpExpr("===" | "==", a, b, _) => s"${code(a)} と ${code(b)} が等しい"
    case CallExpr(VarExpr(f, _), _, _) if questions.contains(f) => answer(f, true)
    case _ => code(e)
  }

  def answer(f: String, value: Boolean): String = questions.get(f) match {
    case Some(q) => s"「$q」の答えが${yes(value)}"
    case None => s"$f の答えが $value"
  }

  private def compare(op: String, l: SurfaceExpr, r: SurfaceExpr): String = op match {
    case ">" => compare("<", r, l)
    case ">=" => compare("<=", r, l)
    case _ =>
      val strict = op == "<"
      (point(l), point(r)) match {
        case (Some(a), Some(b)) if a.of == b.of && a.start && !b.start =>
          s"${a.of} の始まりが終わりより前${if (strict) "" else "か同じ"}"
        case (Some(a), Some(b)) if !a.start && b.start && a.of != b.of =>
          if (strict) s"${a.of} が終わり、間をあけて ${b.of} が始まる" else s"${a.of} が終わってから ${b.of} が始まる"
        case (Some(a), Some(b)) if a.start && !b.start =>
          s"${b.of} が終わる${if (strict) "前" else "前か同時"}に ${a.of} が始まる"
        case _ => s"${code(l)} が ${code(r)} ${if (strict) "より小さい" else "以下"}"
      }
  }

  def statement(p: TopDecl.DefDecl): String = {
    val claim = p.returnType.fold("?")(clause)
    val (ranges, others) = Reading.premises(p).partitionMap(e => ordered(e).toLeft(e))
    val setting = ranges.distinct match {
      case Nil => ""
      case List(one) => s"$one は、始まりが終わりより前とします。"
      case some => s"${some.mkString(" と ")} は、どちらも始まりが終わりより前とします。"
        .replace("どちらも", if (some.size == 2) "どちらも" else "どれも")
    }
    setting + (if (others.isEmpty) s"いつでも、$claim。" else others.map(clause).mkString("、") + s"なら、必ず$claim。")
  }

  /** The thing whose start is said to come before its end. */
  private def ordered(e: SurfaceExpr): Option[String] = e match {
    case BinaryOpExpr("===" | "==", a, BoolLitExpr(true, _), _) => ordered(a)
    case BinaryOpExpr("<", l, r, _) => for (a <- point(l); b <- point(r) if a.of == b.of && a.start) yield a.of
    case BinaryOpExpr(">", l, r, s) => ordered(BinaryOpExpr("<", r, l, s))
    case _ => None
  }

  /** What went wrong at a counterexample. */
  def failure(p: TopDecl.DefDecl, values: List[(String, String)]): String = {
    val answered = Reading.premises(p).collect {
      case BinaryOpExpr("===" | "==", CallExpr(VarExpr(f, _), _, _), BoolLitExpr(b, _), _) => told(f, b)
    }
    val at = if (values.isEmpty) "" else s"${listing(values)} のとき、"
    p.returnType match {
      case Some(BinaryOpExpr("===" | "==", CallExpr(VarExpr(f, _), _, _), BoolLitExpr(b, _), _)) =>
        s"$at${told(f, !b)}ます。ここは${if (questions.contains(f)) yes(b) else b.toString}になるはずです。"
      case claim =>
        val wanted = claim.toList.flatMap {
          case BinaryOpExpr("===", e @ BinaryOpExpr("||", _, _, _), BoolLitExpr(true, _), _) => parts("||", e)
          case e => List(e)
        }.map(e => s"「${clause(e)}」")
        val broken = if (wanted.size > 1) wanted.mkString("も") + "も成り立っていません。" else wanted.mkString + "が成り立っていません。"
        at + (if (answered.isEmpty) broken else answered.mkString("、") + s"ています。でも、$broken")
    }
  }

  private def told(f: String, value: Boolean) = questions.get(f) match {
    case Some(q) => s"「$q」に${yes(value)}と答え"
    case None => s"$f が $value を返し"
  }
}

object Japanese {
  final case class Point(of: String, start: Boolean, partner: String)

  private val Opposite = Map("<" -> ">=", ">=" -> "<", ">" -> "<=", "<=" -> ">")
  private val Suffix = "([A-Za-z0-9]+?)(Start|End)".r

  def yes(value: Boolean): String = if (value) "「はい」" else "「いいえ」"

  /** `aStart` and `aEnd` are the two ends of A. */
  def point(name: String): Option[Point] = name match {
    case Suffix(of, end) =>
      val start = end == "Start"
      Some(Point(if (of.length == 1) of.toUpperCase else of, start, of + (if (start) "End" else "Start")))
    case _ => None
  }

  /** Two ends of the same thing are told as one range. */
  def listing(values: List[(String, String)]): String = {
    val all = values.toMap
    values.flatMap { (n, v) =>
      point(n) match {
        case Some(p) if all.contains(p.partner) => Option.when(p.start)(s"${p.of} が $v〜${all(p.partner)}")
        case _ => Some(s"$n が $v")
      }
    }.mkString("、")
  }

  /** A comment of one line that asks something, such as `// A と B が重なるか`. */
  def question(comment: String): Option[String] = {
    val c = comment.trim.stripSuffix("。").stripSuffix("?").stripSuffix("？")
    Option.when(c.endsWith("か") && !c.contains('\n'))(c)
  }

  private def parts(op: String, e: SurfaceExpr): List[SurfaceExpr] = e match {
    case BinaryOpExpr(`op`, a, b, _) => parts(op, a) ++ parts(op, b)
    case _ => List(e)
  }
}
