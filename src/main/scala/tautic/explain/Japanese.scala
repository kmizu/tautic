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

  /** The answer of `f` as a word, such as 重なる or 重ならない. */
  def said(f: String, value: String): String =
    questions.get(f).flatMap(q => value.toBooleanOption.map(Japanese.answer(q, _))).getOrElse(value)

  private def answer(f: String, value: Boolean): String =
    if (questions.contains(f)) s"答えが「${said(f, value.toString)}」" else s"$f の答えが $value"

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

  /** The claim first, then what it takes for granted. */
  def statement(p: TopDecl.DefDecl): String = {
    val (ranges, others) = Reading.premises(p).partitionMap(e => ordered(e).toLeft(e))
    val claim = p.returnType
    val main = (others, claim) match {
      case (List(Asked(f, b)), Some(c)) if asked(c).isEmpty => s"「${said(f, b.toString)}」と答えるのは、${when(c)}だけ。"
      case (Nil, Some(c)) => s"いつでも、${whole(c)}。"
      case (some, Some(Asked(f, b))) => s"${some.map(when).mkString("、しかも")}は、必ず「${said(f, b.toString)}」と答える。"
      case (some, c) => s"${some.map(when).mkString("、しかも")}は、必ず${c.fold("?")(whole)}。"
    }
    main + (if (ranges.isEmpty) "" else "\n（始まりは、終わりより前とします）")
  }

  private def asked(e: SurfaceExpr): Option[(String, Boolean)] = Asked.unapply(e)

  /** A clause with とき. */
  def when(e: SurfaceExpr): String = {
    val c = whole(e)
    if (List("始まる", "小さい", "等しい", "ない").exists(c.endsWith)) c + "とき" else c + "のとき"
  }

  /** Two conditions that differ only in which of two things comes first are one condition. */
  private def whole(e: SurfaceExpr): String = e match {
    case BinaryOpExpr("===" | "==", a: BinaryOpExpr, BoolLitExpr(true, _), _) => whole(a)
    case BinaryOpExpr("||", l, r, _) if follows(l).exists((a, b) => follows(r).contains((b, a))) => "片方が終わってから、もう片方が始まる"
    case _ => clause(e)
  }

  /** `(a, b)` if the condition is that b starts once a is over. */
  private def follows(e: SurfaceExpr): Option[(String, String)] = e match {
    case BinaryOpExpr("<=", l, r, _) => for (a <- point(l); b <- point(r) if !a.start && b.start && a.of != b.of) yield (a.of, b.of)
    case BinaryOpExpr(">=", l, r, s) => follows(BinaryOpExpr("<=", r, l, s))
    case _ => None
  }

  /** The thing whose start is said to come before its end. */
  private def ordered(e: SurfaceExpr): Option[String] = e match {
    case BinaryOpExpr("===" | "==", a, BoolLitExpr(true, _), _) => ordered(a)
    case BinaryOpExpr("<", l, r, _) => for (a <- point(l); b <- point(r) if a.of == b.of && a.start) yield a.of
    case BinaryOpExpr(">", l, r, s) => ordered(BinaryOpExpr("<", r, l, s))
    case _ => None
  }

  /** What went wrong at a counterexample. The answer that the property asks for is given only
    * if the property is about a single yes-or-no answer, so that only the other answer is left. */
  def failure(p: TopDecl.DefDecl, values: List[(String, String)]): String = {
    val premises = Reading.premises(p)
    val at = if (values.isEmpty) "" else s"\n  ${listing(values)}"
    val answers = premises.flatMap(asked).map((f, b) => (f, b, !b)) ++ p.returnType.flatMap(asked).map((f, b) => (f, !b, b))
    answers match {
      case List((f, now, wanted)) if (premises ++ p.returnType).map(calls).sum == 1 =>
        s"❌ $f の答えが property と合いません$at\n  今の答え: ${said(f, now.toString)}\n  property どおりの答え: ${said(f, wanted.toString)}"
      case _ => s"❌ property が成り立ちません$at\n  成り立たないこと: ${p.returnType.fold("?")(whole)}"
    }
  }

  private def calls(t: Any): Int = t match {
    case c: CallExpr => 1 + c.args.map(calls).sum
    case p: Product => p.productIterator.map(calls).sum
    case xs: Iterable[?] => xs.map(calls).sum
    case _ => 0
  }

  private object Asked {
    def unapply(e: SurfaceExpr): Option[(String, Boolean)] = e match {
      case BinaryOpExpr("===" | "==", CallExpr(VarExpr(f, _), _, _), BoolLitExpr(b, _), _) => Some((f, b))
      case _ => None
    }
  }
}

object Japanese {
  final case class Point(of: String, start: Boolean, partner: String)

  private val Opposite = Map("<" -> ">=", ">=" -> "<", ">" -> "<=", "<=" -> ">")
  private val Suffix = "([A-Za-z0-9]+?)(Start|End)".r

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
        case Some(p) if all.contains(p.partner) => Option.when(p.start)(s"${p.of}: $v〜${all(p.partner)}")
        case _ => Some(s"$n: $v")
      }
    }.mkString("、")
  }

  /** A comment of one line that asks something, such as `// A と B が重なるか`. */
  def question(comment: String): Option[String] = {
    val c = comment.trim.stripSuffix("。").stripSuffix("?").stripSuffix("？").stripSuffix("どうか")
    Option.when(c.length > 1 && c.endsWith("か") && !c.contains('\n'))(c)
  }

  /** The verb of the question, or its negation. はい or いいえ if the form is not certain. */
  def answer(question: String, value: Boolean): String = {
    val said = question.stripSuffix("か").split("[ 　、がはをにでとも]").last
    negated(said).fold(if (value) "はい" else "いいえ")(no => if (value) said else no)
  }

  private val Godan = Map('う' -> 'わ', 'く' -> 'か', 'ぐ' -> 'が', 'す' -> 'さ', 'つ' -> 'た', 'ぬ' -> 'な', 'ぶ' -> 'ば', 'む' -> 'ま')
  // Verbs of one character before る that do not change it. Every other kanji before る changes る to ら.
  private val Ichidan = "見着出寝似煮得経診観居射鋳".toSet
  private val Unclear = List("しゃべる", "すべる", "かえる", "はいる", "しる", "きる", "ける", "へる", "いる", "くる", "ます", "です", "ない", "た", "だ")

  private[explain] def negated(verb: String): Option[String] = {
    val stem = verb.dropRight(1)
    def kanji(c: Char) = Character.UnicodeScript.of(c) == Character.UnicodeScript.HAN
    if (stem.isEmpty) None
    else if (verb == "ある") Some("ない")
    else if (verb.endsWith("する")) Some(verb.dropRight(2) + "しない")
    else if (verb.endsWith("できる") || verb.endsWith("ている")) Some(stem + "ない")
    else if (Unclear.contains(verb) || List("ます", "です", "ない").exists(verb.endsWith)) None
    else if (verb.last == 'る') {
      val before = stem.last
      if (kanji(before)) Some(if (Ichidan(before)) stem + "ない" else stem + "らない")
      else if ("いきぎしじちにひびみりえけげせぜてでねへべめれ".contains(before)) Some(stem + "ない")
      else if ("あかがさざただなはばまやらわうくすつぬふむゆるおこごそぞとどのほぼもよろ".contains(before)) Some(stem + "らない")
      else None
    } else Godan.get(verb.last).map(stem + _ + "ない")
  }

  private def parts(op: String, e: SurfaceExpr): List[SurfaceExpr] = e match {
    case BinaryOpExpr(`op`, a, b, _) => parts(op, a) ++ parts(op, b)
    case _ => List(e)
  }
}
