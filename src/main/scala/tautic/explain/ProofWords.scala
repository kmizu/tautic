package tautic.explain

import tautic.syntax.TacticStmt

/** Fixed wording for the steps of a proof. */
final class ProofWords(source: String, lang: Lang, japanese: Option[Japanese] = None) {
  private val reading = new Reading(source)
  private def told(e: tautic.syntax.SurfaceExpr) = japanese.fold(reading.code(e))(_.clause(e))
  private def say(ja: String, en: String) = if (lang == Lang.Ja) ja else en

  val computed: String = say("すぐに成り立つ", "holds by computation")
  val open: Option[String] = Some(say("まだ証明されていない", "not proved yet"))

  /** Nothing for a step that only tidies the goal. */
  def step(t: TacticStmt): Option[String] = t match {
    case _: (TacticStmt.Intro | TacticStmt.Simp | TacticStmt.Rewrite | TacticStmt.Unfold | TacticStmt.Rename | TacticStmt.Revert) => None
    case _: TacticStmt.ByCases => None
    case TacticStmt.Cases(x, _, _, _) => Some(say(s"${reading.code(x)} の形で分けて考える", s"split on the shape of ${reading.code(x)}"))
    case TacticStmt.Induction(x, _, _) => Some(say(s"${reading.code(x)} についての帰納法", s"induction on ${reading.code(x)}"))
    case TacticStmt.Have(n, p, _, _) => Some(say(s"先に「${told(p)}」を示す", s"first show ${reading.sentence(p)}"))
    case _: TacticStmt.Omega | _: TacticStmt.Arith => Some(say("大小を比べると成り立つ", "holds by arithmetic"))
    case _: TacticStmt.Refl | _: TacticStmt.Decide | _: TacticStmt.Trivial => Some(computed)
    case _: TacticStmt.Assumption => Some(say("条件そのもの", "is one of the conditions"))
    case _: TacticStmt.AutoVerify | _: TacticStmt.Auto => Some(say("自動で証明", "proved automatically"))
    case _: TacticStmt.Sorry | _: TacticStmt.Hole => open
    case other => Some("`" + source.slice(other.span.start.offset, other.span.end.offset).split("\\s+").mkString(" ") + "`")
  }

  /** Which case a goal is, after a step that splits on a condition. */
  def branch(parent: Option[TacticStmt], index: Int): String = parent match {
    case Some(TacticStmt.ByCases(c, _, _, _)) =>
      if (index == 0) say(s"${japanese.fold(reading.code(c))(_.when(c))}", s"if ${reading.code(c)}") else say("そうでないとき", "otherwise")
    case _ => ""
  }
}
