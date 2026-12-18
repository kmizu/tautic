package tautic.backend

import scala.collection.mutable
import tautic.extract.ExtractedExpr

private[backend] object RuntimeExpr {
  def freeVars(e: ExtractedExpr, bound: Set[String]): List[String] = {
    val acc = mutable.LinkedHashSet.empty[String]
    def go(expr: ExtractedExpr, b: Set[String]): Unit = expr match {
      case ExtractedExpr.EVar(n) => if (!b.contains(n)) acc += n
      case ExtractedExpr.EZOp(_, as) => as.foreach(go(_, b))
      case ExtractedExpr.EStrOp(_, as) => as.foreach(go(_, b))
      case ExtractedExpr.ECtor(_, _, _, as) => as.foreach(go(_, b))
      case ExtractedExpr.ELam(p, _, body) => go(body, b + p)
      case ExtractedExpr.EApp(f, a) => go(f, b); go(a, b)
      case ExtractedExpr.ELet(n, v, body) => go(v, b); go(body, b + n)
      case ExtractedExpr.EMatch(_, s, brs) =>
        go(s, b)
        brs.foreach { case (_, fs, body) => go(body, b ++ fs) }
      case _ => ()
    }
    go(e, bound)
    acc.toList
  }

  def splitApps(e: ExtractedExpr): (ExtractedExpr, List[ExtractedExpr]) = {
    val args = mutable.ListBuffer.empty[ExtractedExpr]
    var cur = e
    while (cur.isInstanceOf[ExtractedExpr.EApp]) {
      cur match {
        case ExtractedExpr.EApp(f, a) => args.prepend(a); cur = f
        case _                        => ()
      }
    }
    (cur, args.toList)
  }
}
