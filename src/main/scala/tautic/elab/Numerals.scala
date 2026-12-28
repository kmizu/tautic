package tautic.elab

import tautic.syntax.SurfaceExpr

private[elab] object Numerals {
  /** Numbers without a suffix, and sums, differences and products of them. They are `BigInt` unless a `BigUInt` is expected. */
  def bare(expr: SurfaceExpr): Boolean = expr match {
    case SurfaceExpr.IntLitExpr(_, _) | SurfaceExpr.LargeLitExpr(_, _) => true
    case SurfaceExpr.BinaryOpExpr("+" | "-" | "*", left, right, _) => bare(left) && bare(right)
    case _ => false
  }
}
