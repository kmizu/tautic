package tautic.elab

import tautic.kernel.*
import tautic.syntax.*
import tautic.util.Diagnostic

/** What a number without a suffix is when nothing around it says so, in one reading of a definition. */
private[elab] final class Numerals(val big: Boolean) {
  /** Whether the reading depended on this choice. */
  var used = false
}

/**
 * `val n = 5` can be a `BigUInt` or a `BigInt`. A definition is read with `BigUInt` first, and once more with `BigInt`
 * if the types do not agree. A property is read only once, so that its statement never depends on whether its proof works.
 */
private[elab] object Numerals {
  private val mismatches = Set("E042", "E043", "E050")

  def choose(env: ElabEnv, decl: TopDecl)(elaborate: ElabEnv => Either[Diagnostic, ElabEnv]): Either[Diagnostic, ElabEnv] = {
    val guessed = decl match {
      case d: TopDecl.DefDecl => !d.isProperty
      case d: TopDecl.MutualDecl => d.declarations.forall(!_.isProperty)
      case _: TopDecl.ValDecl => true
      case _ => false
    }
    if (!guessed) elaborate(env)
    else {
      val forgetAttempt = env.proofTrace.fold(() => ())(_.mark())
      def attempt(numerals: Numerals) = elaborate(env.copy(numerals = Some(numerals))).map(_.copy(numerals = env.numerals))
      val nat = new Numerals(big = false)
      def again(first: Option[Diagnostic]) = {
        forgetAttempt()
        // The reading that got further has the more useful message.
        attempt(new Numerals(big = true)).left.map(other =>
          first.filter(_.span.start.offset >= other.span.start.offset).getOrElse(other))
      }
      // A large BigUInt counts one by one, so it can reach a limit where a BigInt does not.
      val read = try Some(attempt(nat)) catch {
        case _: (StackOverflowError | FuelExceededException) if nat.used => None
      }
      read match {
        case None => again(None)
        case Some(Left(error)) if nat.used && mismatches(error.code) => again(Some(error))
        case Some(result) => result
      }
    }
  }

  /** Numbers without a suffix, and sums, differences and products of them. */
  def bare(expr: SurfaceExpr): Boolean = expr match {
    case SurfaceExpr.IntLitExpr(_, _) | SurfaceExpr.LargeLitExpr(_, _) => true
    case SurfaceExpr.BinaryOpExpr("+" | "-" | "*", left, right, _) => bare(left) && bare(right)
    case _ => false
  }

  /** Whether a bare expression has a number that does not fit into an `Int`. */
  def large(expr: SurfaceExpr): Boolean = expr match {
    case SurfaceExpr.LargeLitExpr(_, _) => true
    case SurfaceExpr.BinaryOpExpr(_, left, right, _) => large(left) || large(right)
    case _ => false
  }

  /** Whether `expr` is a `BigInt` only because of the choice for this reading. */
  def bigChoice(env: ElabEnv): Boolean = env.numerals.exists { n => n.used = true; n.big }
}
