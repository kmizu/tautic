package tautic.own

import tautic.extract.{ExtractedExpr, ExtractedType}
import tautic.kernel.{StrPrimOp, ZPrimOp}

/** A run-time variable. `detached` marks a copyable field that is used after the value around
  * it was moved, so that it has to be copied when it is bound. */
final class Var(val name: String, val ty: ExtractedType) {
  var detached: Boolean = false
}

enum How {
  case Move, Borrow
  /** A copyable value. Whoever needs to own it takes a copy. */
  case Copy
}

/** Code with explicit moves and borrows, produced by [[OwnershipCheck]] in the same pass that
  * accepts the program. The backend decides nothing about ownership on its own.
  *
  * Lists of arguments are in evaluation order and carry the position of each argument. */
enum Code {
  case Literal(value: ExtractedExpr)
  case Fail(reason: String)
  case Use(variable: Var, how: How)
  case Construct(ind: String, ctor: String, args: List[(Code, Int)])
  case Integer(op: ZPrimOp, args: List[(Code, Int)])
  case Text(op: StrPrimOp, args: List[(Code, Int)])
  /** `alias` names a borrowed value. Otherwise the variable owns the value. */
  case Let(variable: Var, value: Code, alias: Boolean, body: Code)
  case Match(ind: String, scrutinee: Code, branches: List[(String, List[Option[Var]], Code)])
  /** `params` say whether the argument is lent. A closure that does not escape can live on the stack. */
  case Closure(params: List[(Var, Boolean)], captures: List[(Var, How)], body: Code, escapes: Boolean)
  /** The flag of an argument says whether the callee owns it. */
  case Call(name: String, args: List[(Code, Int, Boolean)])
  /** A definition with missing arguments. The function owns the arguments given. */
  case Partial(name: String, args: List[(Code, Int)])
  /** The flag of an argument says whether it is lent. */
  case Apply(function: Code, args: List[(Code, Int, Boolean)])
  case Clone(value: Code)
}

final case class OwnedDef(name: String, params: List[(Var, Boolean)], result: ExtractedType, body: Code)
