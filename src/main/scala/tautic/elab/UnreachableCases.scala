package tautic.elab

import scala.collection.mutable
import tautic.kernel.*
import tautic.syntax.{MatchCase, Pattern, SurfaceExpr}
import tautic.util.Diagnostic

/**
 * Finds the cases of a `match` that no value can reach, because the cases before them take every value they accept.
 *
 * It asks for each case whether it accepts a value that all earlier cases without a guard leave over. A case that
 * only the indices of a type rule out is not reported.
 */
private[elab] object UnreachableCases {
  /** `scrutinee` is the type of the matched value, if it has constructors. */
  def warn(env: ElabEnv, matched: SurfaceExpr.MatchExpr, scrutinee: Option[Term]): Unit =
    for (log <- env.log if matched.cases.lengthIs > 1 && !compiled(matched))
      find(env.kernelEnv, matched.cases, scrutinee).foreach { c =>
        log.warn(Diagnostic(Diagnostic.Severity.Warning, "W001",
          "This case is never reached: the cases before it take every value that it accepts", c.pattern.span))
      }

  // The pattern compiler makes matches on the fields of a constructor, with cases that the source does not have.
  private def compiled(matched: SurfaceExpr.MatchExpr): Boolean = matched.scrutinee match {
    case SurfaceExpr.VarExpr(name, _) => name.matches("_f\\d+_.*")
    case _ => false
  }

  def find(kernel: KernelEnv, cases: List[MatchCase], scrutinee: Option[Term]): List[MatchCase] = {
    val earlier = mutable.ListBuffer.empty[List[Pattern]]
    cases.filter { c =>
      val reached = new Search(kernel).reaches(earlier.toList, List(c.pattern), List(scrutinee), 0)
      if (c.guard.isEmpty) earlier += List(c.pattern)
      !reached
    }
  }

  private enum Head {
    case Anything
    case Constructor(name: String, args: List[Pattern])
    case Literal(value: Any)
  }
  import Head.*

  /** The search can take exponential time, so it gives up at a limit and then calls the case reachable. */
  private final class Search(kernel: KernelEnv) {
    private var steps = 0

    /** Whether `row` accepts a value that no row of `earlier` accepts. The rows have a pattern for each type. */
    def reaches(earlier: List[List[Pattern]], row: List[Pattern], types: List[Option[Term]], depth: Int): Boolean = {
      steps += 1
      if (steps > 10000 || depth > 500) true
      else row match {
        case Nil => earlier.isEmpty
        case first :: rest =>
          // With `Zero` or `Succ` in the column, its numbers are constructors too. Otherwise they are just different values.
          val unary = (first :: earlier.map(_.head)).exists {
            case Pattern.Ctor(_, "Zero" | "Succ", _, _) => true
            case _ => false
          }
          val rows = earlier.map(r => head(r.head, unary) -> r.tail)

          def constructor(name: String, args: List[Pattern]): Boolean = {
            val wildcards = args.map(a => Pattern.Wildcard(a.span))
            val kept = rows.collect {
              case (Constructor(`name`, as), tail) if as.length == args.length => as ++ tail
              case (Anything, tail) => wildcards ++ tail
            }
            reaches(kept, args ++ rest, fields(types.head, name, args.length) ++ types.tail, depth + 1)
          }

          head(first, unary) match {
            case Constructor(name, args) => constructor(name, args)
            case Literal(value) =>
              reaches(rows.collect { case (Literal(`value`) | Anything, tail) => tail }, rest, types.tail, depth + 1)
            case Anything =>
              val used = rows.collect { case (Constructor(name, _), _) => name }.toSet
              types.head.flatMap(entry).map(_._1.constructors).filter(cs => used.nonEmpty && cs.forall(c => used(c.name))) match {
                case Some(all) => all.exists(c => constructor(c.name, List.fill(c.arity)(Pattern.Wildcard(first.span))))
                case None => reaches(rows.collect { case (Anything, tail) => tail }, rest, types.tail, depth + 1)
              }
          }
      }
    }

    private def entry(ty: Term): Option[(IndEntry, List[Term])] = Term.splitApps(ty) match {
      case (Term.Ind(name), args) => kernel.inductives.get(name).map(ind => ind -> args.take(ind.numParams))
      case _ => None
    }

    private def fields(ty: Option[Term], name: String, count: Int): List[Option[Term]] =
      (for {
        (ind, params) <- ty.flatMap(entry)
        c <- ind.ctor(name) if c.arity == count && params.length == ind.numParams
      } yield ind.instantiateFields(c, params).map(b => Some(b.ty))).getOrElse(List.fill(count)(None))
  }

  private def head(pattern: Pattern, unary: Boolean): Head = pattern match {
    case Pattern.Wildcard(_) | Pattern.Var(_, _) => Anything
    case Pattern.Ctor(_, name, args, _) => Constructor(name, args)
    case Pattern.BoolLit(value, _) => Constructor(if (value) "True" else "False", Nil)
    case Pattern.Cons(first, rest, _) => Constructor("Cons", List(first, rest))
    case Pattern.ListLit(Nil, _) => Constructor("Nil", Nil)
    case Pattern.ListLit(first :: rest, at) => Constructor("Cons", List(first, Pattern.ListLit(rest, at)))
    case Pattern.BigUIntLit(0, _) if unary => Constructor("Zero", Nil)
    case Pattern.BigUIntLit(n, at) if unary && n > 0 => Constructor("Succ", List(Pattern.BigUIntLit(n - 1, at)))
    case Pattern.BigUIntLit(n, _) => Literal(BigInt(n))
    case Pattern.ZLit(n, _) => Literal(n)
    case Pattern.StrLit(text, _) => Literal(text)
  }
}
