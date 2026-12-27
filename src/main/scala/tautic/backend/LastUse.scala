package tautic.backend

import java.util.IdentityHashMap
import tautic.extract.ExtractedType
import tautic.own.{Code, How, Var}

/** Finds the places in a body where a borrowed variable is read for the last time, so that
  * the value can be reused instead of copied.
  *
  * A place is a variable with a path of field positions. A value that is only read counts as
  * used until the operation that reads it has run. */
private[backend] final class LastUse(body: Code) {
  private type Places = Set[(Var, List[Int])]

  private val aliases = new IdentityHashMap[Var, Places]
  private val mentioned = new IdentityHashMap[Code, Places]
  private val last = new IdentityHashMap[Code, Unit]
  go(body, Set.empty)

  /** Whether nothing that `use` refers to is needed after it. */
  def apply(use: Code): Boolean = last.containsKey(use)

  private def places(v: Var): Places = Option(aliases.get(v)).getOrElse(Set(v -> Nil))

  /** Everything that the value of `c` may refer to. */
  private def mentions(c: Code): Places = {
    val known = mentioned.get(c)
    if (known != null) known
    else {
      val r = c match {
        case Code.Use(v, _) => places(v)
        case Code.Closure(_, captures, _, _) => captures.flatMap(c => places(c._1)).toSet
        case _ => LastUse.children(c).foldLeft(Set.empty: Places)(_ ++ mentions(_))
      }
      mentioned.put(c, r)
      r
    }
  }

  private def overlap(a: Places, b: Places): Boolean =
    a.exists((v, p) => b.exists((w, q) => (v eq w) && (p.startsWith(q) || q.startsWith(p))))

  /** Visits `c`, after which `after` is still needed. Returns what is needed before it. */
  private def go(c: Code, after: Places): Places = c match {
    case Code.Literal(_) | Code.Fail(_) => after
    case Code.Use(v, _) =>
      val here = places(v)
      if (!overlap(here, after)) last.put(c, ())
      after ++ here
    case Code.Construct(_, _, args) => sequence(args.map(_._1 -> false), after)
    case Code.Partial(_, args) => sequence(args.map(_._1 -> false), after)
    case Code.Integer(_, args) => sequence(args.map(_._1 -> true), after)
    case Code.Text(_, args) => sequence(args.map(_._1 -> true), after)
    case Code.Call(_, args) => sequence(args.map(a => a._1 -> !a._3), after)
    case Code.Apply(f, args) => sequence((f -> true) :: args.map(a => a._1 -> a._3), after)
    case Code.Clone(value) => go(value, after)
    case Code.Let(v, value, alias, rest) =>
      if (alias) aliases.put(v, mentions(value))
      go(value, go(rest, after))
    case Code.Match(_, s, branches) =>
      val needed = branches.map { (_, fields, code) =>
        for (case (Some(v), i) <- fields.zipWithIndex) aliases.put(v, s match {
          case Code.Use(u, _) => places(u).map((w, path) => (w, path :+ i))
          case _ => mentions(s) + (v -> Nil)
        })
        go(code, after)
      }
      go(s, needed.foldLeft(after)(_ ++ _))
    case Code.Closure(_, captures, code, _) =>
      val captured = captures.flatMap(c => places(c._1)).toSet
      go(code, captured)
      after ++ captured
  }

  /** The flags say which values are borrowed until all of them were computed. */
  private def sequence(cs: List[(Code, Boolean)], after: Places): Places = {
    val earlier = cs.scanLeft(Set.empty: Places) { case (held, (c, borrowed)) => if (borrowed) held ++ mentions(c) else held }
    cs.zip(earlier).foldRight(after) { case (((c, _), held), needed) => go(c, needed ++ held) }
  }
}

private[backend] object LastUse {
  /** The variables from outside of `c` that lose their value in it, or a part of it. A borrow is among them if
    * it is the `last` one, because the backend may turn it into a move. */
  def givenAway(c: Code, last: Option[LastUse]): Set[Var] = {
    val from = new IdentityHashMap[Var, Set[Var]]
    def outer(v: Var): Set[Var] = Option(from.get(v)).getOrElse(Set(v))
    def mentioned(c: Code): Set[Var] = variables(c).flatMap(outer).toSet
    def go(c: Code): Set[Var] = c match {
      case Code.Use(v, How.Move) => outer(v)
      case Code.Use(v, _) => if (last.exists(_(c))) outer(v) else Set.empty
      case Code.Closure(params, captures, code, _) =>
        for ((p, _) <- params) from.put(p, Set.empty)
        captures.collect { case (v, How.Move) => outer(v) }.flatten.toSet ++ go(code)
      case Code.Let(v, value, alias, rest) =>
        val first = go(value)
        from.put(v, if (alias) mentioned(value) else Set.empty)
        first ++ go(rest)
      case Code.Match(_, s, branches) =>
        val first = go(s)
        val around = mentioned(s)
        for ((_, fields, _) <- branches; v <- fields.flatten) from.put(v, around)
        branches.foldLeft(first)((all, b) => all ++ go(b._3))
      case _ => children(c).foldLeft(Set.empty[Var])(_ ++ go(_))
    }
    go(c)
  }

  /** Whether the value of `c`, if it is only read, can be a part of something else. */
  def lends(c: Code, isWord: ExtractedType => Boolean): Boolean = c match {
    case Code.Use(v, _) => !isWord(v.ty)
    case Code.Let(_, _, _, rest) => lends(rest, isWord)
    case Code.Match(_, _, branches) => branches.exists(b => lends(b._3, isWord))
    case Code.Closure(_, captures, _, _) => captures.nonEmpty
    case _ => false
  }

  /** The variables that occur in `c`. */
  def variables(c: Code): List[Var] = c match {
    case Code.Literal(_) | Code.Fail(_) => Nil
    case Code.Use(v, _) => List(v)
    case Code.Closure(_, captures, _, _) => captures.map(_._1)
    case _ => children(c).flatMap(variables)
  }
  def children(c: Code): List[Code] = c match {
    case Code.Literal(_) | Code.Fail(_) | Code.Use(_, _) | Code.Closure(_, _, _, _) => Nil
    case Code.Construct(_, _, args) => args.map(_._1)
    case Code.Integer(_, args) => args.map(_._1)
    case Code.Text(_, args) => args.map(_._1)
    case Code.Partial(_, args) => args.map(_._1)
    case Code.Call(_, args) => args.map(_._1)
    case Code.Apply(f, args) => f :: args.map(_._1)
    case Code.Let(_, value, _, rest) => List(value, rest)
    case Code.Match(_, s, branches) => s :: branches.map(_._3)
    case Code.Clone(value) => List(value)
  }
}
