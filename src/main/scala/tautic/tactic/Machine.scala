package tautic.tactic

import scala.annotation.tailrec
import tautic.elab.ElabEnv
import tautic.syntax.{TacticCaseBranch, TacticStmt}
import tautic.util.{Diagnostic, Span}

/**
 * The small-step machine that runs tactics.
 *
 * A configuration has the instructions that remain, the proof state, and the alternatives to return
 * to when a tactic fails. Only `Machine.Instr.Run` of a tactic that is not a combinator changes the
 * proof, and it does so by solving goals with terms (`ProofState.replaceHead`). Everything else here
 * decides which tactic runs next and on which goal, so it cannot make a proof wrong.
 */
private[tactic] object Machine {
  type Result = Either[Diagnostic, (ElabEnv, ProofState)]

  enum Instr {
    case Run(stmt: TacticStmt)
    /** Run instructions on one goal, which is then the only goal they can see. */
    case On(goalId: Int, body: List[Instr])
    /** The end of `On`: put the isolated proof back into the state around it. */
    case Leave(outer: ProofState, goalId: Int)
    /** Run `body` on each goal that is not in `known`. */
    case OnNew(known: Set[Int], body: List[Instr])
    /** Ordered choice. The first alternative that succeeds is final. */
    case Choose(alternatives: List[List[Instr]], otherwise: Option[Diagnostic])
    /** Drop the newest alternative, because the choice that it belongs to has succeeded. */
    case Commit
    /** Fail if the focused goal and the number of goals are still the same as in `before`. */
    case Progress(before: ProofState)
    case Repeat(body: List[Instr], limit: Int)
    /** Fail if goals are left. */
    case Solved(error: List[ProofGoal] => Diagnostic)
    /** Observe a source block, one of its tactics, and the end of both. These never change the state. */
    case Begin(span: Span)
    case Record(stmt: TacticStmt)
    case End
  }
  import Instr.*

  /** A source block, with its record if someone observes it, and the tactic that runs in it. */
  private final case class Observed(block: Option[ProofTrace.Block], running: Option[TacticStmt] = None)

  private final case class Handler(todo: List[Instr], env: ElabEnv, state: ProofState, observed: List[Observed])

  /** The innermost block that has a record. */
  private def recorded(observed: List[Observed]): Option[ProofTrace.Block] = observed.flatMap(_.block).headOption

  private final case class Config(
    todo: List[Instr],
    env: ElabEnv,
    state: ProofState,
    handlers: List[Handler] = Nil,
    observed: List[Observed] = Nil
  )

  def run(env: ElabEnv, state: ProofState, todo: List[Instr]): Result = loop(Config(todo, env, state))

  /** Run the tactics of a source block, observed when `span` is given. */
  def script(tactics: List[TacticStmt], span: Option[Span]): List[Instr] = span match {
    case Some(s) => Begin(s) :: tactics.flatMap(t => List(Run(t), Record(t))) ::: List(End)
    case None    => tactics.map(Run(_))
  }

  @tailrec private def loop(c: Config): Result = c.todo match {
    case Nil => Right((c.env, c.state))
    case instr :: rest =>
      // `Record` marks the end of a tactic, so the tactic that starts now is known from it.
      val started = (rest, c.observed) match {
        case (Record(stmt) :: _, top :: outer) => c.copy(todo = rest, observed = top.copy(running = Some(stmt)) :: outer)
        case _                                 => c.copy(todo = rest)
      }
      next(instr, started) match {
        case Right(following) => loop(following)
        case Left(error)      =>
          val failed = started.observed.dropRight(started.handlers.headOption.fold(0)(_.observed.length))
          for (o <- failed; block <- o.block; stmt <- o.running) block.record(stmt, Left(error))
          started.handlers match {
            case h :: outer => loop(Config(h.todo, h.env, h.state, outer, h.observed))
            case Nil        => Left(error)
          }
      }
  }

  /** One transition, where `c.todo` no longer has `instr`. `Left` is failure. */
  private def next(instr: Instr, c: Config): Either[Diagnostic, Config] = instr match {
    case Run(stmt) => expand(stmt, c)

    case On(goalId, body) =>
      Right(c.state.focusGoal(goalId) match {
        case Some(focused) => c.copy(todo = body ::: Leave(c.state, goalId) :: c.todo, state = focused.isolateHead)
        case None          => c
      })

    case Leave(outer, goalId) =>
      c.env.proofTrace.foreach(_.recordChildren(recorded(c.observed), goalId, c.state.openGoals))
      Right(c.copy(state = outer.absorb(goalId, c.state)))

    case OnNew(known, body) =>
      val goals = c.state.openGoals.map(_.goalId).filterNot(known)
      Right(c.copy(todo = goals.map(On(_, body)) ::: c.todo))

    case Choose(alternative :: others, otherwise) =>
      val handler = Handler(Choose(others, otherwise) :: c.todo, c.env, c.state, c.observed)
      Right(c.copy(todo = alternative ::: Commit :: c.todo, handlers = handler :: c.handlers))
    case Choose(Nil, otherwise) => otherwise.toLeft(c)
    case Commit                 => Right(c.copy(handlers = c.handlers.tail))

    case Progress(before) =>
      val goal = before.openGoals.head
      val same = c.state.openGoals.length == before.openGoals.length &&
        c.state.openGoals.headOption.exists(g => g.targetType == goal.targetType && g.localCtx == goal.localCtx)
      Either.cond(!same, c, Diagnostic(Diagnostic.Severity.Error, "T074", "The tactic made no progress", Span.synthetic))

    case Repeat(_, limit) if limit <= 0 || c.state.isSolved => Right(c)
    case Repeat(body, limit) =>
      val again = On(c.state.openGoals.head.goalId, body) :: Progress(c.state) :: Repeat(body, limit - 1) :: Nil
      Right(c.copy(todo = Choose(List(again), None) :: c.todo))

    case Solved(error) => Either.cond(c.state.isSolved, c, error(c.state.openGoals))

    case Begin(span) =>
      val block = c.env.proofTrace.flatMap(_.begin(span, c.env, c.state, recorded(c.observed)))
      Right(c.copy(observed = Observed(block) :: c.observed))
    case Record(stmt) =>
      c.observed.head.block.foreach(_.record(stmt, Right((c.env, c.state))))
      Right(c.copy(observed = c.observed.head.copy(running = None) :: c.observed.tail))
    case End => Right(c.copy(observed = c.observed.tail))
  }

  /** Replace a combinator with the instructions that define it, or run any other tactic. */
  private def expand(stmt: TacticStmt, c: Config): Either[Diagnostic, Config] = {
    def instead(todo: Instr*) = Right(c.copy(todo = todo.toList ::: c.todo))
    def perform(tactic: TacticStmt)(more: ProofState => List[Instr]) = {
      val result = c.env.proofTrace match {
        case Some(trace) => trace.within(recorded(c.observed))(Tactics.perform(c.env, c.state, tactic))
        case None        => Tactics.perform(c.env, c.state, tactic)
      }
      result.map((env, state) => c.copy(todo = more(state) ::: c.todo, env = env, state = state))
    }
    def head = c.state.openGoals.head.goalId
    def branches(cases: List[TacticCaseBranch])(state: ProofState): List[Instr] = {
      val byName = cases.map(b => s"case ${b.ctorName}" -> b).toMap
      val created = state.openGoals.dropRight(c.state.openGoals.length - 1)
      for (goal <- created; branch <- byName.get(goal.label)) yield On(goal.goalId, script(branch.body, Some(branch.span)) :+ Solved { left =>
        val goals = left.map(_.formatHuman(c.env.kernelEnv)).mkString("\n")
        Diagnostic(Diagnostic.Severity.Error, "T023", s"Case '${branch.ctorName}' left unsolved goal(s):\n$goals", branch.span)
      })
    }

    stmt match {
      case TacticStmt.Try(_, _) | TacticStmt.Repeat(_, _, _) | TacticStmt.AllGoals(_, _) if c.state.isSolved => Right(c)
      case _ if c.state.isSolved =>
        Left(Diagnostic(Diagnostic.Severity.Error, "T001", s"No open goals remaining for tactic", stmt.span,
          hint = Some("The proof is complete before this tactic. Remove it")))

      case TacticStmt.Block(body, span)      => instead(script(body, Some(span))*)
      case TacticStmt.Try(body, _)           => instead(Choose(List(List(On(head, script(body, None)))), None))
      case TacticStmt.Repeat(body, limit, _) => instead(Repeat(script(body, None), limit.getOrElse(32)))
      case TacticStmt.AllGoals(body, _)      => instead(OnNew(Set.empty, script(body, None)))
      case TacticStmt.SeqAll(first, after, _) =>
        instead(Run(first), OnNew(c.state.openGoals.tail.map(_.goalId).toSet, List(Run(after))))
      case TacticStmt.First(alternatives, span) =>
        val failure = Diagnostic(Diagnostic.Severity.Error, "T074", "All branches of 'first { ... }' failed", span)
        instead(Choose(alternatives.map(body => List(On(head, script(body, None)))), Some(failure)))

      case TacticStmt.Induction(_, cases, _)  => perform(stmt)(branches(cases))
      case TacticStmt.Cases(_, _, cases, _)   => perform(stmt)(branches(cases))
      case TacticStmt.ByCases(_, _, cases, _) => perform(stmt)(branches(cases))
      case TacticStmt.Have(name, _, proof, span) =>
        perform(stmt) { state =>
          List(On(state.openGoals.head.goalId, script(proof, Some(span)) :+ Solved { left =>
            val goals = left.map(_.formatHuman(c.env.kernelEnv)).mkString("\n")
            Diagnostic(Diagnostic.Severity.Error, "T037", s"'have($name)' proof incomplete:\n$goals", span)
          }))
        }
      case _ => perform(stmt)(_ => Nil)
    }
  }
}
