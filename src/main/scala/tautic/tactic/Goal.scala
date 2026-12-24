package tautic.tactic

import tautic.kernel.*
import tautic.syntax.LocalNames
import tautic.util.Json

/**
 * A single open proof obligation (goal) inside a tactic proof or interactive AI proof session.
 */
final case class ProofGoal(
  goalId: Int,
  label: String,
  localCtx: LocalCtx,
  targetType: Term
) {
  /** The term that stands for this goal's proof until the goal is solved. */
  def hole: Term =
    Holes.hole(goalId, localCtx.depth, label.drop(label.lastIndexOf(':') + 1).filter(c => c.isLetterOrDigit || c == '_'))

  /** The goals whose holes occur in the statement. */
  def namedGoals: Set[Int] =
    (targetType :: localCtx.entries.flatMap(e => e.ty :: e.value.toList)).flatMap(Holes.ids).toSet

  /** Apply `f` to the statement: the types and values of the context, and the target. */
  def mapStatement(f: Term => Term): ProofGoal = copy(
    localCtx = LocalCtx(localCtx.entries.map(e => e.copy(ty = f(e.ty), value = e.value.map(f)))),
    targetType = f(targetType)
  )

  private def isInternalSynthetic(name: String): Boolean =
    name.startsWith("_ih_") || name.startsWith("_ind_")

  def goalShape(kernelEnv: KernelEnv): String = {
    val normTarget = NbE.normalize(kernelEnv, localCtx, targetType)
    normTarget match {
      case Term.Pi(_, _, cod) =>
        if (Term.freeVarOccurs(cod, 0)) "forall" else "implication"
      case other =>
        val (head, _) = Term.splitApps(other)
        head match {
          case Term.Ind("Eq")     => "equality"
          case Term.Ind("And")    => "conjunction"
          case Term.Ind("Or")     => "disjunction"
          case Term.Ind("Iff")    => "iff"
          case Term.Ind("Exists") => "existential"
          case Term.Ind("False")  => "contradiction"
          case Term.Ind("True")   => "trivial"
          case Term.Ind(_)        => "inductive"
          case _                  => "proposition"
        }
    }
  }

  def formatHuman(kernelEnv: KernelEnv): String = {
    val sb = new StringBuilder
    sb.append(s"Goal #$goalId ($label):\n")
    val entriesOuterToInner = localCtx.entries.reverse
    var prefixNames: List[String] = Nil
    val visibleEntries = List.newBuilder[(String, String)]
    for (entry <- entriesOuterToInner) {
      if (!isInternalSynthetic(entry.name)) {
        val prettyTy = LocalNames.readable(Pretty.show(entry.ty, prefixNames))
        visibleEntries += (entry.name -> prettyTy)
      }
      prefixNames = entry.name :: prefixNames
    }
    val visible = visibleEntries.result()
    val maxNameLen = visible.map(_._1.length).maxOption.getOrElse(0)
    for ((name, prettyTy) <- visible) {
      val pad = " " * (maxNameLen - name.length)
      sb.append(s"  $name$pad : $prettyTy\n")
    }
    sb.append("  ----------------------------------------\n")
    val normTarget = NbE.normalize(kernelEnv, localCtx, targetType)
    sb.append(s"  ⊢ ${LocalNames.readable(Pretty.show(normTarget, localCtx.names))}\n")
    sb.toString
  }

  def toJson(kernelEnv: KernelEnv): Json = {
    val hypotheses = List.newBuilder[Json]
    val entriesOuterToInner = localCtx.entries.reverse
    var prefixNames: List[String] = Nil
    for (entry <- entriesOuterToInner) {
      if (!isInternalSynthetic(entry.name)) {
        hypotheses += Json.obj(
          "name" -> Json.Str(entry.name),
          "type" -> Json.Str(LocalNames.readable(Pretty.show(entry.ty, prefixNames)))
        )
      }
      prefixNames = entry.name :: prefixNames
    }
    val normTarget = NbE.normalize(kernelEnv, localCtx, targetType)
    Json.obj(
      "goalId" -> Json.Num(goalId),
      "label" -> Json.Str(label),
      "goalShape" -> Json.Str(goalShape(kernelEnv)),
      "hypotheses" -> Json.Arr(hypotheses.result()),
      "target" -> Json.Str(LocalNames.readable(Pretty.show(targetType, localCtx.names))),
      "normalizedTarget" -> Json.Str(LocalNames.readable(Pretty.show(normTarget, localCtx.names)))
    )
  }
}

/**
 * One move of a proof: `goal` was solved with `term`, which has a hole for each goal in `opened`.
 * Every tactic is recorded as a sequence of moves, so a proof can be rebuilt without running tactics.
 */
final case class Refinement(goal: ProofGoal, term: Term, opened: List[ProofGoal]) {
  /** Most terms that solve a goal have no holes, and nothing has to be filled in them. */
  private lazy val hasHoles: Boolean = Holes.ids(term).nonEmpty

  private[tactic] def filled(solutions: Map[Int, Term]): Term =
    if (hasHoles) Holes.fill(term)(solutions.get) else term

  def toJson: Json = Json.obj(
    "goal" -> Json.Num(goal.goalId),
    "term" -> Json.Str(Pretty.show(term, goal.localCtx.names)),
    "opened" -> Json.Arr(opened.map(g => Json.Num(g.goalId)))
  )
}

/**
 * Immutable proof state: a proof of `root` with a hole for each open goal.
 *
 * Because `ProofState` is purely immutable, both human interactive tactics and AI tree-search
 * agents can branch, backtrack, and explore multiple proof paths cleanly.
 * A tactic replaces a hole with a term that may have new holes. When `openGoals` is empty,
 * `buildProofTerm` yields a concrete core `Term` which MUST be verified from scratch by
 * `tautic.kernel.TypeChecker`.
 */
final case class ProofState(
  root: ProofGoal,
  openGoals: List[ProofGoal],
  nextGoalId: Int,
  /** Newest first, so every hole in a term belongs to an open goal or to an earlier element. */
  refinements: List[Refinement],
  usedSorry: Boolean = false,
  /** Goals whose holes occur in the statement of another goal. */
  shared: Set[Int] = Set.empty,
  /** For a proof inside another proof, the goals that were open there. Its statements may name them. */
  enclosing: List[ProofGoal] = Nil
) {
  def isSolved: Boolean = openGoals.isEmpty

  def currentGoal: Option[ProofGoal] = openGoals.headOption

  /** The whole proof, with `initialSolutions` in place of the goals that they solve. */
  def reconstruct(initialSolutions: Map[Int, Term]): Term =
    refinements.foldLeft(initialSolutions) { (solutions, step) =>
      solutions + (step.goal.goalId -> step.filled(solutions))
    }.getOrElse(root.goalId, root.hole)

  /** The proof so far, with a hole for each open goal. */
  def partialProof: Term = reconstruct(Map.empty)

  def buildProofTerm: Either[String, Term] =
    if (openGoals.nonEmpty) {
      Left(s"Proof incomplete: ${openGoals.length} remaining goal(s)")
    } else {
      Right(partialProof)
    }

  /**
   * Check that every way to solve the open goals proves the root: the kernel accepts the partial
   * proof once each hole is a constant of the type that its goal states.
   */
  def validate(kernelEnv: KernelEnv): Either[KernelError, Unit] = {
    val goals = (enclosing ++ openGoals).map(g => g.goalId -> g).toMap
    def constant(id: Int) = s"$$open_$id"
    def constants(term: Term): Term = Holes.replace(term) { (id, args) =>
      goals.get(id).map { goal =>
        val needed = args.zip(goal.localCtx.entries.reverse).collect { case (arg, entry) if entry.value.isEmpty => constants(arg) }
        Term.apps(Term.Const(constant(id)), needed)
      }
    }
    // A statement can name other goals, whose constants must come first.
    def add(env: KernelEnv, goal: ProofGoal, waiting: Set[Int]): Either[KernelError, KernelEnv] =
      if (env.contains(constant(goal.goalId))) Right(env)
      else if (waiting(goal.goalId)) Left(KernelError("T001", s"The statement of goal ${goal.goalId} depends on its own proof"))
      else {
        val ty = Holes.closedType(goal)
        val needed = Holes.ids(ty).toList.flatMap(goals.get)
        for {
          before <- needed.foldLeft[Either[KernelError, KernelEnv]](Right(env))((e, g) => e.flatMap(add(_, g, waiting + goal.goalId)))
          closed = constants(ty)
          _ <- TypeChecker.inferSort(before, LocalCtx.empty, closed)
        } yield before.addAxiom(AxiomEntry(constant(goal.goalId), closed))
      }
    val statement = root.mapStatement(constants)
    // Goals outside this proof matter only where it names them.
    val used = openGoals ++ (root.namedGoals ++ Holes.ids(partialProof)).flatMap(goals.get)
    for {
      env <- used.foldLeft[Either[KernelError, KernelEnv]](Right(kernelEnv))((e, g) => e.flatMap(add(_, g, Set.empty)))
      _ <- TypeChecker.check(env, statement.localCtx, constants(partialProof), statement.targetType)
    } yield ()
  }

  /**
   * Replace the hole of the focused (head) goal with a term. `combineHead` receives the hole of
   * each new subgoal and must place them in the context that the subgoal states. `newShared` lists
   * the new subgoals that the statement of another new subgoal names. Where other goals name the
   * focused goal, its term takes the place of the hole.
   */
  def replaceHead(
    newSubgoals: List[ProofGoal],
    combineHead: Map[Int, Term] => Term,
    newNextGoalId: Int,
    markSorry: Boolean = false,
    newShared: Set[Int] = Set.empty
  ): ProofState = {
    val solved = openGoals.head.goalId
    val term = combineHead(newSubgoals.map(g => g.goalId -> g.hole).toMap)
    val named = shared(solved)
    copy(
      openGoals = newSubgoals ++ (
        if (named) openGoals.tail.map(_.mapStatement(Holes.fill(_)(id => Option.when(id == solved)(term))))
        else openGoals.tail
      ),
      nextGoalId = newNextGoalId,
      refinements = Refinement(openGoals.head, term, newSubgoals) :: refinements,
      usedSorry = usedSorry || markSorry,
      shared = (if (named) shared - solved ++ newSubgoals.map(_.goalId) else shared) ++ newShared
    )
  }

  /** Start a separate proof of the focused goal. `absorb` puts its result back. */
  def isolateHead: ProofState =
    ProofState(openGoals.head, List(openGoals.head), nextGoalId, Nil, enclosing = openGoals.tail ++ enclosing)

  /** Add the moves of a proof from `isolateHead`. Goals that are still open there take the place of the goal here. */
  def absorb(goalId: Int, proof: ProofState): ProofState = {
    val named = shared(goalId)
    lazy val term = proof.partialProof
    val goals = openGoals.flatMap { g =>
      if (g.goalId == goalId) proof.openGoals
      else if (named) List(g.mapStatement(Holes.fill(_)(id => Option.when(id == goalId)(term))))
      else List(g)
    }
    copy(
      openGoals = goals,
      nextGoalId = proof.nextGoalId,
      refinements = proof.refinements ++ refinements,
      usedSorry = usedSorry || proof.usedSorry,
      shared = (if (named) shared - goalId ++ proof.openGoals.map(_.goalId) else shared) ++ proof.shared
    )
  }

  /** The moves that lead from `before` to this state, oldest first. */
  def movesSince(before: ProofState): List[Refinement] =
    refinements.take(refinements.length - before.refinements.length).reverse

  /**
   * Apply one recorded move. This is the whole meaning of a tactic step: the term must have the type
   * that the goal states, for any way to solve the goals that it opens.
   */
  def play(kernelEnv: KernelEnv, move: Refinement): Either[KernelError, ProofState] = {
    val id = move.goal.goalId
    focusGoal(id).toRight(KernelError("T001", s"Goal $id is not open")).flatMap { focused =>
      val fresh = move.opened.map(_.goalId)
      if (fresh.exists(_ < nextGoalId) || fresh.distinct.length != fresh.length)
        Left(KernelError("T001", s"The goals that solve goal $id must be new"))
      else {
        val alone = focused.isolateHead
        val next = alone.replaceHead(move.opened, _ => move.term, (nextGoalId :: fresh.map(_ + 1)).max, newShared = named(move.opened))
        next.validate(kernelEnv).map(_ => absorb(id, next))
      }
    }
  }

  /** The goals in `among` that a statement in `among` names. */
  private def named(among: List[ProofGoal]): Set[Int] =
    among.flatMap(_.namedGoals).toSet.intersect(among.map(_.goalId).toSet)

  /** Rebuild this state from its moves alone, checking each of them. No tactic, search or unification runs. */
  def replay(kernelEnv: KernelEnv): Either[KernelError, ProofState] =
    refinements.reverse.foldLeft[Either[KernelError, ProofState]](
      Right(ProofState(root, List(root), root.goalId + 1, Nil, enclosing = enclosing))
    )((state, move) => state.flatMap(_.play(kernelEnv, move)))

  /** Focus a specific goal by index (for multi-goal tactics or AI selection). */
  def focusGoal(goalId: Int): Option[ProofState] = {
    val idx = openGoals.indexWhere(_.goalId == goalId)
    if (idx < 0) None
    else {
      val chosen = openGoals(idx)
      val rest = openGoals.patch(idx, Nil, 1)
      Some(copy(openGoals = chosen :: rest))
    }
  }
}

object ProofState {
  /** The statement can come from inside another proof, so the new goals must not reuse the ids of its holes. */
  def initial(localCtx: LocalCtx, targetType: Term, label: String = "main"): ProofState = {
    val goal = ProofGoal(0, label, localCtx, targetType)
    val firstId = goal.namedGoals.maxOption.fold(0)(_ + 1)
    val rootGoal = goal.copy(goalId = firstId)
    ProofState(root = rootGoal, openGoals = List(rootGoal), nextGoalId = firstId + 1, refinements = Nil)
  }
}

final case class TacticSuggestion(
  tactic: String,
  confidence: Double,
  rationale: String
) {
  def toJson: Json = Json.obj(
    "tactic" -> Json.Str(tactic),
    "confidence" -> Json.Num(confidence),
    "rationale" -> Json.Str(rationale)
  )
}
