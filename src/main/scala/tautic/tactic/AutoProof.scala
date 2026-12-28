package tautic.tactic

import java.util.IdentityHashMap
import tautic.elab.ElabEnv
import tautic.kernel.*
import tautic.util.Span

/**
 * The search behind `verify`.
 *
 * It works on one goal at a time and only uses moves that other tactics have: introduce, take apart, split into cases,
 * rewrite, use a fact, choose a witness, induction. Moves that lose nothing are made at once. The others are tried in a fixed
 * order within `Limits` and a number of steps, so the same goal always has the same result on every computer.
 *
 * A goal's context only grows. `spent` has the levels of the hypotheses that newer ones replace.
 */
private[tactic] final class AutoProof(start: ElabEnv, span: Span, private var steps: Int) {
  import AutoProof.*

  var env: ElabEnv = start
  private def kernel: KernelEnv = env.kernelEnv

  /** The first case that no move could prove, among the cases that every proof has to deal with. */
  var remaining: Option[ProofGoal] = None

  /** The entry of the context at `index`, counted from the innermost one, with its type in normal form. */
  private final case class Hyp(index: Int, level: Int, ty: Term, isProof: Boolean)

  // ------------------------------------------------------------------ contexts

  // The rest of the context from an entry on is one object for all goals that share it.
  private val types = new IdentityHashMap[List[LocalEntry], (Term, Boolean)]
  private def entry(rest: List[LocalEntry]): (Term, Boolean) = {
    val known = types.get(rest)
    if (known != null) known
    else {
      val ctx = LocalCtx(rest.tail)
      val ty = NbE.normalize(kernel, ctx, rest.head.ty)
      val found = (ty, isProposition(ctx, ty))
      types.put(rest, found)
      found
    }
  }
  private def isProposition(ctx: LocalCtx, ty: Term): Boolean = Term.splitApps(telescope(ty)._2)._1 match {
    case Term.Ind(n) => kernel.inductives.get(n).exists(_.sort == Sort.Prop)
    case Term.ZType | Term.StrType | Term.USort(_) => false
    case _ => TypeChecker.inferSort(kernel, ctx, ty).contains(Sort.Prop)
  }

  private def hypotheses(goal: ProofGoal, spent: Set[Int]): List[Hyp] = {
    val depth = goal.localCtx.depth
    goal.localCtx.entries.tails.zipWithIndex.collect {
      case (rest, i) if rest.nonEmpty && !spent(depth - 1 - i) =>
        val (ty, isProof) = entry(rest)
        Hyp(i, depth - 1 - i, Term.shift(ty, i + 1), isProof)
    }.toList
  }

  private def normal(goal: ProofGoal, t: Term): Term = NbE.normalize(kernel, goal.localCtx, t)

  private def solveWith(state: ProofState, proof: Term): ProofState = state.replaceHead(Nil, _ => proof, state.nextGoalId)

  private def subgoal(state: ProofState, ctx: LocalCtx, target: Term)(term: Term => Term): ProofState = {
    val id = state.nextGoalId
    state.replaceHead(List(ProofGoal(id, state.openGoals.head.label, ctx, target)), holes => term(holes(id)), id + 1)
  }

  /** Put copies of hypotheses in front of the target, so that a split or a rewrite changes them as well. */
  private def push(state: ProofState, indices: Seq[Int]): ProofState =
    if (indices.isEmpty) state
    else {
      val goal = state.openGoals.head
      val outerFirst = indices.distinct.sorted.reverse.toList
      val target = outerFirst.foldRight(goal.targetType) { (i, body) =>
        Term.Pi(goal.localCtx.entries(i).name, goal.localCtx.lookupType(i).get,
          Tactics.replaceVarInTerm(Term.shift(body, 1), i + 1, Term.Var(0)))
      }
      subgoal(state, goal.localCtx, target)(Term.apps(_, outerFirst.map(Term.Var(_))))
    }

  /** Prove each open goal on its own. */
  private def each(state: ProofState)(prove: ProofState => Option[ProofState]): Option[ProofState] =
    state.openGoals.foldLeft(Option(state)) { (now, g) =>
      now.flatMap(s => prove(s.focusGoal(g.goalId).get.isolateHead).map(s.absorb(g.goalId, _)))
    }

  // ------------------------------------------------------------------ the search

  def prove(state: ProofState): Option[ProofState] =
    search(state, Set.empty, AutoProof.Start).filter { solved =>
      val goal = state.openGoals.head
      !replacedNextToProof || solved.buildProofTerm.exists(TypeChecker.check(kernel, goal.localCtx, _, goal.targetType).isRight)
    }

  // Replacing a term that the type of a proof inside the target mentions can give a term without a type.
  private var replacedNextToProof = false
  private def hasProofInside(n: Node): Boolean = {
    def go(t: Term, k: Int): Boolean = t match {
      case Term.Var(i) => n.proofs.exists(_.index == i - k)
      case Term.App(_: Term.Match, _) | Term.App(Term.Ctor("Eq", _), _) => true
      case _ =>
        var found = false
        Matching.children(t)((c, bound) => if (!found) found = go(c, k + bound))
        found
    }
    go(n.target, 0)
  }

  private def search(state: ProofState, spent: Set[Int], left: Limits): Option[ProofState] = {
    steps -= 1
    if (steps <= 0 || Thread.currentThread.isInterrupted) None
    else try attempt(state, spent, left) catch { case _: FuelExceededException => None }
  }

  /** Try a move that often leads nowhere with a part of the steps that are left. */
  private def within(limit: Int)(move: => Option[ProofState]): Option[ProofState] = {
    val kept = math.max(0, steps - limit)
    steps -= kept
    val result = move
    steps = kept + math.max(0, steps)
    result
  }

  private def attempt(state: ProofState, spent: Set[Int], left: Limits): Option[ProofState] = {
    val goal = state.openGoals.head
    val target = normal(goal, goal.targetType)
    target match {
      case Term.Pi(name, _, _) =>
        val base = if (name == "_" || name.isEmpty) "h" else name
        val fresh = if (goal.localCtx.names.contains(base)) s"${base}_${goal.localCtx.depth}" else base
        return Tactics.tacticIntro(env, state, List(fresh), span).toOption.flatMap((_, s) => search(s, spent, left))
      case _ => ()
    }
    if (first) {
      first = false
      byRingLaws(state, target) match {
        case Some(solved) => return Some(solved)
        case None => ()
      }
    }
    val hyps = hypotheses(goal, spent)
    steps -= (target :: hyps.map(_.ty)).map(size).sum / 2000
    val now = Node(state, goal, target, hyps, spent, left)
    takeApart(now) match {
      case Some(result) => return result
      case None => ()
    }
    val proved = close(now).orElse {
      simplify(now) match {
        case Some(simpler) => search(simpler, spent, left)
        case None => Term.splitApps(target) match {
          case (Term.Ind("Iff"), _) => splitGoal(now)
          // What the parts of a conjunction have in common is done once. An induction may need all of them.
          case (Term.Ind("And"), _) => splitCases(now, keepRecords = true).orElse(applyFact(now))
            .orElse(if (stuck(target).exists(isRecordOfCall)) within(80)(splitCases(now)).orElse(induct(now)) else None)
            .orElse(splitGoal(now)).orElse(induct(now))
          case _ => decide(now)
        }
      }
    }
    if (proved.isEmpty && remaining.isEmpty && left.copy(splits = 0) == Start.copy(splits = 0)) remaining = Some(goal)
    proved
  }

  /** An equation in a ring other than the integers is tried once, before any move hides the operations of the ring. */
  private var first = true
  private def byRingLaws(state: ProofState, target: Term): Option[ProofState] = Matching.equation(target).flatMap { case (_, ty, _, _) =>
    if (ty == Term.ZType || ty == BigUIntType || ty == BoolType || !RingTactic.isAvailable(env)) None
    else ArithTactic.solve(env, state, span).toOption.map(_._2)
  }

  private def size(t: Term): Int = {
    var n = 1
    Matching.children(t)((c, _) => n += size(c))
    n
  }

  private final case class Node(state: ProofState, goal: ProofGoal, target: Term, hyps: List[Hyp], spent: Set[Int], left: Limits) {
    val proofs: List[Hyp] = hyps.filter(_.isProof)
    def depth: Int = goal.localCtx.depth
    /** Hypotheses to carry along when `x` changes: those about it, and the proofs in the target whose type mentions it. */
    def about(x: Int): List[Int] = {
      val live = proofs.filter(h => h.index < x && Term.freeVarOccurs(h.ty, x)).map(_.index)
      val used = (0 until x).filter(i => !live.contains(i) && Term.freeVarOccurs(target, i) &&
        Term.freeVarOccurs(goal.localCtx.lookupType(i).get, x))
      live ++ used
    }
    def after(indices: Iterable[Int]): Set[Int] = spent ++ indices.map(depth - 1 - _)
  }

  /** Moves on hypotheses that lose nothing. The inner result is that of the whole goal. */
  private def takeApart(n: Node): Option[Option[ProofState]] = {
    val moves = n.proofs.iterator.flatMap { h =>
      Term.splitApps(h.ty) match {
        case (Term.Ind("And"), _) =>
          val parts = Fact(n.goal.localCtx.entries(h.index).name, Term.Var(h.index), Nil, h.ty).split
          Some(search(assume(n.state, parts.map(f => (f.name, f.conclusion, f.proofFor(Nil)))), n.after(List(h.index)), n.left))
        case (Term.Ind("Iff" | "Exists"), _) =>
          cases(n.state, Term.Var(h.index), h.ty, None).map(s => each(s)(search(_, n.after(List(h.index)), n.left)))
        case _ => Matching.equation(h.ty).flatMap { case (_, _, a, b) => equality(n, h, a, b) }
      }
    }
    moves.nextOption()
  }

  /** A sum without products. */
  private def isSum(t: Term): Boolean = Term.splitApps(t) match {
    case (Term.ZOp(ZPrimOp.Add | ZPrimOp.Sub, as), Nil) => as.forall(isLinear)
    case (h, as @ List(_, _)) => (ArithTactic.isAddHead(h) || Matching.headKey(t) == "sub/2") && as.forall(isLinear)
    case _ => false
  }
  private def isLinear(t: Term): Boolean = !Matching.calls(t).exists {
    case Term.ZOp(ZPrimOp.Mul, _) => true
    case c => ArithTactic.isMulHead(Term.splitApps(c)._1)
  }

  private def equality(n: Node, h: Hyp, a: Term, b: Term): Option[Option[ProofState]] = {
    def constructor(t: Term) = Term.splitApps(t)._1 match { case c: Term.Ctor => Some(c); case _ => None }
    def variable(t: Term, other: Term) = t match {
      // The arithmetic tactics know such an equation, and a sum in place of `x` is harder to recognize.
      case Term.Var(_) if isSum(other) => None
      case Term.Var(x) if !Term.freeVarOccurs(other, x) && n.goal.localCtx.entries(x).value.isEmpty => Some(x)
      case _ => None
    }
    def replace(x: Int, reverse: Boolean) = {
      val carried = n.about(x).filterNot(_ == h.index)
      if (carried.isEmpty && !Term.freeVarOccurs(n.target, x)) None
      else {
        val pushed = push(n.state, carried)
        val goal = pushed.openGoals.head
        replacedNextToProof ||= hasProofInside(n)
        Tactics.rewriteWithCoreRule(env, pushed, goal, new tautic.elab.MetaContext(), Term.Var(h.index), h.ty, reverse, span)
          .toOption.map((_, s) => search(s, n.after(h.index :: carried), n.left))
      }
    }
    if (Term.alphaEq(a, b)) None
    else (constructor(a), constructor(b)) match {
      case (Some(c), Some(d)) =>
        if (c != d) None // `close` finds the contradiction
        else Tactics.injectionOf(env, n.state, Term.Var(h.index), h.ty, Nil, span).toOption.map { (e, s) =>
          env = e
          // The parts become ordinary hypotheses, so that their proofs are never computed.
          search(s, n.after(List(h.index)), n.left)
        }
      case _ => variable(a, b).flatMap(replace(_, reverse = false)).orElse(variable(b, a).flatMap(replace(_, reverse = true)))
    }
  }

  private def splitGoal(n: Node): Option[ProofState] =
    Tactics.tacticSplit(env, n.state, span).toOption.flatMap((_, s) => each(s)(search(_, n.spent, n.left)))

  // ------------------------------------------------------------------ closing a goal

  private def close(n: Node): Option[ProofState] = {
    val k = kernel
    def tactic(result: Either[?, (ElabEnv, ProofState)]) = result.toOption.map((e, s) => { env = e; s })
    val numbers = isAboutNumbers(n.target) || n.proofs.exists(h => isAboutNumbers(h.ty))
    if (Matching.headKey(n.target) == "type And") condition(n.target, n).map(solveWith(n.state, _))
    else tactic(Tactics.tacticTrivial(env, n.state, span))
      .orElse(if (!numbers) None
        else if (isAboutNumbers(n.target)) arithmeticProof(n, n.target).map(solveWith(n.state, _))
        else arithmeticProof(n, Term.Ind("False")).map(p => solveWith(n.state, absurd(p, n.target))))
      .orElse(Matching.equation(n.target).filter(e => e._2 == BigUIntType).flatMap(_ => tactic(ArithTactic.solve(env, n.state, span))))
      .orElse(if (n.proofs.exists(h => Matching.equation(h.ty).nonEmpty)) CongruenceClosure.solveNormal(k, n.goal.localCtx, n.proofs.map(h => (Term.Var(h.index), h.ty)), n.target).map(solveWith(n.state, _)) else None)
  }

  private def arithmeticProof(n: Node, target: Term): Option[Term] =
    OmegaTactic.solveGoal(kernel, n.goal.localCtx, target).orElse {
      // Subtraction of numbers without a sign stops at zero, which only the slower translation to integers knows.
      val subtracts = (target :: n.proofs.map(_.ty)).exists(t => Matching.calls(t).exists(c => Matching.headKey(c) == "sub/2"))
      if (subtracts && BigUIntToInteger.isAvailable(kernel)) BigUIntToInteger.solveGoal(kernel, n.goal.localCtx, target) else None
    }

  private def absurd(proof: Term, target: Term): Term =
    Term.Match("False", Nil, Term.Lam("_f", Term.Ind("False"), Term.shift(target, 1)), proof, Nil)

  private def isAboutNumbers(t: Term): Boolean = Term.splitApps(t) match {
    case (Term.Ind("Le"), _) => true
    case (Term.Pi(_, d, Term.Ind("False")), Nil) => isAboutNumbers(d)
    case (Term.Ind("Or" | "And"), as) => as.exists(isAboutNumbers)
    case (Term.Ind("Eq"), List(ty, a, b)) => ty == BigUIntType || ty == Term.ZType || ty == BoolType && (Matching.isComparison(a) || Matching.isComparison(b))
    case _ => false
  }
  // ------------------------------------------------------------------ rewriting

  /** Rewrite the target with `@simp` rules and with equations among the hypotheses, as long as that is possible. */
  private def simplify(n: Node): Option[ProofState] = {
    val fromHyps = n.proofs.flatMap(facts(_, n.goal)).filter(f => f.orientation.nonEmpty)
    val simp = library.simp
    var state = n.state
    var target = n.target
    var changed = false
    var rounds = 0
    var progress = true
    while (progress && rounds < 24) {
      progress = false
      rounds += 1
      val calls = Matching.calls(target)
      val keys = calls.map(Matching.headKey).toSet
      val rules = (fromHyps.iterator ++ simp.iterator.filter(r => keys(r.key)).map(_.fact))
      val step = rules.flatMap { f =>
        f.orientation.iterator.flatMap { reverse =>
          val (_, _, a, b) = Matching.equation(f.conclusion).get
          val pattern = if (reverse) b else a
          val key = Matching.headKey(pattern)
          calls.iterator.filter(c => Matching.headKey(c) == key)
            .flatMap(c => Matching(pattern, c, f.arity).flatMap(instance(f, _, n)).map(_ -> reverse))
        }
      }.flatMap { case ((proof, ty), reverse) =>
        val goal = state.openGoals.head
        Tactics.rewriteWithCoreRule(env, state, goal, new tautic.elab.MetaContext(), proof, ty, reverse, span).toOption.map(_._2)
      }.nextOption()
      step.foreach { s =>
        state = s
        target = s.openGoals.head.targetType
        progress = !Term.alphaEq(target, n.target)
        changed = progress
      }
    }
    if (changed) replacedNextToProof ||= hasProofInside(n)
    Option.when(changed)(state)
  }

  // ------------------------------------------------------------------ facts

  private def fact(h: Hyp, goal: ProofGoal): Fact = {
    val (binders, conclusion) = telescope(h.ty)
    Fact(goal.localCtx.entries(h.index).name, Term.Var(h.index), binders, conclusion)
  }
  private def facts(h: Hyp, goal: ProofGoal): List[Fact] = fact(h, goal).split

  /** The proof and the statement of `f` for a match. Conditions that are not hypotheses or simple arithmetic make it fail. */
  private def instance(f: Fact, found: Matching.Found, n: Node): Option[(Term, Term)] =
    arguments(f, found, n.goal)((ty, _) => condition(ty, n)).map { args =>
      (f.proofFor(args), normal(n.goal, Term.substMany(f.conclusion, args)))
    }

  private def condition(ty: Term, n: Node): Option[Term] = {
    val goal = normal(n.goal, ty)
    n.proofs.find(h => Term.alphaEq(h.ty, goal)).map(h => Term.Var(h.index)).orElse {
      Matching.equation(goal).filter(e => Term.alphaEq(e._3, e._4)).map(e => Term.apps(Term.Ctor(e._1, "Refl"), List(e._2, e._3)))
    }.orElse(Term.splitApps(goal) match {
      case (Term.Ind("And"), List(p, q)) =>
        for (left <- condition(p, n); right <- condition(q, n)) yield Term.apps(Term.Ctor("And", "Intro"), List(p, q, left, right))
      case _ => if (isAboutNumbers(goal)) OmegaTactic.solveGoal(kernel, n.goal.localCtx, goal) else None
    })
  }

  /** The arguments of `f`, outermost first. `prove` is asked for each condition. */
  private def arguments(f: Fact, found: Matching.Found, goal: ProofGoal)(prove: (Term, Int) => Option[Term]): Option[List[Term]] = {
    var now = found
    // A type that no pattern mentions follows from the value of that type.
    for (i <- f.arity - 1 to 0 by -1; value <- now.get(i) if !Matching.free(f.binders(i).ty, i).subsetOf(now.keySet))
      TypeChecker.infer(kernel, goal.localCtx, value).toOption.map(normal(goal, _)).foreach { ty =>
        Matching(f.binders(i).ty, ty, i, now.filter(_._1 < i)).foreach(more => now = now ++ more)
      }
    (0 until f.arity).foldLeft(Option(List.empty[Term])) { (args, i) =>
      args.flatMap { before =>
        now.get(i).orElse {
          val ty = Term.substMany(f.binders(i).ty, before)
          if (Matching.free(f.binders(i).ty, i).exists(j => j >= before.length) || !isProposition(goal.localCtx, normal(goal, ty))) None
          else prove(ty, i)
        }.map(before :+ _)
      }
    }
  }

  private def assume(state: ProofState, facts: List[(String, Term, Term)]): ProofState = facts.zipWithIndex.foldLeft(state) { case (s, ((name, ty, proof), i)) =>
    val goal = s.openGoals.head
    val (ty1, proof1) = (Term.shift(ty, i), Term.shift(proof, i))
    subgoal(s, goal.localCtx.push(name, ty1), Term.shift(goal.targetType, 1))(hole => Term.App(Term.Lam(name, ty1, hole), proof1))
  }

  /** Instances of `facts` whose pattern occurs in the goal, as new hypotheses. */
  private def instances(n: Node, facts: Iterator[Fact], limit: Int, fromConditions: Boolean = false): List[(String, Term, Term)] = {
    val calls = (n.target :: n.proofs.map(_.ty)).flatMap(Matching.calls).distinct
    val byKey = calls.groupBy(Matching.headKey)
    val seen = scala.collection.mutable.ListBuffer.from(n.proofs.map(_.ty))
    val out = List.newBuilder[(String, Term, Term)]
    var count = 0
    def matches(f: Fact): Iterator[Matching.Found] = f.patterns match {
      case Nil if fromConditions => byConditions(f, n)
      case ps => for (p <- ps.iterator; c <- byKey.getOrElse(Matching.headKey(p), Nil).iterator; found <- Matching(p, c, f.arity)) yield found
    }
    for (f <- facts if count < limit; found <- matches(f) if count < limit; (proof, ty) <- instance(f, found, n)) {
      val trivial = Matching.equation(ty).exists(e => Term.alphaEq(e._3, e._4))
      if (!trivial && !seen.exists(Term.alphaEq(_, ty))) {
        seen += ty
        out += ((s"fact_${f.name.takeWhile(c => c.isLetterOrDigit || c == '_')}", ty, proof))
        count += 1
      }
    }
    out.result()
  }

  /** The values for which the hypotheses meet the conditions of `f`. */
  private def byConditions(f: Fact, n: Node): Iterator[Matching.Found] =
    f.binders.indices.foldLeft(Iterator(Map.empty: Matching.Found)) { (all, i) =>
      if (f.open(i)) all
      else all.flatMap { found =>
        n.proofs.iterator.flatMap(h => Matching(f.binders(i).ty, h.ty, i, found).filter(more => i == 0 || more.nonEmpty))
      }
    }.filter(found => f.open.subsetOf(found.keySet ++ f.byType(found.keySet))).take(8)

  private def useFacts(n: Node): Option[ProofState] =
    if (n.left.facts <= 0) None
    else {
      val left = n.left.copy(facts = n.left.facts - 1)
      val local = instances(n, n.proofs.iterator.flatMap(facts(_, n.goal)).filter(_.arity > 0), 8, fromConditions = true)
      val step = Option.when(local.nonEmpty)(search(assume(n.state, local), n.spent, left)).flatten
      step.orElse {
        val keys = (n.target :: n.proofs.map(_.ty)).flatMap(Matching.calls).map(Matching.headKey).toSet
        val known = instances(n, library.facts(keys), 10)
        if (known.isEmpty) None
        else search(assume(n.state, local ++ known.map((name, ty, p) => (name, ty, p))), n.spent, left)
      }
    }

  // ------------------------------------------------------------------ choices

  private def decide(n: Node): Option[ProofState] =
    splitCases(n).orElse(chooseSide(n)).orElse(witness(n)).orElse(useFacts(n)).orElse(applyFact(n)).orElse(induct(n)).orElse(splitRecursive(n)).orElse(splitSign(n))

  private def cases(state: ProofState, t: Term, ty: Term, equation: Option[String]): Option[ProofState] =
    Tactics.splitTerm(env, state, t, ty, equation, Nil, withInductionHypotheses = false, span, span).toOption.map((e, s) => { env = e; s })

  private def isRecursive(ind: String): Boolean = kernel.inductives.get(ind).exists(i =>
    i.constructors.exists(_.fields.exists(f => Term.mentionsInd(f.ty, ind))))

  /** The tests that hold up a computation in `t`. */
  private def stuck(t: Term): List[(String, Term)] = t match {
    case Term.Match(ind, _, _, s, _) =>
      val inner = stuck(s)
      if (inner.nonEmpty) inner else if (kernel.inductives.get(ind).exists(_.numIndices == 0)) List((ind, s)) else Nil
    case Term.App(f, a) => stuck(f) ++ stuck(a)
    case Term.ZOp(_, as) => as.flatMap(stuck)
    case Term.StrOp(_, as) => as.flatMap(stuck)
    case Term.Lam(_, _, b) => stuck(b).collect { case (ind, s) if !Term.freeVarOccurs(s, 0) => (ind, Term.shift(s, -1)) }
    case _ => Nil
  }

  /** The result of a comparison that follows from the hypotheses, put in place of it. */
  private def knownTest(n: Node, test: Term): Option[ProofState] =
    if (!Matching.isComparison(test)) None
    else List("True", "False").iterator.flatMap { answer =>
      val claim = Term.apps(Term.Ind("Eq"), List(BoolType, test, Term.Ctor("Bool", answer)))
      OmegaTactic.solveGoal(kernel, n.goal.localCtx, claim).map((claim, _))
    }.nextOption().flatMap { (claim, proof) =>
      val key = Matching.headKey(test)
      val carried = n.proofs.filter(h => mentions(h.ty, test, key) && !Term.freeVarOccurs(n.target, h.index)).map(_.index)
      val pushed = push(n.state, carried)
      replacedNextToProof ||= hasProofInside(n)
      Tactics.rewriteWithCoreRule(env, pushed, pushed.openGoals.head, new tautic.elab.MetaContext(), proof, claim, false, span)
        .toOption.flatMap((_, s) => search(s, n.after(carried), n.left))
    }

  private def splitOn(n: Node, scrutinee: Term): Option[ProofState] = knownTest(n, scrutinee).orElse {
    val left = n.left.copy(splits = n.left.splits - 1)
    TypeChecker.infer(kernel, n.goal.localCtx, scrutinee).toOption.flatMap { ty =>
      val (carried, equation) = scrutinee match {
        case Term.Var(x) => (n.about(x), None)
        case _ =>
          val key = Matching.headKey(scrutinee)
          // A proof inside the target belongs to a value whose type names the test, so it has to stay as it is.
          (n.proofs.filter(h => mentions(h.ty, scrutinee, key) && !Term.freeVarOccurs(n.target, h.index)).map(_.index), Some("test"))
      }
      replacedNextToProof ||= hasProofInside(n)
      cases(push(n.state, carried), scrutinee, ty, equation).flatMap(s => each(s)(search(_, n.after(carried), left)))
    }
  }

  private def mentions(t: Term, part: Term, key: String): Boolean = {
    def go(t: Term, k: Int): Boolean =
      Matching.headKey(t) == key && Term.alphaEq(t, if (k == 0) part else Term.shift(part, k)) || {
        var found = false
        Matching.children(t)((c, bound) => if (!found) found = go(c, k + bound))
        found
      }
    go(t, 0)
  }

  /** Split where a test holds up the computation, in the goal or in a hypothesis, or where a hypothesis has two cases. */
  private def splitCases(n: Node, keepRecords: Boolean = false): Option[ProofState] =
    if (n.left.splits <= 0) None
    else {
      val tests = (stuck(n.target).iterator ++ n.proofs.iterator.flatMap(h => stuck(h.ty)))
        .filter { case (ind, Term.Var(_)) => !isRecursive(ind); case (ind, t) => !keepRecords || !isRecordOfCall(ind, t) }
      tests.nextOption() match {
        case Some((_, s)) => splitOn(n, s)
        case None =>
          n.proofs.find(h => Term.splitApps(h.ty)._1 == Term.Ind("Or")).flatMap { h =>
            cases(n.state, Term.Var(h.index), h.ty, None).flatMap(s =>
              each(s)(search(_, n.after(List(h.index)), n.left.copy(splits = n.left.splits - 1))))
          }
      }
    }

  /** Whether `t` is a record that a recursive function returns. Taking it apart hides what an induction is about. */
  private def isRecordOfCall(ind: String, t: Term): Boolean =
    kernel.inductives.get(ind).exists(_.constructors.length == 1) && (Term.splitApps(t) match {
      case (Term.Fix(_, i, _, _), args) => args.lift(i).exists { case Term.Var(_) => true; case _ => false }
      case _ => false
    })

  /** Split on a list, number or tree without an induction hypothesis. */
  private def splitRecursive(n: Node): Option[ProofState] =
    if (n.left.splits <= 0) None
    else (stuck(n.target).iterator ++ n.proofs.iterator.flatMap(h => stuck(h.ty))).collectFirst { case (_, v @ Term.Var(_)) => v }
      .flatMap(v => splitOn(n.copy(left = n.left.copy(splits = math.min(n.left.splits, 4))), v))

  /** The sign of `x` matters for a claim about `x * x`. */
  private def splitSign(n: Node): Option[ProofState] =
    if (n.left.splits <= 0) None
    else Matching.calls(n.target).collectFirst { case Term.ZOp(ZPrimOp.Mul, List(a, b)) if Term.alphaEq(a, b) => a }
      .map(a => Term.ZOp(ZPrimOp.Le, List(Term.ZLit(0), a)))
      .filter(test => !n.proofs.exists(h => Matching.equation(h.ty).exists(e => Term.alphaEq(e._3, test))))
      .flatMap(splitOn(n, _))

  private def chooseSide(n: Node): Option[ProofState] = Term.splitApps(n.target) match {
    case (Term.Ind("Or"), _) =>
      List(true, false).iterator.flatMap(side => Tactics.tacticLeftOrRight(env, n.state, side, span).toOption)
        .flatMap((_, s) => search(s, n.spent, n.left.copy(inductions = 0))).nextOption()
    case _ => None
  }

  // ------------------------------------------------------------------ witnesses

  private def witness(n: Node): Option[ProofState] = Term.splitApps(n.target) match {
    case (Term.Ind("Exists"), List(ty, Term.Lam(_, _, body))) =>
      def parts(t: Term): List[Term] = Term.splitApps(t) match {
        case (Term.Ind("And"), List(p, q)) => parts(p) ++ parts(q)
        case _ => List(t)
      }
      val claims = parts(body)
      val fromEquations = claims.flatMap(Matching.equation(_)).flatMap { case (_, _, a, b) => solveFor(a, b) ++ solveFor(b, a) }
      val fromHyps = for (c <- claims; h <- n.proofs; found <- Matching(c, h.ty, 1); w <- found.get(0)) yield w
      val fromTerms = for (c <- claims; p <- Matching.calls(c); if Term.freeVarOccurs(p, 0); h <- n.proofs; t <- Matching.calls(h.ty)
                           if Matching.headKey(t) == Matching.headKey(p); found <- Matching(p, t, 1); w <- found.get(0)) yield w
      val variables = n.hyps.filter(h => !h.isProof && Term.alphaEq(h.ty, ty)).map(h => Term.Var(h.index))
      val left = n.left.copy(inductions = 0, chain = n.left.chain - 1)
      if (left.chain < 0) None
      else (fromEquations ++ fromHyps ++ fromTerms ++ variables).distinct.take(8).iterator.flatMap { w =>
        val claim = normal(n.goal, Term.subst(body, 0, w))
        val s = subgoal(n.state, n.goal.localCtx, claim)(hole =>
          Term.apps(Term.Ctor("Exists", "Intro"), List(ty, Term.Lam("x", ty, body), w, hole)))
        search(s, n.spent, left)
      }.nextOption()
    case _ => None
  }

  /** Values of the variable 0 in `side` for which `side === other` can hold, without that variable. */
  private def solveFor(side: Term, other: Term): List[Term] = {
    def has(t: Term) = Term.freeVarOccurs(t, 0)
    val one = Term.App(Term.Ctor("BigUInt", "Succ"), Term.Ctor("BigUInt", "Zero"))
    def minus(a: Term, b: Term) = Term.apps(Term.Const("sub"), List(a, b))
    def go(side: Term, other: Term): List[Term] = Term.splitApps(side) match {
      case (Term.Var(0), Nil) => List(other)
      case (Term.Ctor("BigUInt", "Succ"), List(p)) => go(p, minus(other, one))
      case (h, List(a, b)) if ArithTactic.isAddHead(h) => if (has(a)) go(a, minus(other, b)) else go(b, minus(other, a))
      case (h, List(_, _)) if ArithTactic.isMulHead(h) => quotient(side, other).toList
      case (Term.ZOp(ZPrimOp.Add, List(a, b)), Nil) =>
        if (has(a)) go(a, Term.ZOp(ZPrimOp.Sub, List(other, b))) else go(b, Term.ZOp(ZPrimOp.Sub, List(other, a)))
      case (Term.ZOp(ZPrimOp.Sub, List(a, b)), Nil) =>
        if (has(a)) go(a, Term.ZOp(ZPrimOp.Add, List(other, b))) else go(b, Term.ZOp(ZPrimOp.Sub, List(a, other)))
      case (Term.Ctor(i, c), as) => Term.splitApps(other) match {
        case (Term.Ctor(j, d), bs) if i == j && c == d => as.zip(bs).filter((a, _) => has(a)).flatMap(go(_, _))
        case _ => Nil
      }
      case _ => Nil
    }
    if (!has(side) || has(other)) Nil else go(side, other).filterNot(has).map(Term.shift(_, -1))
  }

  /** `other / d` if `product` is `d * x` for the variable 0 and `d` divides every part of `other`. */
  private def quotient(product: Term, other: Term): Option[Term] =
    (ArithTactic.polynomial(product), ArithTactic.polynomial(other)) match {
      case (ArithTactic.Poly(0, List(factors)), ArithTactic.Poly(c, sums)) if factors.count(_ == Term.Var(0)) == 1 =>
        val d = factors.filterNot(_ == Term.Var(0))
        val divided = sums.map(m => d.foldLeft(Option(m))((left, f) => left.filter(_.contains(f)).map(_.diff(List(f)))))
        if (c > 0 && d.nonEmpty || divided.exists(_.isEmpty)) None
        else Some(ArithTactic.polyTerm(ArithTactic.sorted(c + divided.flatten.count(_.isEmpty), divided.flatten.filter(_.nonEmpty))))
      case _ => None
    }

  // ------------------------------------------------------------------ using a fact backwards

  private def applyFact(n: Node): Option[ProofState] =
    if (n.left.chain <= 0) None
    else {
      val left = n.left.copy(chain = n.left.chain - 1, inductions = 0)
      val whole = Matching.headKey(n.target) == "type And"
      val local = n.proofs.iterator.flatMap(h => if (whole) List(fact(h, n.goal)) else facts(h, n.goal)).filter(_.arity > 0)
      val known = if (n.target == Term.Ind("False")) Iterator.empty
        else library.about(Matching.headKey(principal(n.target)))
      def use(f: Fact, contradiction: Boolean): Option[ProofState] = {
        val goals = List.newBuilder[(Int, Term)]
        val base = n.state.nextGoalId
        var count = 0
        val found = if (contradiction) Some(Map.empty[Int, Term]) else Matching(f.conclusion, n.target, f.arity)
        found.flatMap(arguments(f, _, n.goal) { (ty, _) =>
          val id = base + count
          count += 1
          goals += ((id, ty))
          Some(ProofGoal(id, "condition", n.goal.localCtx, ty).hole)
        }).flatMap { args =>
          val opened = goals.result().map((id, ty) => ProofGoal(id, "condition", n.goal.localCtx, ty))
          val proof = f.proofFor(args)
          val term = if (contradiction) absurd(proof, n.target) else proof
          if (opened.exists(_.namedGoals.nonEmpty)) None
          else each(n.state.replaceHead(opened, _ => term, base + count))(search(_, n.spent, left))
        }
      }
      (local.map(f => (f, f.conclusion == Term.Ind("False") && n.target != Term.Ind("False"))) ++ known.map((_, false)))
        .flatMap(use(_, _)).nextOption()
    }

  /** The part of a statement that tells which facts can prove it. */
  private def principal(t: Term): Term = Matching.equation(t).fold(t)(_._3)

  // ------------------------------------------------------------------ induction

  private def induct(n: Node): Option[ProofState] =
    if (n.left.inductions <= 0) None
    else {
      val left = n.left.copy(inductions = n.left.inductions - 1)
      candidates(n).take(3).iterator.flatMap { (x, others) =>
        val moving = others.filter(y => y != x && !Term.freeVarOccurs(n.goal.localCtx.lookupType(x).get, y))
        val hyps = n.proofs.map(_.index).filter { i =>
          val ty = n.goal.localCtx.lookupType(i).get
          (x :: moving).exists(v => i < v && Term.freeVarOccurs(ty, v))
        }
        val used = (x :: moving).flatMap(v => n.about(v))
        val carried = (moving ++ hyps ++ used).distinct.filter(_ != x)
        val pushed = push(n.state, carried)
        Tactics.splitTerm(env, pushed, Term.Var(x), n.goal.localCtx.lookupType(x).get, None, Nil,
          withInductionHypotheses = true, span, span).toOption.flatMap { (e, s) =>
          env = e
          // A type with many constructors has many small cases.
          steps += 10 * math.max(0, s.openGoals.length - 3)
          each(s)(search(_, n.after(x :: carried), left))
        }
      }.nextOption()
    }

  /** Variables that a recursive function waits for, the most frequent first, with the other variables that such functions get. */
  private def candidates(n: Node): List[(Int, List[Int])] = {
    val found = scala.collection.mutable.LinkedHashMap.empty[Int, Int]
    val others = scala.collection.mutable.Set.empty[Int]
    def data(i: Int) = { val h = n.hyps.find(_.index == i); h.exists(h => !h.isProof && !h.ty.isInstanceOf[Term.USort] && !h.ty.isInstanceOf[Term.Pi]) }
    def recursive(i: Int) = n.hyps.find(_.index == i).exists(h => Term.splitApps(h.ty)._1 match {
      case Term.Ind(t) => kernel.inductives.get(t).exists(_.numIndices == 0) && isRecursive(t)
      case _ => false
    })
    def moves(argument: Term): Unit = Term.splitApps(argument) match {
      case (Term.Var(y), Nil) => if (data(y)) others += y
      case (_: Term.Ctor, fields) => fields.foreach(moves)
      case _ => ()
    }
    def visit(t: Term, weight: Int): Unit = for (c <- Matching.calls(t)) {
      val (head, args) = Term.splitApps(c)
      val at = head match {
        case Term.Fix(_, i, _, _) => Some(i)
        case Term.MutualFix(ds, i) => Some(ds(i).recArgIdx)
        case _ => None
      }
      at.flatMap(args.lift).foreach {
        case Term.Var(x) if recursive(x) =>
          found(x) = found.getOrElse(x, 0) + weight
        case _ => ()
      }
      if (at.nonEmpty && weight > 1) args.foreach(moves)
    }
    visit(n.target, 2)
    n.proofs.foreach(h => visit(h.ty, 1))
    for (case (_, Term.Var(x)) <- stuck(n.target) if recursive(x) && !found.contains(x)) found(x) = 1
    found.toList.sortBy(-_._2).map((x, _) => (x, others.filter(_ != x).toList.sorted))
  }

  private lazy val library: Library = Library.of(start)
}

private[tactic] object AutoProof {
  /** How often a branch of the search may still make each kind of move that might lead nowhere. */
  final case class Limits(inductions: Int, splits: Int, facts: Int, chain: Int)
  val Start: Limits = Limits(inductions = 2, splits = 12, facts = 2, chain = 3)

  private val BigUIntType = Term.Ind("BigUInt")
  private val BoolType = Term.Ind("Bool")

  def telescope(t: Term): (List[Binder], Term) = t match {
    case Term.Pi(name, d, c) => val (bs, r) = telescope(c); (Binder(name, d) :: bs, r)
    case _ => (Nil, t)
  }

  final case class Rule(fact: Fact, key: String)

  /** The proved properties that a goal can use, by the functions that they are about. */
  final class Library(all: List[Fact], simpNames: Set[String]) {
    lazy val simp: List[Rule] = all.filter(f => simpNames(f.name) && !f.isConjunction).map(f => Rule(f, f.key))
    // A conjunction of variables, as in `andComm`, would match every conjunction.
    private def saysNothing(f: Fact) = f.isConjunction && Term.splitApps(f.conclusion)._2.forall { case Term.Var(_) => true; case _ => false }
    private lazy val byConclusion: Map[String, List[Fact]] = all.filter(f => f.arity > 0 && !saysNothing(f)).groupBy(_.key)
    def about(key: String): Iterator[Fact] = if (key == "variable" || key == "other") Iterator.empty else byConclusion.getOrElse(key, Nil).iterator
    /** The newest facts first. All functions in the conclusion of a fact must occur in the goal, or all on its left side. */
    def facts(keys: Set[String]): Iterator[Fact] = all.iterator.filter(f => f.arity > 0 && !f.isConjunction && f.functions.nonEmpty && {
      f.functions.subsetOf(keys) || keys(f.key) && Matching.equation(f.conclusion).nonEmpty
    })
  }

  object Library {
    // Definitions never change, so the normal form of a statement is kept. An editor makes new definitions all the time,
    // so the table starts again when it is large.
    private val statements = new IdentityHashMap[DefEntry, List[Fact]]

    private def statement(kernel: KernelEnv, d: DefEntry): List[Fact] = statements.synchronized(Option(statements.get(d))).getOrElse {
      val found = try {
        val (binders, conclusion) = telescope(NbE.normalize(kernel, LocalCtx.empty, d.ty))
        Fact(d.name, Term.Const(d.name), binders, conclusion).withParts
      } catch { case _: FuelExceededException => Nil }
      statements.synchronized {
        if (statements.size > 20000) statements.clear()
        statements.put(d, found)
      }
      found
    }

    /** Only properties that the file can name. So a proof does not depend on what other files keep to themselves. */
    def of(env: ElabEnv): Library = {
      val k = env.declared
      val contracts = env.contractPostconditions.flatMap((f, proofs) => proofs.map(_ -> f))
      new Library(k.declOrder.reverse.flatMap(k.defs.get).toList
        .filter(d => d.isProperty && d.axiomsUsed.isEmpty && env.names.offers(contracts.getOrElse(d.name, d.name))).flatMap(statement(env.kernelEnv, _)), env.simpRules.toSet)
    }
  }
}
