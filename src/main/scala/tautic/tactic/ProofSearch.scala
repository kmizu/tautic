package tautic.tactic

import scala.util.boundary
import scala.util.boundary.break
import tautic.elab.{ElabEnv, MetaContext}
import tautic.kernel.*
import tautic.syntax.*
import tautic.util.{Diagnostic, Span}

/**
 * Automated proof search (`auto` / `tautic`) and AI/Human tactic suggestion engine.
 *
 * Uses bounded backtracking search over intuitionistic logic, equality, simplification,
 * local hypotheses, and `@hint` rules. Every synthesized proof is a concrete core `Term`
 * independently checked by the Trusted Kernel.
 */
object ProofSearch {

  def tacticAuto(
    env: ElabEnv,
    state: ProofState,
    maxDepth: Int,
    span: Span
  ): Either[Diagnostic, (ElabEnv, ProofState)] = {
    val goal = state.openGoals.head
    val singleGoalState = ProofState.initial(goal.localCtx, goal.targetType, goal.label)
    search(env, singleGoalState, maxDepth, span) match {
      case Some((nextEnv, solved)) if solved.isSolved =>
        solved.buildProofTerm match {
          case Right(proofTerm) =>
            Right((nextEnv, state.replaceHead(Nil, _ => proofTerm, state.nextGoalId)))
          case Left(err) =>
            Left(Diagnostic(Diagnostic.Severity.Error, "T050", s"'auto' proof reconstruction failed: $err", span))
        }
      case _ =>
        Left(
          Diagnostic(
            Diagnostic.Severity.Error,
            "T050",
            s"'auto($maxDepth)' could not prove goal:\n${goal.formatHuman(env.kernelEnv)}",
            span,
            hint = Some("Try 'induction(...)', 'rewrite(...)', or inspect suggestions via AI protocol")
          )
        )
    }
  }

  private def search(
    env: ElabEnv,
    state: ProofState,
    depth: Int,
    span: Span
  ): Option[(ElabEnv, ProofState)] = boundary {
    if (state.isSolved) break(Some((env, state)))
    if (depth <= 0) break(None)

    val goal = state.openGoals.head

    // 1. Immediate closers: trivial, decide, omega (linear BigUInt arithmetic & inequalities), cc (congruence closure)
    Tactics.tacticTrivial(env, state, span) match {
      case Right((e1, s1)) =>
        search(e1, s1, depth, span) match {
          case some @ Some(_) => break(some)
          case None           => ()
        }
      case Left(_) => ()
    }

    Tactics.step(env, state, TacticStmt.Decide(span)) match {
      case Right((e1, s1)) =>
        search(e1, s1, depth, span) match {
          case some @ Some(_) => break(some)
          case None           => ()
        }
      case Left(_) => ()
    }

    OmegaTactic.solve(env, state, span) match {
      case Right((e1, s1)) if s1.isSolved =>
        break(Some((e1, s1)))
      case Right((e1, s1)) =>
        search(e1, s1, depth, span).foreach(res => break(Some(res)))
      case Left(_) => ()
    }

    CongruenceClosure.solve(env, state, span) match {
      case Right((e1, s1)) if s1.isSolved =>
        break(Some((e1, s1)))
      case Right((e1, s1)) =>
        search(e1, s1, depth, span).foreach(res => break(Some(res)))
      case Left(_) => ()
    }

    // 2. Reversible introductions: Pi / implication
    val normTarget = NbE.normalize(env.kernelEnv, goal.localCtx, goal.targetType)
    normTarget match {
      case Term.Pi(_, _, _) =>
        Tactics.step(env, state, TacticStmt.Intro(Nil, span)) match {
          case Right((e1, s1)) =>
            break(search(e1, s1, depth, span))
          case Left(_) => ()
        }
      case _ => ()
    }

    // 3. Destruct any And / Or / False / Exists hypotheses in context!
    for (idx <- goal.localCtx.entries.indices) {
      val hypName = goal.localCtx.entries(idx).name
      val hypTy = NbE.normalize(env.kernelEnv, goal.localCtx, goal.localCtx.lookupType(idx).get)
      val (hypHead, _) = Term.splitApps(hypTy)
      hypHead match {
        case Term.Ind("And") | Term.Ind("Or") | Term.Ind("False") | Term.Ind("Exists") =>
          // Avoid re-destructing already destructed names by only destructing if not shadowed
          if (goal.localCtx.entries.indexWhere(_.name == hypName) == idx) {
            Tactics.step(env, state, TacticStmt.Cases(SurfaceExpr.VarExpr(hypName, span), None, Nil, span)) match {
              case Right((e1, s1)) =>
                search(e1, s1, depth - 1, span) match {
                  case some @ Some(_) => break(some)
                  case None           => ()
                }
              case Left(_) => ()
            }
          }
        case _ => ()
      }
    }

    // 4. Split conjunctions (And / Iff / Pair)
    val (targetHead, _) = Term.splitApps(normTarget)
    targetHead match {
      case Term.Ind("And") | Term.Ind("Iff") =>
        Tactics.step(env, state, TacticStmt.Split(span)) match {
          case Right((e1, s1)) =>
            search(e1, s1, depth - 1, span) match {
              case some @ Some(_) => break(some)
              case None           => ()
            }
          case Left(_) => ()
        }

      case Term.Ind("Or") =>
        // Backtracking disjunction search
        Tactics.step(env, state, TacticStmt.LeftBranch(span)) match {
          case Right((e1, s1)) =>
            search(e1, s1, depth - 1, span) match {
              case some @ Some(_) => break(some)
              case None           => ()
            }
          case Left(_) => ()
        }
        Tactics.step(env, state, TacticStmt.RightBranch(span)) match {
          case Right((e1, s1)) =>
            search(e1, s1, depth - 1, span) match {
              case some @ Some(_) => break(some)
              case None           => ()
            }
          case Left(_) => ()
        }

      case Term.Ind("Eq") =>
        // Try proof-producing BigUInt arithmetic solver first!
        ArithTactic.solve(env, state, span) match {
          case Right((e1, s1)) if s1.isSolved =>
            break(Some((e1, s1)))
          case _ => ()
        }
        // Try simp once on equality goals
        Tactics.step(env, state, TacticStmt.Simp(Nil, includeLocalHyps = true, target = None, span)) match {
          case Right((e1, s1)) if s1.isSolved =>
            break(Some((e1, s1)))
          case Right((e1, s1)) =>
            val afterNorm = NbE.normalize(e1.kernelEnv, s1.openGoals.head.localCtx, s1.openGoals.head.targetType)
            if (afterNorm != normTarget) {
              search(e1, s1, depth - 1, span) match {
                case some @ Some(_) => break(some)
                case None           => ()
              }
            }
          case Left(_) => ()
        }
        // Try congr if heads match
        Tactics.step(env, state, TacticStmt.Congr(span)) match {
          case Right((e1, s1)) =>
            search(e1, s1, depth - 1, span) match {
              case some @ Some(_) => break(some)
              case None           => ()
            }
          case Left(_) => ()
        }

      case _ => ()
    }

    // 5. Try backward chaining (`apply`) with local hypotheses
    for (idx <- goal.localCtx.entries.indices) {
      val hypTy = goal.localCtx.lookupType(idx).get
      val metaCtx = new MetaContext()
      Tactics.applyCoreTerm(env, state, goal, metaCtx, Term.Var(idx), hypTy, span) match {
        case Right((e1, s1)) =>
          search(e1, s1, depth - 1, span) match {
            case some @ Some(_) => break(some)
            case None           => ()
          }
        case Left(_) => ()
      }
    }

    // 6. Try backward chaining (`apply`) with `@hint` rules
    for (hintName <- env.hintRules) {
      env.kernelEnv.lookupConstType(hintName).foreach { ruleTy =>
        val metaCtx = new MetaContext()
        Tactics.applyCoreTerm(env, state, goal, metaCtx, Term.Const(hintName), ruleTy, span) match {
          case Right((e1, s1)) =>
            search(e1, s1, depth - 1, span) match {
              case some @ Some(_) => break(some)
              case None           => ()
            }
          case Left(_) => ()
        }
      }
    }

    None
  }

  /**
   * Generate ranked tactic suggestions for a given proof goal — designed for both
   * human interactive assistance and AI agent action spaces!
   * `searched` says that `verify` has failed on the goal, so nothing that closes a goal at once can work.
   */
  def suggest(env: ElabEnv, goal: ProofGoal, searched: Boolean = false): List[TacticSuggestion] = {
    val suggestions = List.newBuilder[TacticSuggestion]
    val state = ProofState.initial(goal.localCtx, goal.targetType, goal.label)
    val normTarget = NbE.normalize(env.kernelEnv, goal.localCtx, goal.targetType)
    val (head, _) = Term.splitApps(normTarget)

    // 1. Check immediate closers
    def closes(result: => Either[?, ?]) = !searched && result.isRight
    if (closes(Tactics.tacticTrivial(env, state, Span.synthetic))) {
      suggestions += TacticSuggestion("trivial", 0.99, "Closes the goal immediately via refl, True, assumption, or contradiction")
    }
    if (closes(OmegaTactic.solve(env, state, Span.synthetic))) {
      suggestions += TacticSuggestion("omega", 0.97, "Closes linear BigUInt arithmetic / inequality goal automatically (0 axioms)")
    }
    if (closes(CongruenceClosure.solve(env, state, Span.synthetic))) {
      suggestions += TacticSuggestion("cc", 0.96, "Closes equality / contradiction goal via congruence closure (0 axioms)")
    }
    if (closes(Tactics.tacticTauto(env, state, Span.synthetic))) {
      suggestions += TacticSuggestion("tauto", 0.95, "Closes intuitionistic propositional tautology automatically (0 axioms)")
    }
    if (closes(Tactics.step(env, state, TacticStmt.Decide(Span.synthetic)))) {
      suggestions += TacticSuggestion("decide", 0.94, "Closes the goal via computational reflection")
    }

    // 2. Structural rules on goal head
    normTarget match {
      case Term.Pi(name, _, _) =>
        val paramName = if (name == "_" || name.isEmpty) "h" else name
        suggestions += TacticSuggestion(s"intro($paramName)", 0.92, "Introduce universally quantified variable or implication hypothesis")
      case _ => ()
    }

    head match {
      case Term.Ind("Eq") =>
        if (closes(ArithTactic.solve(env, state, Span.synthetic))) {
          suggestions += TacticSuggestion("arith", 0.96, "Closes BigUInt algebraic equality automatically via semiring normalization")
        }
        suggestions += TacticSuggestion("simp", 0.85, "Normalize and rewrite using @simp rules")
        suggestions += TacticSuggestion("simp(*)", 0.83, "Normalize and rewrite using local equality hypotheses and @simp rules")
        if (Tactics.step(env, state, TacticStmt.Congr(Span.synthetic)).isRight) {
          suggestions += TacticSuggestion("congr", 0.82, "Reduce equality of applications to equality of arguments")
        }
        suggestions += TacticSuggestion("symmetry", 0.45, "Swap left-hand and right-hand sides of equality")
      case Term.Ind("And") | Term.Ind("Iff") =>
        suggestions += TacticSuggestion("split", 0.90, "Split conjunction into two subgoals")
      case Term.Ind("Or") =>
        suggestions += TacticSuggestion("left", 0.65, "Prove the left branch of disjunction")
        suggestions += TacticSuggestion("right", 0.65, "Prove the right branch of disjunction")
      case _ => ()
    }

    // 3. Induction / cases / rewrite suggestions from local hypotheses
    for (idx <- goal.localCtx.entries.indices) {
      val name = goal.localCtx.entries(idx).name
      val hypTy = NbE.normalize(env.kernelEnv, goal.localCtx, goal.localCtx.lookupType(idx).get)
      val (hypHead, _) = Term.splitApps(hypTy)
      hypHead match {
        case Term.Ind("Eq") =>
          suggestions += TacticSuggestion(s"rewrite($name)", 0.80, s"Rewrite goal using equality hypothesis '$name'")
        case Term.Ind("BigUInt") | Term.Ind("List") =>
          suggestions += TacticSuggestion(s"induction($name)", 0.78, s"Perform structural induction on '$name'")
        case Term.Ind("Bool") | Term.Ind("And") | Term.Ind("Or") | Term.Ind("False") =>
          suggestions += TacticSuggestion(s"cases($name)", 0.84, s"Case split on hypothesis '$name'")
        case _ => ()
      }
    }

    // 4. Matching rules from the environment (type-directed spec search!)
    val matchingRules = searchMatchingProperties(env, goal, limit = 5)
    for ((specName, ruleTypeStr) <- matchingRules) {
      suggestions += TacticSuggestion(s"apply($specName)", 0.75, s"Matches goal with spec: $specName : $ruleTypeStr")
    }

    if (!searched) suggestions += TacticSuggestion("auto", 0.60, "Run bounded automated proof search")
    suggestions.result().distinctBy(_.tactic).sortBy(-_.confidence)
  }

  /** Find checked properties/definitions whose conclusion unifies with `goal.targetType`. */
  def searchMatchingProperties(env: ElabEnv, goal: ProofGoal, limit: Int = 10): List[(String, String)] = {
    val state = ProofState.initial(goal.localCtx, goal.targetType, goal.label)
    val matches = List.newBuilder[(String, String)]
    var count = 0
    val target = NbE.normalize(env.kernelEnv, goal.localCtx, goal.targetType)
    for ((name, defEntry) <- env.kernelEnv.defs
         if count < limit && !tautic.syntax.LocalNames.isLocal(name) && mightProve(AutoProof.telescope(defEntry.ty)._2, target)) {
      val metaCtx = new MetaContext()
      // A definition for small types may not make sense for the types of the goal.
      val applies = try Tactics.applyCoreTerm(env, state, goal, metaCtx, Term.Const(name), defEntry.ty, Span.synthetic).isRight
        catch { case _: IllegalStateException | _: FuelExceededException => false }
      if (applies) {
        matches += ((tautic.syntax.LocalNames.written(name), Pretty.show(defEntry.ty)))
        count += 1
      }
    }
    matches.result()
  }

  /** A quick look at the types alone. A statement about any proposition, as in `absurd`, says nothing about this one. */
  private def mightProve(conclusion: Term, target: Term): Boolean = (Term.splitApps(conclusion), Term.splitApps(target)) match {
    case ((Term.Var(_), _), _) => false
    case ((Term.Ind("Eq"), List(ty, _, _)), (Term.Ind("Eq"), List(of, _, _))) => (Term.splitApps(ty)._1, Term.splitApps(of)._1) match {
      case (a: (Term.Ind | Term.ZType.type | Term.StrType.type), b: (Term.Ind | Term.ZType.type | Term.StrType.type)) => a == b
      case _ => true
    }
    case ((Term.Ind(a), _), (Term.Ind(b), _)) => a == b
    case ((Term.USort(_), _), _) => false
    case _ => true
  }
}
