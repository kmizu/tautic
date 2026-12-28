package tautic.kernel

import scala.util.boundary
import scala.util.boundary.break

/**
 * Structural termination (guardedness) checker for recursive `Fix` and `MutualFix` definitions.
 *
 * Ensures every recursive call passes a structurally strictly smaller subterm of the
 * designated decreasing inductive parameter `recursiveArgIndex`, guaranteeing strong
 * normalization and logical soundness (no `def loop: False = loop` or mutual loops).
 */
object Termination {

  /**
   * The types on which a recursive block may decrease: the types declared together, and the
   * containers in which they are nested. Containers are used only for data. A constructor of
   * `Type(k)` has a higher rank than each of its fields, whatever the parameters are.
   */
  private final case class Group(family: Set[String], containers: Set[String], data: Boolean) {
    def mentions(t: Term): Boolean = family.exists(Term.mentionsInd(t, _))

    /** Whether a match on `indName` with `params` gives a child in the field `position` of `ctor`. */
    def child(ind: IndEntry, params: List[Term], ctor: CtorEntry, position: Int): Boolean =
      if (family.contains(ind.name)) {
        val ty = ctor.fields(position).ty
        isRecursiveFieldType(ty, family) || isRecursiveFieldType(ty, containers) && mentions(ty)
      } else if (containers.contains(ind.name) && params.length == ind.numParams) {
        val ty = ind.instantiateFields(ctor, params)(position).ty
        isRecursiveFieldType(ty, family ++ containers) && mentions(ty)
      } else false
  }

  private def groupOf(kernelEnv: KernelEnv, decreasing: Set[String]): Option[Group] =
    decreasing.toList.sorted.flatMap(kernelEnv.inductives.get).map { ind =>
      val data = ind.sort != Sort.Prop
      Group(ind.family, if (data) ind.containers else Set.empty, data)
    }.find(g => decreasing.forall(n => g.family.contains(n) || g.containers.contains(n)))

  private final case class GuardState(
    mutualFixTargets: Map[Int, (String, Int)], // fixLevel -> (fixName, recursiveArgIndex)
    group: Group,
    currentDepth: Int,
    equalLevels: Set[Int],
    smallerLevels: Set[Int]
  ) {
    def pushPlain: GuardState = copy(currentDepth = currentDepth + 1)
    def pushEqual: GuardState = copy(currentDepth = currentDepth + 1, equalLevels = equalLevels + currentDepth)
    def pushSmaller: GuardState = copy(currentDepth = currentDepth + 1, smallerLevels = smallerLevels + currentDepth)
    def pushPlains(count: Int): GuardState = copy(currentDepth = currentDepth + count)
    def levelOf(deBruijnIndex: Int): Int = currentDepth - deBruijnIndex - 1
  }

  def checkFix(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    fixName: String,
    recursiveArgIndex: Int,
    fixType: Term,
    body: Term
  ): Either[String, Unit] =
    checkMutualFix(kernelEnv, localCtx, List(MutualFixDef(fixName, recursiveArgIndex, fixType, body)))

  def checkMutualFix(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    defs: List[MutualFixDef]
  ): Either[String, Unit] = boundary {
    if (defs.isEmpty) {
      break(Left("Mutual recursive block cannot be empty"))
    }

    // 1. Verify that the definitions decrease on one type, or on types declared or nested together.
    val decreasingIndNames = List.newBuilder[String]
    for (fixDef <- defs) {
      if (fixDef.recArgIdx < 0) {
        break(Left(s"Recursive argument index must be non-negative in '${fixDef.name}'"))
      }
      findInductiveAtArgIndex(kernelEnv, localCtx, fixDef.ty, fixDef.recArgIdx) match {
        case Left(err)   => break(Left(s"Termination error in '${fixDef.name}': $err"))
        case Right(name) => decreasingIndNames += name
      }
    }
    val indNames = decreasingIndNames.result()
    val group = groupOf(kernelEnv, indNames.toSet).getOrElse {
      break(
        Left(
          "Mutual recursive definitions must decrease on the same inductive type, or on types declared or nested together " +
            s"(found: ${indNames.distinct.mkString(", ")})"
        )
      )
    }

    // 2. Build level -> (name, recArgIdx) table for all mutual functions in scope.
    val baseDepth = localCtx.depth
    val numMutual = defs.length
    val mutualTargets: Map[Int, (String, Int)] = defs.zipWithIndex.map { case (d, idx) =>
      (baseDepth + idx) -> (d.name, d.recArgIdx)
    }.toMap

    // 3. Check guardedness of every body in the mutual block.
    for (fixDef <- defs) {
      var curTerm = fixDef.body
      var curDepth = baseDepth + numMutual
      var paramLevel = -1

      for (argPos <- 0 to fixDef.recArgIdx) {
        curTerm match {
          case Term.Lam(_, domain, innerBody) =>
            // NbE evaluates every lambda domain, even when conversion later
            // erases a let in it. No decreasing subterm is available yet.
            val beforeBinder = GuardState(mutualTargets, group, curDepth, Set.empty, Set.empty)
            checkGuarded(kernelEnv, fixDef.name, domain, beforeBinder) match {
              case Left(err) => break(Left(err))
              case Right(()) => ()
            }
            if (argPos == fixDef.recArgIdx) {
              paramLevel = curDepth
            }
            curDepth += 1
            curTerm = innerBody
          case _ =>
            break(
              Left(
                s"Termination error in '${fixDef.name}': body must bind at least ${fixDef.recArgIdx + 1} " +
                  s"lambda parameter(s) to reach decreasing argument #${fixDef.recArgIdx}"
              )
            )
        }
      }

      val initialState = GuardState(
        mutualFixTargets = mutualTargets,
        group = group,
        currentDepth = curDepth,
        equalLevels = Set(paramLevel),
        smallerLevels = Set.empty
      )

      checkGuarded(kernelEnv, fixDef.name, curTerm, initialState) match {
        case Left(err) => break(Left(err))
        case Right(()) => ()
      }
    }

    Right(())
  }

  private def findInductiveAtArgIndex(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    fixType: Term,
    targetIndex: Int
  ): Either[String, String] = boundary {
    val fuel = new NbE.Fuel()
    var evalEnv = NbE.buildEvalEnv(kernelEnv, localCtx, fuel)
    var curValue = NbE.evaluate(kernelEnv, evalEnv, fixType, fuel)
    var curDepth = localCtx.depth
    var pos = 0

    while (pos <= targetIndex) {
      curValue match {
        case Value.VPi(_, domain, codomain) =>
          if (pos == targetIndex) {
            domain match {
              case Value.VInd(indName, _) => break(Right(indName))
              case other =>
                val domainTerm = NbE.quote(kernelEnv, curDepth, other, fuel)
                break(
                  Left(
                    s"decreasing parameter #$targetIndex must have an inductive type, found '${Pretty.show(domainTerm)}'"
                  )
                )
            }
          } else {
            val freshVar = Value.VNeutral(NeutralHead.NVar(curDepth), Nil)
            curValue = NbE.applyClosure(kernelEnv, codomain, freshVar, fuel)
            evalEnv = freshVar :: evalEnv
            curDepth += 1
            pos += 1
          }
        case _ =>
          break(Left(s"function type has fewer than ${targetIndex + 1} parameter(s)"))
      }
    }
    Left(s"could not locate parameter #$targetIndex")
  }

  private def checkGuarded(
    kernelEnv: KernelEnv,
    fixName: String,
    term: Term,
    state: GuardState
  ): Either[String, Unit] = term match {
    case Term.USort(_) | Term.Const(_) | Term.Ind(_) | Term.Ctor(_, _) | Term.ZType | Term.ZLit(_) | Term.StrType | Term.StrLit(_) =>
      Right(())

    case Term.ZOp(_, args) =>
      boundary {
        for (a <- args) {
          checkGuarded(kernelEnv, fixName, a, state) match {
            case Left(err) => break(Left(err))
            case Right(()) => ()
          }
        }
        Right(())
      }

    case Term.StrOp(_, args) =>
      boundary {
        for (a <- args) {
          checkGuarded(kernelEnv, fixName, a, state) match {
            case Left(err) => break(Left(err))
            case Right(()) => ()
          }
        }
        Right(())
      }

    case Term.ZFarkas(targetProp, w1, w2) =>
      boundary {
        checkGuarded(kernelEnv, fixName, targetProp, state) match {
          case Left(err) => break(Left(err))
          case Right(()) => ()
        }
        for (w <- w1 ++ w2) {
          checkGuarded(kernelEnv, fixName, w.hypProof, state) match {
            case Left(err) => break(Left(err))
            case Right(()) => ()
          }
        }
        Right(())
      }

    case Term.Var(index) =>
      val lvl = state.levelOf(index)
      state.mutualFixTargets.get(lvl) match {
        case Some((calleeName, calleeRecIdx)) =>
          Left(
            s"Termination error in '$fixName': recursive reference '$calleeName' cannot be used unapplied " +
              s"(must be applied to a structurally smaller argument at position #$calleeRecIdx)"
          )
        case None =>
          Right(())
      }

    case Term.Pi(_, domain, codomain) =>
      for {
        _ <- checkGuarded(kernelEnv, fixName, domain, state)
        _ <- checkGuarded(kernelEnv, fixName, codomain, state.pushPlain)
      } yield ()

    case Term.Lam(_, domain, body) =>
      for {
        _ <- checkGuarded(kernelEnv, fixName, domain, state)
        _ <- checkGuarded(kernelEnv, fixName, body, state.pushPlain)
      } yield ()

    case Term.Let(_, ty, value, body) =>
      for {
        _ <- checkGuarded(kernelEnv, fixName, ty, state)
        _ <- checkGuarded(kernelEnv, fixName, value, state)
        nextState = position(kernelEnv, value, state) match {
          case Position.Smaller => state.pushSmaller
          case Position.Equal   => state.pushEqual
          case Position.Plain   => state.pushPlain
        }
        _ <- checkGuarded(kernelEnv, fixName, body, nextState)
      } yield ()

    case app @ Term.App(_, _) =>
      val (head, args) = Term.splitApps(app)
      checkList(kernelEnv, fixName, args, state).flatMap { _ =>
        head match {
          case Term.Var(index) if state.mutualFixTargets.contains(state.levelOf(index)) =>
            val (calleeName, calleeRecIdx) = state.mutualFixTargets(state.levelOf(index))
            if (args.length <= calleeRecIdx) {
              Left(
                s"Termination error in '$fixName': recursive call to '$calleeName' is under-applied " +
                  s"(expected at least ${calleeRecIdx + 1} argument(s), got ${args.length})"
              )
            } else {
              val recArg = args(calleeRecIdx)
              if (position(kernelEnv, recArg, state) == Position.Smaller) Right(())
              else
                Left(
                  s"Termination error in '$fixName': recursive call to '$calleeName' argument #$calleeRecIdx " +
                    s"is not structurally strictly smaller than the decreasing parameter"
                )
            }
          case _ =>
            checkGuarded(kernelEnv, fixName, head, state)
        }
      }

    case Term.Match(indName, params, motive, scrutinee, branches) =>
      for {
        _ <- checkList(kernelEnv, fixName, params, state)
        _ <- checkGuarded(kernelEnv, fixName, motive, state)
        _ <- checkGuarded(kernelEnv, fixName, scrutinee, state)
        _ <- checkBranches(kernelEnv, fixName, indName, params, scrutinee, branches, state)
      } yield ()

    case Term.Fix(_, _, ty, innerBody) =>
      for {
        _ <- checkGuarded(kernelEnv, fixName, ty, state)
        _ <- checkGuarded(kernelEnv, fixName, innerBody, state.pushPlain)
      } yield ()

    case Term.MutualFix(innerDefs, _) =>
      boundary {
        for (d <- innerDefs) {
          checkGuarded(kernelEnv, fixName, d.ty, state) match {
            case Left(err) => break(Left(err))
            case Right(()) => ()
          }
          checkGuarded(kernelEnv, fixName, d.body, state.pushPlains(innerDefs.length)) match {
            case Left(err) => break(Left(err))
            case Right(()) => ()
          }
        }
        Right(())
      }
  }

  private def checkBranches(
    kernelEnv: KernelEnv,
    fixName: String,
    indName: String,
    params: List[Term],
    scrutinee: Term,
    branches: List[MatchBranch],
    state: GuardState
  ): Either[String, Unit] = boundary {
    for (branch <- branches) {
      val branchState = enter(kernelEnv, indName, params, scrutinee, branch, state)
      checkGuarded(kernelEnv, fixName, branch.body, branchState) match {
        case Left(err) => break(Left(err))
        case Right(()) => ()
      }
    }
    Right(())
  }

  /**
   * True if `fieldType` is `Ind(name)(...)` or `Pi(..., Ind(name)(...))` with `name` in `names`
   * (supporting both direct recursive fields like `Succ(pred: BigUInt)` and higher-order fields like `Lim(f: BigUInt => Ord)` or `Acc.Intro`).
   */
  private def isRecursiveFieldType(fieldType: Term, names: Set[String]): Boolean = fieldType match {
    case Term.Pi(_, _, codomain) => isRecursiveFieldType(codomain, names)
    case other =>
      Term.splitApps(other)._1 match {
        case Term.Ind(name) => names.contains(name)
        case _              => false
      }
  }

  /** The state of the body of `branch`. The recursive fields of a tracked scrutinee are its children. */
  private def enter(
    kernelEnv: KernelEnv,
    indName: String,
    params: List[Term],
    scrutinee: Term,
    branch: MatchBranch,
    state: GuardState
  ): GuardState = {
    val scrutineeIsTracked = position(kernelEnv, scrutinee, state) != Position.Plain
    val sameGroup = state.group.family.contains(indName) || state.group.containers.contains(indName)
    val indEntryOpt = kernelEnv.inductives.get(indName)
    branch.fieldNames.indices.foldLeft(state) { (curState, fieldIdx) =>
      val recursive = indEntryOpt.exists(ind => ind.ctor(branch.ctorName).exists { ctor =>
        fieldIdx < ctor.fields.length && state.group.child(ind, params, ctor, fieldIdx)
      })
      if (LeanPolicy.recursiveChild(sameGroup, scrutineeIsTracked, recursive)) curState.pushSmaller
      else curState.pushPlain
    }
  }

  private enum Position { case Smaller, Equal, Plain }

  /**
   * Where the value of `term` stands below the decreasing parameter. A variable has the position
   * of its binder. A higher-order child applied to arguments (e.g. `inv(y, ltProof)` from
   * `Acc.Intro`) is a child. A match, such as the projection `folder.items`, returns the value of
   * one of its branches, so each branch must be at least as far down. That holds only for data:
   * a proof that is moved to an equal proposition has no size, and propositional extensionality
   * would make such a recursion contradictory.
   */
  private def position(kernelEnv: KernelEnv, term: Term, state: GuardState): Position = term match {
    case Term.Var(index) =>
      val level = state.levelOf(index)
      if (state.smallerLevels.contains(level)) Position.Smaller
      else if (state.equalLevels.contains(level)) Position.Equal
      else Position.Plain
    case Term.App(_, _) =>
      Term.splitApps(term)._1 match {
        case head: Term.Var if position(kernelEnv, head, state) == Position.Smaller => Position.Smaller
        case _ => Position.Plain
      }
    case Term.Match(indName, params, _, scrutinee, branches) if state.group.data && branches.nonEmpty =>
      val found = branches.map(b => position(kernelEnv, b.body, enter(kernelEnv, indName, params, scrutinee, b, state)))
      if (found.forall(_ == Position.Smaller)) Position.Smaller
      else if (found.contains(Position.Plain)) Position.Plain
      else Position.Equal
    case _ => Position.Plain
  }

  private def checkList(
    kernelEnv: KernelEnv,
    fixName: String,
    terms: List[Term],
    state: GuardState
  ): Either[String, Unit] = boundary {
    for (t <- terms) {
      checkGuarded(kernelEnv, fixName, t, state) match {
        case Left(err) => break(Left(err))
        case Right(()) => ()
      }
    }
    Right(())
  }
}
