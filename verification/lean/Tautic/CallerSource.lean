import Tautic.CallerNamed

/- Concrete Scala syntax for the caller rules. Keep the original methods
   handwritten. Check whole case arms, including the patterns binding the
   roots, not isolated occurrences of selector names. Unrelated arms are
   holes in a source context (see CallerCheck.lean). -/
namespace Tautic.Control.Caller.Source

def openMany (p : Enter α) (name count indent : String) :=
  "LeanControl.openMany(kernelEnv, " ++ p.env.render [name] ++ ",\n" ++
    indent ++ p.body.render [name] ++ ", depth, " ++ count ++ ", fuel)"

def atDepth (k : String) := under.render ["depth",k]

def one (name v : String) :=
  "applyClosure(kernelEnv, " ++ name ++ ", " ++ v ++ ", fuel)"

def field (f : Field α β) (s : String) := (Path.field .here f).render [s]

def records : String :=
  r#"package tautic.kernel

"# ++ closed.declaration ++ "\n\n" ++ branchRow.declaration true ++ "\n\n" ++
  memberRow.declaration true ++ r#"

enum NeutralHead {
  case NVar(level: Int)
  case NConst(constName: String)
  case NFix(fixName: String, recursiveArgIndex: Int, fixType: Value, bodyClosure: Closure)
  case NMutualFix(defs: List[MutualFixClosure], selectedIndex: Int)
  case NZOp(op: ZPrimOp, args: List[Value])
  case NZFarkas(target: Value, witnesses: List[(Value, BigInt)], auxWitnesses: List[(Value, BigInt)])
  case NStrOp(op: StrPrimOp, args: List[Value])
}

enum Eliminator {
  case EApp(argument: Value)
  case EMatch(
    inductiveName: String,
    params: List[Value],
    motive: Value,
    branches: List[BranchClosure]
  )
}

enum Value {
  case VSort(sort: Sort)
  case VPi(binderName: String, domain: Value, codomain: Closure)
  case VLam(binderName: String, domain: Value, body: Closure)
  case VInd(inductiveName: String, arguments: List[Value])
  case VCtor(inductiveName: String, constructorName: String, arguments: List[Value])
  case VZType
  case VZLit(value: BigInt)
  case VStrType
  case VStrLit(value: String)
  case VNeutral(head: NeutralHead, spine: List[Eliminator])
}

final case class FuelExceededException(message: String) extends RuntimeException(message)

/**
 * Normalization by Evaluation (NbE) for the Tautic Trusted Kernel.
 *
 * Implements beta, delta (transparent defs), iota (match & guarded fix), zeta (let),
 * eta-conversion for functions, cumulative Type(i) <= Type(j) subtyping,
 * and definitional proof irrelevance for Prop arguments.
 */
object NbE {
  private val DefaultMaxSteps: Int = 2_000_000

  /** Faster versions of `@ground` definitions for running a program. Checking never has any. */
  type Natives = Map[String, List[Value] => Option[Value]]

  final class Fuel(var remaining: Int = DefaultMaxSteps, val natives: Natives = Map.empty) {
    def consume(): Unit = {
      remaining -= 1
      if (remaining <= 0) {
        throw FuelExceededException("Normalization step limit exceeded")
      }
    }
  }
"#

def context : String :=
  r#"  def buildEvalEnv(kernelEnv: KernelEnv, localCtx: LocalCtx, fuel: Fuel = new Fuel()): List[Value] = {
    // Entries are stored innermost-first; fold from outermost to innermost so let-values see outer bindings.
    val outermostFirst = localCtx.entries.reverse
    var evalEnv: List[Value] = Nil
    var level = 0
    for (entry <- outermostFirst) {
      val boundValue = entry.value match {
        case Some(letValue) => evaluate(kernelEnv, evalEnv, letValue, fuel)
        case None           => "# ++ freshVar.render ["level"] ++ r#"
      }
      evalEnv = boundValue :: evalEnv
      level += 1
    }
    evalEnv
  }

  def normalize(kernelEnv: KernelEnv, localCtx: LocalCtx, term: Term): Term = {
    val fuel = new Fuel()
    val evalEnv = buildEvalEnv(kernelEnv, localCtx, fuel)
    val value = evaluate(kernelEnv, evalEnv, term, fuel)
    quote(kernelEnv, localCtx.depth, value, fuel)
  }
"#

def create : String :=
  r#"  def evaluate(kernelEnv: KernelEnv, evalEnv: List[Value], term: Term, fuel: Fuel = new Fuel()): Value = {
    fuel.consume()
    term match {
      case Term.USort(sort) =>
        Value.VSort(sort)

      case Term.Var(index) =>
        if (index >= 0 && index < evalEnv.length) evalEnv(index)
        else Value.VNeutral(NeutralHead.NVar(-(index + 1)), Nil)

      case Term.Const(constName) =>
        kernelEnv.defs.get(constName) match {
          case Some(defEntry) if defEntry.transparent && !(defEntry.groundOnly && defEntry.paramArity > 0) =>
            evaluate(kernelEnv, Nil, defEntry.body, fuel)
          case _ =>
            Value.VNeutral(NeutralHead.NConst(constName), Nil)
        }

      case Term.Ind(inductiveName) =>
        Value.VInd(inductiveName, Nil)

      case Term.Ctor(inductiveName, constructorName) =>
        Value.VCtor(inductiveName, constructorName, Nil)

      case Term.Pi(binderName, domain, codomain) =>
        Value.VPi(binderName, evaluate(kernelEnv, evalEnv, domain, fuel), "# ++ closeBody.render ["evalEnv","codomain"] ++ r#")

      case Term.Lam(binderName, domain, body) =>
        Value.VLam(binderName, evaluate(kernelEnv, evalEnv, domain, fuel), "# ++ closeBody.render ["evalEnv","body"] ++ r#")

      case Term.App(functionTerm, argumentTerm) =>
        val fnValue = evaluate(kernelEnv, evalEnv, functionTerm, fuel)
        val argValue = evaluate(kernelEnv, evalEnv, argumentTerm, fuel)
        applyValue(kernelEnv, fnValue, argValue, fuel)

      case Term.Let(_, _, boundValueTerm, bodyTerm) =>
        val boundValue = evaluate(kernelEnv, evalEnv, boundValueTerm, fuel)
        evaluate(kernelEnv, boundValue :: evalEnv, bodyTerm, fuel)

      case Term.Match(inductiveName, params, motive, scrutinee, branches) =>
        val paramValues = params.map(evaluate(kernelEnv, evalEnv, _, fuel))
        val motiveValue = evaluate(kernelEnv, evalEnv, motive, fuel)
        val scrutineeValue = evaluate(kernelEnv, evalEnv, scrutinee, fuel)
        val branchClosures = branches.map(branch =>
          "# ++ branchCapture.render ["branch","evalEnv"] ++ r#"
        )
        applyMatch(kernelEnv, inductiveName, paramValues, motiveValue, scrutineeValue, branchClosures, fuel)

      case Term.Fix(fixName, recursiveArgIndex, fixType, body) =>
        val fixTypeValue = evaluate(kernelEnv, evalEnv, fixType, fuel)
        Value.VNeutral(NeutralHead.NFix(fixName, recursiveArgIndex, fixTypeValue, "# ++ closeBody.render ["evalEnv","body"] ++ r#"), Nil)

      case Term.MutualFix(defs, selectedIndex) =>
        val closures = defs.map { d =>
          val tyVal = evaluate(kernelEnv, "# ++ "evalEnv, " ++ field .ty "d" ++ ", fuel" ++ r#")
          "# ++ memberCapture.render ["d","tyVal","evalEnv"] ++ r#"
        }
        Value.VNeutral(NeutralHead.NMutualFix(closures, selectedIndex), Nil)

"#

def stringReflexivity : String :=
  r#"      case (StrPrimOp.Eq, List(a: Value.VNeutral, b: Value.VNeutral)) if a == b =>
        mkBool(true)
"#

def application : String :=
  r#"  def applyClosure(kernelEnv: KernelEnv, closure: Closure, argument: Value, fuel: Fuel): Value =
    LeanControl.beta(kernelEnv, "# ++ beta.render ["closure"] ++ r#", argument, fuel)

  def applyValue(kernelEnv: KernelEnv, functionValue: Value, argumentValue: Value, fuel: Fuel): Value = {
    fuel.consume()
    functionValue match {
      case Value.VLam(_, _, bodyClosure) =>
        "# ++ one "bodyClosure" "argumentValue" ++ r#"

      case Value.VInd(inductiveName, existingArgs) =>
        Value.VInd(inductiveName, existingArgs :+ argumentValue)

      case Value.VCtor(inductiveName, constructorName, existingArgs) =>
        Value.VCtor(inductiveName, constructorName, existingArgs :+ argumentValue)

      case Value.VNeutral(NeutralHead.NConst(constName), spine) =>
        val extendedSpine = "# ++ nextSpine.render ["spine","argumentValue"] ++ r#"
        kernelEnv.defs.get(constName) match {
          case Some(d)
              if d.transparent && d.groundOnly && d.paramArity > 0 &&
                extendedSpine.length == d.paramArity &&
                extendedSpine.forall {
                  case Eliminator.EApp(arg) => isGroundValue(arg)
                  case _                    => false
                } =>
            val native =
              if (fuel.natives.isEmpty) None
              else fuel.natives.get(constName).flatMap(f => f(extendedSpine.collect { case Eliminator.EApp(arg) => arg }))
            native.getOrElse {
              val unfoldedBody = evaluate(kernelEnv, Nil, d.body, fuel)
              applySpine(kernelEnv, unfoldedBody, extendedSpine, fuel)
            }
          case _ =>
            Value.VNeutral(NeutralHead.NConst(constName), extendedSpine)
        }

      case Value.VNeutral(fixHead @ NeutralHead.NFix(_, recursiveArgIndex, _, bodyClosure), spine) =>
        LeanControl.unfoldBlock(kernelEnv, "# ++ beta.render ["bodyClosure"] ++ r#",
          fixHead, "# ++ nextSpine.render ["spine","argumentValue"] ++ r#", recursiveArgIndex, 1,
          "# ++ selfFix.render ++ r#", fuel)

      case Value.VNeutral(mHead @ NeutralHead.NMutualFix(defs, selectedIndex), spine) =>
        val selected = "# ++ choose.render ["defs","selectedIndex"] ++ r#"
        val body = "# ++ field .memberBody "selected" ++ r#"
        LeanControl.unfoldBlock(kernelEnv, "# ++ beta.render ["body"] ++ r#",
          mHead, "# ++ nextSpine.render ["spine","argumentValue"] ++ r#", "# ++ recIndex.render ["selected"] ++ r#", "# ++ blockSize.render ["defs"] ++ r#",
          "# ++ selfGroup.render ++ r#", fuel)

      case Value.VNeutral(head, spine) =>
        Value.VNeutral(head, "# ++ nextSpine.render ["spine","argumentValue"] ++ r#")

      case other =>
        throw new IllegalStateException(s"Cannot apply non-function value: $other")
    }
  }

  def applySpine(kernelEnv: KernelEnv, headValue: Value, spine: List[Eliminator], fuel: Fuel): Value =
    spine.foldLeft(headValue) { (current, eliminator) =>
      eliminator match {
        case Eliminator.EApp(arg) =>
          applyValue(kernelEnv, current, arg, fuel)
        case Eliminator.EMatch(inductiveName, params, motive, branches) =>
          applyMatch(kernelEnv, inductiveName, params, motive, current, branches, fuel)
      }
    }

  def applyMatch(
    kernelEnv: KernelEnv,
    inductiveName: String,
    params: List[Value],
    motive: Value,
    scrutinee: Value,
    branches: List[BranchClosure],
    fuel: Fuel
  ): Value = {
    fuel.consume()
    scrutinee match {
      case Value.VCtor(ctorIndName, constructorName, ctorArgs) if ctorIndName == inductiveName =>
        val numParams = "# ++ parameterCount.render ["kernelEnv.inductives","inductiveName","params"] ++ r#"
        "# ++ search.render ["branches","constructorName"] ++ r#" match {
          case Some(branch) =>
            LeanControl.iota(kernelEnv, "# ++ iota.render ["branch"] ++ r#", ctorArgs, numParams, fuel)
          case None =>
            throw new IllegalStateException(s"Missing match branch for $inductiveName.$constructorName")
        }

      case Value.VNeutral(head, spine) =>
        Value.VNeutral(head, spine :+ Eliminator.EMatch(inductiveName, params, motive, branches))

      case other =>
        throw new IllegalStateException(s"Cannot match on non-inductive value: $other")
    }
  }

"#

def quoteOne : String :=
  r#"  def quote(kernelEnv: KernelEnv, depth: Int, value: Value, fuel: Fuel = new Fuel()): Term = {
    fuel.consume()
    value match {
      case Value.VSort(sort) =>
        Term.USort(sort)

      case Value.VPi(binderName, domain, codomain) =>
        val quotedDomain = quote(kernelEnv, depth, domain, fuel)
        val freshVar = "# ++ freshVar.render ["depth"] ++ r#"
        val quotedCodomain = quote(kernelEnv, "# ++ atDepth "1" ++ r#", "# ++ one "codomain" "freshVar" ++ r#", fuel)
        Term.Pi(binderName, quotedDomain, quotedCodomain)

      case Value.VLam(binderName, domain, body) =>
        val quotedDomain = quote(kernelEnv, depth, domain, fuel)
        val freshVar = "# ++ freshVar.render ["depth"] ++ r#"
        val quotedBody = quote(kernelEnv, "# ++ atDepth "1" ++ r#", "# ++ one "body" "freshVar" ++ r#", fuel)
        Term.Lam(binderName, quotedDomain, quotedBody)

"#

def quoteNeutral : String :=
  r#"      case Value.VNeutral(head, spine) =>
        val quotedHead = head match {
          case NeutralHead.NVar(level) =>
            Term.Var(depth - level - 1)
          case NeutralHead.NConst(constName) =>
            Term.Const(constName)
          case NeutralHead.NZOp(op, args) =>
            Term.ZOp(op, args.map(quote(kernelEnv, depth, _, fuel)))
          case NeutralHead.NStrOp(op, args) =>
            Term.StrOp(op, args.map(quote(kernelEnv, depth, _, fuel)))
          case NeutralHead.NZFarkas(target, w1, w2) =>
            Term.ZFarkas(
              quote(kernelEnv, depth, target, fuel),
              w1.map { case (v, wt) => ZFarkasTerm(quote(kernelEnv, depth, v, fuel), wt) },
              w2.map { case (v, wt) => ZFarkasTerm(quote(kernelEnv, depth, v, fuel), wt) }
            )
          case NeutralHead.NFix(fixName, recursiveArgIndex, fixType, bodyClosure) =>
            val quotedFixType = quote(kernelEnv, depth, fixType, fuel)
            val freshSelf = "# ++ freshVar.render ["depth"] ++ r#"
            val quotedBody = quote(kernelEnv, "# ++ atDepth "1" ++ r#", "# ++ one "bodyClosure" "freshSelf" ++ r#", fuel)
            Term.Fix(fixName, recursiveArgIndex, quotedFixType, quotedBody)
          case NeutralHead.NMutualFix(defs, selectedIndex) =>
            val k = "# ++ blockSize.render ["defs"] ++ r#"
            val quotedDefs = defs.map { d =>
              val qTy = quote(kernelEnv, depth, "# ++ field .memberType "d" ++ r#", fuel)
              val bodyVal = "# ++ openMany selected "d" "k" "                " ++ r#"
              val qBody = quote(kernelEnv, "# ++ atDepth "k" ++ r#", bodyVal, fuel)
              MutualFixDef("# ++ field .memberName "d" ++ r#", "# ++ recIndex.render ["d"] ++ r#", qTy, qBody)
            }
            Term.MutualFix(quotedDefs, selectedIndex)
        }
        spine.foldLeft(quotedHead) { (acc, eliminator) =>
          eliminator match {
            case Eliminator.EApp(arg) =>
              Term.App(acc, quote(kernelEnv, depth, arg, fuel))
            case Eliminator.EMatch(inductiveName, params, motive, branches) =>
              val quotedParams = params.map(quote(kernelEnv, depth, _, fuel))
              val quotedMotive = quote(kernelEnv, depth, motive, fuel)
              val quotedBranches = branches.map { branch =>
                val arity = "# ++ arity.render ["branch"] ++ r#"
                val bodyVal = "# ++ openMany iota "branch" "arity" "                  " ++ r#"
                val quotedBody = quote(kernelEnv, "# ++ atDepth "arity" ++ r#", bodyVal, fuel)
                MatchBranch("# ++ field .ctor "branch" ++ r#", "# ++ field .names "branch" ++ r#", quotedBody)
              }
              Term.Match(inductiveName, quotedParams, quotedMotive, acc, quotedBranches)
          }
        }
    }
  }
"#

def comparison : String :=
  r#"  def isSubtype(
    kernelEnv: KernelEnv,
    depth: Int,
    subType: Value,
    superType: Value,
    fuel: Fuel = new Fuel()
  ): Boolean = {
    fuel.consume()
    (subType, superType) match {
      case (Value.VSort(subSort), Value.VSort(superSort)) =>
        subSort.leq(superSort)
      case (Value.VPi(_, domLeft, codLeft), Value.VPi(_, domRight, codRight)) =>
        areConvertible(kernelEnv, depth, domLeft, domRight, fuel) && {
          val freshVar = "# ++ freshVar.render ["depth"] ++ r#"
          isSubtype(
            kernelEnv,
            "# ++ atDepth "1" ++ r#",
            "# ++ one "codLeft" "freshVar" ++ r#",
            "# ++ one "codRight" "freshVar" ++ r#",
            fuel
          )
        }
      case _ =>
        areConvertible(kernelEnv, depth, subType, superType, fuel)
    }
  }

  private def canApply(value: Value): Boolean = value match {
    case Value.VLam(_, _, _) | Value.VInd(_, _) | Value.VCtor(_, _, _) | Value.VNeutral(_, _) => true
    case _ => false
  }

  /** Check definitional equality of two values, including eta for functions and Prop proof irrelevance. */
  def areConvertible(
    kernelEnv: KernelEnv,
    depth: Int,
    left: Value,
    right: Value,
    fuel: Fuel = new Fuel()
  ): Boolean = {
    fuel.consume()
    (left, right) match {
      case (Value.VSort(s1), Value.VSort(s2)) =>
        s1 == s2

      case (Value.VPi(_, dom1, cod1), Value.VPi(_, dom2, cod2)) =>
        areConvertible(kernelEnv, depth, dom1, dom2, fuel) && {
          val freshVar = "# ++ freshVar.render ["depth"] ++ r#"
          areConvertible(
            kernelEnv,
            "# ++ atDepth "1" ++ r#",
            "# ++ one "cod1" "freshVar" ++ r#",
            "# ++ one "cod2" "freshVar" ++ r#",
            fuel
          )
        }

      case (Value.VLam(_, _, body1), Value.VLam(_, _, body2)) =>
        val freshVar = "# ++ freshVar.render ["depth"] ++ r#"
        areConvertible(
          kernelEnv,
          "# ++ atDepth "1" ++ r#",
          "# ++ one "body1" "freshVar" ++ r#",
          "# ++ one "body2" "freshVar" ++ r#",
          fuel
        )

      // Eta is defined only on heads that accept an argument.
      case (Value.VLam(_, _, _), other) if !canApply(other) => false
      case (other, Value.VLam(_, _, _)) if !canApply(other) => false

      // Eta-equality for functions
      case (Value.VLam(_, _, body1), other) =>
        val freshVar = "# ++ freshVar.render ["depth"] ++ r#"
        areConvertible(
          kernelEnv,
          "# ++ atDepth "1" ++ r#",
          "# ++ one "body1" "freshVar" ++ r#",
          applyValue(kernelEnv, other, freshVar, fuel),
          fuel
        )

      case (other, Value.VLam(_, _, body2)) =>
        val freshVar = "# ++ freshVar.render ["depth"] ++ r#"
        areConvertible(
          kernelEnv,
          "# ++ atDepth "1" ++ r#",
          applyValue(kernelEnv, other, freshVar, fuel),
          "# ++ one "body2" "freshVar" ++ r#",
          fuel
        )

"#

def ctorComparison : String :=
  r#"      case (Value.VInd(name1, args1), Value.VInd(name2, args2)) =>
        name1 == name2 && args1.length == args2.length &&
          args1.zip(args2).forall { case (a1, a2) => areConvertible(kernelEnv, depth, a1, a2, fuel) }

      case (Value.VCtor(ind1, ctor1, args1), Value.VCtor(ind2, ctor2, args2)) =>
        if (ind1 != ind2 || ctor1 != ctor2 || args1.length != args2.length) false
        else {
          // Proof irrelevance applies strictly to Prop-typed fields, while parameters and
          // computational/index fields (e.g. Eq.Refl's value or Exists's witness) are always checked!
          kernelEnv.inductives.get(ind1) match {
            case Some(indEntry) =>
              val paramCount = indEntry.numParams
              val ctorOpt = indEntry.ctor(ctor1)
              args1.zip(args2).zipWithIndex.forall { case ((a1, a2), argPosition) =>
                val isPropField = ctorOpt.exists { ctorEntry =>
                  val fieldIndex = argPosition - paramCount
                  if (fieldIndex >= 0 && fieldIndex < ctorEntry.fieldIsProp.length) {
                    ctorEntry.fieldIsProp(fieldIndex)
                  } else if (fieldIndex >= 0 && fieldIndex < ctorEntry.fields.length) {
                    isKnownPropType(kernelEnv, ctorEntry.fields(fieldIndex).ty)
                  } else false
                }
                isPropField || areConvertible(kernelEnv, depth, a1, a2, fuel)
              }
            case None =>
              args1.zip(args2).forall { case (a1, a2) => areConvertible(kernelEnv, depth, a1, a2, fuel) }
          }
        }

      case (Value.VZType, Value.VZType)           => true
      case (Value.VZLit(v1), Value.VZLit(v2))     => v1 == v2
      case (Value.VStrType, Value.VStrType)       => true
      case (Value.VStrLit(s1), Value.VStrLit(s2)) => s1 == s2

      case (Value.VNeutral(head1, spine1), Value.VNeutral(head2, spine2)) =>
        headsEqual(kernelEnv, depth, head1, head2, fuel) &&
          spine1.length == spine2.length &&
          spine1.zip(spine2).forall { case (e1, e2) => eliminatorsEqual(kernelEnv, depth, e1, e2, fuel) }

      case _ => false
    }
  }

  private def isKnownPropType(kernelEnv: KernelEnv, fieldType: Term): Boolean = {
    val (head, _) = Term.splitApps(fieldType)
    head match {
      case Term.Ind(indName) => kernelEnv.inductives.get(indName).exists(_.sort == Sort.Prop)
      case _                 => false
    }
  }

"#

def stuck : String :=
  r#"  private def headsEqual(
    kernelEnv: KernelEnv,
    depth: Int,
    head1: NeutralHead,
    head2: NeutralHead,
    fuel: Fuel
  ): Boolean = (head1, head2) match {
    case (NeutralHead.NVar(l1), NeutralHead.NVar(l2))     => l1 == l2
    case (NeutralHead.NConst(c1), NeutralHead.NConst(c2)) => c1 == c2
    case (NeutralHead.NZOp(op1, as1), NeutralHead.NZOp(op2, as2)) =>
      op1 == op2 && as1.length == as2.length &&
        as1.zip(as2).forall { case (a1, a2) => areConvertible(kernelEnv, depth, a1, a2, fuel) }
    case (NeutralHead.NStrOp(op1, as1), NeutralHead.NStrOp(op2, as2)) =>
      op1 == op2 && as1.length == as2.length &&
        as1.zip(as2).forall { case (a1, a2) => areConvertible(kernelEnv, depth, a1, a2, fuel) }
    case (NeutralHead.NZFarkas(t1, _, _), NeutralHead.NZFarkas(t2, _, _)) =>
      // Proof irrelevance: any two verified ZFarkas proofs of the same Prop target are convertible
      areConvertible(kernelEnv, depth, t1, t2, fuel)
    case (NeutralHead.NFix(_, idx1, ty1, body1), NeutralHead.NFix(_, idx2, ty2, body2)) =>
      idx1 == idx2 &&
        areConvertible(kernelEnv, depth, ty1, ty2, fuel) && {
          val freshSelf = "# ++ freshVar.render ["depth"] ++ r#"
          areConvertible(
            kernelEnv,
            "# ++ atDepth "1" ++ r#",
            "# ++ one "body1" "freshSelf" ++ r#",
            "# ++ one "body2" "freshSelf" ++ r#",
            fuel
          )
        }
    case (NeutralHead.NMutualFix(ds1, sel1), NeutralHead.NMutualFix(ds2, sel2)) =>
      sel1 == sel2 && "# ++ blockSize.render ["ds1"] ++ r#" == "# ++ blockSize.render ["ds2"] ++ r#" && {
        val k = "# ++ blockSize.render ["ds1"] ++ r#"
        ds1.zip(ds2).forall { case (d1, d2) =>
          "# ++ recIndex.render ["d1"] ++ r#" == "# ++ recIndex.render ["d2"] ++ r#" &&
            areConvertible(kernelEnv, depth, "# ++ field .memberType "d1" ++ r#", "# ++ field .memberType "d2" ++ r#", fuel) && {
              val v1 = "# ++ openMany selected ((lhs (α := Open)).render ["d1","d2"]) "k" "                " ++ r#"
              val v2 = "# ++ openMany selected ((rhs (α := Open)).render ["d1","d2"]) "k" "                " ++ r#"
              areConvertible(kernelEnv, "# ++ atDepth "k" ++ r#", v1, v2, fuel)
            }
        }
      }
    case _ => false
  }

  private def eliminatorsEqual(
    kernelEnv: KernelEnv,
    depth: Int,
    elim1: Eliminator,
    elim2: Eliminator,
    fuel: Fuel
  ): Boolean = (elim1, elim2) match {
    case (Eliminator.EApp(a1), Eliminator.EApp(a2)) =>
      areConvertible(kernelEnv, depth, a1, a2, fuel)

    case (
          Eliminator.EMatch(ind1, params1, motive1, branches1),
          Eliminator.EMatch(ind2, params2, motive2, branches2)
        ) =>
      ind1 == ind2 &&
        params1.length == params2.length &&
        params1.zip(params2).forall { case (p1, p2) => areConvertible(kernelEnv, depth, p1, p2, fuel) } &&
        areConvertible(kernelEnv, depth, motive1, motive2, fuel) &&
        branches1.length == branches2.length &&
        branches1.zip(branches2).forall { case (b1, b2) =>
          "# ++ field .ctor "b1" ++ r#" == "# ++ field .ctor "b2" ++ r#" &&
            "# ++ arity.render ["b1"] ++ r#" == "# ++ arity.render ["b2"] ++ r#" && {
              val arity = "# ++ arity.render ["b1"] ++ r#"
              val v1 = "# ++ openMany iota ((lhs (α := Open)).render ["b1","b2"]) "arity" "                " ++ r#"
              val v2 = "# ++ openMany iota ((rhs (α := Open)).render ["b1","b2"]) "arity" "                " ++ r#"
              areConvertible(kernelEnv, "# ++ atDepth "arity" ++ r#", v1, v2, fuel)
            }
        }

    case _ => false
  }
}
"#

def nbEParts := [records, context, create, stringReflexivity, application, quoteOne, quoteNeutral, comparison, ctorComparison, stuck]

def branchDecl : String :=
  rawBranch.declaration ++ r#" {
  def arity: Int = fieldNames.length
}

"# ++ rawMember.declaration ++ "\n"

def termDecl : String :=
  r#"enum Term {
  case USort(sort: Sort)
  case Var(idx: Int)
  case Const(name: String)
  case Ind(name: String)
  case Ctor(indName: String, ctorName: String)
  case Pi(name: String, domain: Term, codomain: Term)
  case Lam(name: String, domain: Term, body: Term)
  case App(fn: Term, arg: Term)
  case Let(name: String, ty: Term, value: Term, body: Term)
  case Match(
    indName: String,
    params: List[Term],
    motive: Term,
    scrutinee: Term,
    branches: List[MatchBranch]
  )
  case Fix(name: String, recArgIdx: Int, ty: Term, body: Term)
  case MutualFix(defs: List[MutualFixDef], selectedIndex: Int)
"#

def splitApps : String :=
  r#"  def splitApps(t: Term): (Term, List[Term]) = {
    def loop(cur: Term, acc: List[Term]): (Term, List[Term]) = cur match {
      case Term.App(f, a) => loop(f, a :: acc)
      case other          => (other, acc)
    }
    loop(t, Nil)
  }
"#

def termParts := [branchDecl, termDecl, splitApps]

def indEntry : String :=
  r#"final case class CtorEntry(
  name: String,
  fields: List[Binder],
  resultIndices: List[Term],
  fieldIsProp: List[Boolean] = Nil
) {
  def arity: Int = fields.length
}

final case class IndEntry(
  name: String,
  params: List[Binder],
  indices: List[Binder],
  sort: Sort,
  constructors: List[CtorEntry],
  isSubsingleton: Boolean = false,
  /** The types declared together with this one, itself included. Set by the kernel. */
  block: List[String] = Nil,
  /** The earlier types through which the block refers to itself, as `List` in `List[Rose[A]]`. Set by the kernel. */
  containers: Set[String] = Set.empty
) {
  def family: Set[String] = block.toSet + name

  def numParams: Int = params.length
  def numIndices: Int = indices.length

  def ctor(ctorName: String): Option[CtorEntry] =
    constructors.find(_.name == ctorName)
"#

def kernelEnv : String :=
  r#"final case class KernelEnv(
  inductives: Map[String, IndEntry] = Map.empty,
  defs: Map[String, DefEntry] = Map.empty,
  axioms: Map[String, AxiomEntry] = Map.empty,
  declOrder: List[String] = Nil,
  private val typeAxioms: Map[String, Set[String]] = Map.empty,
  private val pendingFamilies: Map[String, Term] = Map.empty
) {
  // A recursive occurrence needs the family signatures. No unverified
  // constructors, eliminators, primitive reductions or flags are visible.
  private[kernel] def withFamilySignatures(block: List[IndEntry]): KernelEnv =
    copy(pendingFamilies = block.map(d => d.name -> d.fullType).toMap)

  private[kernel] def familyType(name: String): Option[Term] =
    inductives.get(name).map(_.fullType).orElse(pendingFamilies.get(name))

"#

def localDecl : String :=
  r#"final case class LocalEntry(name: String, ty: Term, value: Option[Term] = None)

/**
 * Local typing context (De Bruijn stack: index 0 is the head of `entries`).
 */
final case class LocalCtx(entries: List[LocalEntry] = Nil) {
  def depth: Int = entries.length

  def push(name: String, ty: Term, value: Option[Term] = None): LocalCtx =
    LocalCtx(LocalEntry(name, ty, value) :: entries)
"#

def envParts := [indEntry, kernelEnv, localDecl]

def signature : String :=
  r#"    val envWithBlock = kernelEnv.withFamilySignatures(block)
    val checked = block.map { inductive =>
      checkConstructors(envWithBlock, inductive) match {
        case Left(err)    => break(Left(err))
        case Right(ctors) => ctors
      }
    }

"#

def publish : String :=
  r#"    val simple = block.lengthIs == 1 && containers.isEmpty
    Right(kernelEnv.addInductives(block.zip(checked).map { (inductive, constructors) =>
      inductive.copy(
        constructors = constructors,
        isSubsingleton = simple && isSubsingleton(inductive.sort, constructors),
        block = if (block.lengthIs == 1) Nil else names,
        containers = containers
      )
    }))
  }

"#

def familyLookup : String :=
  r#"    case Term.Ind(indName) =>
      kernelEnv.familyType(indName) match {
        case Some(ty) => Right(ty)
        case None => Left(KernelError("K014", s"Unknown inductive type '$indName'"))
      }

    case Term.Ctor(indName, ctorName) =>
      kernelEnv.inductives.get(indName) match {
        case Some(indEntry) =>
          indEntry.ctor(ctorName) match {
            case Some(ctorEntry) => Right(indEntry.ctorType(ctorEntry))
            case None => Left(KernelError("K015", s"Unknown constructor '$indName.$ctorName'"))
          }
        case None => Left(KernelError("K014", s"Unknown inductive type '$indName'"))
      }

"#

def matchLookup : String :=
  r#"  private def inferMatch(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    indName: String,
    params: List[Term],
    motive: Term,
    scrutinee: Term,
    branches: List[MatchBranch]
  ): Either[KernelError, Term] = boundary {
    val indEntry = kernelEnv.inductives.get(indName) match {
      case Some(entry) => entry
      case None        => break(Left(KernelError("K014", s"Unknown inductive type '$indName' in match")))
    }

"#

def proofFlags : String :=
  r#"      var fieldCtx = paramCtx
      val fieldPropFlags = List.newBuilder[Boolean]
      for (field <- constructor.fields) {
        inferSort(envWithBlock, fieldCtx, field.ty) match {
          case Left(err) => break(Left(err))
          case Right(fieldSort) =>
            val isProp = fieldSort == Sort.Prop
            fieldPropFlags += isProp
            // Predicativity check for Type(k) inductives:
            // All constructor fields must live in Prop or Type(j) with j <= k!
            (inductive.sort, fieldSort) match {
              case (Sort.Type(indLevel), Sort.Type(fieldLevel)) if fieldLevel > indLevel =>
                break(
                  Left(
                    KernelError(
                      "K005",
                      s"Universe level error in '${inductive.name}.${constructor.name}': " +
                        s"field '${fiel"# ++ field .memberName "d" ++ r#"}' lives in ${fieldSort}, which exceeds inductive universe ${inductive.sort}"
                    )
                  )
                )
              case _ => ()
            }
            fieldCtx = fieldCtx.push(fiel"# ++ field .memberName "d" ++ r#", field.ty)
        }
      }

      // Check constructor result indices against `inductive.indices` (with params shifted over fields!)
      val numParams = inductive.numParams
      val numFields = constructor.arity
      val shiftedParamVars = (0 until numParams).toList.map(j => Term.Var(numFields + numParams - 1 - j))
      val checkedIndices = List.newBuilder[Term]
      for ((resultIdxTerm, idxPos) <- constructor.resultIndices.zipWithIndex) {
        val rawIndexTy = inductive.indices(idxPos).ty
        val prevChecked = checkedIndices.result()
        // Substitute params and previous result indices into `rawIndexTy`
        val expectedIndexTy = Term.substMany(rawIndexTy, shiftedParamVars ++ prevChecked)
        check(envWithBlock, fieldCtx, resultIdxTerm, expectedIndexTy) match {
          case Left(err) => break(Left(err))
          case Right(()) => checkedIndices += resultIdxTerm
        }
      }

      checkedCtors += constructor.copy(fieldIsProp = fieldPropFlags.result())
    }
"#

def applicationType : String :=
  r#"    case Term.App(functionTerm, argumentTerm) =>
      for {
        functionType <- infer(kernelEnv, localCtx, functionTerm)
        fuel = new NbE.Fuel()
        evalEnv = NbE.buildEvalEnv(kernelEnv, withReachedValues(localCtx, functionType, argumentTerm), fuel)
        fnTypeVal = NbE.evaluate(kernelEnv, evalEnv, functionType, fuel)
        resultType <- fnTypeVal match {
          case Value.VPi(_, domainVal, codomainClosure) =>
            val domainTerm = NbE.quote(kernelEnv, localCtx.depth, domainVal, fuel)
            check(kernelEnv, localCtx, argumentTerm, domainTerm).map { _ =>
              // A result type that ignores the argument needs no value for it (Binding.inst_unused).
              val argVal =
                if (Term.freeVarOccurs(codomainClosure.bodyTerm, 0)) NbE.evaluate(kernelEnv, evalEnv, argumentTerm, fuel)
                else Value.VNeutral(NeutralHead.NVar(localCtx.depth), Nil)
              val resVal = NbE."# ++ one "codomainClosure" "argVal" ++ r#"
              NbE.quote(kernelEnv, localCtx.depth, resVal, fuel)
            }
"#

def motive : String :=
  r#"  private def extractMotiveTargetSort(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    indEntry: IndEntry,
    params: List[Term],
    motiveType: Term
  ): Either[KernelError, Sort] = boundary {
    val fuel = new NbE.Fuel()
    val evalEnv = NbE.buildEvalEnv(kernelEnv, withReachedValues(localCtx, motiveType :: params*), fuel)
    var curVal = NbE.evaluate(kernelEnv, evalEnv, motiveType, fuel)
    var curDepth = localCtx.depth
    val expectedIdxBinders = indEntry.instantiateIndices(params)

    // Verify each index binder
    var idxEvalEnv = evalEnv
    for ((expectedBinder, pos) <- expectedIdxBinders.zipWithIndex) {
      curVal match {
        case Value.VPi(_, actualDom, codomain) =>
          val expectedDomVal = NbE.evaluate(kernelEnv, idxEvalEnv, expectedBinder.ty, fuel)
          if (!NbE.areConvertible(kernelEnv, curDepth, actualDom, expectedDomVal, fuel)) {
            break(Left(KernelError("K029", s"Match motive index #$pos type mismatch")))
          }
          val freshVar = "# ++ freshVar.render ["curDepth"] ++ r#"
          curVal = NbE."# ++ one "codomain" "freshVar" ++ r#"
          idxEvalEnv = freshVar :: idxEvalEnv
          curDepth += 1
        case _ =>
          break(Left(KernelError("K029", s"Match motive has too few index binders for '${indEntry.name}'")))
      }
    }

    // Verify scrutinee binder: (s: Ind(params, idxVars)) => Sort(targetSort)
    val m = indEntry.numIndices
    val idxVars = (0 until m).toList.map(j => Term.Var(m - 1 - j))
    val expectedScrutTy = Term.apps(Term.Ind(indEntry.name), params.map(Term.shift(_, m)) ++ idxVars)
    val expectedScrutVal = NbE.evaluate(kernelEnv, idxEvalEnv, expectedScrutTy, fuel)

    curVal match {
      case Value.VPi(_, actualScrutDom, codomain) =>
        if (!NbE.areConvertible(kernelEnv, curDepth, actualScrutDom, expectedScrutVal, fuel)) {
          break(Left(KernelError("K029", s"Match motive scrutinee binder type mismatch for '${indEntry.name}'")))
        }
        val freshScrut = "# ++ freshVar.render ["curDepth"] ++ r#"
        val resultVal = NbE."# ++ one "codomain" "freshScrut" ++ r#"
        resultVal match {
          case Value.VSort(targetSort) => Right(targetSort)
          case _ =>
            Left(KernelError("K029", s"Match motive must return a Sort (Prop or Type), got '$resultVal'"))
        }
      case _ =>
        Left(KernelError("K029", s"Match motive must abstract over scrutinee of type '${indEntry.name}'"))
"#

def typeCheckerParts := [signature, publish, proofFlags, familyLookup, applicationType, matchLookup, motive]

def decrease : String :=
  r#"  private def findInductiveAtArgIndex(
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
            val freshVar = "# ++ freshVar.render ["curDepth"] ++ r#"
            curValue = NbE."# ++ one "codomain" "freshVar" ++ r#"
            evalEnv = freshVar :: evalEnv
            curDepth += 1
            pos += 1
          }
        case _ =>
          break(Left(s"function type has fewer than ${targetIndex + 1} parameter(s)"))
      }
    }
"#

def terminationParts := [decrease]

def fill (parts gaps : List String) : String :=
  match parts, gaps with
  | [], [last] => last
  | p::ps, g::gs => g ++ p ++ fill ps gs
  | _, _ => "<invalid source context>"

end Tautic.Control.Caller.Source
