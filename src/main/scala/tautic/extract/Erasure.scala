package tautic.extract

import tautic.elab.{ElabEnv, Universes}
import tautic.kernel.*
import tautic.util.{Json, Positions}

enum ExtractedType {
  case TUnit
  case TZ
  case TString
  case TVar(name: String)
  case TInd(name: String, typeArgs: List[ExtractedType])
  case TFun(domain: ExtractedType, codomain: ExtractedType)
  case TAny
}

final case class ExtractedCtor(
  name: String,
  fields: List[(String, ExtractedType)]
)

final case class ExtractedDataDecl(
  name: String,
  typeParams: List[String],
  isRecord: Boolean,
  constructors: List[ExtractedCtor]
)

enum ExtractedExpr {
  case EUnit
  case EZLit(value: BigInt)
  case EZOp(op: ZPrimOp, args: List[ExtractedExpr])
  case EStrLit(value: String)
  case EStrOp(op: StrPrimOp, args: List[ExtractedExpr])
  case EUnreachable(reason: String)
  case EVar(name: String)
  case EConst(name: String, typeArgs: List[ExtractedType])
  case ECtor(indName: String, ctorName: String, typeArgs: List[ExtractedType], args: List[ExtractedExpr])
  case ELam(paramName: String, paramType: ExtractedType, body: ExtractedExpr)
  case EApp(callee: ExtractedExpr, arg: ExtractedExpr)
  case ELet(name: String, value: ExtractedExpr, body: ExtractedExpr)
  case EMatch(
    indName: String,
    scrutinee: ExtractedExpr,
    branches: List[(String, List[String], ExtractedExpr)]
  )
}

object ExtractedExpr {
  /** A run of `BigUInt.Succ` long enough that nested code would strain the target's compiler. */
  object LongBigUInt {
    def unapply(expr: ExtractedExpr): Option[(Int, ExtractedExpr)] = {
      var count = 0
      var rest = expr
      var more = true
      while (more) rest match {
        case ECtor("BigUInt", "Succ", _, List(n)) => count += 1; rest = n
        case _ => more = false
      }
      Option.when(count > 16)((count, rest))
    }
  }
}

final case class ExtractedDefDecl(
  name: String,
  typeParams: List[String],
  valueParams: List[(String, ExtractedType)],
  returnType: ExtractedType,
  body: ExtractedExpr
)

final case class ExtractionManifest(
  extractedTypes: List[String],
  extractedFunctions: List[String],
  erasedPropositions: List[String],
  verifiedProperties: List[String],
  axiomsUsed: Set[String],
  partialFunctions: List[String] = Nil
) {
  def isAxiomFree: Boolean = axiomsUsed.isEmpty
  def isTotal: Boolean = partialFunctions.isEmpty

  def toJson: Json = Json.obj(
    "extractedTypes" -> Json.Arr(extractedTypes.map(Json.Str(_))),
    "extractedFunctions" -> Json.Arr(extractedFunctions.map(Json.Str(_))),
    "erasedPropositions" -> Json.Arr(erasedPropositions.map(Json.Str(_))),
    "verifiedProperties" -> Json.Arr(verifiedProperties.map(Json.Str(_))),
    "axiomsUsed" -> Json.Arr(tautic.syntax.LocalNames.shown(axiomsUsed).map(Json.Str(_))),
    "partialFunctions" -> Json.Arr(partialFunctions.map(Json.Str(_))),
    "isAxiomFree" -> Json.Bool(isAxiomFree),
    "isTotal" -> Json.Bool(isTotal)
  )
}

final case class ExtractedModule(
  moduleName: String,
  dataDecls: List[ExtractedDataDecl],
  defDecls: List[ExtractedDefDecl],
  manifest: ExtractionManifest
)

/**
 * Sound proof- and type-erasure pass from Trusted Kernel declarations to target-independent `ExtractedModule` IR.
 *
 * Guarantees:
 * - All `Prop` types, `property`s, and `Prop`-valued arguments/fields are completely erased.
 * - Subsingleton eliminations (`False`, `Eq`) erase soundly (`False` -> unreachable, `Eq` -> Refl branch).
 * - A copy of a declaration for a larger universe, such as `List^1`, becomes the declaration itself, because types are erased.
 * - Computational semantics of all `Type`-valued functions and algebraic data types are preserved.
 */
object Erasure {

  final case class ExtractionOptions(
    moduleName: String = "ExtractedTautic",
    requireAxiomFree: Boolean = false,
    requireTotal: Boolean = false,
    classical: Boolean = false
  )

  def extract(
    elabEnv: ElabEnv,
    options: ExtractionOptions = ExtractionOptions()
  ): Either[String, ExtractedModule] = {
    val kernelEnv = elabEnv.kernelEnv
    given Option[Positions] = elabEnv.positions

    val rejected = tautic.elab.AxiomPolicy.rejected(kernelEnv, options.requireAxiomFree, options.classical)
    if (rejected.nonEmpty) {
      return Left(
        s"Strict extraction rejected: environment uses axiom(s): ${rejected.mkString(", ")}"
      )
    }
    if (options.requireTotal && kernelEnv.allPartialDefs.nonEmpty) {
      return Left(
        s"Total extraction rejected: environment contains partial function(s): ${kernelEnv.allPartialDefs.toList.sorted.mkString(", ")}"
      )
    }

    val dataDecls = List.newBuilder[ExtractedDataDecl]
    val defDecls = List.newBuilder[ExtractedDefDecl]
    val erasedProps = List.newBuilder[String]
    val verifiedProperties = List.newBuilder[String]
    val partialFunctions = List.newBuilder[String]
    val allAxioms = Set.newBuilder[String]

    // Precompute parameter erasure masks for every inductive and def
    val indParamKeepMask: Map[String, List[Boolean]] = kernelEnv.inductives.map { case (name, ind) =>
      val mask = ind.params.map(b => isTypeParam(b.ty))
      name -> mask
    }

    val ctorFieldKeepMask: Map[(String, String), List[Boolean]] =
      kernelEnv.inductives.flatMap { case (indName, ind) =>
        ind.constructors.map { ctor =>
          val ctx0 = LocalCtx.empty.pushBinders(ind.params)
          var curCtx = ctx0
          val mask = ctor.fields.map { f =>
            val keep = isComputationalValueType(kernelEnv, curCtx, f.ty)
            curCtx = curCtx.push(f.name, f.ty)
            keep
          }
          (indName, ctor.name) -> mask
        }
      }

    // Pass 1: Precompute signature roles for all computational defs (enables mutual forward calls!)
    val defRoles = scala.collection.mutable.Map.empty[String, List[Role]]
    val defSigCache = scala.collection.mutable.Map.empty[String, (List[Role], Term, LocalCtx)]
    for (declName <- kernelEnv.declOrder if !elabEnv.noExtractNames.contains(declName)) {
      kernelEnv.defs.get(declName).foreach { defEntry =>
        if (!defEntry.isProperty && !isPropType(kernelEnv, LocalCtx.empty, defEntry.ty) && !isTypeLevelDef(kernelEnv, defEntry.ty)) {
          val analyzed = analyzeDefSignature(kernelEnv, defEntry.ty, indParamKeepMask)
          defRoles(defEntry.name) = analyzed._1
          defSigCache(defEntry.name) = analyzed
        }
      }
    }
    val defRolesMap = defRoles.toMap

    // Pass 2: Extract data types and function bodies
    for (declName <- kernelEnv.declOrder if !elabEnv.noExtractNames.contains(declName) && !Universes.isCopy(declName)) {
      kernelEnv.inductives.get(declName) match {
        case Some(ind) =>
          if (ind.sort == Sort.Prop) {
            erasedProps += ind.name
          } else {
            val typeParamNames = ind.params.collect {
              case b if isTypeParam(b.ty) => b.name
            }
            val paramCtx = LocalCtx.empty.pushBinders(ind.params)
            val extractedCtors = ind.constructors.map { ctor =>
              val keepMask = ctorFieldKeepMask((ind.name, ctor.name))
              var fieldCtx = paramCtx
              val keptFields = List.newBuilder[(String, ExtractedType)]
              for ((field, keep) <- ctor.fields.zip(keepMask)) {
                if (keep) {
                  val eTy = eraseType(kernelEnv, fieldCtx, field.ty, indParamKeepMask)
                  keptFields += (field.name -> eTy)
                }
                fieldCtx = fieldCtx.push(field.name, field.ty)
              }
              ExtractedCtor(ctor.name, keptFields.result())
            }
            dataDecls += ExtractedDataDecl(
              name = ind.name,
              typeParams = typeParamNames,
              isRecord = elabEnv.recordFields.contains(ind.name),
              constructors = extractedCtors
            )
          }

        case None =>
          kernelEnv.defs.get(declName).foreach { defEntry =>
            allAxioms ++= defEntry.axiomsUsed
            if (defEntry.isProperty || isPropType(kernelEnv, LocalCtx.empty, defEntry.ty) || isTypeLevelDef(kernelEnv, defEntry.ty)) {
              verifiedProperties += defEntry.name
            } else {
              if (defEntry.isPartial) {
                partialFunctions += defEntry.name
              }
              val (roles, returnTypeCore, innerCtx) = defSigCache(defEntry.name)
              val typeParams = roles.collect { case Role.TParam(n) => n }
              val valueParams = roles.collect { case Role.VParam(n, t) => (n, t) }
              val retType = eraseType(kernelEnv, innerCtx, returnTypeCore, indParamKeepMask)

              // Peel Fix / MutualFix / Lam matching the signature binders
              val (bodyCore, ctxForBody, selfNames) = peelDefBody(defEntry.name, defEntry.body, roles.length, innerCtx)
              // A match may return a proof function. Its binder appears inside
              // each branch, so only push the lambdas actually peeled above.
              val peeled = ctxForBody.depth - selfNames.size
              val eraseEnv = buildEraseNameEnv(roles.take(peeled), selfNames)
              val extractedBody = eraseTerm(
                kernelEnv,
                ctxForBody,
                bodyCore,
                eraseEnv,
                indParamKeepMask,
                ctorFieldKeepMask,
                defRolesMap
              )

              defDecls += ExtractedDefDecl(
                name = defEntry.name,
                typeParams = typeParams,
                valueParams = valueParams,
                returnType = retType,
                // The type can have more arguments than the body has lambdas, as in
                // `def f(x: A): B => C = { g(x) }`.
                body = roles.drop(peeled).foldLeft(extractedBody) {
                  case (body, Role.VParam(n, _)) => applyTo(body, n)
                  case (body, Role.TParam(_) | Role.ErasedType) => applyToUnit(body)
                  case (body, _) => body
                }
              )
            }
          }
      }
    }

    val finalData = dataDecls.result()
    val finalDefs = defDecls.result().map(closeTypes)
    val manifest = ExtractionManifest(
      extractedTypes = finalData.map(_.name),
      extractedFunctions = finalDefs.map(_.name),
      erasedPropositions = erasedProps.result(),
      verifiedProperties = verifiedProperties.result(),
      axiomsUsed = allAxioms.result() ++ kernelEnv.allAxiomsUsed,
      partialFunctions = partialFunctions.result()
    )

    axiomInMain(finalDefs) match {
      case Some((name, reason)) => Left(s"'main' cannot run, because '$name' computes with an axiom: $reason")
      case None                 => Right(ExtractedModule(options.moduleName, finalData, finalDefs, manifest))
    }
  }

  private val AxiomReason = "no value is known for the axiom "

  /** An axiom says that a value exists, but does not compute it. */
  private def noValue(axiom: String): ExtractedExpr = ExtractedExpr.EUnreachable(s"$AxiomReason'$axiom'")

  /** The first function that `main` can reach and that needs the value of an axiom, with the reason. */
  private def axiomInMain(defs: List[ExtractedDefDecl]): Option[(String, String)] = {
    import ExtractedExpr.*
    val byName = defs.map(d => d.name -> d).toMap
    val seen = scala.collection.mutable.Set.empty[String]
    val queue = scala.collection.mutable.Queue("main")
    var found = Option.empty[(String, String)]
    while (queue.nonEmpty && found.isEmpty) {
      val name = queue.dequeue()
      def visit(e: ExtractedExpr): Unit = e match {
        case EUnreachable(reason) => if (reason.startsWith(AxiomReason)) found = found.orElse(Some((name, reason)))
        case EConst(next, _)      => queue += next
        case ECtor(_, _, _, args) => args.foreach(visit)
        case ELam(_, _, body)     => visit(body)
        case EApp(f, a)           => visit(f); visit(a)
        case ELet(_, value, body) => visit(value); visit(body)
        case EMatch(_, value, bs) => visit(value); bs.foreach(b => visit(b._3))
        case EZOp(_, args)        => args.foreach(visit)
        case EStrOp(_, args)      => args.foreach(visit)
        case EUnit | EZLit(_) | EStrLit(_) | EVar(_) => ()
      }
      if (seen.add(name)) byName.get(name).foreach(d => visit(d.body))
    }
    found
  }

  private def isTypeParam(binderTy: Term): Boolean = binderTy match {
    case Term.USort(Sort.Type(_)) => true
    case _                        => false
  }

  private def isPropType(kernelEnv: KernelEnv, localCtx: LocalCtx, termType: Term): Boolean =
    TypeChecker.inferSort(kernelEnv, localCtx, termType).contains(Sort.Prop)

  private def isTypeLevelDef(kernelEnv: KernelEnv, defType: Term): Boolean = {
    def codomainIsSort(t: Term): Boolean = t match {
      case Term.USort(_)    => true
      case Term.Pi(_, _, c) => codomainIsSort(c)
      case _                => false
    }
    codomainIsSort(NbE.normalize(kernelEnv, LocalCtx.empty, defType))
  }

  private def isComputationalValueType(kernelEnv: KernelEnv, localCtx: LocalCtx, fieldTy: Term): Boolean = {
    val norm = NbE.normalize(kernelEnv, localCtx, fieldTy)
    norm match {
      case Term.USort(_) => false
      case _ =>
        !isPropType(kernelEnv, localCtx, norm)
    }
  }

  /**
   * Whether a function value takes an argument of this type at run time. A type argument counts, as a unit: generic code
   * such as `map` passes its elements to the function, also when these are types. Only proofs are left out.
   */
  private def isPassed(kernelEnv: KernelEnv, localCtx: LocalCtx, ty: Term): Boolean =
    !isPropType(kernelEnv, localCtx, NbE.normalize(kernelEnv, localCtx, ty))

  private sealed trait Role
  private object Role {
    final case class TParam(name: String) extends Role
    final case class VParam(name: String, extractedTy: ExtractedType) extends Role
    case object Erased extends Role
    /** A type after the type parameters, or a function to types. Calls by name leave it out. */
    case object ErasedType extends Role
  }

  private def analyzeDefSignature(
    kernelEnv: KernelEnv,
    defType: Term,
    indParamKeepMask: Map[String, List[Boolean]]
  ): (List[Role], Term, LocalCtx) = {
    var cur = defType
    var ctx = LocalCtx.empty
    val roles = List.newBuilder[Role]
    var stillTypePrefix = true

    while (cur.isInstanceOf[Term.Pi]) {
      val Term.Pi(name, domain, codomain) = cur: @unchecked
      val cleanName = if (name == "_" || name.isEmpty) s"_p${ctx.depth}" else name
      val role =
        if (stillTypePrefix && isTypeParam(domain)) {
          Role.TParam(cleanName)
        } else {
          stillTypePrefix = false
          if (isComputationalValueType(kernelEnv, ctx, domain)) {
            Role.VParam(cleanName, eraseType(kernelEnv, ctx, domain, indParamKeepMask))
          } else if (isPassed(kernelEnv, ctx, domain)) Role.ErasedType
          else Role.Erased
        }
      roles += role
      ctx = ctx.push(cleanName, domain)
      cur = codomain
    }

    (roles.result(), cur, ctx)
  }

  private def peelDefBody(
    defName: String,
    body: Term,
    numBinders: Int,
    sigCtx: LocalCtx
  ): (Term, LocalCtx, List[String]) = {
    val (unwrapped, selfNames, baseCtx) = body match {
      case Term.Fix(fixName, _, fixTy, inner) =>
        (inner, List(defName), LocalCtx.empty.push(fixName, fixTy))
      case Term.MutualFix(defs, sel) =>
        val mutualCtx = defs.zipWithIndex.foldLeft(LocalCtx.empty) { case (ctxAcc, (d, j)) =>
          ctxAcc.push(d.name, Term.shift(d.ty, j))
        }
        (defs(sel).body, defs.map(_.name), mutualCtx)
      case other =>
        (other, Nil, LocalCtx.empty)
    }

    var cur = unwrapped
    var remaining = numBinders
    var ctx = baseCtx
    val sigEntriesOuterToInner = sigCtx.entries.reverse
    var entryIdx = 0

    while (remaining > 0) {
      cur match {
        case Term.Lam(name, dom, inner) =>
          val binderName = if (entryIdx < sigEntriesOuterToInner.length) sigEntriesOuterToInner(entryIdx).name else name
          ctx = ctx.push(binderName, dom)
          cur = inner
          remaining -= 1
          entryIdx += 1
        case _ =>
          remaining = 0
      }
    }
    (cur, ctx, selfNames)
  }

  // Only the binders introduced by a fixpoint refer to global definitions.
  // Local function parameters can have the same spelling and a different arity.
  private case class Binding(name: String, recursive: Boolean = false)

  /** Applies the function that `e` returns to the parameter `arg`. */
  private def applyTo(e: ExtractedExpr, arg: String)(using positions: Option[Positions]): ExtractedExpr = {
    import ExtractedExpr.*
    val result = e match {
      case EUnreachable(_) => e
      case ELam(n, _, body) => if (n == arg) body else ELet(n, EVar(arg), body)
      case ELet(n, v, body) if n != arg => ELet(n, v, applyTo(body, arg))
      case EMatch(ind, s, branches) if !branches.exists(_._2.contains(arg)) =>
        EMatch(ind, s, branches.map((c, ns, body) => (c, ns, applyTo(body, arg))))
      case _ => EApp(e, EVar(arg))
    }
    positions.foreach(_.copy(e, result))
    result
  }

  /** A type that a function value takes as an argument is erased, so the types that mention it are unknown. */
  private def closeTypes(d: ExtractedDefDecl)(using positions: Option[Positions]): ExtractedDefDecl = {
    import ExtractedExpr.*
    val known = d.typeParams.toSet
    def ty(t: ExtractedType): ExtractedType = t match {
      case ExtractedType.TVar(n) if !known(n)  => ExtractedType.TAny
      case ExtractedType.TInd(n, args)         => ExtractedType.TInd(n, args.map(ty))
      case ExtractedType.TFun(domain, result)  => ExtractedType.TFun(ty(domain), ty(result))
      case _                                   => t
    }
    def go(e: ExtractedExpr): ExtractedExpr = {
      val result = e match {
        case EConst(n, types)          => EConst(n, types.map(ty))
        case ECtor(ind, c, types, args) => ECtor(ind, c, types.map(ty), args.map(go))
        case ELam(n, t, body)          => ELam(n, ty(t), go(body))
        case EApp(f, a)                => EApp(go(f), go(a))
        case ELet(n, value, body)      => ELet(n, go(value), go(body))
        case EMatch(ind, value, bs)    => EMatch(ind, go(value), bs.map((c, ns, body) => (c, ns, go(body))))
        case EZOp(op, args)            => EZOp(op, args.map(go))
        case EStrOp(op, args)          => EStrOp(op, args.map(go))
        case EUnit | EZLit(_) | EStrLit(_) | EUnreachable(_) | EVar(_) => e
      }
      positions.foreach(_.copy(e, result))
      result
    }
    def open(e: ExtractedExpr): Boolean = e match {
      case EConst(_, types)       => types.exists(t => ty(t) != t)
      case ECtor(_, _, types, args) => types.exists(t => ty(t) != t) || args.exists(open)
      case ELam(_, t, body)       => ty(t) != t || open(body)
      case EApp(f, a)             => open(f) || open(a)
      case ELet(_, value, body)   => open(value) || open(body)
      case EMatch(_, value, bs)   => open(value) || bs.exists(b => open(b._3))
      case EZOp(_, args)          => args.exists(open)
      case EStrOp(_, args)        => args.exists(open)
      case EUnit | EZLit(_) | EStrLit(_) | EUnreachable(_) | EVar(_) => false
    }
    if (open(d.body)) d.copy(body = go(d.body)) else d
  }

  private def applyToUnit(e: ExtractedExpr)(using positions: Option[Positions]): ExtractedExpr = {
    import ExtractedExpr.*
    val result = e match {
      case EUnreachable(_)           => e
      case ELam(n, _, body) if !exprMentionsVar(body, n) => body
      case ELet(n, v, body)          => ELet(n, v, applyToUnit(body))
      case EMatch(ind, s, branches)  => EMatch(ind, s, branches.map((c, ns, body) => (c, ns, applyToUnit(body))))
      case _                         => EApp(e, EUnit)
    }
    positions.foreach(_.copy(e, result))
    result
  }

  /** `function` still lacks the arguments `missing`. As a value it takes a unit for each type among them. */
  private def asValue(function: List[ExtractedType] => ExtractedExpr, missing: List[Role], depth: Int): ExtractedExpr = {
    val last = missing.lastIndexWhere { case Role.TParam(_) | Role.ErasedType => true; case _ => false }
    val taken = missing.take(last + 1).zipWithIndex
    val types = taken.collect { case (Role.TParam(_), _) => ExtractedType.TAny }
    val applied = taken.foldLeft(function(types)) {
      case (f, (Role.VParam(_, _), i)) => ExtractedExpr.EApp(f, ExtractedExpr.EVar(s"_a${depth}_$i"))
      case (f, _) => f
    }
    taken.foldRight(applied) {
      case ((Role.VParam(_, ty), i), body) => ExtractedExpr.ELam(s"_a${depth}_$i", if (mentionsVariable(ty)) ExtractedType.TAny else ty, body)
      case ((Role.Erased, _), body)        => body
      case ((_, i), body)                  => ExtractedExpr.ELam(s"_a${depth}_$i", ExtractedType.TUnit, body)
    }
  }

  private def mentionsVariable(ty: ExtractedType): Boolean = ty match {
    case ExtractedType.TVar(_)       => true
    case ExtractedType.TInd(_, args) => args.exists(mentionsVariable)
    case ExtractedType.TFun(a, b)    => mentionsVariable(a) || mentionsVariable(b)
    case _                           => false
  }

  private def buildEraseNameEnv(roles: List[Role], selfNames: List[String]): List[Option[Binding]] = {
    // Push selfNames left-to-right so the last mutual def is innermost (matching LocalCtx)
    val base: List[Option[Binding]] = selfNames.foldLeft(List.empty[Option[Binding]])((acc, n) => Some(Binding(n, recursive = true)) :: acc)
    roles.foldLeft(base) { (env, role) =>
      role match {
        case Role.VParam(n, _) => Some(Binding(n)) :: env
        case _                 => None :: env
      }
    }
  }

  private def eraseType(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    typeTerm: Term,
    indParamKeepMask: Map[String, List[Boolean]]
  ): ExtractedType = {
    val norm = NbE.normalize(kernelEnv, localCtx, typeTerm)
    if (isPropType(kernelEnv, localCtx, norm)) return ExtractedType.TUnit

    norm match {
      case Term.USort(_) => ExtractedType.TUnit
      case Term.ZType    => ExtractedType.TZ
      case Term.StrType  => ExtractedType.TString
      case Term.Var(idx) =>
        if (idx >= 0 && idx < localCtx.entries.length) ExtractedType.TVar(localCtx.entries(idx).name)
        else ExtractedType.TAny
      case Term.Pi(name, domain, codomain) =>
        val nextCtx = localCtx.push(name, domain)
        if (!isPassed(kernelEnv, localCtx, domain)) {
          // A proof parameter is erased from the runtime function type!
          eraseType(kernelEnv, nextCtx, codomain, indParamKeepMask)
        } else {
          ExtractedType.TFun(
            eraseType(kernelEnv, localCtx, domain, indParamKeepMask),
            eraseType(kernelEnv, nextCtx, codomain, indParamKeepMask)
          )
        }
      case other =>
        val (head, args) = Term.splitApps(other)
        head match {
          case Term.Ind(indName) =>
            kernelEnv.inductives.get(indName) match {
              case Some(ind) if ind.sort == Sort.Prop => ExtractedType.TUnit
              case Some(ind) =>
                val mask = indParamKeepMask.getOrElse(indName, Nil)
                val paramArgs = args.take(ind.numParams)
                val keptTypeArgs = paramArgs.zip(mask).collect {
                  case (arg, true) => eraseType(kernelEnv, localCtx, arg, indParamKeepMask)
                }
                ExtractedType.TInd(Universes.base(indName), keptTypeArgs)
              case None => ExtractedType.TAny
            }
          case _ => ExtractedType.TAny
        }
    }
  }

  private def eraseTerm(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    term: Term,
    nameEnv: List[Option[Binding]],
    indParamKeepMask: Map[String, List[Boolean]],
    ctorFieldKeepMask: Map[(String, String), List[Boolean]],
    defRoles: Map[String, List[Role]]
  )(using positions: Option[Positions]): ExtractedExpr = {
    val result = eraseNode(kernelEnv, localCtx, term, nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
    if (result ne ExtractedExpr.EUnit) positions.foreach(_.copy(term, result))
    result
  }

  /** A function to types or propositions, used as a value: it takes the arguments that remain and returns a unit. */
  private def typeFunction(kernelEnv: KernelEnv, localCtx: LocalCtx, term: Term, masks: Map[String, List[Boolean]]): ExtractedExpr = {
    def lambdas(ctx: LocalCtx, ty: Term): ExtractedExpr = ty match {
      case Term.Pi(_, domain, rest) =>
        val name = s"_x${ctx.depth}"
        val body = lambdas(ctx.push(name, domain), rest)
        if (isPassed(kernelEnv, ctx, domain)) ExtractedExpr.ELam(name, eraseType(kernelEnv, ctx, domain, masks), body) else body
      case _ => ExtractedExpr.EUnit
    }
    TypeChecker.infer(kernelEnv, localCtx, term).fold(_ => ExtractedExpr.EUnit,
      ty => lambdas(localCtx, NbE.normalize(kernelEnv, localCtx, ty)))
  }

  private def eraseNode(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    term: Term,
    nameEnv: List[Option[Binding]],
    indParamKeepMask: Map[String, List[Boolean]],
    ctorFieldKeepMask: Map[(String, String), List[Boolean]],
    defRoles: Map[String, List[Role]]
  )(using positions: Option[Positions]): ExtractedExpr = {
    term match {
      case Term.USort(_) => ExtractedExpr.EUnit
      case Term.ZType    => ExtractedExpr.EUnit
      case Term.ZLit(v)  => ExtractedExpr.EZLit(v)
      case Term.ZFarkas(_, _, _) => ExtractedExpr.EUnit
      case Term.ZOp(op, args) =>
        ExtractedExpr.EZOp(op, args.map(eraseTerm(kernelEnv, localCtx, _, nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)))
      case Term.StrType   => ExtractedExpr.EUnit
      case Term.StrLit(s) => ExtractedExpr.EStrLit(s)
      case Term.StrOp(op, args) =>
        ExtractedExpr.EStrOp(op, args.map(eraseTerm(kernelEnv, localCtx, _, nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)))

      case Term.Var(idx) =>
        if (idx >= 0 && idx < nameEnv.length) {
          nameEnv(idx) match {
            case Some(binding) => ExtractedExpr.EVar(binding.name)
            case None       => ExtractedExpr.EUnit
          }
        } else ExtractedExpr.EUnit

      case Term.Const(axiom) if kernelEnv.axioms.contains(axiom) => noValue(axiom)

      case Term.Const(name) if kernelEnv.defs.get(name).exists(d => isTypeLevelDef(kernelEnv, d.ty)) =>
        typeFunction(kernelEnv, localCtx, term, indParamKeepMask)

      case Term.Const(constName) =>
        asValue(ExtractedExpr.EConst(Universes.base(constName), _), defRoles.getOrElse(constName, Nil), localCtx.depth)

      case Term.Ind(_) =>
        ExtractedExpr.EUnit

      case Term.Ctor(indName, ctorName) =>
        if (kernelEnv.inductives.get(indName).exists(_.sort == Sort.Prop)) ExtractedExpr.EUnit
        else ExtractedExpr.ECtor(Universes.base(indName), ctorName, Nil, Nil)

      case Term.Lam(name, domain, body) =>
        val cleanName = if (name == "_" || name.isEmpty) s"_x${localCtx.depth}" else name
        val nextCtx = localCtx.push(cleanName, domain)
        if (!isPassed(kernelEnv, localCtx, domain)) {
          eraseTerm(kernelEnv, nextCtx, body, None :: nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
        } else {
          val eDom = eraseType(kernelEnv, localCtx, domain, indParamKeepMask)
          val eBody = eraseTerm(kernelEnv, nextCtx, body, Some(Binding(cleanName)) :: nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
          ExtractedExpr.ELam(cleanName, eDom, eBody)
        }

      case Term.Let(name, ty, value, body) =>
        val cleanName = if (name == "_" || name.isEmpty) s"_v${localCtx.depth}" else name
        val nextCtx = localCtx.push(cleanName, ty, Some(value))
        if (!isComputationalValueType(kernelEnv, localCtx, ty)) {
          eraseTerm(kernelEnv, nextCtx, body, None :: nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
        } else {
          val eVal = eraseTerm(kernelEnv, localCtx, value, nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
          val eBody = eraseTerm(kernelEnv, nextCtx, body, Some(Binding(cleanName)) :: nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
          ExtractedExpr.ELet(cleanName, eVal, eBody)
        }

      // A literal is a long chain of `Succ`, too deep for one call after the other.
      case Term.App(Term.Ctor("BigUInt", "Succ"), Term.App(Term.Ctor("BigUInt", "Succ"), _)) =>
        var count = 0
        var rest = term
        while (rest match { case Term.App(Term.Ctor("BigUInt", "Succ"), n) => rest = n; true; case _ => false }) count += 1
        val inner = eraseTerm(kernelEnv, localCtx, rest, nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
        (0 until count).foldLeft(inner)((n, _) => ExtractedExpr.ECtor("BigUInt", "Succ", Nil, List(n)))

      case app @ Term.App(_, _) =>
        val (head, args) = Term.splitApps(app)
        head match {
          case Term.Ctor(indName, ctorName) =>
            kernelEnv.inductives.get(indName) match {
              case Some(ind) if ind.sort == Sort.Prop => ExtractedExpr.EUnit
              case Some(ind) =>
                val paramMask = indParamKeepMask.getOrElse(indName, Nil)
                val (paramArgs, fieldArgs) = args.splitAt(ind.numParams)
                val keptTypeArgs = paramArgs.zip(paramMask).collect {
                  case (a, true) => eraseType(kernelEnv, localCtx, a, indParamKeepMask)
                }
                val fieldMask = ctorFieldKeepMask.getOrElse((indName, ctorName), fieldArgs.map(_ => true))
                val keptFieldArgs = fieldArgs.zip(fieldMask).collect {
                  case (a, true) =>
                    eraseTerm(kernelEnv, localCtx, a, nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
                }
                ExtractedExpr.ECtor(Universes.base(indName), ctorName, keptTypeArgs, keptFieldArgs)
              case None => ExtractedExpr.EUnit
            }

          case Term.Const(axiom) if kernelEnv.axioms.contains(axiom) => noValue(axiom)

          case Term.Const(name) if kernelEnv.defs.get(name).exists(d => isTypeLevelDef(kernelEnv, d.ty)) =>
            typeFunction(kernelEnv, localCtx, term, indParamKeepMask)

          case Term.Const(constName) if defRoles.contains(constName) =>
            applyWithRoles(kernelEnv, localCtx, ExtractedExpr.EConst(Universes.base(constName), Nil), Some(constName), args, defRoles(constName), nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)

          case Term.Var(idx) if idx >= 0 && idx < nameEnv.length && nameEnv(idx).exists(b => b.recursive && defRoles.contains(b.name)) =>
            val selfName = nameEnv(idx).get.name
            applyWithRoles(kernelEnv, localCtx, ExtractedExpr.EVar(selfName), Some(selfName), args, defRoles(selfName), nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)

          case Term.Fix(fixName, _, _, _) if defRoles.contains(fixName) =>
            applyWithRoles(kernelEnv, localCtx, ExtractedExpr.EConst(fixName, Nil), Some(fixName), args, defRoles(fixName), nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)

          case Term.MutualFix(defs, sel) if sel >= 0 && sel < defs.length && defRoles.contains(defs(sel).name) =>
            val fnName = defs(sel).name
            applyWithRoles(kernelEnv, localCtx, ExtractedExpr.EConst(fnName, Nil), Some(fnName), args, defRoles(fnName), nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)

          case Term.Ind(_) | Term.Const(_) if !head.isInstanceOf[Term.Const] || TypeChecker.inferSort(kernelEnv, localCtx, app).isRight =>
            ExtractedExpr.EUnit

          case _ =>
            val eHead = eraseTerm(kernelEnv, localCtx, head, nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
            args.foldLeft(eHead) { (acc, arg) =>
              if (!TypeChecker.infer(kernelEnv, localCtx, arg).toOption.forall(isPassed(kernelEnv, localCtx, _))) acc
              else ExtractedExpr.EApp(acc, eraseTerm(kernelEnv, localCtx, arg, nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles))
            }
        }

      case matchTerm @ Term.Match(indName, params, _, scrutinee, branches) =>
        kernelEnv.inductives.get(indName) match {
          case Some(ind) if ind.sort == Sort.Prop =>
            // Sound subsingleton Prop elimination erasure!
            branches match {
              case Nil =>
                ExtractedExpr.EUnreachable(s"eliminated empty Prop '$indName'")
              case List(singleBranch) =>
                // Eq.Refl / True.Intro / And.Intro / Acc.Intro -> erase scrutinee and evaluate branch directly!
                // Any non-Prop field forced by a result index (e.g. `current` in Acc.Intro) is bound via ELet
                // to the corresponding actual index of the scrutinee's type!
                val ctor = ind.constructors.head
                val instFields = ind.instantiateFields(ctor, params)
                val branchCtx = instFields.zip(singleBranch.fieldNames).foldLeft(localCtx) { case (c, (b, n)) =>
                  c.push(n, b.ty)
                }

                // Extract actual index terms from scrutinee's type if needed for index-forced fields
                val scrutActualIndices: List[Term] =
                  if (ind.numIndices > 0) {
                    TypeChecker.infer(kernelEnv, localCtx, scrutinee).toOption match {
                      case Some(scrutTy) =>
                        val fuel = new NbE.Fuel()
                        val evalEnv = NbE.buildEvalEnv(kernelEnv, localCtx, fuel)
                        NbE.evaluate(kernelEnv, evalEnv, scrutTy, fuel) match {
                          case Value.VInd(_, allArgs) =>
                            allArgs.drop(ind.numParams).map(NbE.quote(kernelEnv, localCtx.depth, _, fuel))
                          case _ => Nil
                        }
                      case None => Nil
                    }
                  } else Nil

                val numFields = ctor.arity
                val indexLetBindings = List.newBuilder[(String, ExtractedExpr)]
                val branchNameEnv = singleBranch.fieldNames.zipWithIndex.foldLeft(nameEnv) {
                  case (envAcc, (fieldName, fieldIdx)) =>
                    val isPropField = fieldIdx < ctor.fieldIsProp.length && ctor.fieldIsProp(fieldIdx)
                    if (isPropField) {
                      None :: envAcc
                    } else {
                      val fieldVar = Term.Var(numFields - 1 - fieldIdx)
                      val idxPos = ctor.resultIndices.indexOf(fieldVar)
                      if (idxPos >= 0 && idxPos < scrutActualIndices.length) {
                        val safeName = if (fieldName == "_" || fieldName.isEmpty) s"_idx$fieldIdx" else fieldName
                        val eIdxVal = eraseTerm(
                          kernelEnv,
                          localCtx,
                          scrutActualIndices(idxPos),
                          nameEnv,
                          indParamKeepMask,
                          ctorFieldKeepMask,
                          defRoles
                        )
                        indexLetBindings += (safeName -> eIdxVal)
                        Some(Binding(safeName)) :: envAcc
                      } else {
                        None :: envAcc
                      }
                    }
                }
                val innerErased = eraseTerm(kernelEnv, branchCtx, singleBranch.body, branchNameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
                indexLetBindings.result().foldRight(innerErased) { case ((bindName, bindVal), acc) =>
                  if (exprMentionsVar(acc, bindName)) ExtractedExpr.ELet(bindName, bindVal, acc)
                  else acc
                }
              case _ =>
                ExtractedExpr.EUnreachable(s"unexpected multi-branch Prop match on '$indName'")
            }

          case Some(ind) =>
            val eScrut = eraseTerm(kernelEnv, localCtx, scrutinee, nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
            val overallErasedTypeOpt =
              if (ind.numIndices > 0)
                TypeChecker.infer(kernelEnv, localCtx, matchTerm).toOption.map(eraseType(kernelEnv, localCtx, _, indParamKeepMask))
              else None

            val eBranches = branches.zip(ind.constructors).map { case (br, ctor) =>
              val instFields = ind.instantiateFields(ctor, params)
              val keepMask = ctorFieldKeepMask.getOrElse((indName, ctor.name), List.fill(ctor.arity)(true))
              val branchCtx = instFields.zip(br.fieldNames).foldLeft(localCtx) { case (c, (b, n)) =>
                c.push(n, b.ty)
              }
              val keptFieldNames = List.newBuilder[String]
              val branchNameEnv = br.fieldNames.zip(keepMask).foldLeft(nameEnv) { case (envAcc, (fName, keep)) =>
                if (keep) {
                  val safeName = if (fName == "_" || fName.isEmpty) "_" else fName
                  keptFieldNames += safeName
                  Some(Binding(safeName)) :: envAcc
                } else {
                  None :: envAcc
                }
              }
              // For indexed families (e.g. Vec[A](Succ(n))), detect provably unreachable dummy branches
              // whose erased type differs from the overall match type (e.g. Unit vs Element) and emit EUnreachable!
              val isUnreachableIndexedBranch = overallErasedTypeOpt.exists { expectedErasedTy =>
                TypeChecker.infer(kernelEnv, branchCtx, br.body).toOption.exists { branchTy =>
                  val erasedBranchTy = eraseType(kernelEnv, branchCtx, branchTy, indParamKeepMask)
                  erasedBranchTy != expectedErasedTy
                }
              }
              val eBody =
                if (isUnreachableIndexedBranch) {
                  ExtractedExpr.EUnreachable(s"impossible indexed branch $indName.${ctor.name}")
                } else {
                  eraseTerm(kernelEnv, branchCtx, br.body, branchNameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
                }
              (ctor.name, keptFieldNames.result(), eBody)
            }
            ExtractedExpr.EMatch(Universes.base(indName), eScrut, eBranches)

          case None => ExtractedExpr.EUnit
        }

      case Term.Fix(fixName, _, _, body) =>
        if (defRoles.contains(fixName)) ExtractedExpr.EConst(fixName, Nil)
        else eraseTerm(kernelEnv, localCtx, body, None :: nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)

      case Term.MutualFix(defs, sel) =>
        if (sel >= 0 && sel < defs.length && defRoles.contains(defs(sel).name)) ExtractedExpr.EConst(defs(sel).name, Nil)
        else {
          val padded = defs.foldLeft(nameEnv)((acc, d) => Some(Binding(d.name, recursive = true)) :: acc)
          eraseTerm(kernelEnv, localCtx, defs(sel).body, padded, indParamKeepMask, ctorFieldKeepMask, defRoles)
        }

      case Term.Pi(_, _, _) => ExtractedExpr.EUnit
    }
  }

  private def exprMentionsVar(expr: ExtractedExpr, target: String): Boolean = expr match {
    case ExtractedExpr.EUnit | ExtractedExpr.EZLit(_) | ExtractedExpr.EStrLit(_) | ExtractedExpr.EUnreachable(_) | ExtractedExpr.EConst(_, _) => false
    case ExtractedExpr.EZOp(_, args) => args.exists(exprMentionsVar(_, target))
    case ExtractedExpr.EStrOp(_, args) => args.exists(exprMentionsVar(_, target))
    case ExtractedExpr.EVar(name) => name == target
    case ExtractedExpr.ECtor(_, _, _, args) => args.exists(exprMentionsVar(_, target))
    case ExtractedExpr.ELam(p, _, body) => p != target && exprMentionsVar(body, target)
    case ExtractedExpr.EApp(c, a) => exprMentionsVar(c, target) || exprMentionsVar(a, target)
    case ExtractedExpr.ELet(n, v, b) => exprMentionsVar(v, target) || (n != target && exprMentionsVar(b, target))
    case ExtractedExpr.EMatch(_, scrut, branches) =>
      exprMentionsVar(scrut, target) || branches.exists { case (_, fields, body) =>
        !fields.contains(target) && exprMentionsVar(body, target)
      }
  }

  private def applyWithRoles(
    kernelEnv: KernelEnv,
    localCtx: LocalCtx,
    baseExpr: ExtractedExpr,
    constNameOpt: Option[String],
    args: List[Term],
    roles: List[Role],
    nameEnv: List[Option[Binding]],
    indParamKeepMask: Map[String, List[Boolean]],
    ctorFieldKeepMask: Map[(String, String), List[Boolean]],
    defRoles: Map[String, List[Role]]
  )(using positions: Option[Positions]): ExtractedExpr = {
    val typeArgs = List.newBuilder[ExtractedType]
    val valueArgs = List.newBuilder[ExtractedExpr]

    for ((arg, idx) <- args.zipWithIndex) {
      if (idx < roles.length) {
        roles(idx) match {
          case Role.TParam(_) =>
            typeArgs += eraseType(kernelEnv, localCtx, arg, indParamKeepMask)
          case Role.VParam(_, _) =>
            valueArgs += eraseTerm(kernelEnv, localCtx, arg, nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
          case Role.Erased | Role.ErasedType => ()
        }
      } else {
        // Extra curried argument beyond declared signature
        valueArgs += eraseTerm(kernelEnv, localCtx, arg, nameEnv, indParamKeepMask, ctorFieldKeepMask, defRoles)
      }
    }

    val known = typeArgs.result()
    def applied(rest: List[ExtractedType]): ExtractedExpr = {
      val head = constNameOpt match {
        case Some(name) => ExtractedExpr.EConst(Universes.base(name), known ++ rest)
        case None       => baseExpr
      }
      valueArgs.result().foldLeft(head)(ExtractedExpr.EApp(_, _))
    }
    asValue(applied, roles.drop(args.length), localCtx.depth)
  }
}
