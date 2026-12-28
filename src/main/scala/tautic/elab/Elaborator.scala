package tautic.elab

import tautic.platform.{Files, Path}
import scala.annotation.tailrec
import scala.util.boundary
import scala.util.boundary.break
import tautic.kernel.*
import tautic.syntax.*
import tautic.tactic.{ProofState, Tactics}
import tautic.util.{Diagnostic, Json, Span}
import tautic.verify.{ModelChecker, ModelCheckMode, ModelCheckStatus}

final case class HoleInfo(
  name: Option[String],
  span: Span,
  localCtx: LocalCtx,
  expectedType: Term
) {
  def toJson(kernelEnv: KernelEnv): Json = {
    val hyps = List.newBuilder[Json]
    var prefixNames: List[String] = Nil
    for (entry <- localCtx.entries.reverse) {
      hyps += Json.obj(
        "name" -> Json.Str(entry.name),
        "type" -> Json.Str(Pretty.show(entry.ty, prefixNames))
      )
      prefixNames = entry.name :: prefixNames
    }
    Json.obj(
      "name" -> name.map(Json.Str(_)).getOrElse(Json.Null),
      "span" -> span.toJson,
      "hypotheses" -> Json.Arr(hyps.result()),
      "expectedType" -> Json.Str(Pretty.show(NbE.normalize(kernelEnv, localCtx, expectedType), localCtx.names))
    )
  }
}

final case class DirectiveResult(
  directive: String,
  output: String,
  span: Span,
  report: Option[Json] = None
) {
  def toJson: Json = Json.Obj(List(
    "directive" -> Json.Str(directive),
    "output" -> Json.Str(output),
    "span" -> span.toJson
  ) ++ report.map("report" -> _))
}

final case class WfContext(
  fnName: String,
  wfHelperName: String,
  numBinders: Int,
  measureCore: Term, // in depth = numBinders (binders 0..numBinders-1)
  wfSelfLevel: Int,
  wfCurMeasureLevel: Int,
  wfInvLevel: Int,
  wfEqMLevel: Int,
  decreasingBy: Option[List[TacticStmt]]
)

/**
 * Rich surface-level elaboration environment backed by the immutable Trusted KernelEnv.
 */
final case class ElabEnv(
  kernelEnv: KernelEnv = KernelEnv.empty,
  implicitParamCounts: Map[String, Int] = Map.empty,
  shortConstructors: Map[String, List[(String, String)]] = Map.empty,
  recordFields: Map[String, List[String]] = Map.empty,
  simpRules: List[String] = Nil,
  hintRules: List[String] = Nil,
  traits: Set[String] = Set.empty,
  givens: List[String] = Nil,
  private[tautic] val methods: Methods.Table = Map.empty,
  wfHints: List[String] = Nil,
  noExtractNames: Set[String] = Set.empty,
  loadedModules: Set[String] = Set.empty,
  importedFrom: Map[String, Path] = Map.empty,
  searchPaths: List[Path] = Nil,
  holes: List[HoleInfo] = Nil,
  directives: List[DirectiveResult] = Nil,
  holeCollectionMode: Boolean = false,
  localRecursiveNames: Set[String] = Set.empty,
  wfContext: Option[WfContext] = None,
  contractPreconditions: Map[String, Int] = Map.empty,
  contractPostconditions: Map[String, List[String]] = Map.empty,
  skipModelCheckDirectives: Boolean = false,
  proofTrace: Option[tautic.tactic.ProofTrace] = None,
  sourceOverrides: Map[Path, String] = Map.empty,
  onSource: Option[(ModuleSurface, List[TopDecl]) => Unit] = None,
  log: Option[DiagnosticLog] = None,
  warnings: List[Diagnostic] = Nil,
  positions: Option[tautic.util.Positions] = None,
  qualifiedOnly: Map[(Int, String), List[String]] = Map.empty,
  names: LocalNames = LocalNames.none,
  targets: Map[String, ImportTarget] = Map.empty,
  packages: Option[Packages] = None,
  universes: Option[Universes] = None,
  proofs: Option[ProofMemory.At] = None,
  /** Receives the environment after the first imports of the main file, and all of its declarations. */
  private[tautic] val onImports: Option[(ElabEnv, List[TopDecl]) => Unit] = None
) {
  /** The kernel environment as the source declares it, without the copies for larger universes. Only for display. */
  lazy val declared: KernelEnv =
    if (!kernelEnv.declOrder.exists(Universes.isCopy)) kernelEnv
    else kernelEnv.copy(inductives = kernelEnv.inductives.filterNot((n, _) => Universes.isCopy(n)),
      defs = kernelEnv.defs.filterNot((n, _) => Universes.isCopy(n)), declOrder = kernelEnv.declOrder.filterNot(Universes.isCopy))

  /** Whether `module` is that of the standard library. A program can have its own versions of the
    * library's files. So this file must come from the directory of Prelude.taut, and so must every
    * imported file that this directory has too. */
  private[tautic] def fromLibrary(module: String): Boolean =
    importedFrom.get(module).map(_.getParent).exists { library =>
      importedFrom.get("Prelude").exists(_.getParent == library) &&
        importedFrom.values.forall(file => file.getParent == library || !Files.exists(library.resolve(file.getFileName.toString)))
    }

  /** `name`, or its copy for larger universes if this use needs one. */
  private[elab] def leveled(name: String, span: Span): String =
    universes.flatMap(_.levels.get(Universes.place(name, span))).fold(name)(Universes.at(name, _))

  /** What only holds for the file that is being checked. */
  private[tautic] def forFile(other: ElabEnv): ElabEnv =
    copy(searchPaths = other.searchPaths, qualifiedOnly = other.qualifiedOnly,
      names = other.names, targets = other.targets, packages = other.packages,
      proofs = proofs.map(_.copy(imported = other.proofs.exists(_.imported))))

  private[tautic] def in(surface: ModuleSurface, paths: List[Path]): ElabEnv =
    copy(searchPaths = paths, qualifiedOnly = surface.qualifiedOnly,
      names = surface.names, targets = surface.targets, packages = Some(surface.packages))

  def withSearchPaths(paths: List[Path]): ElabEnv = copy(searchPaths = paths)

  def registerShortCtor(indName: String, ctorName: String): ElabEnv = {
    val existing = shortConstructors.getOrElse(ctorName, Nil)
    if (existing.contains((indName, ctorName))) this
    else copy(shortConstructors = shortConstructors + (ctorName -> ((indName, ctorName) :: existing)))
  }

  def ensureSorryAxiom: (ElabEnv, String) = {
    val sorryName = "$sorry"
    if (kernelEnv.axioms.contains(sorryName)) {
      (this, sorryName)
    } else {
      // axiom $sorry: (A: Type0) => A  (and a Prop version $sorryProp: (P: Prop) => P)
      val sorryPropName = "$sorryProp"
      val env1 = TypeChecker
        .checkAxiom(kernelEnv, sorryName, Term.Pi("A", Term.USort(Sort.Type(0)), Term.Var(0)))
        .fold(_ => kernelEnv, identity)
      val env2 = TypeChecker
        .checkAxiom(env1, sorryPropName, Term.Pi("P", Term.USort(Sort.Prop), Term.Var(0)))
        .fold(_ => env1, identity)
      (copy(kernelEnv = env2), sorryName)
    }
  }
}

final case class ElabError(diagnostic: Diagnostic)

/**
 * Bidirectional surface-to-core elaborator for Tautic.
 *
 * Translates programmer-friendly Scala 3 brace syntax into explicit Core Kernel Terms,
 * performs implicit type argument inference via unification, compiles patterns and case classes,
 * runs tactic scripts, and ALWAYS validates every final declaration through the Trusted Kernel.
 */
object Elaborator {
  /** A literal of type BigUInt becomes a term with this many constructors. */
  /** Up to here a literal of `BigUInt` is a chain of `Succ`, which proofs can take apart. */
  private val LargestUnaryLiteral = 1_000_000

  /** An operation of the kernel with a name. No module declares it. */
  private final case class Primitive(params: List[Term], result: Term, build: List[Term] => Term) {
    def scope(env: ElabEnv, span: Span): Either[Diagnostic, Unit] =
      if (result == Term.Ind("Bool")) requireSymbol(env, "Bool", span) else Right(())

    /** The operation as a function value. */
    def function: (Term, Term) = {
      val binders = params.zipWithIndex.map((ty, i) => Binder(s"x${i + 1}", ty))
      (Term.lams(binders, build(params.indices.reverse.map(Term.Var(_)).toList)), Term.pis(binders, result))
    }
  }

  private val primitives: Map[String, Primitive] = {
    val strings = List(
      "strLen" -> StrPrimOp.Len, "strConcat" -> StrPrimOp.Concat, "strContains" -> StrPrimOp.Contains,
      "strSlice" -> StrPrimOp.Slice, "bigIntToString" -> StrPrimOp.FromZ, "strIsBigInt" -> StrPrimOp.IsZ,
      "strToBigInt" -> StrPrimOp.ToZ, "strIndexOf" -> StrPrimOp.IndexOf, "strReplace" -> StrPrimOp.Replace,
      "strTrim" -> StrPrimOp.Trim, "strCodeAt" -> StrPrimOp.CodeAt, "strFromCode" -> StrPrimOp.FromCode,
      "strStartsWith" -> StrPrimOp.StartsWith
    ).map((name, op) => name -> Primitive(op.paramTypes, op.returnType, Term.StrOp(op, _)))
    strings.toMap + ("bigIntMod" -> Primitive(List(Term.ZType, Term.ZType), Term.ZType, Term.ZOp(ZPrimOp.Mod, _)))
  }

  // Offer migration hints only after ordinary name resolution has failed.
  private val renamedIntegers = Map(
    "Z" -> "BigInt", "strToZ" -> "strToBigInt", "strIsZ" -> "strIsBigInt",
    "zToString" -> "bigIntToString", "zMod" -> "bigIntMod", "parseZ" -> "parseBigInt",
    "absZ" -> "absBigInt", "minZ" -> "minBigInt", "maxZ" -> "maxBigInt",
    "clampZ" -> "clampBigInt", "signZ" -> "signBigInt", "powZ" -> "powBigInt",
    "isEvenZ" -> "isEvenBigInt"
  )


  def checkSource(
    file: String,
    source: String,
    initialEnv: ElabEnv = ElabEnv()
  ): Either[Diagnostic, ElabEnv] = checkSource(file, source, initialEnv, (_, _) => (), false)

  private def checkSource(
    file: String, source: String, initialEnv: ElabEnv, onLookup: (Path, Span) => Unit, imported: Boolean
  ): Either[Diagnostic, ElabEnv] = {
    val paths = SurfaceModules.searchPaths(file, initialEnv.searchPaths)
    SurfaceModules.resolve(file, source, paths, overrides = initialEnv.sourceOverrides,
      onLookup = onLookup, project = initialEnv.packages, earlier = initialEnv.names.owned, imported = imported).flatMap { surface =>
      val parsed = surface.parseAll().left.map(_.map(LocalNames.readable)).left.map { errors =>
        initialEnv.log.foreach(log => errors.foreach(log.add))
        errors.head
      }
      for (log <- initialEnv.log) surface.warnings.foreach(log.warn)
      parsed.flatMap { decls =>
        initialEnv.onSource.foreach(_(surface, decls))
        // The caller keeps the operators and paths of the file, for later expressions.
        elaborateDecls(initialEnv.in(surface, paths), decls)
          .map(_.copy(qualifiedOnly = initialEnv.qualifiedOnly, packages = initialEnv.packages)).left.map(LocalNames.readable)
      }
    }
  }

  def checkFile(path: Path, initialEnv: ElabEnv = ElabEnv()): Either[Diagnostic, ElabEnv] =
    checkFile(path, initialEnv, (_, _) => ())

  private[tautic] def checkFile(path: Path, initialEnv: ElabEnv,
                                onLookup: (Path, Span) => Unit): Either[Diagnostic, ElabEnv] =
    checkFile(path, initialEnv, onLookup, None)

  /** `imported` is the name that an import gives to the file. */
  private def checkFile(path: Path, initialEnv: ElabEnv, onLookup: (Path, Span) => Unit,
                        imported: Option[String]): Either[Diagnostic, ElabEnv] = {
    if (!initialEnv.sourceOverrides.contains(path.toAbsolutePath.normalize()) && !Files.exists(path)) {
      Left(Diagnostic(Diagnostic.Severity.Error, "E001", s"File not found: $path", Span.synthetic))
    } else {
      val content = initialEnv.sourceOverrides.getOrElse(path.toAbsolutePath.normalize(), Files.readString(path))
      val env = imported.fold(initialEnv)(key => initialEnv.copy(proofs = initialEnv.proofs.map(_.enter(key, content))))
      checkSource(path.toString, content, env, onLookup, imported.nonEmpty)
    }
  }

  /** Check a file and report every independent error, in source order of the declarations. */
  private[tautic] def checkFileAll(path: Path, initialEnv: ElabEnv,
                                   onLookup: (Path, Span) => Unit = (_, _) => ()): Either[List[Diagnostic], ElabEnv] =
    collectErrors(initialEnv, path.toString)(checkFile(path, _, onLookup))

  /** The environment holds the warnings about `file`. */
  private[tautic] def collectErrors(initialEnv: ElabEnv, file: String)(
    check: ElabEnv => Either[Diagnostic, ElabEnv]
  ): Either[List[Diagnostic], ElabEnv] = {
    val log = new DiagnosticLog(file)
    check(initialEnv.copy(log = Some(log))) match {
      case Left(first) => Left(if (log.all.isEmpty) List(first) else log.all)
      case Right(env) => Right(env.copy(log = None, warnings = log.warnings))
    }
  }

  /** Like `collectErrors`, but goes on with the declarations that have no errors, where there are any to go on with. */
  private[tautic] def collectUsable(initialEnv: ElabEnv, file: String)(
    check: ElabEnv => Either[Diagnostic, ElabEnv]
  ): Either[List[Diagnostic], (ElabEnv, List[Diagnostic])] = {
    val log = new DiagnosticLog(file)
    def plain(env: ElabEnv) = env.copy(log = None, qualifiedOnly = initialEnv.qualifiedOnly, packages = initialEnv.packages)
    check(initialEnv.copy(log = Some(log))) match {
      case Right(env) => Right((plain(env), Nil))
      case Left(first) => log.usable.map(env => (plain(env), log.all)).toRight(if (log.all.isEmpty) List(first) else log.all)
    }
  }

  def elaborateDecls(initialEnv: ElabEnv, decls: List[TopDecl]): Either[Diagnostic, ElabEnv] = {
    boundary {
      var waiting = initialEnv.onImports
      var currentEnv = if (waiting.isEmpty) initialEnv else initialEnv.copy(onImports = None)
      var first: Option[Diagnostic] = None
      for ((decl, position) <- decls.zipWithIndex) {
        if (waiting.nonEmpty && !decl.isInstanceOf[TopDecl.ImportDecl]) {
          decl match {
            // The whole file is one object, whose imports come first.
            case _: TopDecl.ModuleDecl if position == decls.size - 1 => currentEnv = currentEnv.copy(onImports = waiting)
            case _ => waiting.foreach(_(currentEnv, decls))
          }
          waiting = None
        }
        if (initialEnv.log.exists(_.follows(decl))) initialEnv.log.foreach(_.fail(decl))
        else elaborateWithinLimits(currentEnv, decl) match {
          case Right(nextEnv) => currentEnv = nextEnv
          case Left(problem) =>
            val err = DiagnosticLog.withLaterDeclaration(problem, decl, decls.drop(position + 1))
            first = first.orElse(Some(err))
            initialEnv.log match {
              case Some(log) if DiagnosticLog.isolated(decl) =>
                log.add(err)
                log.fail(decl)
              case log =>
                log.foreach(_.add(err))
                break(Left(first.get))
            }
        }
      }
      if (first.nonEmpty) initialEnv.log.foreach(_.keep(currentEnv))
      first.toLeft(currentEnv)
    }
  }

  // A resource limit is an error at the declaration that reached it, not a crash.
  private def elaborateWithinLimits(env: ElabEnv, decl: TopDecl): Either[Diagnostic, ElabEnv] = {
    def limit(message: String) = Left(Diagnostic(Diagnostic.Severity.Error, "E034", message, decl.span,
      hint = Some("A closed computation runs during checking. Take the large input as a parameter or read it at run time")))
    try elaborateDecl(env, decl) catch {
      case _: StackOverflowError => limit("Checking this declaration exceeded the recursion depth limit")
      case _: FuelExceededException => limit("Checking this declaration exceeded the normalization step limit")
    }
  }

  def elaborateDecl(env: ElabEnv, decl: TopDecl): Either[Diagnostic, ElabEnv] = decl match {
    case _: TopDecl.ModuleDecl | _: TopDecl.ImportDecl | _: TopDecl.DirectiveDecl => elaborateDeclAt(env, decl)
    // The history does not cover the declarations of the main file.
    case _ => Universes.search(env.copy(proofs = env.proofs.filter(_.imported)))(elaborateDeclAt(_, decl))
      .flatMap(Methods.register(_, decl)).flatMap(next => missingType(next, decl).toLeft(next))
  }

  /** A reader and the importers of a file need the types of its declarations. The error names the type to write. */
  private def missingType(env: ElabEnv, decl: TopDecl): Option[Diagnostic] = {
    def error(name: String, params: Int, at: Span): Option[Diagnostic] = env.kernelEnv.defs.get(name).map { d =>
      def result(ty: Term, left: Int, names: List[String]): String = ty match {
        case Term.Pi(n, _, to) if left > 0 => result(to, left - 1, n :: names)
        case _ => LocalNames.readable(typeArguments(env, Pretty.show(named(env, ty), names)))
      }
      Diagnostic(Diagnostic.Severity.Error, "E126", s"'${LocalNames.readable(name)}' needs a written type", at,
        hint = Some(s"Write ': ${result(d.ty, params, Nil)}' before '='"))
    }
    decl match {
      case d: TopDecl.ValDecl if d.typeAnnotation.isEmpty => error(d.name, 0, d.span)
      case d: TopDecl.DefDecl if d.returnType.isEmpty => error(d.name, d.typeParams.size + d.valueParams.size, d.span)
      case m: TopDecl.MutualDecl => m.declarations.iterator.flatMap(missingType(env, _)).nextOption()
      case _ => None
    }
  }

  /** The type with the names of rows and other types that the elaborator has unfolded. */
  private def named(env: ElabEnv, ty: Term): Term = {
    val names = env.kernelEnv.defs.valuesIterator.collect {
      case d if d.ty.isInstanceOf[Term.USort] && d.body.isInstanceOf[Term.App] && !d.name.contains("$") => d.body -> d.name
    }.toMap
    def go(t: Term): Term = names.get(t) match {
      case Some(name) => Term.Const(name)
      case None => t match {
        case Term.App(f, x) => Term.App(go(f), go(x))
        case Term.Pi(n, a, b) => Term.Pi(n, go(a), go(b))
        case other => other
      }
    }
    go(ty)
  }

  /** `Parallel[Row]` for `Parallel(Row)`, as the source writes the arguments of type parameters. */
  private def typeArguments(env: ElabEnv, text: String): String =
    "(\\w+)\\(".r.findFirstMatchIn(text).fold(text) { m =>
      val end = (m.end until text.length).iterator.scanLeft((m.end - 1, 1)) { case ((_, depth), i) =>
        i -> (text(i) match { case '(' | '[' | '{' => depth + 1; case ')' | ']' | '}' => depth - 1; case _ => depth })
      }.collectFirst { case (i, 0) => i }.getOrElse(text.length - 1)
      val inside = typeArguments(env, text.slice(m.end, end))
      val (open, close) = if (env.implicitParamCounts.getOrElse(m.group(1), 0) > 0) ("[", "]") else ("(", ")")
      text.take(m.end - 1) + open + inside + close + typeArguments(env, text.drop(end + 1))
    }

  /** A name in an import selector that the module does not have. */
  private def unoffered(env: ElabEnv, module: String, selector: ImportSelector): Option[String] = {
    val names = selector match {
      case ImportSelector.Wildcard => Nil
      case ImportSelector.Single(name) => List(name)
      case ImportSelector.Multiple(names) => names
    }
    env.targets.get(module).flatMap(t => names.find(n => !t.offers(n)))
  }

  private def elaborateDeclAt(env: ElabEnv, decl: TopDecl): Either[Diagnostic, ElabEnv] = decl match {
    case TopDecl.ModuleDecl(moduleName, innerDecls, _) =>
      elaborateDecls(env.copy(loadedModules = env.loadedModules +
        env.names.members.get(moduleName).fold(Packages.key(env.names.pkg, moduleName))(_.key)), innerDecls)

    case TopDecl.ImportDecl(moduleName, selector, span, _) if unoffered(env, moduleName, selector).nonEmpty =>
      Left(Diagnostic(Diagnostic.Severity.Error, "E061",
        s"Module '$moduleName' has no public name '${unoffered(env, moduleName, selector).get}'", span,
        hint = Some("Constructors come with their type and are not listed")))

    case TopDecl.ImportDecl(moduleName, _, span, _) =>
      val target = env.targets.get(moduleName)
      val key = target.fold(moduleName)(_.key)
      if (env.loadedModules.contains(key)) {
        Right(env)
      } else {
        target.map(_.path).orElse(SurfaceModules.find(env.searchPaths, moduleName, env.sourceOverrides)) match {
          case Some(filePath) =>
            checkFile(filePath, env.copy(loadedModules = env.loadedModules + key,
              importedFrom = env.importedFrom + (key -> filePath.toAbsolutePath.normalize()),
              names = LocalNames.none), (_, _) => (), Some(key)).map(_.forFile(env))
          case None =>
            Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                "E002",
                s"Cannot find module '$moduleName' in search paths: ${env.searchPaths.mkString(", ")}",
                span,
                hint = Some(s"Ensure '${moduleName}.taut' exists in the workspace or stdlib directory")
              )
            )
        }
      }

    case enumDecl: TopDecl.EnumDecl =>
      elaborateTypes(env, List(enumDecl), enumDecl.span)

    case foreign: TopDecl.CaseClassDecl if Foreign.declared(foreign) =>
      for {
        closer <- Foreign.closer(foreign)
        typed <- elaborateTypes(env, List(foreign), foreign.span)
        next <- elaborateDef(typed, closer)
      } yield next

    case foreign: TopDecl.DefDecl if Foreign.declared(foreign) =>
      Foreign.expand(env, foreign).flatMap(elaborateDef(env, _))

    case caseClassDecl: TopDecl.CaseClassDecl =>
      elaborateTypes(env, List(caseClassDecl), caseClassDecl.span)

    case TopDecl.MutualTypes(declarations, span) =>
      elaborateTypes(env, declarations, span)

    case defDecl: TopDecl.DefDecl =>
      elaborateDef(env, defDecl)

    case mutualDecl: TopDecl.MutualDecl =>
      elaborateMutual(env, mutualDecl)

    case valDecl: TopDecl.ValDecl =>
      elaborateVal(env, valDecl)

    case axiomDecl: TopDecl.AxiomDecl =>
      elaborateAxiom(env, axiomDecl)

    case machineDecl: TopDecl.MachineDecl =>
      elaborateMachine(env, machineDecl)

    case TopDecl.DirectiveDecl(dirName, target, span) =>
      elaborateDirective(env, dirName, target, span)
  }

  // ===========================================================================
  // Enum & Case Class Elaboration
  // ===========================================================================

  /**
   * Declare enums and case classes together. Each may refer to the others in its constructors.
   * Types without a written universe live in `Type(level)`, the lowest one that holds their fields.
   */
  private def elaborateTypes(env: ElabEnv, decls: List[TopDecl], span: Span, level: Int = 0): Either[Diagnostic, ElabEnv] = boundary {
    val enums = decls.collect {
      case e: TopDecl.EnumDecl => e
      case c: TopDecl.CaseClassDecl =>
        new TopDecl.EnumDecl(
          annotations = c.annotations,
          name = c.name,
          typeParams = c.typeParams,
          indexParams = Nil,
          sortAnnotation = c.sortAnnotation,
          cases = List(EnumCaseDecl("Mk", c.fields, None, c.span)),
          span = c.span
        )
    }
    val signatures = enums.map { e =>
      elaborateTypeSignature(env, e, level) match {
        case Left(err)  => break(Left(err))
        case Right(ind) => ind
      }
    }
    val paramCounts = signatures.map(ind => ind.name -> ind.numParams)

    // Constructor fields can refer to every type of the block.
    val tentativeEnv = env.copy(
      kernelEnv = env.kernelEnv.addInductives(signatures),
      implicitParamCounts = env.implicitParamCounts ++ paramCounts
    )
    val block = enums.zip(signatures).map { (e, ind) =>
      elaborateConstructors(tentativeEnv, e, ind) match {
        case Left(err)    => break(Left(err))
        case Right(ctors) => ind.copy(constructors = ctors)
      }
    }

    // Validate through the Trusted Kernel!
    TypeChecker.checkInductives(env.kernelEnv, block) match {
      case Left(kErr) if kErr.code == "K005" && level < Universes.highest && enums.exists(e => e.sortAnnotation.isEmpty && kErr.message.contains(s"'${e.name}.")) =>
        elaborateTypes(env, decls, span, level + 1)
      case Left(kErr) =>
        val at = enums.find(e => kErr.message.contains(s"'${e.name}.")).fold(span)(_.span)
        Left(Diagnostic(Diagnostic.Severity.Error, kErr.code, kErr.message, at))
      case Right(checkedKernelEnv) =>
        var updatedEnv = env.copy(
          kernelEnv = checkedKernelEnv,
          implicitParamCounts = env.implicitParamCounts ++ paramCounts,
          recordFields = env.recordFields ++ decls.collect { case c: TopDecl.CaseClassDecl => c.name -> c.fields.map(_.name) },
          traits = env.traits ++ enums.filter(_.annotations.exists(_.name == "trait")).map(_.name)
        )
        for (ind <- block; ctor <- ind.constructors) {
          updatedEnv = updatedEnv
            .copy(implicitParamCounts = updatedEnv.implicitParamCounts + (s"${ind.name}.${ctor.name}" -> ind.numParams))
            .registerShortCtor(ind.name, ctor.name)
        }
        val hidden = enums.filter(_.annotations.exists(_.name == "noextract")).map(_.name)
        Right(updatedEnv.copy(noExtractNames = updatedEnv.noExtractNames ++ hidden))
    }
  }

  /** The parameters, indices and sort of a type, without its constructors. */
  private def elaborateTypeSignature(env: ElabEnv, decl: TopDecl.EnumDecl, level: Int): Either[Diagnostic, IndEntry] = boundary {
    val metaCtx = new MetaContext()

    // 1. Elaborate type parameters (default type is Type0)
    var paramCtx = LocalCtx.empty
    val paramBinders = List.newBuilder[Binder]
    for (param <- decl.typeParams) {
      val paramType = param.typeAnnotation match {
        case Some(ann) =>
          elaborateType(env, metaCtx, paramCtx, ann) match {
            case Left(err) => break(Left(err))
            case Right(t)  => metaCtx.zonk(t, paramCtx.depth)
          }
        case None =>
          Term.USort(Sort.Type(0))
      }
      paramBinders += Binder(param.name, paramType)
      paramCtx = paramCtx.push(param.name, paramType)
    }
    val params = paramBinders.result()

    // 2. Elaborate index parameters under params
    var indexCtx = paramCtx
    val indexBinders = List.newBuilder[Binder]
    for (idxParam <- decl.indexParams) {
      val idxType = idxParam.typeAnnotation match {
        case Some(ann) =>
          elaborateType(env, metaCtx, indexCtx, ann) match {
            case Left(err) => break(Left(err))
            case Right(t)  => metaCtx.zonk(t, indexCtx.depth)
          }
        case None =>
          break(Left(Diagnostic(Diagnostic.Severity.Error, "E003", s"Index parameter '${idxParam.name}' requires a type annotation", idxParam.span)))
      }
      indexBinders += Binder(idxParam.name, idxType)
      indexCtx = indexCtx.push(idxParam.name, idxType)
    }
    val indices = indexBinders.result()

    // 3. Determine result Sort (defaults to Type(0))
    val resultSort: Sort = decl.sortAnnotation match {
      case None => Sort.Type(level)
      case Some(SurfaceExpr.SortExpr(true, _, _))  => Sort.Prop
      case Some(SurfaceExpr.SortExpr(false, l, _)) => Sort.Type(l)
      case Some(other) =>
        break(Left(Diagnostic(Diagnostic.Severity.Error, "E004", s"Enum sort must be 'Type', 'TypeN', or 'Prop'", other.span)))
    }

    Right(IndEntry(decl.name, params, indices, resultSort, Nil))
  }

  private def elaborateConstructors(tentativeEnv: ElabEnv, decl: TopDecl.EnumDecl, ind: IndEntry): Either[Diagnostic, List[CtorEntry]] = boundary {
    val metaCtx = new MetaContext()
    val params = ind.params
    val indices = ind.indices
    val paramCtx = LocalCtx.empty.pushBinders(params)

    // Elaborate each constructor case
    val ctorEntries = List.newBuilder[CtorEntry]
    for (c <- decl.cases) {
      var fieldCtx = paramCtx
      val fieldBinders = List.newBuilder[Binder]
      for (field <- c.fields) {
        val fieldType = field.typeAnnotation match {
          case Some(ann) =>
            elaborateType(tentativeEnv, metaCtx, fieldCtx, ann) match {
              case Left(err) => break(Left(err))
              case Right(t)  => metaCtx.zonk(t, fieldCtx.depth)
            }
          case None =>
            break(Left(Diagnostic(Diagnostic.Severity.Error, "E005", s"Constructor field '${field.name}' requires a type annotation", field.span)))
        }
        fieldBinders += Binder(field.name, fieldType)
        fieldCtx = fieldCtx.push(field.name, fieldType)
      }
      val fields = fieldBinders.result()

      val resultIndices: List[Term] = c.resultType match {
        case None =>
          if (indices.nonEmpty) {
            break(
              Left(
                Diagnostic(
                  Diagnostic.Severity.Error,
                  "E006",
                  s"Indexed enum constructor '${decl.name}.${c.name}' must specify return type with ${indices.length} index argument(s)",
                  c.span
                )
              )
            )
          } else Nil

        case Some(retExpr) =>
          val elaboratedRet = elaborateType(tentativeEnv, metaCtx, fieldCtx, retExpr) match {
            case Left(err) => break(Left(err))
            case Right(t)  => metaCtx.zonk(t, fieldCtx.depth)
          }
          val (head, allArgs) = Term.splitApps(elaboratedRet)
          if (head != Term.Ind(decl.name)) {
            break(
              Left(
                Diagnostic(
                  Diagnostic.Severity.Error,
                  "E007",
                  s"Constructor '${decl.name}.${c.name}' must return '${decl.name}', found '${Pretty.show(elaboratedRet, fieldCtx.names)}'",
                  retExpr.span
                )
              )
            )
          }
          if (allArgs.length != params.length + indices.length) {
            break(
              Left(
                Diagnostic(
                  Diagnostic.Severity.Error,
                  "E008",
                  s"Constructor '${decl.name}.${c.name}' return type has ${allArgs.length} argument(s), expected ${params.length + indices.length}",
                  retExpr.span
                )
              )
            )
          }
          allArgs.drop(params.length)
      }

      ctorEntries += CtorEntry(c.name, fields, resultIndices)
    }
    Right(ctorEntries.result())
  }

  // ===========================================================================
  // Def / Property / Val / Axiom Elaboration
  // ===========================================================================

  private def elaborateDef(env: ElabEnv, decl: TopDecl.DefDecl): Either[Diagnostic, ElabEnv] = {
    if (decl.isPartial && decl.isProperty) {
      return Left(Diagnostic(Diagnostic.Severity.Error, "E016", s"Property '${decl.name}' cannot be declared partial", decl.span))
    }
    if (decl.isPartial && decl.terminationBy.isDefined) {
      return Left(Diagnostic(Diagnostic.Severity.Error, "E016", s"Partial function '${decl.name}' does not need a termination_by clause", decl.span))
    }
    if (decl.terminationBy.isDefined) {
      return elaborateWellFoundedDef(env, decl)
    }

    boundary {
      val metaCtx = new MetaContext(env.positions)
      var localCtx = LocalCtx.empty
      val allBinders = List.newBuilder[Binder]

      // 1. Type parameters (implicit)
      for (tp <- decl.typeParams) {
        val paramType = tp.typeAnnotation match {
          case Some(ann) =>
            elaborateType(env, metaCtx, localCtx, ann) match {
              case Left(err) => break(Left(err))
              case Right(t)  => metaCtx.zonk(t, localCtx.depth)
            }
          case None => Term.USort(Sort.Type(0))
        }
        allBinders += Binder(tp.name, paramType)
        localCtx = localCtx.push(tp.name, paramType)
      }

      // 2. Value parameters (+ trailing `requires` contract preconditions in Prop, erased at extraction!)
      val reqBinders = decl.requiresClauses.zipWithIndex.map { case (reqExpr, idx) =>
        ParamBinder(s"_req_$idx", Some(reqExpr), reqExpr.span)
      }
      val effectiveValueParams = decl.valueParams ++ reqBinders
      for (vp <- effectiveValueParams) {
        val paramType = vp.typeAnnotation match {
          case Some(ann) =>
            elaborateType(env, metaCtx, localCtx, ann) match {
              case Left(err) => break(Left(err))
              case Right(t)  => metaCtx.zonk(t, localCtx.depth)
            }
          case None =>
            break(Left(Diagnostic(Diagnostic.Severity.Error, "E010", s"Parameter '${vp.name}' in '${decl.name}' requires a type annotation", vp.span)))
        }
        allBinders += Binder(vp.name, paramType)
        localCtx = localCtx.push(vp.name, paramType)
      }

      val binders = allBinders.result()
      val isRecursive = !decl.body.isInstanceOf[SurfaceExpr.TacticBlockExpr] && mentionsIdent(decl.body, decl.name)

      // 3. Return type
      val returnTypeCore: Term = decl.returnType match {
        case Some(retExpr) =>
          elaborateType(env, metaCtx, localCtx, retExpr) match {
            case Left(err) => break(Left(err))
            case Right(t)  => metaCtx.zonk(t, localCtx.depth)
          }
        case None if isRecursive || decl.isPartial =>
          break(Left(Diagnostic(Diagnostic.Severity.Error, "E011", s"Recursive/partial function '${decl.name}' requires an explicit return type", decl.span)))
        case None =>
          metaCtx.freshMeta(localCtx.depth, Term.USort(Sort.Type(0)), Some("returnType"))
      }

      val fullTypeRaw = Term.pis(binders, returnTypeCore)

      // An imported property that was proved before keeps only its statement and its axioms.
      // The proof cannot say which value the statement means.
      if (decl.isProperty) Instances.solveAll(env, metaCtx, decl.span) match {
        case Left(err) => break(Left(err))
        case Right(_) => ()
      }
      val statement = if (decl.isProperty && env.proofs.isDefined && checkAllMetasSolved(env, metaCtx, decl.span).isRight)
        Some(metaCtx.zonk(fullTypeRaw, 0)) else None
      val recalled = for { s <- statement; p <- env.proofs; axioms <- p.recall(decl.span.start.offset, s) } yield axioms

      // 4. Elaborate body (partial def, tactic block, non-recursive, or structural Fix)
      var currentEnv = env
      val finalBodyTerm: Term =
        if (recalled.isDefined) Term.Const(decl.name)
        else if (decl.isPartial) {
          val fullTypeZonked = metaCtx.zonk(fullTypeRaw, 0)
          val tentativeSelf = DefEntry(
            name = decl.name,
            ty = fullTypeZonked,
            body = Term.Const(decl.name),
            transparent = false,
            isProperty = false,
            axiomsUsed = Set.empty,
            isPartial = true
          )
          val envWithSelf = currentEnv.copy(
            kernelEnv = currentEnv.kernelEnv.addDef(tentativeSelf),
            implicitParamCounts = currentEnv.implicitParamCounts + (decl.name -> decl.typeParams.length)
          )
          val (elabBody, envAfterBody) = checkExpr(envWithSelf, metaCtx, localCtx, decl.body, returnTypeCore) match {
            case Left(err)  => break(Left(err))
            case Right(res) => res
          }
          currentEnv = currentEnv.copy(
            holes = envAfterBody.holes,
            directives = envAfterBody.directives
          )
          val zonkedBody = metaCtx.zonk(elabBody, localCtx.depth)
          checkAllMetasSolved(env, metaCtx, decl.span) match {
            case Left(err) => break(Left(err))
            case Right(()) => ()
          }
          Term.lams(binders, zonkedBody)
        } else decl.body match {
          case SurfaceExpr.TacticBlockExpr(tactics, tacticSpan) =>
            val initState = ProofState.initial(localCtx, returnTypeCore, label = decl.name)
            Tactics.runScript(currentEnv, initState, tactics, Some(tacticSpan)) match {
              case Left(err) => break(Left(err))
              case Right((nextEnv, finalState)) =>
                currentEnv = nextEnv
                if (!finalState.isSolved) {
                  val goalsText = finalState.openGoals.map(_.formatHuman(currentEnv.kernelEnv)).mkString("\n")
                  break(
                    Left(
                      Diagnostic(
                        Diagnostic.Severity.Error,
                        "E020",
                        s"Incomplete proof for '${decl.name}': ${finalState.openGoals.length} unsolved goal(s)\n$goalsText",
                        tacticSpan
                      )
                    )
                  )
                }
                finalState.buildProofTerm match {
                  case Left(msg) =>
                    break(Left(Diagnostic(Diagnostic.Severity.Error, "E021", msg, tacticSpan)))
                  case Right(proofBody) =>
                    Term.lams(binders, proofBody)
                }
            }

          case bodyExpr if !isRecursive =>
            val (elabBody, envAfterBody) = checkExpr(currentEnv, metaCtx, localCtx, bodyExpr, returnTypeCore) match {
              case Left(err)  => break(Left(err))
              case Right(res) => res
            }
            currentEnv = envAfterBody
            val zonkedBody = metaCtx.zonk(elabBody, localCtx.depth)
            checkAllMetasSolved(env, metaCtx, decl.span) match {
              case Left(err) => break(Left(err))
              case Right(()) => ()
            }
            Term.lams(binders, zonkedBody)

          case bodyExpr =>
            // Recursive definition: bind self at outermost level inside Fix!
            val envWithSelfMeta = currentEnv.copy(
              implicitParamCounts = currentEnv.implicitParamCounts + (decl.name -> decl.typeParams.length),
              localRecursiveNames = currentEnv.localRecursiveNames + decl.name
            )
            val shiftedBinders = binders.zipWithIndex.map { case (b, i) =>
              Binder(b.name, Term.shift(b.ty, 1, i))
            }
            val shiftedReturn = Term.shift(returnTypeCore, 1, binders.length)
            var recCtx = LocalCtx.empty.push(decl.name, fullTypeRaw)
            for (b <- shiftedBinders) recCtx = recCtx.push(b.name, b.ty)

            val (elabBody, envAfterBody) = checkExpr(envWithSelfMeta, metaCtx, recCtx, bodyExpr, shiftedReturn) match {
              case Left(err)  => break(Left(err))
              case Right(res) => res
            }
            currentEnv = envAfterBody.copy(localRecursiveNames = currentEnv.localRecursiveNames)
            val zonkedBody = metaCtx.zonk(elabBody, recCtx.depth)
            checkAllMetasSolved(env, metaCtx, decl.span) match {
              case Left(err) => break(Left(err))
              case Right(()) => ()
            }
            val lambdaUnderFix = Term.lams(shiftedBinders, zonkedBody)
            val fullTypeZonked = metaCtx.zonk(fullTypeRaw, 0)

            // Select decreasing parameter index (explicit @decreasing or automatic detection!)
            val chosenRecIdx = chooseDecreasingArgIndex(currentEnv.kernelEnv, decl, binders, fullTypeZonked, lambdaUnderFix) match {
              case Left(err)  => break(Left(err))
              case Right(idx) => idx
            }
            Term.Fix(decl.name, chosenRecIdx, fullTypeZonked, lambdaUnderFix)
        }

      val fullTypeFinal = metaCtx.zonk(fullTypeRaw, 0)

      // 5. Verify completely from scratch with the Trusted Kernel!
      // `@ground` and `@opaque` hide the body only after the definition's own `ensures` clauses are
      // proved, because those proofs have to unfold it.
      val isOpaque = decl.annotations.exists(_.name == "opaque") || decl.isProperty || decl.isPartial
      val isGround = decl.annotations.exists(_.name == "ground")
      val sealedLater = isOpaque && !decl.isProperty && !decl.isPartial && decl.ensuresClauses.nonEmpty
      val registered = recalled match {
        case Some(axioms) => TypeChecker.admitRecalledProperty(currentEnv.kernelEnv, decl.name, fullTypeFinal, axioms)
        case None => TypeChecker.checkDef(
          currentEnv.kernelEnv,
          decl.name,
          fullTypeFinal,
          finalBodyTerm,
          transparent = !isOpaque || sealedLater,
          isProperty = decl.isProperty,
          isPartial = decl.isPartial,
          groundOnly = false
        )
      }
      registered match {
        case Left(kErr) =>
          Left(Diagnostic(Diagnostic.Severity.Error, kErr.code, kErr.message, decl.span))
        case Right(checkedKernelEnv) =>
          if (recalled.isEmpty) for (s <- statement if s == fullTypeFinal; p <- env.proofs)
            p.remember(decl.span.start.offset, s, checkedKernelEnv.defs(decl.name).axiomsUsed)
          if (decl.isAnonymous) {
            // Verified by the Trusted Kernel (axioms & holes preserved), without polluting exported namespace!
            // Keep the pre-registration environment, including its declaration order.
            Right(currentEnv)
          } else {
            var updated = currentEnv.copy(
              kernelEnv = checkedKernelEnv,
              implicitParamCounts = currentEnv.implicitParamCounts + (decl.name -> decl.typeParams.length)
            )
            if (decl.annotations.exists(_.name == "simp")) {
              updated = updated.copy(simpRules = decl.name :: updated.simpRules)
            }
            if (decl.annotations.exists(_.name == "hint")) {
              updated = updated.copy(hintRules = decl.name :: updated.hintRules)
            }
            if (decl.annotations.exists(_.name == "given")) {
              updated = updated.copy(givens = decl.name :: updated.givens)
            }
            if (decl.annotations.exists(_.name == "wf")) {
              updated = updated.copy(wfHints = decl.name :: updated.wfHints)
            }
            if (decl.annotations.exists(_.name == "noextract")) {
              updated = updated.copy(noExtractNames = updated.noExtractNames + decl.name)
            }
            if (decl.requiresClauses.nonEmpty) {
              updated = updated.copy(contractPreconditions = updated.contractPreconditions + (decl.name -> decl.requiresClauses.length))
            }
            val afterEnsures =
              if (decl.ensuresClauses.nonEmpty) {
                verifyEnsuresClauses(updated, decl, effectiveValueParams)
              } else {
                Right(updated)
              }
            afterEnsures.map { finalEnv =>
              if (sealedLater || (isGround && !isOpaque)) {
                finalEnv.kernelEnv.defs.get(decl.name) match {
                  case Some(entry) =>
                    val hidden = if (sealedLater) entry.copy(transparent = false) else entry.copy(groundOnly = true)
                    finalEnv.copy(
                      kernelEnv = finalEnv.kernelEnv.copy(
                        defs = finalEnv.kernelEnv.defs.updated(decl.name, hidden)
                      )
                    )
                  case None => finalEnv
                }
              } else {
                finalEnv
              }
            }
          }
      }
    }
  }

  // ===========================================================================
  // Mutual Recursion (`mutual { def ...; def ... }`)
  // ===========================================================================

  private def elaborateMutual(env: ElabEnv, decl: TopDecl.MutualDecl): Either[Diagnostic, ElabEnv] = boundary {
    val defs = decl.declarations
    if (defs.isEmpty) {
      break(Left(Diagnostic(Diagnostic.Severity.Error, "E017", "'mutual' block cannot be empty", decl.span)))
    }
    val anyPartial = defs.exists(_.isPartial)
    val allPartial = defs.forall(_.isPartial)
    if (anyPartial && !allPartial) {
      break(
        Left(
          Diagnostic(
            Diagnostic.Severity.Error,
            "E017",
            "Cannot mix total 'def' and 'partial def' inside the same 'mutual' block",
            decl.span
          )
        )
      )
    }
    if (defs.exists(_.isProperty) && !defs.forall(_.isProperty)) {
      break(Left(Diagnostic(Diagnostic.Severity.Error, "E017", "Put the functions and the properties in separate 'mutual' blocks", decl.span)))
    }
    defs.find(d => d.requiresClauses.nonEmpty || d.ensuresClauses.nonEmpty).foreach { d =>
      break(Left(Diagnostic(Diagnostic.Severity.Error, "E017", s"'requires' and 'ensures' are not supported inside 'mutual' blocks. State them in a separate property about '${d.name}'", d.span)))
    }
    if (defs.exists(_.terminationBy.isDefined)) {
      break(
        Left(
          Diagnostic(
            Diagnostic.Severity.Error,
            "E017",
            "'termination_by' is not supported inside 'mutual' blocks; use structural recursion or 'partial def'",
            decl.span
          )
        )
      )
    }

    // 1. Elaborate signatures for all declarations in the mutual block
    final case class SigInfo(
      decl: TopDecl.DefDecl,
      binders: List[Binder],
      returnTypeCore: Term,
      fullType: Term,
      localCtx: LocalCtx
    )
    val sigs = List.newBuilder[SigInfo]
    for (d <- defs) {
      val metaCtx = new MetaContext(env.positions)
      var localCtx = LocalCtx.empty
      val allBinders = List.newBuilder[Binder]
      for (tp <- d.typeParams) {
        val paramType = tp.typeAnnotation match {
          case Some(ann) =>
            elaborateType(env, metaCtx, localCtx, ann) match {
              case Left(err) => break(Left(err))
              case Right(t)  => metaCtx.zonk(t, localCtx.depth)
            }
          case None => Term.USort(Sort.Type(0))
        }
        allBinders += Binder(tp.name, paramType)
        localCtx = localCtx.push(tp.name, paramType)
      }
      for (vp <- d.valueParams) {
        val paramType = vp.typeAnnotation match {
          case Some(ann) =>
            elaborateType(env, metaCtx, localCtx, ann) match {
              case Left(err) => break(Left(err))
              case Right(t)  => metaCtx.zonk(t, localCtx.depth)
            }
          case None =>
            break(Left(Diagnostic(Diagnostic.Severity.Error, "E010", s"Parameter '${vp.name}' in '${d.name}' requires a type annotation", vp.span)))
        }
        allBinders += Binder(vp.name, paramType)
        localCtx = localCtx.push(vp.name, paramType)
      }
      val returnTypeCore = d.returnType match {
        case Some(retExpr) =>
          elaborateType(env, metaCtx, localCtx, retExpr) match {
            case Left(err) => break(Left(err))
            case Right(t)  => metaCtx.zonk(t, localCtx.depth)
          }
        case None =>
          break(Left(Diagnostic(Diagnostic.Severity.Error, "E011", s"Mutually recursive function '${d.name}' requires an explicit return type", d.span)))
      }
      val bindersList = allBinders.result()
      val fullType = metaCtx.zonk(Term.pis(bindersList, returnTypeCore), 0)
      sigs += SigInfo(d, bindersList, returnTypeCore, fullType, localCtx)
    }
    val sigList = sigs.result()
    val implicitUpdates = sigList.map(s => s.decl.name -> s.decl.typeParams.length).toMap

    if (allPartial) {
      // Mutually recursive partial defs: register all as tentative opaque partial constants, check bodies, commit.
      var tentativeKernel = env.kernelEnv
      for (s <- sigList) {
        tentativeKernel = tentativeKernel.addDef(
          DefEntry(s.decl.name, s.fullType, Term.Const(s.decl.name), transparent = false, isProperty = false, axiomsUsed = Set.empty, isPartial = true)
        )
      }
      val envForBodies = env.copy(
        kernelEnv = tentativeKernel,
        implicitParamCounts = env.implicitParamCounts ++ implicitUpdates
      )
      var collectedHoles = env.holes
      var collectedDirectives = env.directives
      val checkedEntries = List.newBuilder[(String, Term, Term)]
      for (s <- sigList) {
        val metaCtx = new MetaContext(env.positions)
        val (elabBody, envAfter) = checkExpr(envForBodies, metaCtx, s.localCtx, s.decl.body, s.returnTypeCore) match {
          case Left(err)  => break(Left(err))
          case Right(res) => res
        }
        collectedHoles = envAfter.holes
        collectedDirectives = envAfter.directives
        val zonkedBody = metaCtx.zonk(elabBody, s.localCtx.depth)
        checkAllMetasSolved(env, metaCtx, s.decl.span) match {
          case Left(err) => break(Left(err))
          case Right(()) => ()
        }
        checkedEntries += ((s.decl.name, s.fullType, Term.lams(s.binders, zonkedBody)))
      }
      TypeChecker.checkMutualPartialDefs(env.kernelEnv, checkedEntries.result()) match {
        case Left(kErr) =>
          break(Left(Diagnostic(Diagnostic.Severity.Error, kErr.code, kErr.message, decl.span)))
        case Right(checkedKernel) =>
          var updated = env.copy(
            kernelEnv = checkedKernel,
            implicitParamCounts = env.implicitParamCounts ++ implicitUpdates,
            holes = collectedHoles,
            directives = collectedDirectives
          )
          for (s <- sigList) {
            if (s.decl.annotations.exists(_.name == "noextract")) {
              updated = updated.copy(noExtractNames = updated.noExtractNames + s.decl.name)
            }
          }
          break(Right(updated))
      }
    }

    // Total mutually recursive block -> Term.MutualFix
    val k = sigList.length
    val mutualNames = sigList.map(_.decl.name).toSet
    val envForBodies = env.copy(
      implicitParamCounts = env.implicitParamCounts ++ implicitUpdates,
      localRecursiveNames = env.localRecursiveNames ++ mutualNames
    )

    // Base mutual context has d_0, d_1, ..., d_{k-1} pushed (d_j's type shifted by +j)
    val baseMutualCtx = sigList.zipWithIndex.foldLeft(LocalCtx.empty) { case (ctxAcc, (s, j)) =>
      ctxAcc.push(s.decl.name, Term.shift(s.fullType, j))
    }

    var currentEnv = env
    val rawLambdas = List.newBuilder[Term]
    for (s <- sigList) {
      val metaCtx = new MetaContext(env.positions)
      val shiftedBinders = s.binders.zipWithIndex.map { case (b, i) =>
        Binder(b.name, Term.shift(b.ty, k, i))
      }
      val shiftedReturn = Term.shift(s.returnTypeCore, k, s.binders.length)
      val recCtx = shiftedBinders.foldLeft(baseMutualCtx)((ctxAcc, b) => ctxAcc.push(b.name, b.ty))
      val (elabBody, envAfter) = checkExpr(envForBodies, metaCtx, recCtx, s.decl.body, shiftedReturn) match {
        case Left(err)  => break(Left(err))
        case Right(res) => res
      }
      currentEnv = currentEnv.copy(holes = envAfter.holes, directives = envAfter.directives)
      val zonkedBody = metaCtx.zonk(elabBody, recCtx.depth)
      checkAllMetasSolved(env, metaCtx, s.decl.span) match {
        case Left(err) => break(Left(err))
        case Right(()) => ()
      }
      rawLambdas += Term.lams(shiftedBinders, zonkedBody)
    }
    val lambdaList = rawLambdas.result()

    // Choose decreasing parameter index for each mutual function (explicit @decreasing or automatic search)
    val candidateLists: List[List[Int]] = sigList.map { s =>
      s.decl.annotations.find(_.name == "decreasing") match {
        case Some(ann) =>
          ann.args.headOption match {
            case Some(SurfaceExpr.IntLitExpr(i, _)) => List(i)
            case Some(SurfaceExpr.VarExpr(paramName, _)) =>
              val idx = s.binders.indexWhere(_.name == paramName)
              if (idx >= 0) List(idx) else Nil
            case _ => Nil
          }
        case None =>
          s.binders.zipWithIndex.collect {
            case (b, idx) if isInductiveHead(currentEnv.kernelEnv, b.ty) => idx
          }
      }
    }

    // Generate Cartesian product of candidate decreasing indices (usually tiny: 1-2 candidates per function)
    def cartesian(lists: List[List[Int]]): List[List[Int]] = lists match {
      case Nil          => List(Nil)
      case head :: tail => for (h <- head; t <- cartesian(tail)) yield h :: t
    }
    val tuples = cartesian(candidateLists)
    var chosenMutualDefs: Option[List[MutualFixDef]] = None
    var lastError = "No valid decreasing inductive parameter combination found"
    for (tuple <- tuples if chosenMutualDefs.isEmpty) {
      val defsCandidate = sigList.zip(lambdaList).zip(tuple).map { case ((s, lam), recIdx) =>
        MutualFixDef(s.decl.name, recIdx, s.fullType, lam)
      }
      Termination.checkMutualFix(currentEnv.kernelEnv, LocalCtx.empty, defsCandidate) match {
        case Right(()) => chosenMutualDefs = Some(defsCandidate)
        case Left(msg) => lastError = msg
      }
    }

    val verifiedDefs = chosenMutualDefs match {
      case Some(ds) => ds
      case None =>
        break(
          Left(
            Diagnostic(
              Diagnostic.Severity.Error,
              "K020",
              s"Could not prove mutual structural termination: $lastError",
              decl.span,
              hint = Some("Ensure every mutual recursive call passes a structurally smaller pattern-matched subterm of the same inductive type, or of a type declared or nested together with it")
            )
          )
        )
    }

    // Register each function in the Trusted Kernel via TypeChecker.checkDef
    var updatedEnv = currentEnv
    for ((s, idx) <- sigList.zipWithIndex) {
      val isOpaque = s.decl.annotations.exists(_.name == "opaque") || s.decl.isProperty
      val mutualTerm = Term.MutualFix(verifiedDefs, idx)
      TypeChecker.checkDef(
        updatedEnv.kernelEnv,
        s.decl.name,
        s.fullType,
        mutualTerm,
        transparent = !isOpaque,
        isProperty = s.decl.isProperty,
        isPartial = false
      ) match {
        case Left(kErr) =>
          break(Left(Diagnostic(Diagnostic.Severity.Error, kErr.code, kErr.message, s.decl.span)))
        case Right(nextKernel) =>
          updatedEnv = updatedEnv.copy(
            kernelEnv = nextKernel,
            implicitParamCounts = updatedEnv.implicitParamCounts + (s.decl.name -> s.decl.typeParams.length)
          )
          if (s.decl.annotations.exists(_.name == "simp")) {
            updatedEnv = updatedEnv.copy(simpRules = s.decl.name :: updatedEnv.simpRules)
          }
          if (s.decl.annotations.exists(_.name == "hint")) {
            updatedEnv = updatedEnv.copy(hintRules = s.decl.name :: updatedEnv.hintRules)
          }
          if (s.decl.annotations.exists(_.name == "wf")) {
            updatedEnv = updatedEnv.copy(wfHints = s.decl.name :: updatedEnv.wfHints)
          }
          if (s.decl.annotations.exists(_.name == "noextract")) {
            updatedEnv = updatedEnv.copy(noExtractNames = updatedEnv.noExtractNames + s.decl.name)
          }
      }
    }

    Right(updatedEnv)
  }

  // ===========================================================================
  // Well-Founded Recursion (`termination_by { measure }` -> 0-Axiom Acc[BigUInt, Lt])
  // ===========================================================================

  private def elaborateWellFoundedDef(env: ElabEnv, decl: TopDecl.DefDecl): Either[Diagnostic, ElabEnv] = boundary {
    // 1. Ensure WellFounded primitives (Acc, Lt, bigUIntWf, eqSubstLt, Eq, BigUInt) are in scope
    for (req <- List("BigUInt", "Eq", "Acc", "Lt", "bigUIntWf", "eqSubstLt")) {
      if (!env.kernelEnv.contains(req)) {
        break(
          Left(
            Diagnostic(
              Diagnostic.Severity.Error,
              "E018",
              s"'termination_by' requires '$req' to be in scope (add 'import WellFounded.*')",
              decl.span
            )
          )
        )
      }
    }

    val measureExpr = decl.terminationBy.get
    val metaCtx = new MetaContext(env.positions)
    var localCtx = LocalCtx.empty
    val allBinders = List.newBuilder[Binder]

    for (tp <- decl.typeParams) {
      val paramType = tp.typeAnnotation match {
        case Some(ann) =>
          elaborateType(env, metaCtx, localCtx, ann) match {
            case Left(err) => break(Left(err))
            case Right(t)  => metaCtx.zonk(t, localCtx.depth)
          }
        case None => Term.USort(Sort.Type(0))
      }
      allBinders += Binder(tp.name, paramType)
      localCtx = localCtx.push(tp.name, paramType)
    }
    for (vp <- decl.valueParams) {
      val paramType = vp.typeAnnotation match {
        case Some(ann) =>
          elaborateType(env, metaCtx, localCtx, ann) match {
            case Left(err) => break(Left(err))
            case Right(t)  => metaCtx.zonk(t, localCtx.depth)
          }
        case None =>
          break(Left(Diagnostic(Diagnostic.Severity.Error, "E010", s"Parameter '${vp.name}' in '${decl.name}' requires a type annotation", vp.span)))
      }
      allBinders += Binder(vp.name, paramType)
      localCtx = localCtx.push(vp.name, paramType)
    }
    val binders = allBinders.result()
    val m = binders.length

    val returnTypeCore = decl.returnType match {
      case Some(retExpr) =>
        elaborateType(env, metaCtx, localCtx, retExpr) match {
          case Left(err) => break(Left(err))
          case Right(t)  => metaCtx.zonk(t, localCtx.depth)
        }
      case None =>
        break(Left(Diagnostic(Diagnostic.Severity.Error, "E011", s"Well-founded function '${decl.name}' requires an explicit return type", decl.span)))
    }

    // 2. Elaborate measure expression against BigUInt
    val (measureRaw, envAfterMeasure) = checkExpr(env, metaCtx, localCtx, measureExpr, Term.Ind("BigUInt")) match {
      case Left(err)  => break(Left(err))
      case Right(res) => res
    }
    val measureCore = metaCtx.zonk(measureRaw, m)
    checkAllMetasSolved(env, metaCtx, measureExpr.span) match {
      case Left(err) => break(Left(err))
      case Right(()) => ()
    }

    // 3. Build internal structurally-recursive helper `f_wf` on `acc: Acc[BigUInt, Lt](measureCore)`
    val wfHelperName = s"${decl.name}_wf"
    val accParamType = Term.apps(Term.Ind("Acc"), List(Term.Ind("BigUInt"), Term.Const("Lt"), measureCore))
    val wfBinders = binders :+ Binder("_wfAcc", accParamType)
    val wfReturnType = Term.shift(returnTypeCore, 1)
    val wfFullType = Term.pis(wfBinders, wfReturnType)

    // Inside Term.Fix(wfHelperName, recArgIdx = m, wfFullType, ...):
    //   level 0: wfHelperName
    //   levels 1..m: binders (shifted over level 0 -> shift(b.ty, 1, i))
    //   level m+1: _wfAcc : Acc[BigUInt, Lt](measureUnderFix)
    //   level m+2: _wfCurMeasure : BigUInt
    //   level m+3: _wfInv : (smaller: BigUInt) => Lt(smaller, _wfCurMeasure) => Acc[BigUInt, Lt](smaller)
    //   level m+4: _wfEqM : Eq(BigUInt, measureAtAcc, _wfCurMeasure)
    val shiftedWfBinders = wfBinders.zipWithIndex.map { case (b, i) =>
      Binder(b.name, Term.shift(b.ty, 1, i))
    }

    val measureAtAcc = Term.shift(measureCore, 1) // at depth m + 2 (under wfSelf, binders, _wfAcc)
    val retAtAcc = Term.shift(returnTypeCore, 1)

    // Build motive for Acc match at depth m + 2:
    //   (_wfM: BigUInt) => (_wfA: Acc(BigUInt, Lt, _wfM)) => Eq(BigUInt, shift(measureAtAcc, 2), _wfM) => shift(retAtAcc, 3)
    val accTypeAtM = Term.apps(Term.Ind("Acc"), List(Term.Ind("BigUInt"), Term.Const("Lt"), Term.Var(0)))
    val motiveEqTy = Term.apps(Term.Ind("Eq"), List(Term.Ind("BigUInt"), Term.shift(measureAtAcc, 2), Term.Var(1)))
    val motiveBody = Term.Pi("_wfEq", motiveEqTy, Term.shift(retAtAcc, 3))
    val accMotive = Term.Lam("_wfM", Term.Ind("BigUInt"), Term.Lam("_wfA", accTypeAtM, motiveBody))

    // Construct context inside Acc.Intro(_wfCurMeasure, _wfInv) and Lam(_wfEqM, ...) at depth m + 5
    var innerCtx = LocalCtx.empty.push(wfHelperName, wfFullType)
    for (b <- shiftedWfBinders) innerCtx = innerCtx.push(b.name, b.ty)
    innerCtx = innerCtx.push("_wfCurMeasure", Term.Ind("BigUInt"))
    val invFieldTy = Term.Pi(
      "smaller",
      Term.Ind("BigUInt"),
      Term.Pi(
        "relProof",
        Term.apps(Term.Const("Lt"), List(Term.Var(0), Term.Var(1))),
        Term.apps(Term.Ind("Acc"), List(Term.Ind("BigUInt"), Term.Const("Lt"), Term.Var(1)))
      )
    )
    innerCtx = innerCtx.push("_wfInv", invFieldTy)
    val eqMType = Term.apps(Term.Ind("Eq"), List(Term.Ind("BigUInt"), Term.shift(measureAtAcc, 2), Term.Var(1)))
    innerCtx = innerCtx.push("_wfEqM", eqMType)

    val expectedInnerRet = Term.shift(retAtAcc, 3)

    val wfCtx = WfContext(
      fnName = decl.name,
      wfHelperName = wfHelperName,
      numBinders = m,
      measureCore = measureCore,
      wfSelfLevel = 0,
      wfCurMeasureLevel = m + 2,
      wfInvLevel = m + 3,
      wfEqMLevel = m + 4,
      decreasingBy = decl.decreasingBy
    )
    val envForBody = envAfterMeasure.copy(
      implicitParamCounts = envAfterMeasure.implicitParamCounts + (decl.name -> decl.typeParams.length),
      wfContext = Some(wfCtx)
    )

    val bodyMetaCtx = new MetaContext(env.positions)
    val (elabBody, envAfterBody) = checkExpr(envForBody, bodyMetaCtx, innerCtx, decl.body, expectedInnerRet) match {
      case Left(err)  => break(Left(err))
      case Right(res) => res
    }
    val zonkedBody = bodyMetaCtx.zonk(elabBody, innerCtx.depth)
    checkAllMetasSolved(env, bodyMetaCtx, decl.span) match {
      case Left(err) => break(Left(err))
      case Right(()) => ()
    }

    val introBranchBody = Term.Lam("_wfEqM", eqMType, zonkedBody)
    val accMatch = Term.Match(
      indName = "Acc",
      params = List(Term.Ind("BigUInt"), Term.Const("Lt")),
      motive = accMotive,
      scrutinee = Term.Var(0), // _wfAcc at depth m + 2
      branches = List(MatchBranch("Intro", List("_wfCurMeasure", "_wfInv"), introBranchBody))
    )
    val reflMeasure = Term.apps(Term.Ctor("Eq", "Refl"), List(Term.Ind("BigUInt"), measureAtAcc))
    val wfHelperCoreBody = Term.App(accMatch, reflMeasure)
    val wfLambdaUnderFix = Term.lams(shiftedWfBinders, wfHelperCoreBody)
    val wfFixTerm = Term.Fix(wfHelperName, m, wfFullType, wfLambdaUnderFix)

    // 4. Verify `f_wf` from scratch with the Trusted Kernel (checks Acc structural recursion!)
    val kernelAfterWf = TypeChecker.checkDef(
      envAfterBody.kernelEnv,
      wfHelperName,
      wfFullType,
      wfFixTerm,
      transparent = true,
      isProperty = false,
      isPartial = false
    ) match {
      case Left(kErr) =>
        break(Left(Diagnostic(Diagnostic.Severity.Error, kErr.code, kErr.message, decl.span)))
      case Right(k) => k
    }

    // 5. Define clean user-facing wrapper `f(p_0, ..., p_{m-1}) = f_wf(p_0, ..., p_{m-1}, bigUIntWf(measureCore))`
    val fullTypeFinal = Term.pis(binders, returnTypeCore)
    val paramVars = (0 until m).toList.map(i => Term.Var(m - 1 - i))
    val wfCall = Term.apps(
      Term.Const(wfHelperName),
      paramVars :+ Term.App(Term.Const("bigUIntWf"), measureCore)
    )
    val wrapperBody = Term.lams(binders, wfCall)
    val isOpaque = decl.annotations.exists(_.name == "opaque")

    TypeChecker.checkDef(
      kernelAfterWf,
      decl.name,
      fullTypeFinal,
      wrapperBody,
      transparent = !isOpaque,
      isProperty = false,
      isPartial = false
    ) match {
      case Left(kErr) =>
        Left(Diagnostic(Diagnostic.Severity.Error, kErr.code, kErr.message, decl.span))
      case Right(finalKernel) =>
        var updated = envAfterBody.copy(
          kernelEnv = finalKernel,
          implicitParamCounts = envAfterBody.implicitParamCounts + (decl.name -> decl.typeParams.length),
          wfContext = None
        )
        if (decl.annotations.exists(_.name == "simp")) {
          updated = updated.copy(simpRules = decl.name :: updated.simpRules)
        }
        if (decl.annotations.exists(_.name == "hint")) {
          updated = updated.copy(hintRules = decl.name :: updated.hintRules)
        }
        if (decl.annotations.exists(_.name == "wf")) {
          updated = updated.copy(wfHints = decl.name :: updated.wfHints)
        }
        if (decl.annotations.exists(_.name == "noextract")) {
          updated = updated.copy(noExtractNames = updated.noExtractNames + decl.name)
        }
        Right(updated)
    }
  }

  /**
   * Automatically discharges a well-founded decrease proof obligation `Lt(nextMeasure, curMeasure)`
   * using either user-supplied `decreasing_by` tactics or bounded tactic search with `@wf` rules.
   * Every synthesized proof term is re-verified by the Trusted Kernel.
   */
  private def proveWellFoundedDecrease(
    env: ElabEnv,
    localCtx: LocalCtx,
    goalType: Term,
    decreasingBy: Option[List[TacticStmt]],
    callSpan: Span
  ): Either[Diagnostic, Term] = boundary {
    val cleanEnv = env.copy(wfContext = None)
    val initState = ProofState.initial(localCtx, goalType, label = "termination_by")

    // 1. If user provided explicit `decreasing_by { ... }`, run it directly!
    decreasingBy.foreach { userTactics =>
      Tactics.runScript(cleanEnv, initState, userTactics) match {
        case Left(err) => break(Left(err))
        case Right((_, finalState)) =>
          if (!finalState.isSolved) {
            val rem = finalState.openGoals.map(_.formatHuman(cleanEnv.kernelEnv)).mkString("\n")
            break(
              Left(
                Diagnostic(
                  Diagnostic.Severity.Error,
                  "K020",
                  s"Well-founded termination proof incomplete in 'decreasing_by':\n$rem",
                  callSpan
                )
              )
            )
          }
          finalState.buildProofTerm match {
            case Left(msg) => break(Left(Diagnostic(Diagnostic.Severity.Error, "K020", msg, callSpan)))
            case Right(pt) => break(Right(pt))
          }
      }
    }

    // 2. Apply each matching branch equality (`_wf_eq_*`) individually without aborting on non-matching ones
    val eqHypNames = localCtx.entries.map(_.name).filter(_.startsWith("_wf_eq_"))
    val rewrittenState: ProofState = eqHypNames.foldLeft(initState) { (st, hypName) =>
      Tactics.step(cleanEnv, st, TacticStmt.Rewrite(List(SurfaceExpr.VarExpr(hypName, callSpan)), reverse = false, target = None, callSpan)) match {
        case Right((_, nextSt)) => nextSt
        case Left(_)            => st
      }
    }

    // Build a state where the two BigUInt arguments inside `Lt(lhs, rhs)` are normalized while keeping `Lt` folded!
    def normalizeInsideLt(st: ProofState): ProofState = {
      if (st.openGoals.isEmpty) st
      else {
        val g = st.openGoals.head
        val (hd, args) = Term.splitApps(g.targetType)
        hd match {
          case Term.Const("Lt") if args.length == 2 =>
            val lhsNorm = NbE.normalize(cleanEnv.kernelEnv, g.localCtx, args(0))
            val rhsNorm = NbE.normalize(cleanEnv.kernelEnv, g.localCtx, args(1))
            val foldedTarget = Term.apps(Term.Const("Lt"), List(lhsNorm, rhsNorm))
            // Definitionally equal to g.targetType, so identity proof term is kernel-valid!
            val newGoal = g.copy(goalId = st.nextGoalId, targetType = foldedTarget)
            st.replaceHead(List(newGoal), holes => holes(newGoal.goalId), st.nextGoalId + 1)
          case _ => st
        }
      }
    }

    val simpStep = TacticStmt.Simp(Nil, includeLocalHyps = true, target = None, callSpan)
    val decideStep = TacticStmt.Decide(callSpan)
    val omegaStep = TacticStmt.Omega(callSpan)
    val autoStep = TacticStmt.Auto(Some(6), callSpan)

    val normLtRewritten = normalizeInsideLt(rewrittenState)
    val normLtInit = normalizeInsideLt(initState)

    // Helper to close all open subgoals with simp / assumption / decide / omega / auto / @wf rules
    def solveState(state: ProofState, depth: Int): Option[ProofState] = boundary {
      if (state.isSolved) break(Some(state))
      if (depth <= 0) break(None)

      // Try simple closing tactics on head goal
      val quickTactics: List[TacticStmt] = List(
        TacticStmt.Assumption(callSpan),
        TacticStmt.Refl(callSpan),
        decideStep,
        omegaStep,
        autoStep
      )
      for (qt <- quickTactics) {
        Tactics.step(cleanEnv, state, qt) match {
          case Right((_, next)) if next.openGoals.length < state.openGoals.length =>
            solveState(next, depth - 1).foreach(s => break(Some(s)))
          case _ => ()
        }
      }

      // Try @wf rules (e.g. ltOfLeSucc, lengthFilterLe, subLtSelf, modLtDivisor, halfLtSelf, ltSelfSucc)
      val wfCandidates = (cleanEnv.wfHints ++ List("ltSelfSucc", "ltOfLeSucc", "leSuccMono", "subLtSelf", "modLtDivisor", "halfLtSelf", "lengthFilterLe"))
        .distinct
        .filter(cleanEnv.kernelEnv.defs.contains)
      for (lemName <- wfCandidates) {
        Tactics.step(cleanEnv, state, TacticStmt.Apply(SurfaceExpr.VarExpr(lemName, callSpan), callSpan)) match {
          case Right((_, next)) =>
            solveState(next, depth - 1).foreach(s => break(Some(s)))
          case _ => ()
        }
      }
      None
    }

    // Try folded states FIRST (so `Lt` stays intact for `@wf` spec unification), then simplified fallback
    val prepStates: List[ProofState] = List(
      Some(initState),
      Some(rewrittenState),
      Some(normLtRewritten),
      Some(normLtInit),
      Tactics.step(cleanEnv, rewrittenState, simpStep).toOption.map(_._2),
      Tactics.step(cleanEnv, initState, simpStep).toOption.map(_._2)
    ).flatten

    for (st <- prepStates) {
      solveState(st, depth = 4).flatMap(_.buildProofTerm.toOption).foreach { pt =>
        if (TypeChecker.check(cleanEnv.kernelEnv, localCtx, pt, goalType).isRight) {
          break(Right(pt))
        }
      }
    }

    val normGoal = NbE.normalize(cleanEnv.kernelEnv, localCtx, goalType)
    Left(
      Diagnostic(
        Diagnostic.Severity.Error,
        "K020",
        s"Could not automatically prove well-founded measure decrease:\n  ⊢ ${Pretty.show(normGoal, localCtx.names)}",
        callSpan,
        hint = Some("Add a 'decreasing_by { ... }' tactic block or annotate a helper spec with '@wf'")
      )
    )
  }

  private def zonkLocalCtx(metaCtx: MetaContext, localCtx: LocalCtx): LocalCtx = {
    val entriesOuterFirst = localCtx.entries.reverse
    var acc = LocalCtx.empty
    for (entry <- entriesOuterFirst) {
      val d = acc.depth
      acc = acc.push(entry.name, metaCtx.zonk(entry.ty, d), entry.value.map(metaCtx.zonk(_, d)))
    }
    acc
  }

  private def chooseDecreasingArgIndex(
    kernelEnv: KernelEnv,
    decl: TopDecl.DefDecl,
    binders: List[Binder],
    fullType: Term,
    lambdaUnderFix: Term
  ): Either[Diagnostic, Int] = {
    // Check explicit @decreasing annotation first
    decl.annotations.find(_.name == "decreasing") match {
      case Some(ann) =>
        val idxOpt = ann.args.headOption match {
          case Some(SurfaceExpr.IntLitExpr(i, _)) => Some(i)
          case Some(SurfaceExpr.VarExpr(paramName, _)) =>
            val found = binders.indexWhere(_.name == paramName)
            if (found >= 0) Some(found) else None
          case _ => None
        }
        idxOpt match {
          case Some(idx) =>
            Termination.checkFix(kernelEnv, LocalCtx.empty, decl.name, idx, fullType, lambdaUnderFix) match {
              case Right(()) => Right(idx)
              case Left(msg) => Left(Diagnostic(Diagnostic.Severity.Error, "K020", msg, decl.span))
            }
          case None =>
            Left(Diagnostic(Diagnostic.Severity.Error, "E012", s"Invalid @decreasing annotation on '${decl.name}'", ann.span))
        }

      case None =>
        // Automatically try each parameter whose type is an inductive type!
        val candidateIndices = binders.zipWithIndex.collect {
          case (b, idx) if isInductiveHead(kernelEnv, b.ty) => idx
        }
        if (candidateIndices.isEmpty) {
          return Left(
            Diagnostic(
              Diagnostic.Severity.Error,
              "K020",
              s"Termination error in '${decl.name}': recursive function has no inductive parameter to decrease on",
              decl.span
            )
          )
        }
        var lastError = ""
        boundary {
          for (idx <- candidateIndices) {
            Termination.checkFix(kernelEnv, LocalCtx.empty, decl.name, idx, fullType, lambdaUnderFix) match {
              case Right(()) => break(Right(idx))
              case Left(msg) => lastError = msg
            }
          }
          Left(
            Diagnostic(
              Diagnostic.Severity.Error,
              "K020",
              s"Could not prove termination of '${decl.name}' on any inductive parameter. Last check: $lastError",
              decl.span,
              hint = Some("Ensure recursive calls pass a structurally smaller pattern-matched subterm")
            )
          )
        }
    }
  }

  private def isInductiveHead(kernelEnv: KernelEnv, term: Term): Boolean = {
    val (head, _) = Term.splitApps(term)
    head match {
      case Term.Ind(name) => kernelEnv.inductives.contains(name)
      case _              => false
    }
  }

  private def elaborateVal(env: ElabEnv, decl: TopDecl.ValDecl): Either[Diagnostic, ElabEnv] = {
    val metaCtx = new MetaContext(env.positions)
    decl.typeAnnotation match {
      case Some(typeExpr) =>
        for {
          valTypeRaw <- elaborateType(env, metaCtx, LocalCtx.empty, typeExpr)
          valType = metaCtx.zonk(valTypeRaw, 0)
          res <- checkExpr(env, metaCtx, LocalCtx.empty, decl.value, valType)
          (bodyRaw, envAfter) = res
          body = metaCtx.zonk(bodyRaw, 0)
          _ <- checkAllMetasSolved(env, metaCtx, decl.span)
          checkedKernel <- TypeChecker
            .checkDef(envAfter.kernelEnv, decl.name, valType, body, transparent = true, isProperty = false)
            .left
            .map(e => Diagnostic(Diagnostic.Severity.Error, e.code, e.message, decl.span))
        } yield envAfter.copy(kernelEnv = checkedKernel)

      case None =>
        for {
          res <- inferExpr(env, metaCtx, LocalCtx.empty, decl.value)
          (bodyRaw, inferredTyRaw, envAfter) = res
          body = metaCtx.zonk(bodyRaw, 0)
          valType = metaCtx.zonk(inferredTyRaw, 0)
          _ <- checkAllMetasSolved(env, metaCtx, decl.span)
          checkedKernel <- TypeChecker
            .checkDef(envAfter.kernelEnv, decl.name, valType, body, transparent = true, isProperty = false)
            .left
            .map(e => Diagnostic(Diagnostic.Severity.Error, e.code, e.message, decl.span))
        } yield envAfter.copy(kernelEnv = checkedKernel)
    }
  }

  private def elaborateAxiom(env: ElabEnv, decl: TopDecl.AxiomDecl): Either[Diagnostic, ElabEnv] = {
    boundary {
      val metaCtx = new MetaContext()
      var localCtx = LocalCtx.empty
      val binders = List.newBuilder[Binder]
      for (tp <- decl.typeParams) {
        val paramType = tp.typeAnnotation match {
          case Some(ann) =>
            elaborateType(env, metaCtx, localCtx, ann) match {
              case Left(err) => break(Left(err))
              case Right(t)  => metaCtx.zonk(t, localCtx.depth)
            }
          case None => Term.USort(Sort.Type(0))
        }
        binders += Binder(tp.name, paramType)
        localCtx = localCtx.push(tp.name, paramType)
      }
      for (vp <- decl.valueParams) {
        val paramType = vp.typeAnnotation match {
          case Some(ann) =>
            elaborateType(env, metaCtx, localCtx, ann) match {
              case Left(err) => break(Left(err))
              case Right(t)  => metaCtx.zonk(t, localCtx.depth)
            }
          case None =>
            break(Left(Diagnostic(Diagnostic.Severity.Error, "E010", s"Axiom parameter '${vp.name}' requires a type annotation", vp.span)))
        }
        binders += Binder(vp.name, paramType)
        localCtx = localCtx.push(vp.name, paramType)
      }
      val retType = elaborateType(env, metaCtx, localCtx, decl.returnType) match {
        case Left(err) => break(Left(err))
        case Right(t)  => metaCtx.zonk(t, localCtx.depth)
      }
      val fullType = Term.pis(binders.result(), retType)
      TypeChecker.checkAxiom(env.kernelEnv, decl.name, fullType) match {
        case Left(kErr) => Left(Diagnostic(Diagnostic.Severity.Error, kErr.code, kErr.message, decl.span))
        case Right(checkedKernel) =>
          Right(
            env.copy(
              kernelEnv = checkedKernel,
              implicitParamCounts = env.implicitParamCounts + (decl.name -> decl.typeParams.length)
            )
          )
      }
    }
  }

  /** Infer a closed expression and fill in its `using` arguments. */
  def inferWithInstances(env: ElabEnv, metaCtx: MetaContext, expr: SurfaceExpr, span: Span): Either[Diagnostic, (Term, Term, ElabEnv)] =
    inferExpr(env, metaCtx, LocalCtx.empty, expr).flatMap(result => Instances.solveAll(result._3, metaCtx, span).map(_ => result))

  /** The error for a directive about a name that is no definition. */
  private def unknownTarget(env: ElabEnv, name: String, span: Span): Left[Diagnostic, ElabEnv] =
    resolveIdentifier(env, new MetaContext(), LocalCtx.empty, name, insertImplicits = false, span) match {
      case Left(unknown) => Left(unknown)
      case Right(_) => Left(Diagnostic(Diagnostic.Severity.Error, "E031", s"'$name' is not a definition, property or axiom", span))
    }

  private def elaborateDirective(
    env: ElabEnv,
    dirName: String,
    target: SurfaceExpr,
    span: Span
  ): Either[Diagnostic, ElabEnv] = dirName match {
    case "check" =>
      val metaCtx = new MetaContext()
      inferWithInstances(env, metaCtx, target, span).map { case (term, termType, nextEnv) =>
        val zTerm = metaCtx.zonk(term, 0)
        val zType = NbE.normalize(nextEnv.kernelEnv, LocalCtx.empty, metaCtx.zonk(termType, 0))
        val msg = s"${Pretty.show(zTerm)} : ${Pretty.show(zType)}"
        nextEnv.copy(directives = nextEnv.directives :+ DirectiveResult("check", msg, span))
      }

    case "eval" =>
      val metaCtx = new MetaContext()
      inferWithInstances(env, metaCtx, target, span).flatMap { case (term, _, nextEnv) =>
        val zTerm = metaCtx.zonk(term, 0)
        tautic.runtime.CompactNumbers.evaluate(nextEnv, zTerm) match {
          case Right(normalized) =>
            Right(nextEnv.copy(directives = nextEnv.directives :+ DirectiveResult("eval", Pretty.show(normalized), span)))
          case Left(errMsg) =>
            Left(Diagnostic(Diagnostic.Severity.Error, "E033", errMsg, span))
        }
      }

    case "print" =>
      target match {
        case SurfaceExpr.VarExpr(name, _) =>
          val output = env.kernelEnv.defs.get(name) match {
            case Some(defEntry) =>
              if (defEntry.isRecalled) throw ProofMemory.ProofNeeded
              val kind =
                if (defEntry.isProperty) "property"
                else if (defEntry.isPartial) "partial def"
                else "def"
              s"$kind $name : ${Pretty.show(defEntry.ty)} = ${Pretty.show(defEntry.body)}"
            case None =>
              env.kernelEnv.inductives.get(name) match {
                case Some(ind) =>
                  s"enum ${ind.name} : ${Pretty.show(ind.fullType)} { ${ind.constructors.map(_.name).mkString(", ")} }"
                case None =>
                  env.kernelEnv.axioms.get(name) match {
                    case Some(ax) => s"axiom ${ax.name} : ${Pretty.show(ax.ty)}"
                    case None => return unknownTarget(env, name, span)
                  }
              }
          }
          Right(env.copy(directives = env.directives :+ DirectiveResult("print", output, span)))
        case _ =>
          Left(Diagnostic(Diagnostic.Severity.Error, "E030", "#print expects an identifier", span))
      }

    case "axioms" =>
      target match {
        case SurfaceExpr.VarExpr(name, _) =>
          val output = env.kernelEnv.defs.get(name) match {
            case Some(defEntry) =>
              if (defEntry.axiomsUsed.isEmpty) s"'$name' is 100% axiom-free and kernel-verified!"
              else s"'$name' depends on axiom(s): ${defEntry.axiomsUsed.mkString(", ")}"
            case None if env.kernelEnv.axioms.contains(name) => s"'$name' is an axiom"
            case None => return unknownTarget(env, name, span)
          }
          Right(env.copy(directives = env.directives :+ DirectiveResult("axioms", output, span)))
        case _ =>
          Left(Diagnostic(Diagnostic.Severity.Error, "E031", "#axioms expects an identifier", span))
      }

    case "refute" =>
      val metaCtx = new MetaContext()
      inferExpr(env, metaCtx, LocalCtx.empty, target).flatMap { case (propTermRaw, _, nextEnv) =>
        val propTerm = metaCtx.zonk(propTermRaw, 0)
        tautic.ai.CounterexampleFinder.falsify(nextEnv.kernelEnv, LocalCtx.empty, propTerm) match {
          case Some(ce) =>
            Right(
              nextEnv.copy(
                directives = nextEnv.directives :+ DirectiveResult("refute", s"REFUTED as expected:\n${ce.formatHuman}", span)
              )
            )
          case None =>
            Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                "E091",
                s"'#refute' could not find a counterexample for: ${tautic.ai.AiDiagnostics.compactShow(propTerm, Nil)}",
                span,
                hint = Some("The proposition may be valid, or its preconditions may be unsatisfiable (vacuous).")
              )
            )
        }
      }

    case "model_check" if env.skipModelCheckDirectives => Right(env)

    case "model_check" if (target match {
      case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr("exhaustive" | "step", _), _, _) => true
      case _ => false
    }) =>
      val (query, exhaustive) = target match {
        case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr("exhaustive", _), List(inner), _) => (inner, true)
        case _ => (target, false)
      }
      val (machineOpt, modeRes): (Option[String], Either[Diagnostic, tautic.verify.GraphCheckMode]) = query match {
        case SurfaceExpr.VarExpr(mName, _) =>
          (Some(mName), Right(tautic.verify.GraphCheckMode.Safety))
        case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(op @ ("reach" | "always" | "step"), _),
            List(SurfaceExpr.VarExpr(mName, _), predExpr), _) =>
          val metaCtx = new MetaContext()
          val predMode = inferExpr(env, metaCtx, LocalCtx.empty, predExpr).map { case (pRaw, _, _) =>
            val pred = metaCtx.zonk(pRaw, 0)
            op match {
              case "reach"  => tautic.verify.GraphCheckMode.Reach(pred)
              case "always" => tautic.verify.GraphCheckMode.Always(pred)
              case "step"   => tautic.verify.GraphCheckMode.Step(pred)
            }
          }
          (Some(mName), predMode)
        case _ =>
          (None, Left(Diagnostic(Diagnostic.Severity.Error, "E092", "'#model_check' expects `<Machine>`, `reach(<Machine>, pred)`, `always(<Machine>, pred)`, or `step(<Machine>, pred)`", span)))
      }
      modeRes.flatMap { mode =>
        tautic.verify.GraphChecker.checkMachine(env, machineOpt, mode, exhaustive = exhaustive) match {
          case Left(err) =>
            Left(Diagnostic(Diagnostic.Severity.Error, "E092", err, span))
          case Right(report) if report.passed =>
            Right(env.copy(directives = env.directives :+ DirectiveResult("model_check", report.formatHuman, span)))
          case Right(report) =>
            Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                "E092",
                report.formatHuman,
                span,
                aiPayload = Some(report.toJson)
              )
            )
        }
      }

    case "model_check" =>
      val request: Either[Diagnostic, (String, ModelCheckMode, ElabEnv)] = target match {
        case SurfaceExpr.VarExpr(mName, _) =>
          Right((mName, ModelCheckMode.Safety, env))
        case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(kind, _), List(SurfaceExpr.VarExpr(mName, _), predExpr), _)
            if kind == "reach" || kind == "always" =>
          val metaCtx = new MetaContext()
          inferExpr(env, metaCtx, LocalCtx.empty, predExpr).flatMap { case (pRaw, _, nextEnv) =>
            checkAllMetasSolved(env, metaCtx, predExpr.span).map { _ =>
              val predicate = metaCtx.zonk(pRaw, 0)
              val mode = if (kind == "reach") ModelCheckMode.Reach(predicate) else ModelCheckMode.Always(predicate)
              (mName, mode, nextEnv)
            }
          }
        case _ =>
          Left(Diagnostic(Diagnostic.Severity.Error, "E092", "'#model_check' expects `<Machine>`, `reach(<Machine>, pred)`, or `always(<Machine>, pred)`", span))
      }
      request.flatMap { case (machineName, mode, nextEnv) =>
        ModelChecker.checkMachine(nextEnv, Some(machineName), mode) match {
          case Left(err) =>
            Left(Diagnostic(Diagnostic.Severity.Error, "E092", err, span))
          case Right(report) if report.passed =>
            val directive = DirectiveResult("model_check", report.formatHuman, span, Some(report.toJson))
            Right(nextEnv.copy(directives = nextEnv.directives :+ directive))
          case Right(report) =>
            Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                if (report.status == ModelCheckStatus.Incomplete) "E093" else "E092",
                report.formatHuman,
                span,
                aiPayload = Some(report.toJson)
              )
            )
        }
      }

    case other =>
      Left(Diagnostic(Diagnostic.Severity.Error, "E032", s"Unknown directive '#$other'", span))
  }

  // ===========================================================================
  // Expression Elaboration (Bidirectional: Type, Check, Infer)
  // ===========================================================================

  def elaborateType(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    expr: SurfaceExpr
  ): Either[Diagnostic, Term] = expr match {
    case SurfaceExpr.ArrowExpr(params, body, alwaysPi, _) =>
      // (A, B) => C is a function type here. The same syntax in a
      // value position binds two names inferred from the expected type.
      val inputs = if (!alwaysPi && params.forall(_.typeAnnotation.isEmpty))
        params.map(p => p.copy(name = "_", typeAnnotation = Some(SurfaceExpr.VarExpr(p.name, p.span))))
      else params
      elaboratePiChain(env, metaCtx, localCtx, inputs, body)

    case SurfaceExpr.ExistsExpr(params, body, span) =>
      elaborateExists(env, metaCtx, localCtx, params, body, span)

    case SurfaceExpr.RefinementExpr(binderName, baseType, pred, span) =>
      for {
        _ <- requireSymbol(env, "Subset", span)
        dom <- elaborateType(env, metaCtx, localCtx, baseType)
        predBody <- elaborateType(env, metaCtx, localCtx.push(binderName, dom), pred)
      } yield Term.apps(typeOperator(env, metaCtx, localCtx, "Subset", span, dom), List(dom, Term.Lam(binderName, dom, predBody)))

    case SurfaceExpr.BinaryOpExpr("/\\", left, right, span) =>
      for {
        l <- elaborateType(env, metaCtx, localCtx, left)
        r <- elaborateType(env, metaCtx, localCtx, right)
        _ <- requireSymbol(env, "And", span)
      } yield Term.apps(Term.Ind("And"), List(l, r))

    case SurfaceExpr.BinaryOpExpr("\\/", left, right, span) =>
      for {
        l <- elaborateType(env, metaCtx, localCtx, left)
        r <- elaborateType(env, metaCtx, localCtx, right)
        _ <- requireSymbol(env, "Or", span)
      } yield Term.apps(Term.Ind("Or"), List(l, r))

    case SurfaceExpr.UnaryOpExpr("~", operand, span) =>
      for {
        p <- elaborateType(env, metaCtx, localCtx, operand)
        _ <- requireSymbol(env, "Not", span)
      } yield Term.App(Term.Const("Not"), p)

    case SurfaceExpr.BinaryOpExpr("===", left, right, span) =>
      elaborateEq(env, metaCtx, localCtx, left, right, span).map(_._1)

    case SurfaceExpr.BinaryOpExpr("!==", left, right, span) =>
      for {
        eqRes <- elaborateEq(env, metaCtx, localCtx, left, right, span)
        _ <- requireSymbol(env, "Not", span)
      } yield Term.App(Term.Const("Not"), eqRes._1)

    case other =>
      inferExpr(env, metaCtx, localCtx, other).flatMap { case (term, inferredTy, _) =>
        val normTy = evalToValue(env.kernelEnv, localCtx, metaCtx.zonk(inferredTy, localCtx.depth))
        normTy match {
          case Value.VSort(_) => Right(term)
          case Value.VNeutral(NeutralHead.NConst(m), Nil) if MetaContext.isMeta(m) => Right(term)
          case Value.VInd("Bool", Nil) if env.kernelEnv.inductives.contains("Eq") =>
            comparisonProposition(term).toRight(Diagnostic(Diagnostic.Severity.Error, "E040",
              s"Expected a type expression, found term of type '${Pretty.show(inferredTy, localCtx.names)}'", other.span))
          case _ =>
            Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                "E040",
                s"Expected a type expression, found term of type '${Pretty.show(metaCtx.zonk(inferredTy, localCtx.depth), localCtx.names)}'",
                other.span
              )
            )
        }
      }
  }

  private def elaboratePiChain(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    params: List[ParamBinder],
    body: SurfaceExpr
  ): Either[Diagnostic, Term] = params match {
    case Nil => elaborateType(env, metaCtx, localCtx, body)
    case head :: tail =>
      val domainEither: Either[Diagnostic, Term] = head.typeAnnotation match {
        case Some(ann) => elaborateType(env, metaCtx, localCtx, ann)
        case None      => Right(Term.USort(Sort.Type(0)))
      }
      for {
        dom <- domainEither
        cod <- elaboratePiChain(env, metaCtx, localCtx.push(head.name, dom), tail, body)
      } yield Term.Pi(head.name, dom, cod)
  }

  private def elaborateExists(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    params: List[ParamBinder],
    body: SurfaceExpr,
    span: Span
  ): Either[Diagnostic, Term] = params match {
    case Nil => elaborateType(env, metaCtx, localCtx, body)
    case head :: tail =>
      for {
        _ <- requireSymbol(env, "Exists", span)
        dom <- head.typeAnnotation match {
          case Some(ann) => elaborateType(env, metaCtx, localCtx, ann)
          case None =>
            Left(Diagnostic(Diagnostic.Severity.Error, "E041", s"Exists binder '${head.name}' requires a type annotation", head.span))
        }
        predBody <- elaborateExists(env, metaCtx, localCtx.push(head.name, dom), tail, body, span)
      } yield Term.apps(typeOperator(env, metaCtx, localCtx, "Exists", span, dom), List(dom, Term.Lam(head.name, dom, predBody)))
  }

  /** The type `name` behind an operator, with `argument` as its first type argument. */
  private def typeOperator(env: ElabEnv, metaCtx: MetaContext, localCtx: LocalCtx, name: String, span: Span, argument: Term): Term.Ind = {
    val leveled = env.leveled(name, span)
    val head = new Term.Ind(leveled)
    for (universes <- env.universes; param <- env.kernelEnv.inductives(leveled).params.headOption) {
      universes.written(head, leveled, span)
      universes.argument(head, metaCtx, env.kernelEnv, localCtx, argument, param.ty)
    }
    head
  }

  private def elaborateEq(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    left: SurfaceExpr,
    right: SurfaceExpr,
    span: Span
  ): Either[Diagnostic, (Term, ElabEnv)] = {
    for {
      _ <- requireSymbol(env, "Eq", span)
      lRes <- inferExpr(env, metaCtx, localCtx, left)
      (lTerm, lType, env1) = lRes
      rRes <- checkExpr(env1, metaCtx, localCtx, right, lType)
      (rTerm, env2) = rRes
    } yield (Term.apps(typeOperator(env, metaCtx, localCtx, "Eq", span, lType), List(metaCtx.zonk(lType, localCtx.depth), lTerm, rTerm)), env2)
  }

  def checkExpr(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    expr: SurfaceExpr,
    expectedType: Term
  ): Either[Diagnostic, (Term, ElabEnv)] = {
    val result = checkExprNode(env, metaCtx, localCtx, expr, expectedType)
    if (result.isRight) Instances.solveKnown(env, metaCtx)
    for (positions <- env.positions; (term, _) <- result) positions.record(term, expr.span)
    result
  }

  private def checkExprNode(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    expr: SurfaceExpr,
    expectedType: Term
  ): Either[Diagnostic, (Term, ElabEnv)] = {
    val zonkedExpected = metaCtx.zonk(expectedType, localCtx.depth)
    val expectedVal = evalToValue(env.kernelEnv, localCtx, zonkedExpected)

    expr match {
      // The members of a `given`, in any order.
      case SurfaceExpr.RecordCopyExpr(SurfaceExpr.VarExpr(tautic.syntax.Parser.`givenMembers`, _), members, span) =>
        expectedVal match {
          case Value.VInd(name, args) if env.traits(name) =>
            val wanted = env.recordFields(name)
            val missing = wanted.filterNot(members.map(_._1).contains)
            val unknown = members.map(_._1).filterNot(wanted.contains)
            val repeated = members.map(_._1).diff(wanted)
            if (missing.nonEmpty || unknown.nonEmpty || repeated.nonEmpty) {
              val problems = List("is missing" -> missing, "does not have" -> unknown, "repeats" -> repeated.diff(unknown))
              Left(Diagnostic(Diagnostic.Severity.Error, "E124", problems.collect { case (what, names) if names.nonEmpty =>
                if (what == "does not have") s"'$name' does not have ${names.mkString(", ")}" else s"This given $what ${names.mkString(", ")}" }.mkString(". "), span))
            } else {
              val ind = env.kernelEnv.inductives(name)
              val params = args.map(NbE.quote(env.kernelEnv, localCtx.depth, _, new NbE.Fuel()))
              val ctor = ind.constructors.head
              val ctorType = Term.pis(ind.instantiateFields(ctor, params), Term.shift(Term.apps(Term.Ind(name), params), ctor.arity))
              applyArgsList(env, metaCtx, localCtx, Term.apps(Term.Ctor(name, ctor.name), params), ctorType,
                wanted.map(members.toMap), span).map((term, _, next) => (term, next))
            }
          case _ =>
            Left(Diagnostic(Diagnostic.Severity.Error, "E124",
              s"A given with members needs a trait as its type, found '${Pretty.show(zonkedExpected, localCtx.names)}'", span))
        }

      case SurfaceExpr.HoleExpr(nameOpt, _) if metaCtx.holesAreGoals =>
        Right((metaCtx.freshGoal(localCtx, zonkedExpected, nameOpt), env))

      case SurfaceExpr.HoleExpr(nameOpt, span) =>
        val holeInfo = HoleInfo(nameOpt, span, localCtx, zonkedExpected)
        env.proofTrace.foreach(_.recordHole(span, env,
          ProofState.initial(localCtx, zonkedExpected, label = "?" + nameOpt.getOrElse("_"))))
        if (env.holeCollectionMode) {
          val (envWithSorry, _) = env.ensureSorryAxiom
          val isProp = TypeChecker.inferSort(envWithSorry.kernelEnv, localCtx, zonkedExpected).contains(Sort.Prop)
          val sorryConst = if (isProp) "$sorryProp" else "$sorry"
          Right((Term.App(Term.Const(sorryConst), zonkedExpected), envWithSorry.copy(holes = envWithSorry.holes :+ holeInfo)))
        } else {
          val meta = metaCtx.freshMeta(localCtx.depth, zonkedExpected, nameOpt)
          Right((meta, env.copy(holes = env.holes :+ holeInfo)))
        }

      case SurfaceExpr.SorryExpr(_) =>
        val (envWithSorry, _) = env.ensureSorryAxiom
        val isProp = TypeChecker.inferSort(envWithSorry.kernelEnv, localCtx, zonkedExpected).contains(Sort.Prop)
        val sorryConst = if (isProp) "$sorryProp" else "$sorry"
        Right((Term.App(Term.Const(sorryConst), zonkedExpected), envWithSorry))

      case SurfaceExpr.TacticBlockExpr(tactics, tacticSpan) =>
        val initState = ProofState.initial(localCtx, zonkedExpected, label = "by")
        Tactics.runScript(env, initState, tactics, Some(tacticSpan)).flatMap { case (nextEnv, finalState) =>
          if (!finalState.isSolved) {
            val goalsText = finalState.openGoals.map(_.formatHuman(nextEnv.kernelEnv)).mkString("\n")
            Left(Diagnostic(Diagnostic.Severity.Error, "E020", s"Incomplete tactic proof:\n$goalsText", tacticSpan))
          } else {
            finalState.buildProofTerm
              .left
              .map(msg => Diagnostic(Diagnostic.Severity.Error, "E021", msg, tacticSpan))
              .map(proof => (proof, nextEnv))
          }
        }

      case SurfaceExpr.BlockExpr(stmts, result, _) =>
        elaborateBlock(env, metaCtx, localCtx, stmts, result, Some(zonkedExpected)).map { case (t, _, nextEnv) =>
          (t, nextEnv)
        }

      case SurfaceExpr.IntLitExpr(value, _) if expectedVal == Value.VZType =>
        Right((Term.ZLit(BigInt(value)), env))

      case SurfaceExpr.IntLitExpr(value, span) if expectedVal == BigUIntType => bigUIntLiteral(env, value, span).map(_ -> env)
      case SurfaceExpr.LargeLitExpr(value, span) if expectedVal == BigUIntType => bigUIntLiteral(env, value, span).map(_ -> env)

      case SurfaceExpr.BinaryOpExpr(op @ ("+" | "-" | "*"), left, right, _) if expectedVal == Value.VZType =>
        for {
          (l, env1) <- checkExpr(env, metaCtx, localCtx, left, Term.ZType)
          (r, env2) <- checkExpr(env1, metaCtx, localCtx, right, Term.ZType)
        } yield (Term.ZOp(op match { case "+" => ZPrimOp.Add; case "-" => ZPrimOp.Sub; case _ => ZPrimOp.Mul }, List(l, r)), env2)

      case SurfaceExpr.BinaryOpExpr(op @ ("+" | "-" | "*"), left, right, span) if expectedVal == BigUIntType && Numerals.bare(expr) =>
        val function = SurfaceExpr.VarExpr(op match { case "+" => "add"; case "-" => "sub"; case _ => "mul" }, span)
        elaborateCall(env, metaCtx, localCtx, function, List(left, right), span).map((term, _, next) => (term, next))

      case SurfaceExpr.UnaryOpExpr("-", SurfaceExpr.IntLitExpr(value, _), _) if expectedVal == Value.VZType =>
        Right((Term.ZLit(BigInt(-value)), env))

      // The element type is known, so that `[1, 2]` can be a `List[BigInt]`.
      case SurfaceExpr.ListLitExpr(elements, span) if knownList(env, localCtx, expectedVal) =>
        val list = SurfaceExpr.VarExpr("List", span)
        val cells = elements.foldRight[SurfaceExpr](SurfaceExpr.SelectExpr(list, "Nil", span)) { (elem, tail) =>
          SurfaceExpr.CallExpr(SurfaceExpr.SelectExpr(list, "Cons", span), List(elem, tail), elem.span.merge(tail.span))
        }
        checkExpr(env, metaCtx, localCtx, cells, zonkedExpected)

      case SurfaceExpr.BinaryOpExpr("::", head, tail, span) if knownList(env, localCtx, expectedVal) =>
        val cons = SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr("List", span), "Cons", span)
        checkExpr(env, metaCtx, localCtx, SurfaceExpr.CallExpr(cons, List(head, tail), span), zonkedExpected)

      case SurfaceExpr.BinaryOpExpr("++", left, right, span) if knownList(env, localCtx, expectedVal) && !localCtx.entries.exists(_.name == "append") =>
        for {
          (function, functionType, env1) <- resolveIdentifier(env, metaCtx, localCtx, "append", insertImplicits = true, span)
          _ = functionType match {
            case Term.Pi(_, first, _) => metaCtx.unify(env1.kernelEnv, localCtx, first, zonkedExpected)
            case _                    => ()
          }
          (term, _, env2) <- applyArgsList(env1, metaCtx, localCtx, function, functionType, List(left, right), span)
        } yield (term, env2)

      case SurfaceExpr.VarExpr("refl", span) if isUnboundTermBuiltin(env, localCtx, "refl") =>
        expectedVal match {
          case Value.VInd(eq, List(eqTyVal, lhsVal, rhsVal)) if Universes.base(eq) == "Eq" =>
            val fuel = new NbE.Fuel()
            val eqTyTerm = NbE.quote(env.kernelEnv, localCtx.depth, eqTyVal, fuel)
            val lhsTerm = NbE.quote(env.kernelEnv, localCtx.depth, lhsVal, fuel)
            val rhsTerm = NbE.quote(env.kernelEnv, localCtx.depth, rhsVal, fuel)
            metaCtx.unify(env.kernelEnv, localCtx, lhsTerm, rhsTerm) match {
              case Right(()) =>
                val zonkedTy = metaCtx.zonk(eqTyTerm, localCtx.depth)
                val zonkedLhs = metaCtx.zonk(lhsTerm, localCtx.depth)
                Right((Term.apps(Term.Ctor(eq, "Refl"), List(zonkedTy, zonkedLhs)), env))
              case Left(_) =>
                val normLhs = NbE.normalize(env.kernelEnv, localCtx, metaCtx.zonk(lhsTerm, localCtx.depth))
                val normRhs = NbE.normalize(env.kernelEnv, localCtx, metaCtx.zonk(rhsTerm, localCtx.depth))
                Left(
                  Diagnostic(
                    Diagnostic.Severity.Error,
                    "E058",
                    s"'refl' failed: '${Pretty.show(normLhs, localCtx.names)}' is not definitionally equal to '${Pretty.show(normRhs, localCtx.names)}'",
                    span
                  )
                )
            }
          case _ =>
            Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                "E058",
                s"'refl' expects an equality type ('a === b'), found '${Pretty.show(zonkedExpected, localCtx.names)}'",
                span
              )
            )
        }

      case SurfaceExpr.VarExpr("prove", span) if isUnboundTermBuiltin(env, localCtx, "prove") =>
        Tactics.tryAutoProve(env, localCtx, zonkedExpected, span)

      case SurfaceExpr.VarExpr("verify", span) if isUnboundTermBuiltin(env, localCtx, "verify") =>
        Tactics.tryAutoVerify(env, localCtx, zonkedExpected, span)

      case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr("refine", _), List(valExpr), span)
          if isUnboundTermBuiltin(env, localCtx, "refine") =>
        expectedVal match {
          case Value.VInd("Subset", List(domVal, predVal)) =>
            val fuel = new NbE.Fuel()
            val domTerm = NbE.quote(env.kernelEnv, localCtx.depth, domVal, fuel)
            val predTerm = NbE.quote(env.kernelEnv, localCtx.depth, predVal, fuel)
            for {
              valRes <- checkExpr(env, metaCtx, localCtx, valExpr, domTerm)
              (valTermRaw, env1) = valRes
              valTerm = metaCtx.zonk(valTermRaw, localCtx.depth)
              propGoal = NbE.normalize(env1.kernelEnv, localCtx, Term.App(predTerm, valTerm))
              proofRes <- Tactics.tryAutoProve(env1, zonkLocalCtx(metaCtx, localCtx), propGoal, span).left.map(d =>
                Diagnostic(
                  Diagnostic.Severity.Error,
                  "E068",
                  s"Refinement check failed for 'refine(...)': could not prove '${Pretty.show(propGoal, localCtx.names)}'",
                  span
                )
              )
              (proofTerm, env2) = proofRes
            } yield (Term.apps(Term.Ctor("Subset", "Mk"), List(domTerm, predTerm, valTerm, proofTerm)), env2)
          case _ =>
            Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                "E068",
                s"'refine(...)' expects a refinement type '{ x: T | P(x) }' / 'Subset[T, P]', found '${Pretty.show(zonkedExpected, localCtx.names)}'",
                span
              )
            )
        }

      case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr("refine", _), List(valExpr, proofExpr), span)
          if isUnboundTermBuiltin(env, localCtx, "refine") =>
        expectedVal match {
          case Value.VInd("Subset", List(domVal, predVal)) =>
            val fuel = new NbE.Fuel()
            val domTerm = NbE.quote(env.kernelEnv, localCtx.depth, domVal, fuel)
            val predTerm = NbE.quote(env.kernelEnv, localCtx.depth, predVal, fuel)
            for {
              valRes <- checkExpr(env, metaCtx, localCtx, valExpr, domTerm)
              (valTermRaw, env1) = valRes
              valTerm = metaCtx.zonk(valTermRaw, localCtx.depth)
              propGoal = NbE.normalize(env1.kernelEnv, localCtx, Term.App(predTerm, valTerm))
              proofRes <- checkExpr(env1, metaCtx, localCtx, proofExpr, propGoal)
              (proofTerm, env2) = proofRes
            } yield (Term.apps(Term.Ctor("Subset", "Mk"), List(domTerm, predTerm, valTerm, proofTerm)), env2)
          case _ =>
            Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                "E068",
                s"'refine(val, proof)' expects a refinement type '{ x: T | P(x) }' / 'Subset[T, P]', found '${Pretty.show(zonkedExpected, localCtx.names)}'",
                span
              )
            )
        }

      case SurfaceExpr.IfExpr(cond, thenBranch, elseBranch, span) =>
        val isRefinedOrBoundedTarget = expectedVal match {
          case Value.VInd("Subset" | "Option" | "Int32" | "Int64" | "UInt32" | "UInt64", _) => true
          case Value.VInd(indName, _) =>
            env.kernelEnv.inductives.get(indName).exists(_.constructors.exists(_.fieldIsProp.contains(true)))
          case _ => false
        }
        val isFlowTarget =
          env.kernelEnv.inductives.contains("Eq") &&
            env.kernelEnv.inductives.contains("Bool") &&
            (isRefinedOrBoundedTarget || TypeChecker.inferSort(env.kernelEnv, localCtx, zonkedExpected).contains(Sort.Prop))
        if (isFlowTarget) {
          elaborateFlowSensitiveIf(env, metaCtx, localCtx, cond, thenBranch, elseBranch, zonkedExpected, span)
        } else {
          val desugared = SurfaceExpr.MatchExpr(
            cond,
            None,
            List(
              MatchCase(Pattern.BoolLit(true, span), thenBranch, thenBranch.span),
              MatchCase(Pattern.BoolLit(false, span), elseBranch, elseBranch.span)
            ),
            span
          )
          checkExpr(env, metaCtx, localCtx, desugared, zonkedExpected)
        }

      case matchExpr: SurfaceExpr.MatchExpr =>
        elaborateMatch(env, metaCtx, localCtx, matchExpr, Some(zonkedExpected)).map { case (t, _, nextEnv) =>
          (t, nextEnv)
        }

      case SurfaceExpr.ArrowExpr(params, body, alwaysPi, span) =>
        expectedVal match {
          case Value.VSort(_) =>
            elaborateType(env, metaCtx, localCtx, expr).map(t => (t, env))

          case Value.VPi(_, _, _) if !alwaysPi =>
            elaborateLamAgainstPi(env, metaCtx, localCtx, params, body, zonkedExpected, span)

          case _ =>
            // Fallback: bidirectional constructor inference for parameterized inductives (Option, List, Result, Pair, StepOut, etc.)
            tryCheckParameterizedCtor(env, metaCtx, localCtx, expr, expectedVal, zonkedExpected) match {
              case Some(res) => res
              case None      => inferAndUnify(env, metaCtx, localCtx, expr, zonkedExpected)
            }
        }

      case _ =>
        tryCheckParameterizedCtor(env, metaCtx, localCtx, expr, expectedVal, zonkedExpected) match {
          case Some(res) => res
          case None      => inferAndUnify(env, metaCtx, localCtx, expr, zonkedExpected)
        }
    }
  }

  /** Is a list expected whose element type has no unknown part? */
  private def knownList(env: ElabEnv, localCtx: LocalCtx, expected: Value): Boolean = expected match {
    case Value.VInd(name, List(element)) =>
      Universes.base(name) == "List" &&
        !MetaContext.mentionsMeta(NbE.quote(env.kernelEnv, localCtx.depth, element, new NbE.Fuel()))
    case _ => false
  }

  /**
   * Bidirectional constructor inference: when expected type is `Ind[T1, ..., Tk]`,
   * allow omitting explicit type parameters on `Ind.Ctor(...)`, `Ctor(...)`, or record `Ind(...)`.
   */
  private def tryCheckParameterizedCtor(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    expr: SurfaceExpr,
    expectedVal: Value,
    zonkedExpected: Term
  ): Option[Either[Diagnostic, (Term, ElabEnv)]] = {
    expectedVal match {
      case Value.VInd(indName, allArgs) =>
        env.kernelEnv.inductives.get(indName).flatMap { ind =>
          if (ind.numParams <= 0 || allArgs.length < ind.numParams) None
          else {
            val matched: Option[(CtorEntry, List[SurfaceExpr], Span)] = expr match {
              case SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr(q, _), ctorName, sp) if q == Universes.base(indName) =>
                ind.ctor(ctorName).filter(_.arity == 0).map(c => (c, Nil, sp))
              case SurfaceExpr.CallExpr(SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr(q, _), ctorName, _), args, sp)
                  if q == Universes.base(indName) =>
                ind.ctor(ctorName).filter(_.arity == args.length).map(c => (c, args, sp))
              case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(cls, _), args, sp)
                  if cls == Universes.base(indName) && env.recordFields.contains(indName) =>
                ind.ctor("Mk").filter(_.arity == args.length).map(c => (c, args, sp))
              case SurfaceExpr.VarExpr(ctorName, sp) if isUnboundTermBuiltin(env, localCtx, ctorName) =>
                ind.ctor(ctorName).filter(_.arity == 0).map(c => (c, Nil, sp))
              case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(ctorName, _), args, sp)
                  if isUnboundTermBuiltin(env, localCtx, ctorName) =>
                ind.ctor(ctorName).filter(_.arity == args.length).map(c => (c, args, sp))
              case _ => None
            }

            matched.map { case (ctor, valArgs, sp) =>
              val fuel = new NbE.Fuel()
              val paramTerms = allArgs.take(ind.numParams).map(NbE.quote(env.kernelEnv, localCtx.depth, _, fuel))
              val baseCtor = Term.apps(Term.Ctor(indName, ctor.name), paramTerms)
              val instFields = ind.instantiateFields(ctor, paramTerms)
              val instIndices = ind.instantiateResultIndices(ctor, paramTerms)
              val retParamTerms = paramTerms.map(Term.shift(_, ctor.arity))
              val ctorAppliedTy = Term.pis(instFields, Term.apps(Term.Ind(indName), retParamTerms ++ instIndices))
              applyArgsList(env, metaCtx, localCtx, baseCtor, ctorAppliedTy, valArgs, sp).flatMap {
                case (fullTerm, fullTy, env1) =>
                  metaCtx.unify(env1.kernelEnv, localCtx, fullTy, zonkedExpected, allowSubtyping = true) match {
                    case Right(()) => Right((fullTerm, env1))
                    case Left(_) =>
                      val normExp = NbE.normalize(env1.kernelEnv, localCtx, metaCtx.zonk(zonkedExpected, localCtx.depth))
                      val normInf = NbE.normalize(env1.kernelEnv, localCtx, metaCtx.zonk(fullTy, localCtx.depth))
                      val error = Diagnostic(
                        Diagnostic.Severity.Error,
                        "E042",
                        "Type mismatch",
                        sp,
                        expected = Some(tautic.ai.AiDiagnostics.compactShow(normExp, localCtx.names)),
                        found = Some(tautic.ai.AiDiagnostics.compactShow(normInf, localCtx.names))
                      )
                      env1.universes.foreach(_.mismatch(error, fullTerm, normExp, normInf))
                      Left(error)
                  }
              }
            }
          }
        }
      case _ => None
    }
  }

  // Use the same comparison-to-proposition coercion in types and in Prop arguments.
  private def comparisonProposition(term: Term): Option[Term] = term match {
    case Term.ZOp(op, _) if op.returnsBool =>
      Some(Term.apps(Term.Ind("Eq"), List(Term.Ind("Bool"), term, Term.Ctor("Bool", "True"))))
    case Term.App(Term.Const("notBool"), inner @ Term.ZOp(op, _)) if op.returnsBool =>
      Some(Term.apps(Term.Ind("Eq"), List(Term.Ind("Bool"), inner, Term.Ctor("Bool", "False"))))
    case _ => None
  }

  private def inferAndUnify(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    expr: SurfaceExpr,
    expectedType: Term
  ): Either[Diagnostic, (Term, ElabEnv)] = {
    val inferred = expr match {
      case SurfaceExpr.CallExpr(f @ SurfaceExpr.VarExpr(n, _), args, at)
          if env.implicitParamCounts.getOrElse(n, 0) > 0 && !localCtx.entries.exists(_.name == n) =>
        evalToValue(env.kernelEnv, localCtx, expectedType) match {
          case Value.VInd("Eff", List(row, _)) =>
            elaborateCall(env, metaCtx, localCtx, f, args, at,
              Some(NbE.quote(env.kernelEnv, localCtx.depth, row, new NbE.Fuel())), Some(expectedType))
          case _ => inferExpr(env, metaCtx, localCtx, expr, Some(expectedType))
        }
      case _ => inferExpr(env, metaCtx, localCtx, expr, Some(expectedType))
    }
    inferred.flatMap { case (term, inferredType, nextEnv) =>
      if (expectedType == Term.USort(Sort.Prop) && inferredType == Term.Ind("Bool") &&
          nextEnv.kernelEnv.inductives.contains("Eq"))
        comparisonProposition(term).map(p => (p, nextEnv)).toRight(Diagnostic(
          Diagnostic.Severity.Error, "E042", "Expected a proposition, found Bool", expr.span))
      else metaCtx.unify(nextEnv.kernelEnv, localCtx, inferredType, expectedType, allowSubtyping = true) match {
        case Right(()) => Right((term, nextEnv))
        case Left(_) =>
          val zonkedExp = metaCtx.zonk(expectedType, localCtx.depth)
          val zonkedInf = metaCtx.zonk(inferredType, localCtx.depth)
          val normExp = NbE.normalize(nextEnv.kernelEnv, localCtx, zonkedExp)
          val normInf = NbE.normalize(nextEnv.kernelEnv, localCtx, zonkedInf)
          val expCompact = tautic.ai.AiDiagnostics.compactShow(normExp, localCtx.names, 360)
          val infCompact = tautic.ai.AiDiagnostics.compactShow(normInf, localCtx.names, 360)
          val diffOpt = tautic.ai.AiDiagnostics.minimalDiff(normExp, normInf, localCtx.names)
          val diffHint = diffOpt.map {
            case ("Float64", "BigInt" | "BigUInt") => "Write a literal with a point, such as '2.0', or convert a BigInt with 'floatOf(n)'"
            case ("BigInt", "BigUInt") if normExp == Term.ZType => "Convert the BigUInt with 'bigUIntToBigInt(n)' from the module BigUInt"
            case (ed, fd) => s"First difference: expected '$ed' vs found '$fd'"
          }
          val aiJson = diffOpt.map { case (ed, fd) =>
            Json.obj(
              "diffExpected" -> Json.Str(ed),
              "diffFound" -> Json.Str(fd)
            )
          }
          val error = Diagnostic(
            Diagnostic.Severity.Error,
            "E042",
            "Type mismatch",
            expr.span,
            hint = diffHint,
            expected = Some(expCompact),
            found = Some(infCompact),
            aiPayload = aiJson
          )
          nextEnv.universes.foreach(_.mismatch(error, term, normExp, normInf))
          Left(error)
      }
    }
  }

  /** Whether a function of one pair is wanted here, so that `(k, v) => …` names its two parts. */
  private def takesPair(env: ElabEnv, metaCtx: MetaContext, localCtx: LocalCtx, expected: Term): Boolean =
    NbE.normalize(env.kernelEnv, localCtx, metaCtx.zonk(expected, localCtx.depth)) match {
      case Term.Pi(_, domain, codomain) =>
        !codomain.isInstanceOf[Term.Pi] && (Term.splitApps(domain)._1 match {
          case Term.Ind(name) => Universes.base(name) == "Pair"
          case _ => false
        })
      case _ => false
    }

  private def elaborateLamAgainstPi(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    params: List[ParamBinder],
    body: SurfaceExpr,
    expectedType: Term,
    span: Span
  ): Either[Diagnostic, (Term, ElabEnv)] = params match {
    case Nil => checkExpr(env, metaCtx, localCtx, body, expectedType)
    case List(first, second) if List(first, second).forall(p => p.typeAnnotation.isEmpty && !p.isBareArrowLeft) &&
        takesPair(env, metaCtx, localCtx, expectedType) =>
      def part(p: ParamBinder) = if (p.name == "_") Pattern.Wildcard(p.span) else Pattern.Var(p.name, p.span)
      val at = first.span.merge(second.span)
      val parts = MatchCase(Pattern.Ctor(Some("Pair"), "Mk", List(part(first), part(second)), at), body, at.merge(body.span))
      elaborateLamAgainstPi(env, metaCtx, localCtx, List(ParamBinder("_pair", None, at)),
        SurfaceExpr.MatchExpr(SurfaceExpr.VarExpr("_pair", at), None, List(parts), span), expectedType, span)
    case head :: tail =>
      val fuel = new NbE.Fuel()
      val evalEnv = NbE.buildEvalEnv(env.kernelEnv, localCtx, fuel)
      NbE.evaluate(env.kernelEnv, evalEnv, metaCtx.zonk(expectedType, localCtx.depth), fuel) match {
        case Value.VPi(piName, piDomVal, piCodClosure) =>
          val piDomTerm = NbE.quote(env.kernelEnv, localCtx.depth, piDomVal, fuel)
          // Handle bare `x => body` parsed as `ParamBinder("_", Some(VarExpr("x")), isBareArrowLeft = true)`
          // without misinterpreting an explicit `(_: BigUInt) => body` wildcard annotation.
          val (binderName, explicitAnn) =
            if (head.isBareArrowLeft && head.name == "_") {
              head.typeAnnotation match {
                case Some(SurfaceExpr.VarExpr(varName, _)) => (varName, None)
                case other                                 => (piName, other)
              }
            } else (head.name, head.typeAnnotation)

          val domainChecked: Either[Diagnostic, Term] = explicitAnn match {
            case Some(ann) =>
              elaborateType(env, metaCtx, localCtx, ann).flatMap { annTerm =>
                metaCtx.unify(env.kernelEnv, localCtx, annTerm, piDomTerm) match {
                  case Right(()) => Right(annTerm)
                  case Left(err) => Left(Diagnostic(Diagnostic.Severity.Error, "E043", s"Lambda parameter type mismatch: $err", ann.span))
                }
              }
            case None => Right(piDomTerm)
          }

          for {
            domTerm <- domainChecked
            freshVar = Value.VNeutral(NeutralHead.NVar(localCtx.depth), Nil)
            codVal = NbE.applyClosure(env.kernelEnv, piCodClosure, freshVar, fuel)
            codTerm = NbE.quote(env.kernelEnv, localCtx.depth + 1, codVal, fuel)
            res <- elaborateLamAgainstPi(env, metaCtx, localCtx.push(binderName, domTerm), tail, body, codTerm, span)
            (bodyTerm, nextEnv) = res
          } yield (Term.Lam(binderName, domTerm, bodyTerm), nextEnv)

        case other =>
          val quoted = NbE.quote(env.kernelEnv, localCtx.depth, other, fuel)
          Left(
            Diagnostic(
              Diagnostic.Severity.Error,
              "E044",
              s"Lambda expression cannot have non-function type '${Pretty.show(quoted, localCtx.names)}'",
              span
            )
          )
      }
  }

  /** `expected` is a hint for calls: the type that the result has to have, if it is known. The caller still compares the types. */
  def inferExpr(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    expr: SurfaceExpr,
    expected: Option[Term] = None
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    val result = inferExprNode(env, metaCtx, localCtx, expr, expected)
    Instances.locate(metaCtx, expr.span)
    if (result.isRight) Instances.solveKnown(env, metaCtx)
    for (positions <- env.positions; (term, _, _) <- result) positions.record(term, expr.span)
    result
  }

  private val BigUIntType = Value.VInd("BigUInt", Nil)

  private def bigUIntLiteral(env: ElabEnv, value: BigInt, span: Span): Either[Diagnostic, Term] =
    if (!env.kernelEnv.inductives.contains("BigUInt"))
      Left(Diagnostic(Diagnostic.Severity.Error, "E050", s"Integer literal '$value' requires 'BigUInt' to be in scope", span))
    else if (value > LargestUnaryLiteral && env.kernelEnv.contains("bigUIntLiteral")) Right(Pretty.LargeNumber(value))
    else if (value > LargestUnaryLiteral)
      Left(Diagnostic(Diagnostic.Severity.Error, "E050", s"The literal '$value' is too large for this BigUInt, which is not that of the library", span,
        hint = Some(s"Write '${value}z' for a BigInt, or name the type that the literal should have")))
    else Right((0 until value.toInt).foldLeft[Term](Term.Ctor("BigUInt", "Zero"))((n, _) => Term.App(Term.Ctor("BigUInt", "Succ"), n)))

  private def inferExprNode(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    expr: SurfaceExpr,
    expected: Option[Term]
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = expr match {
    case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(form @ ("tasks:job" | "tasks:parallel" | "tasks:add" | "tasks:checked"), _), args, span) =>
      TaskElaboration.infer(env, metaCtx, localCtx, form, args, span)

    case SurfaceExpr.SortExpr(true, _, _) =>
      Right((Term.USort(Sort.Prop), Term.USort(Sort.Type(0)), env))

    case SurfaceExpr.SortExpr(false, level, _) =>
      Right((Term.USort(Sort.Type(level)), Term.USort(Sort.Type(level + 1)), env))

    // Nothing around the number asks for a `BigUInt`.
    case SurfaceExpr.IntLitExpr(value, _) =>
      Right((Term.ZLit(BigInt(value)), Term.ZType, env))

    case SurfaceExpr.LargeLitExpr(value, _) =>
      Right((Term.ZLit(value), Term.ZType, env))

    case SurfaceExpr.ZLitExpr(value, _) =>
      Right((Term.ZLit(value), Term.ZType, env))

    case SurfaceExpr.StrLitExpr(value, _) =>
      Right((Term.StrLit(value), Term.StrType, env))

    case SurfaceExpr.InterpStrExpr(parts, span) =>
      elaborateInterpString(env, metaCtx, localCtx, parts, span)

    case SurfaceExpr.RecordCopyExpr(receiver, updates, span) =>
      def isPlace(e: SurfaceExpr): Boolean = e match {
        case SurfaceExpr.SelectExpr(inner, _, _) => isPlace(inner)
        case _ => e.isInstanceOf[SurfaceExpr.VarExpr]
      }
      if (isPlace(receiver)) elaborateRecordCopy(env, metaCtx, localCtx, receiver, updates, span)
      else {
        // The copy reads several fields, but the receiver is computed only once.
        val name = Iterator.iterate("copied")(_ + "1").find(n => !DiagnosticLog.mentions(updates, _ == n)).get
        val copy = SurfaceExpr.RecordCopyExpr(SurfaceExpr.VarExpr(name, receiver.span), updates, span)
        inferExpr(env, metaCtx, localCtx,
          SurfaceExpr.BlockExpr(List(BlockStatement.LocalVal(name, None, receiver, receiver.span)), copy, span))
      }

    case SurfaceExpr.BoolLitExpr(value, span) =>
      if (!env.kernelEnv.inductives.contains("Bool")) {
        Left(Diagnostic(Diagnostic.Severity.Error, "E051", s"Boolean literal '$value' requires 'Bool' to be in scope", span))
      } else {
        val ctor = if (value) "True" else "False"
        Right((Term.Ctor("Bool", ctor), Term.Ind("Bool"), env))
      }

    case SurfaceExpr.ListLitExpr(elements, span) =>
      if (!env.kernelEnv.inductives.contains("List")) {
        Left(Diagnostic(Diagnostic.Severity.Error, "E056", "List literal '[...]' requires 'List' to be in scope (try 'import List.*')", span))
      } else {
        val desugared = elements.foldRight[SurfaceExpr](
          SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr("List", span), "Nil", span)
        ) { (elem, tail) =>
          SurfaceExpr.BinaryOpExpr("::", elem, tail, elem.span.merge(tail.span))
        }
        inferExpr(env, metaCtx, localCtx, desugared)
      }

    case SurfaceExpr.CalcExpr(start, steps, span) =>
      elaborateCalc(env, metaCtx, localCtx, start, steps, span)

    case SurfaceExpr.HoleExpr(nameOpt, _) if metaCtx.holesAreGoals =>
      val tyMeta = metaCtx.freshMeta(localCtx.depth, Term.USort(Sort.Type(0)), Some("holeType"))
      Right((metaCtx.freshGoal(localCtx, tyMeta, nameOpt), tyMeta, env))

    case SurfaceExpr.HoleExpr(nameOpt, span) =>
      val tyMeta = metaCtx.freshMeta(localCtx.depth, Term.USort(Sort.Type(0)), Some("holeType"))
      val termMeta = metaCtx.freshMeta(localCtx.depth, tyMeta, nameOpt)
      val holeInfo = HoleInfo(nameOpt, span, localCtx, tyMeta)
      Right((termMeta, tyMeta, env.copy(holes = env.holes :+ holeInfo)))

    case SurfaceExpr.SorryExpr(_) =>
      val (envWithSorry, sorryConst) = env.ensureSorryAxiom
      val tyMeta = metaCtx.freshMeta(localCtx.depth, Term.USort(Sort.Type(0)), Some("sorryType"))
      Right((Term.App(Term.Const(sorryConst), tyMeta), tyMeta, envWithSorry))

    case SurfaceExpr.AscribeExpr(inner, expectedTyExpr, _) =>
      for {
        ty <- elaborateType(env, metaCtx, localCtx, expectedTyExpr)
        res <- checkExpr(env, metaCtx, localCtx, inner, ty)
      } yield (res._1, ty, res._2)

    case read if metaCtx.readAlready(read).nonEmpty =>
      metaCtx.readAlready(read).map((term, ty) => (term, ty, env)).toRight(Diagnostic(Diagnostic.Severity.Error, "E061", "Unknown value", read.span))

    case SurfaceExpr.VarExpr(name, span) =>
      resolveIdentifier(env, metaCtx, localCtx, name, insertImplicits = true, span)

    case SurfaceExpr.SelectExpr(receiver, member, span) =>
      elaborateSelect(env, metaCtx, localCtx, receiver, member, insertImplicits = true, span)

    case SurfaceExpr.TypeAppExpr(callee, typeArgs, span) =>
      elaborateTypeApp(env, metaCtx, localCtx, callee, typeArgs, span)

    case SurfaceExpr.UsingExpr(callee, values, span) =>
      val before = metaCtx.wanted
      inferExprNode(env, metaCtx, localCtx, withoutModule(env, localCtx, callee), None).flatMap { (term, ty, start) =>
        val open = metaCtx.wanted.take(metaCtx.wanted.length - before.length).reverse
        if (open.length != values.length)
          Left(Diagnostic(Diagnostic.Severity.Error, "E125", s"${open.length} 'using' parameter(s) expected, but ${values.length} given", span))
        else values.zip(open).foldLeft[Either[Diagnostic, ElabEnv]](Right(start)) { case (done, (value, (id, _))) =>
          for {
            current <- done
            goal = metaCtx.zonk(metaCtx.getEntry(id).get.expectedType, localCtx.depth)
            (found, next) <- checkExpr(current, metaCtx, localCtx, value, goal).left.map { error =>
              env.universes.foreach(_.argumentFailed(error, term))
              error
            }
            _ <- metaCtx.unify(next.kernelEnv, localCtx, Term.Const(MetaContext.metaName(id)), found)
              .left.map(_ => Diagnostic(Diagnostic.Severity.Error, "E125", "This value does not fit the 'using' parameter", value.span))
          } yield {
            metaCtx.wanted = metaCtx.wanted.filterNot(_._1 == id)
            next
          }
        }.map(last => (metaCtx.zonk(term, localCtx.depth), metaCtx.zonk(ty, localCtx.depth), last))
      }

    case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr("sym", _), List(eqExpr), span)
        if isUnboundTermBuiltin(env, localCtx, "sym") =>
      elaborateTermSym(env, metaCtx, localCtx, eqExpr, span)

    case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr("trans", _), List(eq1Expr, eq2Expr), span)
        if isUnboundTermBuiltin(env, localCtx, "trans") =>
      elaborateTermTrans(env, metaCtx, localCtx, eq1Expr, eq2Expr, span)

    case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr("cong", _), List(fnExpr, eqExpr), span)
        if isUnboundTermBuiltin(env, localCtx, "cong") =>
      elaborateTermCong(env, metaCtx, localCtx, fnExpr, eqExpr, span)

    case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(name, _), args, span)
        if primitives.get(name).exists(_.params.length == args.length) && isUnboundTermBuiltin(env, localCtx, name) =>
      val primitive = primitives(name)
      val start: Either[Diagnostic, (List[Term], ElabEnv)] = primitive.scope(env, span).map(_ => (Nil, env))
      args.zip(primitive.params).foldLeft(start) { case (done, (arg, ty)) =>
        done.flatMap((terms, current) =>
          checkExpr(current, metaCtx, localCtx, arg, ty).map((term, next) => (terms :+ term, next)))
      }.map((terms, last) => (primitive.build(terms), primitive.result, last))

    case SurfaceExpr.CallExpr(callee, args, span) =>
      elaborateCall(env, metaCtx, localCtx, callee, args, span, expected = expected)

    case SurfaceExpr.UnaryOpExpr(op, operand, span) =>
      op match {
        case "!" => elaborateCall(env, metaCtx, localCtx, SurfaceExpr.VarExpr("notBool", span), List(operand), span)
        case "-" =>
          operand match {
            case SurfaceExpr.IntLitExpr(n, _) => Right((Term.ZLit(BigInt(-n)), Term.ZType, env))
            case SurfaceExpr.ZLitExpr(n, _)   => Right((Term.ZLit(-n), Term.ZType, env))
            case SurfaceExpr.LargeLitExpr(n, _) => Right((Term.ZLit(-n), Term.ZType, env))
            case _ if isFloatOperand(env, localCtx, operand) =>
              elaborateCall(env, metaCtx, localCtx, SurfaceExpr.VarExpr("floatNegate", span), List(operand), span)
            case _ =>
              checkExpr(env, metaCtx, localCtx, operand, Term.ZType).map { case (t, env1) =>
                (Term.ZOp(ZPrimOp.Neg, List(t)), Term.ZType, env1)
              }
          }
        case "~" =>
          for {
            p <- elaborateType(env, metaCtx, localCtx, operand)
            _ <- requireSymbol(env, "Not", span)
          } yield (Term.App(Term.Const("Not"), p), Term.USort(Sort.Prop), env)
        case other =>
          Left(Diagnostic(Diagnostic.Severity.Error, "E052", s"Unknown unary operator '$other'", span))
      }

    case SurfaceExpr.BinaryOpExpr(op, left, right, span) if Methods.ofOperator(op).exists(name =>
        env.methods.keysIterator.exists(_._2 == name) && operandType(env, localCtx, left).exists(ty => env.methods.contains((ty, name)))) =>
      inferExpr(env, metaCtx, localCtx, SurfaceExpr.CallExpr(SurfaceExpr.SelectExpr(left, Methods.ofOperator(op).get, span), List(right), span))

    case SurfaceExpr.BinaryOpExpr(op, left, right, span) =>
      op match {
        case "===" =>
          elaborateEq(env, metaCtx, localCtx, left, right, span).map { case (t, e) => (t, Term.USort(Sort.Prop), e) }
        case "!==" =>
          for {
            eqRes <- elaborateEq(env, metaCtx, localCtx, left, right, span)
            _ <- requireSymbol(eqRes._2, "Not", span)
          } yield (Term.App(Term.Const("Not"), eqRes._1), Term.USort(Sort.Prop), eqRes._2)
        case "/\\" =>
          for {
            l <- elaborateType(env, metaCtx, localCtx, left)
            r <- elaborateType(env, metaCtx, localCtx, right)
            _ <- requireSymbol(env, "And", span)
          } yield (Term.apps(Term.Ind("And"), List(l, r)), Term.USort(Sort.Prop), env)
        case "\\/" =>
          for {
            l <- elaborateType(env, metaCtx, localCtx, left)
            r <- elaborateType(env, metaCtx, localCtx, right)
            _ <- requireSymbol(env, "Or", span)
          } yield (Term.apps(Term.Ind("Or"), List(l, r)), Term.USort(Sort.Prop), env)
        case "+" if isStrOperandHint(env, metaCtx, localCtx, left) =>
          inferExpr(env, metaCtx, localCtx, SurfaceExpr.BinaryOpExpr("++", left, right, span))
        case "+"  => elaborateNumOp(env, metaCtx, localCtx, left, right, "add", ZPrimOp.Add, flip = false, invert = false, span)
        case "-"  => elaborateNumOp(env, metaCtx, localCtx, left, right, "sub", ZPrimOp.Sub, flip = false, invert = false, span)
        case "*"  => elaborateNumOp(env, metaCtx, localCtx, left, right, "mul", ZPrimOp.Mul, flip = false, invert = false, span)
        case "/" if isFloatOperand(env, localCtx, left) || isFloatOperand(env, localCtx, right) =>
          elaborateCall(env, metaCtx, localCtx, SurfaceExpr.VarExpr("floatDiv", span), List(left, right), span)
        case "/"  =>
          for {
            r1 <- checkExpr(env, metaCtx, localCtx, left, Term.ZType)
            (lTerm, env1) = r1
            r2 <- checkExpr(env1, metaCtx, localCtx, right, Term.ZType)
            (rTerm, env2) = r2
          } yield (Term.ZOp(ZPrimOp.Div, List(lTerm, rTerm)), Term.ZType, env2)
        case "%"  =>
          for {
            r1 <- checkExpr(env, metaCtx, localCtx, left, Term.ZType)
            (lTerm, env1) = r1
            r2 <- checkExpr(env1, metaCtx, localCtx, right, Term.ZType)
            (rTerm, env2) = r2
          } yield (Term.ZOp(ZPrimOp.Rem, List(lTerm, rTerm)), Term.ZType, env2)
        case "&&" => elaborateCall(env, metaCtx, localCtx, SurfaceExpr.VarExpr("andBool", span), List(left, right), span)
        case "||" => elaborateCall(env, metaCtx, localCtx, SurfaceExpr.VarExpr("orBool", span), List(left, right), span)
        case "==" =>
          if (isStrOperandHint(env, metaCtx, localCtx, left) || isStrOperandHint(env, metaCtx, localCtx, right)) {
            for {
              _ <- requireSymbol(env, "Bool", span)
              r1 <- checkExpr(env, metaCtx, localCtx, left, Term.StrType)
              (lTerm, env1) = r1
              r2 <- checkExpr(env1, metaCtx, localCtx, right, Term.StrType)
              (rTerm, env2) = r2
            } yield (Term.StrOp(StrPrimOp.Eq, List(lTerm, rTerm)), Term.Ind("Bool"), env2)
          } else {
            elaborateNumOp(env, metaCtx, localCtx, left, right, "beq", ZPrimOp.Eq, flip = false, invert = false, span)
          }
        case "!=" =>
          if (isStrOperandHint(env, metaCtx, localCtx, left) || isStrOperandHint(env, metaCtx, localCtx, right)) {
            for {
              _ <- requireSymbol(env, "Bool", span)
              _ <- requireSymbol(env, "notBool", span)
              r1 <- checkExpr(env, metaCtx, localCtx, left, Term.StrType)
              (lTerm, env1) = r1
              r2 <- checkExpr(env1, metaCtx, localCtx, right, Term.StrType)
              (rTerm, env2) = r2
            } yield (Term.App(Term.Const("notBool"), Term.StrOp(StrPrimOp.Eq, List(lTerm, rTerm))), Term.Ind("Bool"), env2)
          } else {
            elaborateNumOp(env, metaCtx, localCtx, left, right, "beq", ZPrimOp.Eq, flip = false, invert = true, span)
          }
        case "<=" => elaborateNumOp(env, metaCtx, localCtx, left, right, "ble", ZPrimOp.Le, flip = false, invert = false, span)
        case "<"  => elaborateNumOp(env, metaCtx, localCtx, left, right, "blt", ZPrimOp.Lt, flip = false, invert = false, span)
        case ">=" => elaborateNumOp(env, metaCtx, localCtx, left, right, "ble", ZPrimOp.Le, flip = true, invert = false, span)
        case ">"  => elaborateNumOp(env, metaCtx, localCtx, left, right, "blt", ZPrimOp.Lt, flip = true, invert = false, span)
        case "::" =>
          val consRef = SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr("List", span), "Cons", span)
          elaborateCall(env, metaCtx, localCtx, consRef, List(left, right), span)
        case "++" =>
          if (isStrOperandHint(env, metaCtx, localCtx, left) || isStrOperandHint(env, metaCtx, localCtx, right)) {
            for {
              r1 <- checkExpr(env, metaCtx, localCtx, left, Term.StrType)
              (lTerm, env1) = r1
              r2 <- checkExpr(env1, metaCtx, localCtx, right, Term.StrType)
              (rTerm, env2) = r2
            } yield (Term.StrOp(StrPrimOp.Concat, List(lTerm, rTerm)), Term.StrType, env2)
          } else {
            elaborateCall(env, metaCtx, localCtx, SurfaceExpr.VarExpr("append", span), List(left, right), span)
          }
        case other =>
          Left(Diagnostic(Diagnostic.Severity.Error, "E053", s"Unknown binary operator '$other'", span))
      }

    // `x => body` looks like a function type. It is a function if `x` is no type.
    case SurfaceExpr.ArrowExpr(List(ParamBinder("_", Some(x @ SurfaceExpr.VarExpr(name, _)), at, true, _)), body, false, span)
        if elaborateType(env, metaCtx, localCtx, x).isLeft =>
      elaborateTypedLam(env, metaCtx, localCtx, List(ParamBinder(name, None, at)), body, span)

    case SurfaceExpr.ArrowExpr(params, body, alwaysPi, span) =>
      if (alwaysPi || params.forall(_.name == "_")) {
        elaboratePiChain(env, metaCtx, localCtx, params, body).flatMap { piTerm =>
          TypeChecker.infer(env.kernelEnv, localCtx, metaCtx.zonk(piTerm, localCtx.depth)) match {
            case Right(sortTerm) => Right((piTerm, sortTerm, env))
            case Left(_)         => Right((piTerm, Term.USort(Sort.Type(0)), env))
          }
        }
      } else {
        // Explicit typed lambda `(x: A) => body`
        elaborateTypedLam(env, metaCtx, localCtx, params, body, span)
      }

    case SurfaceExpr.ExistsExpr(params, body, span) =>
      elaborateExists(env, metaCtx, localCtx, params, body, span).map(t => (t, Term.USort(Sort.Prop), env))

    case SurfaceExpr.RefinementExpr(binderName, baseType, pred, span) =>
      for {
        _ <- requireSymbol(env, "Subset", span)
        dom <- elaborateType(env, metaCtx, localCtx, baseType)
        predBody <- elaborateType(env, metaCtx, localCtx.push(binderName, dom), pred)
      } yield (Term.apps(Term.Ind("Subset"), List(dom, Term.Lam(binderName, dom, predBody))), Term.USort(Sort.Type(0)), env)

    case SurfaceExpr.EffectTypeExpr(resultType, effects, span) =>
      for {
        _ <- requireSymbol(env, "Eff", span)
        resTy <- elaborateType(env, metaCtx, localCtx, resultType)
        rowTy <- effects match {
          case Nil =>
            requireSymbol(env, "Pure", span).map(_ => Term.Ind("Pure"))
          case List(single) =>
            elaborateType(env, metaCtx, localCtx, single)
          case many =>
            for {
              _ <- requireSymbol(env, "EffAdd", span)
              effTerms <- many.foldRight[Either[Diagnostic, List[Term]]](Right(Nil)) { (e, accEither) =>
                for {
                  acc <- accEither
                  et  <- elaborateType(env, metaCtx, localCtx, e)
                } yield et :: acc
              }
            } yield effTerms.reduceRight((l, r) => Term.apps(Term.Ind("EffAdd"), List(l, r)))
        }
      } yield (Term.apps(Term.Ind("Eff"), List(rowTy, resTy)), Term.USort(Sort.Type(0)), env)

    case SurfaceExpr.BlockExpr(stmts, result, _) =>
      elaborateBlock(env, metaCtx, localCtx, stmts, result, None)

    case SurfaceExpr.IfExpr(cond, thenBranch, elseBranch, span) =>
      val desugared = new SurfaceExpr.MatchExpr(
        cond,
        None,
        List(
          MatchCase(Pattern.BoolLit(true, span), thenBranch, thenBranch.span),
          MatchCase(Pattern.BoolLit(false, span), elseBranch, elseBranch.span)
        ),
        span
      )
      elaborateMatch(env, metaCtx, localCtx, desugared, None)

    case matchExpr: SurfaceExpr.MatchExpr =>
      elaborateMatch(env, metaCtx, localCtx, matchExpr, None)

    case SurfaceExpr.TacticBlockExpr(_, span) =>
      Left(Diagnostic(Diagnostic.Severity.Error, "E054", "Tactic block 'by { ... }' requires a known expected type (e.g. a property return type)", span))
  }

  private def elaborateTypedLam(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    params: List[ParamBinder],
    body: SurfaceExpr,
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = params match {
    case Nil => inferExpr(env, metaCtx, localCtx, body)
    case head :: tail =>
      val domEither: Either[Diagnostic, Term] = head.typeAnnotation match {
        case Some(ann) => elaborateType(env, metaCtx, localCtx, ann)
        case None => Right(metaCtx.freshMeta(localCtx.depth, Term.USort(Sort.Type(0)), Some(head.name)))
      }
      for {
        dom <- domEither
        res <- elaborateTypedLam(env, metaCtx, localCtx.push(head.name, dom), tail, body, span)
        (bodyTerm, bodyType, nextEnv) = res
      } yield (Term.Lam(head.name, dom, bodyTerm), Term.Pi(head.name, dom, bodyType), nextEnv)
  }

  private def elaborateBlock(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    stmts: List[BlockStatement],
    result: SurfaceExpr,
    expectedType: Option[Term]
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = stmts match {
    case Nil =>
      expectedType match {
        case Some(exp) => checkExpr(env, metaCtx, localCtx, result, exp).map { case (t, e) => (t, exp, e) }
        case None      => inferExpr(env, metaCtx, localCtx, result)
      }

    case BlockStatement.LocalVal(name, typeAnn, valueExpr, span) :: rest =>
      val valRes: Either[Diagnostic, (Term, Term, ElabEnv)] = typeAnn match {
        case Some(ann) =>
          for {
            ty <- elaborateType(env, metaCtx, localCtx, ann)
            res <- checkExpr(env, metaCtx, localCtx, valueExpr, ty)
          } yield (res._1, ty, res._2)
        case None =>
          inferExpr(env, metaCtx, localCtx, valueExpr)
      }
      for {
        (valTerm, valType, env1) <- valRes
        zValType = metaCtx.zonk(valType, localCtx.depth)
        zValTerm = metaCtx.zonk(valTerm, localCtx.depth)
        nextCtx = localCtx.push(name, zValType, Some(zValTerm))
        shiftedExp = expectedType.map(Term.shift(_, 1))
        (bodyTerm, bodyType, env2) <- elaborateBlock(env1, metaCtx, nextCtx, rest, result, shiftedExp)
      } yield {
        val let = Term.Let(name, zValType, zValTerm, bodyTerm)
        env.positions.foreach(_.record(let, span))
        (let, Term.subst(bodyType, 0, zValTerm), env2)
      }

    case BlockStatement.AssertStmt(propExpr, proofOpt, span) :: rest =>
      for {
        propRaw <- elaborateType(env, metaCtx, localCtx, propExpr)
        propTerm = metaCtx.zonk(propRaw, localCtx.depth)
        proofRes <- proofOpt match {
          case Some(pfExpr) => checkExpr(env, metaCtx, localCtx, pfExpr, propTerm)
          case None =>
            Tactics.tryAutoProve(env, zonkLocalCtx(metaCtx, localCtx), propTerm, span).left.map(_ =>
              Diagnostic(
                Diagnostic.Severity.Error,
                "E067",
                s"Assertion failed: could not prove '${Pretty.show(propTerm, localCtx.names)}'",
                span
              )
            )
        }
        (proofTermRaw, env1) = proofRes
        proofTerm = metaCtx.zonk(proofTermRaw, localCtx.depth)
        assertName = s"_assert_${localCtx.depth}"
        nextCtx = localCtx.push(assertName, propTerm, Some(proofTerm))
        shiftedExp = expectedType.map(Term.shift(_, 1))
        (bodyTerm, bodyType, env2) <- elaborateBlock(env1, metaCtx, nextCtx, rest, result, shiftedExp)
      } yield (
        Term.Let(assertName, propTerm, proofTerm, bodyTerm),
        Term.subst(bodyType, 0, proofTerm),
        env2
      )

    case BlockStatement.ExprStmt(e) :: rest =>
      for {
        (valTerm, valType, env1) <- inferExpr(env, metaCtx, localCtx, e)
        nextCtx = localCtx.push("_", valType, Some(valTerm))
        shiftedExp = expectedType.map(Term.shift(_, 1))
        (bodyTerm, bodyType, env2) <- elaborateBlock(env1, metaCtx, nextCtx, rest, result, shiftedExp)
      } yield (
        Term.Let("_", valType, valTerm, bodyTerm),
        Term.subst(bodyType, 0, valTerm),
        env2
      )
  }

  // ===========================================================================
  // Name Resolution, Implicit Arguments, Calls & Dot Notation (UFCS / Records)
  // ===========================================================================

  private def privateHint(env: ElabEnv, name: String): Option[String] =
    (env.kernelEnv.defs.keysIterator ++ env.kernelEnv.inductives.keysIterator)
      .collectFirst { case n if LocalNames.isPrivate(n) && LocalNames.readable(n) == name =>
        s"'$name' is in '${LocalNames.owner(n)}' without 'export'. Write 'export' before its declaration to use it here"
      }

  private def resolveIdentifier(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    written: String,
    insertImplicits: Boolean,
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    // 1. Local variable (De Bruijn lookup)
    val localIdx = localCtx.entries.indexWhere(_.name == written)
    if (localIdx >= 0) {
      val varType = localCtx.lookupType(localIdx).get
      val baseTerm = Term.Var(localIdx)
      if (insertImplicits) {
        val impCount = env.implicitParamCounts.getOrElse(written, 0)
        val (applied, appliedTy) =
          if (impCount > 0 && env.localRecursiveNames.contains(written))
            insertImplicitMetas(env, metaCtx, localCtx, baseTerm, varType, impCount)
          else (baseTerm, varType)
        return Right((applied, appliedTy, env))
      } else {
        return Right((baseTerm, varType, env))
      }
    }

    val name = env.leveled(written, span)
    val unclear = env.qualifiedOnly.getOrElse((span.start.offset, name), Nil)
    if (unclear.nonEmpty) {
      val (problem, hint) = unclear match {
        case List(add) if add.startsWith("import ") => ("Undefined", s"Add '$add'")
        case List(one) =>
          val way = if (env.names.aliases.contains(one.takeWhile(_ != '.'))) "import the module without 'as'" else "add it to the import"
          ("Undefined", s"Write '$one', or $way")
        case modules => ("Ambiguous", s"${modules.mkString(" and ")} declare it. Give one a name, as in 'import ${modules.head} as M', and write 'M.$name'")
      }
      return Left(Diagnostic(Diagnostic.Severity.Error, "E061", s"$problem identifier '$name'", span, hint = Some(hint)))
    }

    // 2. Top-level def / property / axiom
    env.kernelEnv.lookupConstType(name) match {
      case Some(constTy) =>
        val baseTerm = Term.Const(name)
        env.universes.foreach(_.written(baseTerm, name, span))
        val (term, ty) =
          if (insertImplicits)
            insertImplicitMetas(env, metaCtx, localCtx, baseTerm, constTy, env.implicitParamCounts.getOrElse(name, 0))
          else (baseTerm, constTy)
        return Right((term, ty, env))
      case None => ()
    }

    // 3. Inductive type name
    env.kernelEnv.inductives.get(name) match {
      case Some(ind) =>
        val baseTerm = Term.Ind(name)
        env.universes.foreach(_.written(baseTerm, name, span))
        return Right((baseTerm, ind.fullType, env))
      case None => ()
    }

    // 4. Built-in primitive arbitrary-precision integer type `BigInt : Type0` and `String : Type0`
    if (name == "BigInt" && !localCtx.entries.exists(_.name == "BigInt") && !env.kernelEnv.contains("BigInt")) {
      return Right((Term.ZType, Term.USort(Sort.Type(0)), env))
    }
    if (name == "String" && !localCtx.entries.exists(_.name == "String") && !env.kernelEnv.contains("String")) {
      return Right((Term.StrType, Term.USort(Sort.Type(0)), env))
    }

    // A named operation without its arguments, as in `map(bigIntToString, ns)`
    primitives.get(name) match {
      case Some(primitive) if isUnboundTermBuiltin(env, localCtx, name) =>
        return primitive.scope(env, span).map { _ =>
          val (term, ty) = primitive.function
          (term, ty, env)
        }
      case _ => ()
    }

    // 5. Unqualified constructor name (if unambiguous!)
    env.shortConstructors.get(name).map(_.filter(c => env.names.sees(c._1))) match {
      case Some(List((declared, ctorName))) =>
        val indName = env.leveled(declared, span)
        val ind = env.kernelEnv.inductives(indName)
        val ctor = ind.ctor(ctorName).get
        val baseTerm = Term.Ctor(indName, ctorName)
        env.universes.foreach(_.written(baseTerm, indName, span))
        val ctorTy = ind.ctorType(ctor)
        val (term, ty) =
          if (insertImplicits)
            insertImplicitMetas(env, metaCtx, localCtx, baseTerm, ctorTy, ind.numParams)
          else (baseTerm, ctorTy)
        return Right((term, ty, env))
      case Some(multiple) if multiple.length > 1 =>
        val options = multiple.map { case (i, c) => s"$i.$c" }.mkString(", ")
        return Left(
          Diagnostic(
            Diagnostic.Severity.Error,
            "E060",
            s"Ambiguous constructor '$name'; qualify with inductive type name: $options",
            span
          )
        )
      case _ => ()
    }

    val suggestions = renamedIntegers.get(name) match {
      case Some(replacement) => List(replacement -> (if (name == "Z") Some("Type") else None))
      case None => tautic.ai.SpecRetriever.didYouMean(env, localCtx.names, name, limit = 5)
    }
    val hintOpt =
      if (privateHint(env, name).nonEmpty) privateHint(env, name)
      else if (LibraryIndex.functionHint(env, name).nonEmpty) LibraryIndex.functionHint(env, name)
      else if (suggestions.isEmpty) None
      else Some(s"Did you mean: ${suggestions.map(_._1).mkString(", ")}?")
    val aiJsonOpt =
      if (suggestions.isEmpty) None
      else
        Some(
          tautic.util.Json.obj(
            "status" -> tautic.util.Json.Str("UNDEFINED_SYMBOL"),
            "symbol" -> tautic.util.Json.Str(name),
            "didYouMean" -> tautic.util.Json.Arr(
              suggestions.map { case (cand, sigOpt) =>
                tautic.util.Json.obj(
                  "name" -> tautic.util.Json.Str(cand),
                  "signature" -> sigOpt.map(tautic.util.Json.Str(_)).getOrElse(tautic.util.Json.Null)
                )
              }
            )
          )
        )
    if (name == "floatDecimal") // The parser turns `1.5` into a call of this function.
      Left(Diagnostic(Diagnostic.Severity.Error, "E061", "A number with a decimal point needs the floating point library", span,
        hint = Some("Add 'import Float.*'")))
    else Left(Diagnostic(Diagnostic.Severity.Error, "E061", s"Undefined identifier '$name'", span, hint = hintOpt, aiPayload = aiJsonOpt))
  }

  /** `Module.name` as the name alone, so that types and constructors work after a module too. */
  private def withoutModule(env: ElabEnv, localCtx: LocalCtx, e: SurfaceExpr): SurfaceExpr = e match {
    case SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr(m, _), name, span)
        if env.loadedModules.contains(m) && env.kernelEnv.contains(name) && !localCtx.entries.exists(_.name == m) &&
          !env.kernelEnv.inductives.get(m).exists(_.ctor(name).nonEmpty) =>
      SurfaceExpr.VarExpr(name, span)
    case SurfaceExpr.TypeAppExpr(callee, args, span) =>
      SurfaceExpr.TypeAppExpr(withoutModule(env, localCtx, callee), args, span)
    case SurfaceExpr.UsingExpr(callee, values, span) =>
      SurfaceExpr.UsingExpr(withoutModule(env, localCtx, callee), values, span)
    case _ => e
  }

  /** Whether `receiver`, a name or a path of names, has the field `name`. A field wins over a function of the same name. */
  private def hasField(env: ElabEnv, metaCtx: MetaContext, localCtx: LocalCtx, receiver: SurfaceExpr, name: String): Boolean = {
    def isPath(expr: SurfaceExpr): Boolean = expr match {
      case SurfaceExpr.VarExpr(_, _) => true
      case SurfaceExpr.SelectExpr(inner, _, _) => isPath(inner)
      case _ => false
    }
    env.recordFields.values.exists(_.contains(name)) && isPath(receiver) &&
      metaCtx.attempt[Boolean](_ => false)(inferExpr(env, metaCtx, localCtx, receiver) match {
        case Right((_, ty, env1)) =>
          Term.splitApps(NbE.normalize(env1.kernelEnv, localCtx, metaCtx.zonk(ty, localCtx.depth)))._1 match {
            case Term.Ind(record) => env1.recordFields.get(record).exists(_.contains(name))
            case _ => false
          }
        case Left(_) => false
      })
  }

  private def elaborateSelect(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    selected: SurfaceExpr,
    member: String,
    insertImplicits: Boolean,
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    val receiver = withoutModule(env, localCtx, selected)
    // 1. Enum constructor access (`EnumName.CtorName`) OR qualified module member (`ModuleName.defName`)
    receiver match {
      case SurfaceExpr.VarExpr(qualName, _) if env.kernelEnv.inductives.contains(qualName) =>
        val indName = env.leveled(qualName, span)
        val ind = env.kernelEnv.inductives(indName)
        ind.ctor(member) match {
          case Some(ctor) =>
            val baseTerm = Term.Ctor(indName, member)
            env.universes.foreach(_.written(baseTerm, indName, span))
            val ctorTy = ind.ctorType(ctor)
            val (term, ty) =
              if (insertImplicits) insertImplicitMetas(env, metaCtx, localCtx, baseTerm, ctorTy, ind.numParams)
              else (baseTerm, ctorTy)
            return Right((term, ty, env))
          case None if env.traits(qualName) && env.recordFields(qualName).contains(member) =>
            return elaborateTraitMember(env, metaCtx, localCtx, qualName, Nil, member, span)
          case None if env.loadedModules.contains(qualName) && env.kernelEnv.contains(member) =>
            return resolveIdentifier(env, metaCtx, localCtx, member, insertImplicits, span)
          case None =>
            return Left(Diagnostic(Diagnostic.Severity.Error, "E062", s"Inductive '$qualName' has no constructor '$member'", span,
              hint = constructorHint(ind, member)))
        }
      case SurfaceExpr.VarExpr(modName, _) if env.loadedModules.contains(modName) && env.kernelEnv.contains(member) =>
        return resolveIdentifier(env, metaCtx, localCtx, member, insertImplicits, span)
      case SurfaceExpr.VarExpr(modName, _) if env.loadedModules.contains(modName) &&
          !env.kernelEnv.contains(modName) && !localCtx.entries.exists(_.name == modName) =>
        return Left(Diagnostic(Diagnostic.Severity.Error, "E061", s"Module '$modName' has no public name '$member'", span,
          hint = privateHint(env, member)))
      case _ => ()
    }

    // 2. Record field projection (`pair.first`) OR UFCS 0-arg method call (`xs.length`, `xs.reverse`)!
    inferExpr(env, metaCtx, localCtx, receiver).flatMap { case (recvTerm, recvType, env1) =>
      val fuel = new NbE.Fuel()
      val evalEnv = NbE.buildEvalEnv(env1.kernelEnv, localCtx, fuel)
      val normRecvType = NbE.evaluate(env1.kernelEnv, evalEnv, metaCtx.zonk(recvType, localCtx.depth), fuel)

      // Check case class field projection first
      var projMatchOpt: Option[(Term, Term)] = None
      normRecvType match {
        case Value.VInd(indName, allArgs) if env1.recordFields.contains(indName) =>
          val fields = env1.recordFields(indName)
          if (fields.contains(member)) {
            val params = allArgs.take(env1.kernelEnv.inductives(indName).numParams).map(NbE.quote(env1.kernelEnv, localCtx.depth, _, fuel))
            projMatchOpt = Records.project(env1, recvTerm, indName, params, member)
          }
        case _ => ()
      }

      projMatchOpt match {
        case None if normRecvType == Value.VStrType && member == "length" =>
          Right((Term.StrOp(StrPrimOp.Len, List(recvTerm)), Term.ZType, env1))
        case None if normRecvType == Value.VStrType && member == "trim" =>
          Right((Term.StrOp(StrPrimOp.Trim, List(recvTerm)), Term.StrType, env1))
        case None if normRecvType == Value.VZType && member == "toString" =>
          Right((Term.StrOp(StrPrimOp.FromZ, List(recvTerm)), Term.StrType, env1))
        case Some((projMatch, resultTy)) => Right((projMatch, resultTy, env1))
        case None =>
          // Otherwise try UFCS: `recv.member` -> `member(recv)`
          val function = env1.names.global(member)
          val method = Methods.typeName(env1, metaCtx, localCtx, recvType).flatMap(Methods.find(env1, _, member))
          if (method.nonEmpty)
            inferExpr(env1, metaCtx, localCtx,
              Methods.call(method.get, metaCtx.elaborated(recvTerm, recvType, receiver.span), Nil, span, span))
          else if (env1.kernelEnv.lookupConstType(function).isDefined) {
            elaborateCall(env1, metaCtx, localCtx, SurfaceExpr.VarExpr(function, span), List(receiver), span)
          } else env1.traits.filter(t => env1.recordFields(t).contains(member)).toList.sorted match {
            // `x.combine(y)` for a method of a trait: `Monoid.combine(x, y)`
            case List(name) =>
              elaborateCall(env1, metaCtx, localCtx,
                SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr(name, span), member, span), List(receiver), span)
            case several => Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                "E063",
                s"No field or function '$member' applicable to value of type '${Pretty.show(metaCtx.zonk(recvType, localCtx.depth), localCtx.names)}'",
                span,
                hint =
                  if (several.nonEmpty) Some(s"Several traits have it. Write ${several.map(t => s"$t.$member").mkString(" or ")}")
                  else LibraryIndex.methodHint(env1, Methods.typeName(env1, metaCtx, localCtx, recvType), member)
              )
            )
          }
      }
    }
  }

  /** `Monoid.combine` with the instance left out, as if it were a function with a `using` parameter. */
  private def elaborateTraitMember(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    name: String,
    typeArgs: List[SurfaceExpr],
    member: String,
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    val traitName = env.leveled(name, span)
    val ind = env.kernelEnv.inductives(traitName)
    val head = Term.Ind(traitName)
    env.universes.foreach(_.written(head, traitName, span))
    val applied =
      if (typeArgs.isEmpty) Right(insertImplicitMetas(env, metaCtx, localCtx, head, ind.fullType, ind.numParams) -> env)
      else if (typeArgs.length != ind.numParams)
        Left(Diagnostic(Diagnostic.Severity.Error, "E065", s"'$name' has ${ind.numParams} type parameter(s), got ${typeArgs.length}", span))
      else applyArgsList(env, metaCtx, localCtx, head, ind.fullType, typeArgs, span).map((t, ty, next) => (t, ty) -> next)
    applied.map { case ((self, _), next) =>
      val instance = metaCtx.freshMeta(localCtx.depth, self, Some(name))
      metaCtx.wanted = (MetaContext.metaId(instance), localCtx) :: metaCtx.wanted
      val (term, ty) = Records.project(next, instance, traitName, Term.splitApps(self)._2, member).get
      (term, ty, next)
    }
  }

  private def elaborateTypeApp(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    callee: SurfaceExpr,
    typeArgs: List[SurfaceExpr],
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    callee match {
      case SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr(name, _), member, s)
          if env.traits(name) && env.recordFields(name).contains(member) && !localCtx.entries.exists(_.name == name) =>
        return elaborateTraitMember(env, metaCtx, localCtx, name, typeArgs, member, s)
      case _ => ()
    }
    val headRes: Either[Diagnostic, (Term, Term, ElabEnv)] = callee match {
      case SurfaceExpr.VarExpr(name, s) =>
        resolveIdentifier(env, metaCtx, localCtx, name, insertImplicits = false, s)
      case SurfaceExpr.SelectExpr(recv, mem, s) =>
        elaborateSelect(env, metaCtx, localCtx, recv, mem, insertImplicits = false, s)
      case other =>
        inferExpr(env, metaCtx, localCtx, other)
    }
    headRes.flatMap { case (headTerm, headType, env1) =>
      applyArgsList(env1, metaCtx, localCtx, headTerm, headType, typeArgs, span)
    }
  }

  private val stringMethods = Map("contains" -> "strContains", "startsWith" -> "strStartsWith",
    "indexOf" -> "strIndexOf", "slice" -> "strSlice", "replace" -> "strReplace")

  private def elaborateCall(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    function: SurfaceExpr,
    args: List[SurfaceExpr],
    span: Span,
    expectedRow: Option[Term] = None,
    expected: Option[Term] = None
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    val callee = withoutModule(env, localCtx, function)
    // 0. Well-founded recursive call inside `termination_by` body:
    //    `f(a_0, ..., a_{m-1})` -> `f_wf(a_0, ..., a_{m-1}, _wfInv(nextMeasure, eqSubstLt(..., decreaseProof, _wfEqM)))`
    env.wfContext match {
      case Some(wf) =>
        val matchedWfCall: Option[List[SurfaceExpr]] = callee match {
          case SurfaceExpr.VarExpr(name, _) if name == wf.fnName =>
            Some(args)
          case SurfaceExpr.TypeAppExpr(SurfaceExpr.VarExpr(name, _), tArgs, _) if name == wf.fnName =>
            Some(tArgs ++ args)
          case _ => None
        }
        matchedWfCall match {
          case Some(allSurfaceArgs) =>
            val depth = localCtx.depth
            val wfSelfIdx = depth - 1 - wf.wfSelfLevel
            val wfSelfType = localCtx.lookupType(wfSelfIdx).get
            val wfSelfBase = Term.Var(wfSelfIdx)
            val impCount =
              callee match {
                case SurfaceExpr.TypeAppExpr(_, _, _) => 0
                case _                                => env.implicitParamCounts.getOrElse(wf.fnName, 0)
              }
            val (fnWithImplicits, tyAfterImplicits) =
              if (impCount > 0) insertImplicitMetas(env, metaCtx, localCtx, wfSelfBase, wfSelfType, impCount)
              else (wfSelfBase, wfSelfType)

            return applyArgsList(env, metaCtx, localCtx, fnWithImplicits, tyAfterImplicits, allSurfaceArgs, span).flatMap {
              case (appliedTerm, tyAfterArgs, env1) =>
                val (_, allAppliedArgs) = Term.splitApps(metaCtx.zonk(appliedTerm, depth))
                if (allAppliedArgs.length != wf.numBinders) {
                  Left(
                    Diagnostic(
                      Diagnostic.Severity.Error,
                      "E065",
                      s"Recursive call to '${wf.fnName}' expected ${wf.numBinders} total argument(s), got ${allAppliedArgs.length}",
                      span
                    )
                  )
                } else {
                  val nextMeasure = metaCtx.zonk(Term.substMany(wf.measureCore, allAppliedArgs), depth)
                  val curMeasureShift = depth - 1 - wf.numBinders
                  val curMeasureInCtx = Term.shift(wf.measureCore, curMeasureShift)
                  val decreaseGoal = Term.apps(Term.Const("Lt"), List(nextMeasure, curMeasureInCtx))
                  val zonkedLocalCtx = zonkLocalCtx(metaCtx, localCtx)

                  proveWellFoundedDecrease(env1, zonkedLocalCtx, decreaseGoal, wf.decreasingBy, span).flatMap { decreaseProof =>
                    val wfCurMeasureVar = Term.Var(depth - 1 - wf.wfCurMeasureLevel)
                    val wfInvVar = Term.Var(depth - 1 - wf.wfInvLevel)
                    val wfEqMVar = Term.Var(depth - 1 - wf.wfEqMLevel)
                    val liftedProof = Term.apps(
                      Term.Const("eqSubstLt"),
                      List(nextMeasure, curMeasureInCtx, wfCurMeasureVar, decreaseProof, wfEqMVar)
                    )
                    val smallerAcc = Term.apps(wfInvVar, List(nextMeasure, liftedProof))
                    val fullCall = Term.App(appliedTerm, smallerAcc)
                    // Peel final Acc Pi from tyAfterArgs to obtain result type
                    val fuel = new NbE.Fuel()
                    val evalEnv = NbE.buildEvalEnv(env1.kernelEnv, localCtx, fuel)
                    NbE.evaluate(env1.kernelEnv, evalEnv, metaCtx.zonk(tyAfterArgs, depth), fuel) match {
                      case Value.VPi(_, _, codClosure) =>
                        val accVal = NbE.evaluate(env1.kernelEnv, evalEnv, smallerAcc, fuel)
                        val resTy = NbE.quote(env1.kernelEnv, depth, NbE.applyClosure(env1.kernelEnv, codClosure, accVal, fuel), fuel)
                        Right((fullCall, resTy, env1))
                      case _ =>
                        Right((fullCall, tyAfterArgs, env1))
                    }
                  }
                }
            }
          case None => ()
        }
      case None => ()
    }

    // 1. Check UFCS method call: `receiver.method(arg1, arg2)` -> `method(receiver, arg1, arg2)`
    callee match {
      case SurfaceExpr.SelectExpr(receiver, methodName, selSpan) =>
        val isEnumOrModule = receiver match {
          case SurfaceExpr.VarExpr(qualName, _)
              if env.kernelEnv.inductives.contains(qualName) || env.loadedModules.contains(qualName) =>
            true
          case _ => false
        }
        if (!isEnumOrModule) Methods.select(env, metaCtx, localCtx, receiver, methodName) match {
          case Some((method, value, next)) =>
            return inferExpr(next, metaCtx, localCtx, Methods.call(method, value, args, selSpan, span), expected)
          case None => ()
        }
        if (!isEnumOrModule && Set("map", "filter")(methodName) && args.size == 1 &&
            env.loadedModules.contains("List")) {
          val helper = if (methodName == "map") "mapListItems" else "filterListItems"
          if (env.kernelEnv.lookupConstType(helper).isDefined)
            return elaborateCall(env, metaCtx, localCtx, SurfaceExpr.VarExpr(helper, selSpan), receiver :: args, span, expected = expected)
        }
        if (!isEnumOrModule && stringMethods.contains(methodName) &&
            isStrOperandHint(env, metaCtx, localCtx, receiver)) {
          val builtin = stringMethods(methodName)
          if (isUnboundTermBuiltin(env, localCtx, builtin))
            return inferExpr(env, metaCtx, localCtx, SurfaceExpr.CallExpr(
              SurfaceExpr.VarExpr(builtin, selSpan), receiver :: args, span), expected)
        }
        if (!isEnumOrModule && env.kernelEnv.lookupConstType(methodName).isDefined &&
            !hasField(env, metaCtx, localCtx, receiver, methodName)) {
          return elaborateCall(env, metaCtx, localCtx, SurfaceExpr.VarExpr(methodName, selSpan), receiver :: args, span, expected = expected)
        }
      case SurfaceExpr.VarExpr(name, at) if (name == "bind" && args.length == 2 || name == "pure" && args.length == 1) &&
          !localCtx.entries.exists(_.name == name) =>
        Methods.ofBlock(env, metaCtx, localCtx, name, args, expected, at, span) match {
          case Some((call, next)) => return inferExpr(next, metaCtx, localCtx, call, expected)
          case None => ()
        }
      // 2. Check case class constructor sugar: `Pair(a, b)` -> `Pair.Mk(a, b)` (when NOT applied to Type args!)
      case SurfaceExpr.VarExpr(className, clsSpan) if env.recordFields.contains(className) =>
        val mkRef = SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr(className, clsSpan), "Mk", clsSpan)
        return elaborateCall(env, metaCtx, localCtx, mkRef, args, span, expected = expected)
      case SurfaceExpr.TypeAppExpr(SurfaceExpr.VarExpr(className, clsSpan), tArgs, _)
          if env.recordFields.contains(className) =>
        val mkRef = SurfaceExpr.TypeAppExpr(
          SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr(className, clsSpan), "Mk", clsSpan),
          tArgs,
          clsSpan
        )
        return elaborateCall(env, metaCtx, localCtx, mkRef, args, span, expected = expected)
      case _ => ()
    }

    inferExpr(env, metaCtx, localCtx, callee).flatMap { case (fnTerm, fnType, env1) =>
      // Propagate the expected effect row through bind *before* checking
      // its first argument. HasEff obligations must see the instantiated row.
      // Only specialize a direct implicit parameter in Eff[row, result].
      expectedRow.foreach { row =>
        Term.splitApps(fnTerm) match {
          case (Term.Const(name), implicitArgs) =>
            env1.kernelEnv.defs.get(name).foreach { d =>
              def rowArgument(t: Term, depth: Int): Option[Term] = t match {
                case Term.Pi(_, _, body) => rowArgument(body, depth + 1)
                case Term.App(Term.App(Term.Ind("Eff"), Term.Var(i)), _) =>
                  implicitArgs.lift(depth - 1 - i)
                case _ => None
              }
              rowArgument(d.ty, 0).foreach { param =>
                metaCtx.unify(env1.kernelEnv, localCtx, param, row)
              }
            }
          case _ => ()
        }
      }
      // Calling a thunk supplies Unit. A zero-argument definition which
      // already denotes a value (e.g. readLine()) still receives no arguments.
      val actual = if (args.isEmpty && (metaCtx.zonk(fnType, localCtx.depth) match {
        case Term.Pi(_, Term.Ind("Unit"), _) => true
        case _ => false
      })) List(SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr("Unit", span), "Mk", span))
      else args
      applyArgsList(env1, metaCtx, localCtx, fnTerm, fnType, actual, span, expected).flatMap {
        case (appliedFn, appliedTy, env2) =>
          val calleeNameOpt: Option[String] = callee match {
            case SurfaceExpr.VarExpr(n, _) => Some(n)
            case SurfaceExpr.TypeAppExpr(SurfaceExpr.VarExpr(n, _), _, _) => Some(n)
            case SurfaceExpr.UsingExpr(SurfaceExpr.VarExpr(n, _), _, _) => Some(n)
            case _ => None
          }
          calleeNameOpt.flatMap(n => env2.contractPreconditions.get(n).map(c => (n, c))) match {
            case Some((fnName, reqCount)) =>
              dischargeContractPreconditions(env2, metaCtx, localCtx, fnName, appliedFn, appliedTy, reqCount, span)
            case None =>
              Right((appliedFn, appliedTy, env2))
          }
      }
    }
  }

  /**
   * Compares the result of a call with the type that it has to have, before the arguments are read:
   * `append([1], [2])` where a `List[BigInt]` is wanted. The types are compared again after the call,
   * so nothing is lost when they do not agree here.
   */
  private def expectResult(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    functionType: Term,
    arity: Int,
    expected: Term
  ): Unit = {
    afterArguments(metaCtx.zonk(functionType, localCtx.depth), arity).foreach { found =>
      val generic = Term.splitApps(found) match {
        case (Term.Ind(_), args) => args.exists(MetaContext.mentionsMeta)
        case _ => false
      }
      if (generic) metaCtx.unify(env.kernelEnv, localCtx, found, expected, allowSubtyping = true)
    }
  }

  /** The rest of a function type after `count` arguments, if it does not depend on their values. */
  @tailrec private def afterArguments(ty: Term, count: Int): Option[Term] = ty match {
    case _ if count == 0 => Some(ty)
    case Term.Pi(_, _, codomain) if !Term.freeVarOccurs(codomain, 0) => afterArguments(Term.shift(codomain, -1), count - 1)
    case _ => None
  }

  /** The value before a dot is known first, so `option.map(x => …)` knows the type of `x` although the function comes first. */
  private def expectParameter(env: ElabEnv, metaCtx: MetaContext, localCtx: LocalCtx, functionType: Term, place: Int, ty: Term): Unit =
    afterArguments(metaCtx.zonk(functionType, localCtx.depth), place).foreach {
      case Term.Pi(_, domain, _) => metaCtx.unify(env.kernelEnv, localCtx, ty, domain, allowSubtyping = true)
      case _ => ()
    }

  private def applyArgsList(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    initialFn: Term,
    initialType: Term,
    args: List[SurfaceExpr],
    callSpan: Span,
    expected: Option[Term] = None
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    expected.foreach(expectResult(env, metaCtx, localCtx, initialType, args.length, _))
    for ((arg, i) <- args.zipWithIndex; (_, ty) <- metaCtx.readAlready(arg))
      expectParameter(env, metaCtx, localCtx, initialType, i, ty)
    boundary {
      var curFn = initialFn
      var curType = initialType
      var curEnv = env
      for (argExpr <- args) {
        val fuel = new NbE.Fuel()
        val evalEnv = NbE.buildEvalEnv(curEnv.kernelEnv, localCtx, fuel)
        val fnTyVal = NbE.evaluate(curEnv.kernelEnv, evalEnv, metaCtx.zonk(curType, localCtx.depth), fuel)
        fnTyVal match {
          case Value.VPi(_, domVal, codClosure) =>
            val domTerm = NbE.quote(curEnv.kernelEnv, localCtx.depth, domVal, fuel)
            checkExpr(curEnv, metaCtx, localCtx, argExpr, domTerm) match {
              case Left(err) =>
                env.universes.foreach(_.argumentFailed(err, initialFn))
                break(Left(err))
              case Right((argTerm, nextEnv)) =>
                env.universes.foreach(_.argument(initialFn, metaCtx, nextEnv.kernelEnv, localCtx, argTerm, domTerm))
                curEnv = nextEnv
                curFn = Term.App(curFn, argTerm)
                // Only a dependent result needs the value. Running a closed argument
                // here would execute the program while checking it.
                val argVal =
                  if (Term.freeVarOccurs(codClosure.bodyTerm, 0))
                    NbE.evaluate(curEnv.kernelEnv, evalEnv, metaCtx.zonk(argTerm, localCtx.depth), fuel)
                  else Value.VSort(Sort.Prop)
                val nextTyVal = NbE.applyClosure(curEnv.kernelEnv, codClosure, argVal, fuel)
                curType = NbE.quote(curEnv.kernelEnv, localCtx.depth, nextTyVal, fuel)
            }
          case other =>
            val quoted = NbE.quote(curEnv.kernelEnv, localCtx.depth, other, fuel)
            break(
              Left(
                Diagnostic(
                  Diagnostic.Severity.Error,
                  "E064",
                  s"Cannot apply argument to non-function of type '${Pretty.show(quoted, localCtx.names)}'",
                  argExpr.span
                )
              )
            )
        }
      }
      Right((curFn, curType, curEnv))
    }
  }

  private def insertImplicitMetas(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    baseTerm: Term,
    baseType: Term,
    count: Int
  ): (Term, Term) = {
    var curTerm = baseTerm
    var curType = baseType
    val kernelEnv = env.kernelEnv
    var remaining = count
    val fuel = new NbE.Fuel()
    val evalEnv = NbE.buildEvalEnv(kernelEnv, localCtx, fuel)

    def insert(name: String, domain: Term, rest: Term => Term): Unit = {
      val meta = metaCtx.freshMeta(localCtx.depth, domain, Some(name))
      if (Instances.traitOf(env, domain).nonEmpty)
        metaCtx.wanted = (MetaContext.metaId(meta), localCtx) :: metaCtx.wanted
      env.universes.foreach(_.argument(baseTerm, metaCtx, env.kernelEnv, localCtx, meta, domain))
      curTerm = Term.App(curTerm, meta)
      curType = rest(meta)
      remaining -= 1
    }

    while (remaining > 0) metaCtx.zonk(curType, localCtx.depth) match {
      // The definitions that the type names stay folded, so that a goal can match them by name.
      case Term.Pi(name, domain, codomain) => insert(name, domain, Term.subst(codomain, 0, _))
      case zonked => NbE.evaluate(kernelEnv, evalEnv, zonked, fuel) match {
        case Value.VPi(name, domVal, codClosure) =>
          insert(name, NbE.quote(kernelEnv, localCtx.depth, domVal, fuel), meta =>
            NbE.quote(kernelEnv, localCtx.depth, NbE.applyClosure(kernelEnv, codClosure, NbE.evaluate(kernelEnv, evalEnv, meta, fuel), fuel), fuel))
        case _ => remaining = 0
      }
    }
    (curTerm, curType)
  }

  // ===========================================================================
  // Pattern Matching Elaboration (Dependent Motives + Unreachable Case Synthesis!)
  // ===========================================================================

  private def elaboratePrimitiveMatch(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    matchExpr: SurfaceExpr.MatchExpr,
    isString: Boolean,
    expectedTypeOpt: Option[Term]
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    val typeName = if (isString) "String" else "BigInt"

    // Find the first unguarded catch-all (`case _` or `case x`) — required for exhaustiveness on infinite primitive types!
    val catchAllIdx = matchExpr.cases.indexWhere { c =>
      c.guard.isEmpty && (c.pattern match {
        case Pattern.Wildcard(_) | Pattern.Var(_, _) => true
        case _                                       => false
      })
    }
    if (catchAllIdx < 0) {
      return Left(
        Diagnostic(
          Diagnostic.Severity.Error,
          "E071",
          s"Non-exhaustive match on '$typeName': add an unguarded fallback 'case _ => ...' branch",
          matchExpr.span
        )
      )
    }

    UnreachableCases.warn(env, matchExpr, None)

    val prefixCases = matchExpr.cases.take(catchAllIdx)
    val fallbackCase = matchExpr.cases(catchAllIdx)
    val origScrut = matchExpr.scrutinee
    val needsTempBind = !origScrut.isInstanceOf[SurfaceExpr.VarExpr]
    val scrutRef: SurfaceExpr =
      if (!needsTempBind) origScrut
      else SurfaceExpr.VarExpr(s"_pmScrut_${matchExpr.span.start.offset}", origScrut.span)

    val fallbackExpr: SurfaceExpr = fallbackCase.pattern match {
      case Pattern.Var(name, sp) =>
        SurfaceExpr.BlockExpr(
          List(BlockStatement.LocalVal(name, None, scrutRef, sp)),
          fallbackCase.body,
          fallbackCase.span
        )
      case _ =>
        fallbackCase.body
    }

    val desugaredEither: Either[Diagnostic, SurfaceExpr] =
      prefixCases.foldRight[Either[Diagnostic, SurfaceExpr]](Right(fallbackExpr)) { (mc, accEither) =>
        accEither.flatMap { elseExpr =>
          (mc.pattern, mc.guard) match {
            case (Pattern.Var(name, sp), Some(guardExpr)) =>
              Right(
                SurfaceExpr.BlockExpr(
                  List(BlockStatement.LocalVal(name, None, scrutRef, sp)),
                  SurfaceExpr.IfExpr(guardExpr, mc.body, elseExpr, mc.span.merge(elseExpr.span)),
                  mc.span.merge(elseExpr.span)
                )
              )
            case (Pattern.Wildcard(_), Some(guardExpr)) =>
              Right(SurfaceExpr.IfExpr(guardExpr, mc.body, elseExpr, mc.span.merge(elseExpr.span)))
            case _ =>
              val litExprEither: Either[Diagnostic, SurfaceExpr] = (isString, mc.pattern) match {
                case (true, Pattern.StrLit(s, sp))  => Right(SurfaceExpr.StrLitExpr(s, sp))
                case (false, Pattern.ZLit(v, sp))   => Right(SurfaceExpr.ZLitExpr(v, sp))
                case (false, Pattern.BigUIntLit(v, sp)) => Right(SurfaceExpr.ZLitExpr(BigInt(v), sp))
                case (_, other) =>
                  Left(
                    Diagnostic(
                      Diagnostic.Severity.Error,
                      "E072",
                      s"Invalid pattern in match on '$typeName' (expected ${if (isString) "string" else "integer"} literal or '_')",
                      other.span
                    )
                  )
              }
              litExprEither.map { litExpr =>
                val eqCond = SurfaceExpr.BinaryOpExpr("==", scrutRef, litExpr, mc.pattern.span)
                val fullCond = mc.guard match {
                  case Some(g) => SurfaceExpr.BinaryOpExpr("&&", eqCond, g, mc.pattern.span.merge(g.span))
                  case None    => eqCond
                }
                SurfaceExpr.IfExpr(fullCond, mc.body, elseExpr, mc.span.merge(elseExpr.span))
              }
          }
        }
      }

    desugaredEither.map { body =>
      scrutRef match {
        case SurfaceExpr.VarExpr(tmpName, sp) if needsTempBind =>
          SurfaceExpr.BlockExpr(
            List(BlockStatement.LocalVal(tmpName, None, origScrut, sp)),
            body,
            matchExpr.span
          )
        case _ => body
      }
    }.flatMap { desugared =>
      expectedTypeOpt match {
        case Some(expTy) =>
          checkExpr(env, metaCtx, localCtx, desugared, expTy).map { case (t, env2) => (t, expTy, env2) }
        case None =>
          inferExpr(env, metaCtx, localCtx, desugared)
      }
    }
  }

  private def elaborateMatch(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    matchExpr: SurfaceExpr.MatchExpr,
    expectedTypeOpt: Option[Term]
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    boundary {
      val (scrutTerm, scrutTypeRaw, env1) = inferExpr(env, metaCtx, localCtx, matchExpr.scrutinee) match {
        case Left(err) => break(Left(err))
        case Right(r)  => r
      }
      val fuel = new NbE.Fuel()
      val evalEnv = NbE.buildEvalEnv(env1.kernelEnv, localCtx, fuel)
      val scrutTypeVal = NbE.evaluate(env1.kernelEnv, evalEnv, metaCtx.zonk(scrutTypeRaw, localCtx.depth), fuel)

      scrutTypeVal match {
        case Value.VStrType =>
          break(elaboratePrimitiveMatch(env1, metaCtx, localCtx, matchExpr, isString = true, expectedTypeOpt))
        case Value.VZType =>
          break(elaboratePrimitiveMatch(env1, metaCtx, localCtx, matchExpr, isString = false, expectedTypeOpt))
        case _ => ()
      }

      val (indName, paramTerms, indexTerms) = scrutTypeVal match {
        case Value.VInd(name, allArgs) =>
          val ind = env1.kernelEnv.inductives.getOrElse(name, {
            val hint = if (name == "Bool") " Add 'import Prelude.*'." else ""
            break(Left(Diagnostic(Diagnostic.Severity.Error, "E070",
              s"Unknown inductive type '$name'.$hint", matchExpr.scrutinee.span)))
          })
          val (pVals, iVals) = allArgs.splitAt(ind.numParams)
          (
            name,
            pVals.map(NbE.quote(env1.kernelEnv, localCtx.depth, _, fuel)),
            iVals.map(NbE.quote(env1.kernelEnv, localCtx.depth, _, fuel))
          )
        case other =>
          val quoted = NbE.quote(env1.kernelEnv, localCtx.depth, other, fuel)
          break(
            Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                "E070",
                s"Match scrutinee must have an inductive type, found '${Pretty.show(quoted, localCtx.names)}'",
                matchExpr.scrutinee.span
              )
            )
          )
      }

      val indEntry = env1.kernelEnv.inductives(indName)
      val resultType: Term = expectedTypeOpt.getOrElse(
        metaCtx.freshMeta(localCtx.depth, Term.USort(Sort.Type(0)), Some("matchResult"))
      )

      // Map user cases to constructors (handling wildcards, literals, cons, and nested patterns)
      val expandedCases = expandUserCases(indEntry, matchExpr.cases, matchExpr.span, localCtx.depth) match {
        case Left(err) => break(Left(err))
        case Right(m)  => m
      }
      UnreachableCases.warn(env1, matchExpr, Some(Term.apps(Term.Ind(indName), paramTerms)))

      // Check for omitted unreachable constructors on indexed types (e.g. Vec[A](Succ(n)) omitting Nil!)
      val missingCtors = indEntry.constructors.filterNot(c => expandedCases.contains(c.name))

      if (missingCtors.nonEmpty && indEntry.numIndices > 0) {
        // Attempt discriminating motive synthesis for impossible constructors!
        tryBuildIndexedDiscriminatingMatch(
          env1,
          metaCtx,
          localCtx,
          indEntry,
          paramTerms,
          indexTerms,
          scrutTerm,
          resultType,
          expandedCases,
          matchExpr.span
        ) match {
          case Right(res) => return Right(res)
          case Left(err)  => break(Left(err))
        }
      }

      if (missingCtors.nonEmpty) {
        break(
          Left(
            Diagnostic(
              Diagnostic.Severity.Error,
              "E071",
              s"Non-exhaustive match on '${indEntry.name}': missing case(s) for ${missingCtors.map(_.name).mkString(", ")}",
              matchExpr.span
            )
          )
        )
      }

      // Inside a well-founded `termination_by` body, track branch equalities `_wf_eq : scrut === Ctor(...)`
      // so `if` conditions and `match` patterns are available automatically to the decrease verifier!
      if (
        env1.wfContext.isDefined &&
        matchExpr.motive.isEmpty &&
        indEntry.numIndices == 0 &&
        env1.kernelEnv.inductives.contains("Eq")
      ) {
        val scrutTypeClean = Term.apps(Term.Ind(indName), paramTerms)
        val (eq, eqEnv) = Universes.equality(env1, localCtx, scrutTypeClean)
        val eqPi = Term.Pi(
          "_wfBranchEq",
          Term.apps(Term.Ind(eq), List(Term.shift(scrutTypeClean, 1), Term.shift(scrutTerm, 1), Term.Var(0))),
          Term.shift(resultType, 2)
        )
        val eqMotiveTerm = Term.Lam("_wfScrut", scrutTypeClean, eqPi)
        var curEnv = eqEnv
        val kernelBranches = List.newBuilder[MatchBranch]
        for (ctor <- indEntry.constructors) {
          val (fieldBinders, bodyExpr) = expandedCases(ctor.name)
          val instFields = indEntry.instantiateFields(ctor, paramTerms)
          val branchCtx = instFields.zip(fieldBinders).foldLeft(localCtx) { case (ctx, (binder, fieldName)) =>
            ctx.push(fieldName, binder.ty)
          }
          val r = ctor.arity
          val ctorApp = Term.apps(
            Term.Ctor(indName, ctor.name),
            paramTerms.map(Term.shift(_, r)) ++ (0 until r).toList.map(k => Term.Var(r - 1 - k))
          )
          val eqHypName = s"_wf_eq_${localCtx.depth}"
          val eqHypType = Term.apps(Term.Ind(eq), List(Term.shift(scrutTypeClean, r), Term.shift(scrutTerm, r), ctorApp))
          val branchCtxWithEq = branchCtx.push(eqHypName, eqHypType)
          val expectedBranchRet = Term.shift(resultType, r + 1)
          checkExpr(curEnv, metaCtx, branchCtxWithEq, bodyExpr, expectedBranchRet) match {
            case Left(err) => break(Left(err))
            case Right((branchBodyTerm, nextEnv)) =>
              curEnv = nextEnv
              kernelBranches += MatchBranch(ctor.name, fieldBinders, Term.Lam(eqHypName, eqHypType, branchBodyTerm))
          }
        }
        val matchTerm = Term.Match(indName, paramTerms, eqMotiveTerm, scrutTerm, kernelBranches.result())
        val reflScrut = Term.apps(Term.Ctor(eq, "Refl"), List(scrutTypeClean, scrutTerm))
        break(Right((Term.App(matchTerm, reflScrut), resultType, curEnv)))
      }

      // Build motive (explicit `returning`, dependent abstraction on scrutinee var, or constant motive)
      val motiveTerm: Term = matchExpr.motive match {
        case Some(motiveExpr) =>
          elaborateMatchMotive(env1, metaCtx, localCtx, indEntry, paramTerms, motiveExpr) match {
            case Left(err) => break(Left(err))
            case Right(m)  => m
          }
        case None =>
          synthesizeMotive(indEntry, paramTerms, indexTerms, scrutTerm, resultType)
      }

      // Elaborate each constructor branch in kernel order
      var curEnv = env1
      val kernelBranches = List.newBuilder[MatchBranch]
      for (ctor <- indEntry.constructors) {
        val (fieldBinders, bodyExpr) = expandedCases(ctor.name)
        val instFields = indEntry.instantiateFields(ctor, paramTerms)
        val branchCtx = instFields.zip(fieldBinders).foldLeft(localCtx) { case (ctx, (binder, fieldName)) =>
          ctx.push(fieldName, binder.ty)
        }
        val expectedBranchTy = indEntry.branchBodyType(ctor, paramTerms, motiveTerm)
        checkExpr(curEnv, metaCtx, branchCtx, bodyExpr, expectedBranchTy) match {
          case Left(err) => break(Left(err))
          case Right((branchBodyTerm, nextEnv)) =>
            curEnv = nextEnv
            kernelBranches += MatchBranch(ctor.name, fieldBinders, branchBodyTerm)
        }
      }

      val matchTerm = Term.Match(indName, paramTerms, motiveTerm, scrutTerm, kernelBranches.result())
      val inferredMatchType = Term.apps(motiveTerm, indexTerms :+ scrutTerm)
      Right((matchTerm, inferredMatchType, curEnv))
    }
  }

  private def synthesizeMotive(
    indEntry: IndEntry,
    paramTerms: List[Term],
    indexTerms: List[Term],
    scrutTerm: Term,
    resultType: Term
  ): Term = {
    val instIndices = indEntry.instantiateIndices(paramTerms)
    val numIdx = indEntry.numIndices
    val idxVars = (0 until numIdx).toList.map(j => Term.Var(numIdx - 1 - j))
    val scrutBinderTy = Term.apps(Term.Ind(indEntry.name), paramTerms.map(Term.shift(_, numIdx)) ++ idxVars)

    // Dependent abstraction when scrutinee (and indices) are local variables!
    val bodyUnderBinders: Term = {
      var body = Term.shift(resultType, numIdx + 1)
      // Replace shifted scrutinee variable with Var(0)
      scrutTerm match {
        case Term.Var(scrutIdx) =>
          body = replaceVar(body, scrutIdx + numIdx + 1, Term.Var(0))
        case _ => ()
      }
      // Replace shifted index variables with their motive index binders
      for ((idxTerm, pos) <- indexTerms.zipWithIndex) {
        idxTerm match {
          case Term.Var(varIdx) =>
            val targetBinderIdx = numIdx - pos // since scrutinee is at 0, last index is at 1, first at numIdx
            body = replaceVar(body, varIdx + numIdx + 1, Term.Var(targetBinderIdx))
          case _ => ()
        }
      }
      body
    }

    val scrutLam = Term.Lam("_scrut", scrutBinderTy, bodyUnderBinders)
    Term.lams(instIndices, scrutLam)
  }

  private def replaceVar(term: Term, targetIdx: Int, replacement: Term): Term = term match {
    case Term.Var(i) if i == targetIdx => replacement
    case Term.USort(_) | Term.Var(_) | Term.Const(_) | Term.Ind(_) | Term.Ctor(_, _) | Term.ZType | Term.ZLit(_) | Term.StrType | Term.StrLit(_) => term
    case Term.ZOp(op, args) => Term.ZOp(op, args.map(replaceVar(_, targetIdx, replacement)))
    case Term.StrOp(op, args) => Term.StrOp(op, args.map(replaceVar(_, targetIdx, replacement)))
    case Term.ZFarkas(t, w1, w2) =>
      Term.ZFarkas(
        replaceVar(t, targetIdx, replacement),
        w1.map(w => w.copy(hypProof = replaceVar(w.hypProof, targetIdx, replacement))),
        w2.map(w => w.copy(hypProof = replaceVar(w.hypProof, targetIdx, replacement)))
      )
    case Term.Pi(n, d, c) => Term.Pi(n, replaceVar(d, targetIdx, replacement), replaceVar(c, targetIdx + 1, Term.shift(replacement, 1)))
    case Term.Lam(n, d, b) => Term.Lam(n, replaceVar(d, targetIdx, replacement), replaceVar(b, targetIdx + 1, Term.shift(replacement, 1)))
    case Term.App(f, a) => Term.App(replaceVar(f, targetIdx, replacement), replaceVar(a, targetIdx, replacement))
    case Term.Let(n, ty, v, b) =>
      Term.Let(n, replaceVar(ty, targetIdx, replacement), replaceVar(v, targetIdx, replacement), replaceVar(b, targetIdx + 1, Term.shift(replacement, 1)))
    case Term.Match(ind, ps, m, s, brs) =>
      Term.Match(
        ind,
        ps.map(replaceVar(_, targetIdx, replacement)),
        replaceVar(m, targetIdx, replacement),
        replaceVar(s, targetIdx, replacement),
        brs.map(br => br.copy(body = replaceVar(br.body, targetIdx + br.arity, Term.shift(replacement, br.arity))))
      )
    case Term.Fix(n, r, ty, b) =>
      Term.Fix(n, r, replaceVar(ty, targetIdx, replacement), replaceVar(b, targetIdx + 1, Term.shift(replacement, 1)))
    case Term.MutualFix(defs, sel) =>
      val k = defs.length
      Term.MutualFix(
        defs.map(d =>
          d.copy(
            ty = replaceVar(d.ty, targetIdx, replacement),
            body = replaceVar(d.body, targetIdx + k, Term.shift(replacement, k))
          )
        ),
        sel
      )
  }

  private def elaborateMatchMotive(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    indEntry: IndEntry,
    paramTerms: List[Term],
    motiveExpr: SurfaceExpr
  ): Either[Diagnostic, Term] = {
    val expectedMotiveType = indEntry.motiveType(paramTerms, Sort.Type(0))
    checkExpr(env, metaCtx, localCtx, motiveExpr, expectedMotiveType).map(_._1).orElse {
      val propMotiveType = indEntry.motiveType(paramTerms, Sort.Prop)
      checkExpr(env, metaCtx, localCtx, motiveExpr, propMotiveType).map(_._1)
    }
  }

  /**
   * Automatically constructs a 100% kernel-verified discriminating motive for indexed matches
   * with unreachable constructors (e.g. `head(v: Vec[A](Succ(n)))` omitting `Vec.Nil`!).
   */
  private def tryBuildIndexedDiscriminatingMatch(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    indEntry: IndEntry,
    paramTerms: List[Term],
    indexTerms: List[Term],
    scrutTerm: Term,
    resultType: Term,
    expandedCases: Map[String, (List[String], SurfaceExpr)],
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    boundary {
      // Find an index position `discIdxPos` whose actual scrutinee index is headed by a constructor `actualCtor`
      // of an inductive type `idxIndName`, and every missing constructor of `indEntry` has a DIFFERENT constructor head!
      val instIndices = indEntry.instantiateIndices(paramTerms)
      val numIdx = indEntry.numIndices

      var chosenOpt: Option[(Int, IndEntry, List[Term], String)] = None
      for (pos <- 0 until numIdx if chosenOpt.isEmpty) {
        val actualIdxNorm = NbE.normalize(env.kernelEnv, localCtx, indexTerms(pos))
        val (actualHead, _) = Term.splitApps(actualIdxNorm)
        actualHead match {
          case Term.Ctor(idxIndName, actualCtorName) =>
            env.kernelEnv.inductives.get(idxIndName).foreach { idxInd =>
              val allMissingDisjoint = indEntry.constructors.forall { ctor =>
                if (expandedCases.contains(ctor.name)) true
                else {
                  val ctorResIdx = ctor.resultIndices(pos)
                  val (ctorIdxHead, _) = Term.splitApps(ctorResIdx)
                  ctorIdxHead match {
                    case Term.Ctor(ci, cc) if ci == idxIndName && cc != actualCtorName => true
                    case _ => false
                  }
                }
              }
              if (allMissingDisjoint) {
                val (idxTyHead, idxTyArgs) = Term.splitApps(instIndices(pos).ty)
                if (idxTyHead == Term.Ind(idxIndName)) {
                  chosenOpt = Some((pos, idxInd, idxTyArgs.take(idxInd.numParams), actualCtorName))
                }
              }
            }
          case _ => ()
        }
      }

      val (discPos, idxInd, idxIndParams, actualCtorName) = chosenOpt match {
        case Some(found) => found
        case None =>
          val missing = indEntry.constructors.filterNot(c => expandedCases.contains(c.name)).map(_.name)
          return Left(
            Diagnostic(
              Diagnostic.Severity.Error,
              "E071",
              s"Non-exhaustive match on '${indEntry.name}': missing case(s) for ${missing.mkString(", ")}",
              span
            )
          )
      }

      // Build discriminating motive:
      // (i_0..i_{m-1}) => (_s: Ind(params, i_0..i_{m-1})) =>
      //   i_{discPos} match {
      //     case actualCtor(...) => resultType
      //     case otherCtor(...)  => idxIndType (inhabited by i_{discPos} itself!)
      //   }
      val idxVars = (0 until numIdx).toList.map(j => Term.Var(numIdx - 1 - j))
      val scrutBinderTy = Term.apps(Term.Ind(indEntry.name), paramTerms.map(Term.shift(_, numIdx)) ++ idxVars)
      val discVarUnderMotive = Term.Var(numIdx - discPos) // scrut is 0, last idx is 1, discPos is numIdx - discPos
      val discTypeUnderMotive = Term.shift(instIndices(discPos).ty, numIdx - discPos + 1)
      val shiftedResultType = Term.shift(resultType, numIdx + 1)

      val targetSort = TypeChecker.inferSort(env.kernelEnv, localCtx, metaCtx.zonk(resultType, localCtx.depth)).getOrElse(Sort.Type(0))
      val innerMotive = Term.Lam("_d", discTypeUnderMotive, Term.USort(targetSort))

      val dummyTypeForImpossible: Term =
        if (targetSort == Sort.Prop && env.kernelEnv.inductives.contains("True")) Term.Ind("True")
        else if (env.kernelEnv.inductives.contains("Unit")) Term.Ind("Unit")
        else discTypeUnderMotive

      val discBranches = idxInd.constructors.map { idxCtor =>
        val arity = idxCtor.arity
        val body =
          if (idxCtor.name == actualCtorName) Term.shift(shiftedResultType, arity)
          else Term.shift(dummyTypeForImpossible, arity)
        MatchBranch(idxCtor.name, idxCtor.fields.map(_.name), body)
      }

      val motiveBody = Term.Match(
        idxInd.name,
        idxIndParams.map(Term.shift(_, numIdx + 1)),
        innerMotive,
        discVarUnderMotive,
        discBranches
      )
      val motiveTerm = Term.lams(instIndices, Term.Lam("_scrut", scrutBinderTy, motiveBody))

      // Build branches for every constructor of `indEntry`
      var curEnv = env
      val kernelBranches = List.newBuilder[MatchBranch]
      for (ctor <- indEntry.constructors) {
        val instFields = indEntry.instantiateFields(ctor, paramTerms)
        expandedCases.get(ctor.name) match {
          case Some((fieldBinders, bodyExpr)) =>
            val branchCtx = instFields.zip(fieldBinders).foldLeft(localCtx) { case (ctx, (binder, fieldName)) =>
              ctx.push(fieldName, binder.ty)
            }
            val expectedBranchTy = indEntry.branchBodyType(ctor, paramTerms, motiveTerm)
            checkExpr(curEnv, metaCtx, branchCtx, bodyExpr, expectedBranchTy) match {
              case Left(err) => break(Left(err))
              case Right((branchBodyTerm, nextEnv)) =>
                curEnv = nextEnv
                kernelBranches += MatchBranch(ctor.name, fieldBinders, branchBodyTerm)
            }

          case None =>
            // Impossible constructor! Synthesize dummy inhabitant matching `dummyTypeForImpossible`!
            val dummyInhabitant: Term =
              if (targetSort == Sort.Prop && env.kernelEnv.inductives.contains("True")) Term.Ctor("True", "Intro")
              else if (env.kernelEnv.inductives.contains("Unit")) Term.Ctor("Unit", "Mk")
              else indEntry.instantiateResultIndices(ctor, paramTerms)(discPos)
            kernelBranches += MatchBranch(ctor.name, ctor.fields.map(_.name), dummyInhabitant)
        }
      }

      val matchTerm = Term.Match(indEntry.name, paramTerms, motiveTerm, scrutTerm, kernelBranches.result())
      val inferredMatchType = Term.apps(motiveTerm, indexTerms :+ scrutTerm)
      Right((matchTerm, inferredMatchType, curEnv))
    }
  }

  /**
   * Decision-tree pattern matrix compiler: expands surface match cases (wildcards, variable
   * fallbacks, BigUInt/Bool/Cons literals, and multi-clause overlapping nested patterns such as
   * `case 0 => ...; case 1 => ...; case _ => ...` or `case a :: b :: rest => ...`)
   * into a map `ctorName -> (fieldBinderNames, bodySurfaceExpr)`.
   */
  private def expandUserCases(
    indEntry: IndEntry,
    cases: List[MatchCase],
    span: Span,
    depth: Int
  ): Either[Diagnostic, Map[String, (List[String], SurfaceExpr)]] = {
    boundary {
      val normalizedRows: List[(Pattern, Option[SurfaceExpr], SurfaceExpr)] = cases.map { mc =>
        (constructorOfClass(indEntry, normalizePattern(Universes.base(indEntry.name), mc.pattern)), mc.guard, mc.body)
      }

      // Validate all top-level constructor patterns belong to `indEntry` and have right arity
      for ((pat, _, _) <- normalizedRows) {
        pat match {
          case Pattern.Ctor(qualOpt, ctorName, subPats, patSpan) =>
            qualOpt.foreach { q =>
              if (q != Universes.base(indEntry.name)) {
                break(Left(Diagnostic(Diagnostic.Severity.Error, "E072", s"Pattern constructor '$q.$ctorName' does not match type '${indEntry.name}'", patSpan)))
              }
            }
            val ctor = indEntry.ctor(ctorName) match {
              case Some(c) => c
              case None =>
                break(Left(Diagnostic(Diagnostic.Severity.Error, "E076", s"Inductive '${indEntry.name}' has no constructor '$ctorName'", patSpan,
                  hint = constructorHint(indEntry, ctorName))))
            }
            if (subPats.length != ctor.arity) {
              break(
                Left(
                  Diagnostic(
                    Diagnostic.Severity.Error,
                    "E077",
                    s"Constructor '${indEntry.name}.$ctorName' expects ${ctor.arity} pattern argument(s), got ${subPats.length}",
                    patSpan
                  )
                )
              )
            }
          case Pattern.Wildcard(_) | Pattern.Var(_, _) => ()
          case other =>
            break(Left(Diagnostic(Diagnostic.Severity.Error, "E075", s"Unsupported pattern '$other' for '${indEntry.name}'", other.span)))
        }
      }

      var result = Map.empty[String, (List[String], SurfaceExpr)]

      // Specialize the ordered pattern matrix for each constructor of `indEntry`
      for (ctor <- indEntry.constructors) {
        // Inner matches on the same constructor must not shadow outer field references.
        val defaultFieldNames = ctor.fields.zipWithIndex.map { case (f, i) => s"_f${depth}_${i}_${f.name}" }
        val specializedRows = List.newBuilder[(List[Pattern], Option[SurfaceExpr], SurfaceExpr)]

        for ((pat, guardOpt, body) <- normalizedRows) {
          pat match {
            case Pattern.Ctor(_, cName, subPats, _) if cName == ctor.name =>
              specializedRows += ((subPats, guardOpt, body))
            case Pattern.Wildcard(pSpan) =>
              specializedRows += ((List.fill(ctor.arity)(Pattern.Wildcard(pSpan)), guardOpt, body))
            case Pattern.Var(boundName, pSpan) =>
              val ctorExpr =
                if (defaultFieldNames.isEmpty) SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr(Universes.base(indEntry.name), pSpan), ctor.name, pSpan)
                else SurfaceExpr.CallExpr(
                  SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr(Universes.base(indEntry.name), pSpan), ctor.name, pSpan),
                  defaultFieldNames.map(SurfaceExpr.VarExpr(_, pSpan)),
                  pSpan
                )
              val wrappedBody = SurfaceExpr.BlockExpr(
                List(BlockStatement.LocalVal(boundName, None, ctorExpr, pSpan)),
                body,
                pSpan
              )
              val wrappedGuard = guardOpt.map { g =>
                SurfaceExpr.BlockExpr(
                  List(BlockStatement.LocalVal(boundName, None, ctorExpr, pSpan)),
                  g,
                  pSpan
                )
              }
              specializedRows += ((List.fill(ctor.arity)(Pattern.Wildcard(pSpan)), wrappedGuard, wrappedBody))
            case _ => ()
          }
        }

        val rows = specializedRows.result()
        if (rows.nonEmpty) {
          val (firstSubPats, firstGuard, firstBody) = rows.head
          val firstIsFlat = firstGuard.isEmpty && firstSubPats.forall {
            case Pattern.Var(_, _) | Pattern.Wildcard(_) => true
            case _                                       => false
          }
          if (firstIsFlat) {
            val binderNames = firstSubPats.zipWithIndex.map {
              case (Pattern.Var(n, _), _) => n
              case (_, i)                 => defaultFieldNames(i)
            }
            result = result + (ctor.name -> (binderNames, firstBody))
          } else {
            compileSubpatternMatrix(defaultFieldNames, rows, span) match {
              case Left(err)          => break(Left(err))
              case Right(compiledBody) => result = result + (ctor.name -> (defaultFieldNames, compiledBody))
            }
          }
        }
      }

      Right(result)
    }
  }

  /**
   * Compile a multi-column sub-pattern matrix (supporting both nested constructor patterns and `if guard`).
   */
  private def compileSubpatternMatrix(
    colVarNames: List[String],
    rows: List[(List[Pattern], Option[SurfaceExpr], SurfaceExpr)],
    span: Span
  ): Either[Diagnostic, SurfaceExpr] = {
    if (rows.isEmpty) {
      return Left(
        Diagnostic(
          Diagnostic.Severity.Error,
          "E071",
          "Non-exhaustive match (a guarded case might fail without a matching fallback)",
          span
        )
      )
    }

    val (firstPats, firstGuard, firstBody) = rows.head
    val firstHasNested = firstPats.exists {
      case Pattern.Var(_, _) | Pattern.Wildcard(_) => false
      case _                                       => true
    }

    // Check if the leading row is flat (all Var/Wildcard)
    if (!firstHasNested) {
      val bindings = firstPats.zip(colVarNames).collect {
        case (Pattern.Var(userName, pSpan), colVar) if userName != colVar =>
          BlockStatement.LocalVal(userName, None, SurfaceExpr.VarExpr(colVar, pSpan), pSpan)
      }
      def wrapBindings(e: SurfaceExpr): SurfaceExpr =
        if (bindings.isEmpty) e else SurfaceExpr.BlockExpr(bindings, e, span)

      return firstGuard match {
        case None =>
          Right(wrapBindings(firstBody))
        case Some(g) =>
          compileSubpatternMatrix(colVarNames, rows.tail, span).map { elseExpr =>
            SurfaceExpr.IfExpr(wrapBindings(g), wrapBindings(firstBody), elseExpr, span)
          }
      }
    }

    // If any row has a guard AND there are multiple rows, isolate the leading row against a fallback thunk
    if (rows.exists(_._2.isDefined)) {
      return compileSubpatternMatrix(colVarNames, rows.tail, span).flatMap { elseExpr =>
        val fbName = s"_mgFb_${span.start.offset}_${rows.length}"
        val fbLam = SurfaceExpr.ArrowExpr(
          List(ParamBinder("_unused", Some(SurfaceExpr.VarExpr("Bool", span)), span)),
          elseExpr,
          alwaysPi = false,
          span
        )
        val fbCall = SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(fbName, span), List(SurfaceExpr.BoolLitExpr(true, span)), span)
        val nestedColIdx = firstPats.indexWhere {
          case Pattern.Var(_, _) | Pattern.Wildcard(_) => false
          case _                                       => true
        }
        val scrutVarName = colVarNames(nestedColIdx)
        val colPat = firstPats(nestedColIdx)
        val remainingCols = colVarNames.patch(nestedColIdx, Nil, 1)
        val otherPats = firstPats.patch(nestedColIdx, Nil, 1)
        val onMatchRows = List((otherPats, firstGuard, firstBody), (List.fill(remainingCols.length)(Pattern.Wildcard(span)), None, fbCall))
        val onMatchEither =
          if (remainingCols.isEmpty) {
            firstGuard match {
              case None    => Right(firstBody)
              case Some(g) => Right(SurfaceExpr.IfExpr(g, firstBody, fbCall, span))
            }
          } else {
            compileSubpatternMatrix(remainingCols, onMatchRows, span)
          }
        onMatchEither.map { innerMatch =>
          val outerMatch = SurfaceExpr.MatchExpr(
            SurfaceExpr.VarExpr(scrutVarName, span),
            None,
            List(
              MatchCase(colPat, innerMatch, colPat.span),
              MatchCase(Pattern.Wildcard(span), fbCall, span)
            ),
            span
          )
          SurfaceExpr.BlockExpr(List(BlockStatement.LocalVal(fbName, None, fbLam, span)), outerMatch, span)
        }
      }
    }

    val nestedColIdx = (0 until colVarNames.length).indexWhere { col =>
      rows.exists { case (pats, _, _) =>
        pats(col) match {
          case Pattern.Var(_, _) | Pattern.Wildcard(_) => false
          case _                                       => true
        }
      }
    }

    if (nestedColIdx < 0) {
      val bindings = firstPats.zip(colVarNames).collect {
        case (Pattern.Var(userName, pSpan), colVar) if userName != colVar =>
          BlockStatement.LocalVal(userName, None, SurfaceExpr.VarExpr(colVar, pSpan), pSpan)
      }
      Right(if (bindings.isEmpty) firstBody else SurfaceExpr.BlockExpr(bindings, firstBody, span))
    } else {
      val scrutVarName = colVarNames(nestedColIdx)
      val remainingCols = colVarNames.patch(nestedColIdx, Nil, 1)
      // When a row can still fail in another column, the rows after it have to stay in reach.
      if (rows.length > 1 && rows.exists(_._1.patch(nestedColIdx, Nil, 1).exists {
          case Pattern.Var(_, _) | Pattern.Wildcard(_) => false
          case _                                       => true
        })) return splitColumn(nestedColIdx, colVarNames, rows, span)
      val innerCasesEither = rows.foldRight[Either[Diagnostic, List[MatchCase]]](Right(Nil)) {
        case ((pats, guardOpt, body), accEither) =>
          accEither.flatMap { acc =>
            val colPat = pats(nestedColIdx)
            val otherPats = pats.patch(nestedColIdx, Nil, 1)
            val innerBodyEither =
              if (remainingCols.isEmpty) Right(body)
              else compileSubpatternMatrix(remainingCols, List((otherPats, guardOpt, body)), span)
            innerBodyEither.map(ib => MatchCase(colPat, ib, colPat.span, guardOpt) :: acc)
          }
      }
      innerCasesEither.map { innerCases =>
        SurfaceExpr.MatchExpr(SurfaceExpr.VarExpr(scrutVarName, span), None, innerCases, span)
      }
    }
  }

  /** Matches one column. Each constructor or literal in it keeps, in order, the rows that agree with it, and
   *  `case _` keeps those that accept everything. */
  private def splitColumn(
    col: Int,
    colVarNames: List[String],
    rows: List[(List[Pattern], Option[SurfaceExpr], SurfaceExpr)],
    span: Span
  ): Either[Diagnostic, SurfaceExpr] = {
    val name = colVarNames(col)
    val others = colVarNames.patch(col, Nil, 1)
    // In a column with `Succ`, numbers are constructors too. Otherwise they may be of type BigInt.
    val written = rows.map(_._1(col))
    val isBigUInt = written.exists { case Pattern.Ctor(_, "Zero" | "Succ", _, _) => true; case _ => false }
    val column = written.map {
      case n: Pattern.BigUIntLit if !isBigUInt => n
      case other => normalizePattern("", other)
    }
    /** What tells two patterns apart, and nothing for a pattern that accepts everything. */
    def head(p: Pattern): Option[Any] = p match {
      case Pattern.Wildcard(_) | Pattern.Var(_, _) => None
      case Pattern.Ctor(_, c, subs, _)             => Some((c, subs.length))
      case Pattern.BigUIntLit(n, _)                    => Some(BigInt(n))
      case Pattern.ZLit(n, _)                      => Some(n)
      case Pattern.StrLit(text, _)                 => Some(text)
      case other                                   => Some(other)
    }
    def bound(p: Pattern, body: SurfaceExpr): SurfaceExpr = p match {
      case Pattern.Var(user, at) if user != name =>
        SurfaceExpr.BlockExpr(List(BlockStatement.LocalVal(user, None, SurfaceExpr.VarExpr(name, at), at)), body, at)
      case _ => body
    }
    val all = column.zip(rows)
    val firsts = column.filter(head(_).nonEmpty).distinctBy(head)
    val split = firsts.map { first =>
      val (fields, pattern) = first match {
        case Pattern.Ctor(owner, c, subs, at) =>
          val names = subs.indices.toList.map(i => s"${name}_$i")
          (names, Pattern.Ctor(owner, c, names.map(Pattern.Var(_, at)), at))
        case literal => (Nil, literal)
      }
      val kept = all.collect {
        case (p, (pats, guard, body)) if head(p).forall(head(first).contains) =>
          val subs = p match {
            case Pattern.Ctor(_, _, subs, _) => subs
            case _                           => fields.map(_ => Pattern.Wildcard(p.span))
          }
          (subs ++ pats.patch(col, Nil, 1), guard, bound(p, body))
      }
      compileSubpatternMatrix(fields ++ others, kept, span).map(MatchCase(pattern, _, first.span))
    }
    val rest = all.collect { case (p, (pats, guard, body)) if head(p).isEmpty => (pats.patch(col, Nil, 1), guard, bound(p, body)) }
    val default = Option.when(rest.nonEmpty)(compileSubpatternMatrix(others, rest, span).map(MatchCase(Pattern.Wildcard(span), _, span)))
    (split ++ default).foldRight[Either[Diagnostic, List[MatchCase]]](Right(Nil))((c, acc) => c.flatMap(x => acc.map(x :: _)))
      .map(SurfaceExpr.MatchExpr(SurfaceExpr.VarExpr(name, span), None, _, span))
  }

  /** `case Point(x, y)` for a case class, which has the constructor `Point.Mk`. */
  private def constructorOfClass(ind: IndEntry, pattern: Pattern): Pattern = pattern match {
    case Pattern.Ctor(None, name, fields, span)
        if name == Universes.base(ind.name) && ind.ctor(name).isEmpty && ind.constructors.map(_.name) == List("Mk") =>
      Pattern.Ctor(Some(name), "Mk", fields, span)
    case other => other
  }

  private def constructorHint(ind: IndEntry, name: String): Option[String] = {
    val known = ind.constructors.map(_.name)
    known.find(_.equalsIgnoreCase(name)).map(c => s"Did you mean: $c?")
      .orElse(Option.when(known.nonEmpty && known.size <= 12)(s"Constructors: ${known.mkString(", ")}"))
  }

  private def normalizePattern(indName: String, pat: Pattern): Pattern = pat match {
    case Pattern.BigUIntLit(0, s) => Pattern.Ctor(Some("BigUInt"), "Zero", Nil, s)
    case Pattern.BigUIntLit(n, s) if n > 0 =>
      Pattern.Ctor(Some("BigUInt"), "Succ", List(normalizePattern("BigUInt", Pattern.BigUIntLit(n - 1, s))), s)
    case Pattern.BoolLit(true, s)  => Pattern.Ctor(Some("Bool"), "True", Nil, s)
    case Pattern.BoolLit(false, s) => Pattern.Ctor(Some("Bool"), "False", Nil, s)
    case Pattern.Cons(h, t, s) => Pattern.Ctor(Some("List"), "Cons", List(h, t), s)
    case Pattern.ListLit(elems, s) =>
      elems.foldRight[Pattern](Pattern.Ctor(Some("List"), "Nil", Nil, s)) { (headPat, tailPat) =>
        Pattern.Ctor(Some("List"), "Cons", List(headPat, tailPat), headPat.span.merge(tailPat.span))
      }
    case other => other
  }

  // ===========================================================================
  // Helpers
  // ===========================================================================

  private def evalToValue(kernelEnv: KernelEnv, localCtx: LocalCtx, term: Term): Value = {
    val fuel = new NbE.Fuel()
    val evalEnv = NbE.buildEvalEnv(kernelEnv, localCtx, fuel)
    NbE.evaluate(kernelEnv, evalEnv, term, fuel)
  }

  private def requireSymbol(env: ElabEnv, name: String, span: Span): Either[Diagnostic, Unit] =
    if (env.kernelEnv.contains(name)) Right(())
    else Left(Diagnostic(Diagnostic.Severity.Error, "E080", s"Operator requires '$name' to be in scope (try 'import Prelude.*')", span))

  private def checkAllMetasSolved(env: ElabEnv, metaCtx: MetaContext, span: Span): Either[Diagnostic, Unit] = Instances.solveAll(env, metaCtx, span).flatMap { _ =>
    val unsolved = metaCtx.unsolvedEntries
    if (unsolved.isEmpty) Right(())
    else {
      val details = unsolved.map(e => s"?${e.nameHint.getOrElse(e.id.toString)} : ${Pretty.show(e.expectedType)}").mkString(", ")
      Left(
        Diagnostic(
          Diagnostic.Severity.Error,
          "E081",
          s"Could not infer implicit argument(s) or unsolved hole(s): $details",
          span,
          hint = Some("Provide explicit type arguments with [...] or fill in '?' holes")
        )
      )
    }
  }

  private def mentionsIdent(expr: SurfaceExpr, targetName: String): Boolean = expr match {
    case SurfaceExpr.VarExpr(n, _)                 => n == targetName
    case SurfaceExpr.SelectExpr(r, _, _)           => mentionsIdent(r, targetName)
    case SurfaceExpr.TypeAppExpr(c, args, _)       => mentionsIdent(c, targetName) || args.exists(mentionsIdent(_, targetName))
    case SurfaceExpr.UsingExpr(c, values, _)       => mentionsIdent(c, targetName) || values.exists(mentionsIdent(_, targetName))
    case SurfaceExpr.CallExpr(c, args, _)          => mentionsIdent(c, targetName) || args.exists(mentionsIdent(_, targetName))
    case SurfaceExpr.UnaryOpExpr(_, o, _)          => mentionsIdent(o, targetName)
    case SurfaceExpr.BinaryOpExpr(_, l, r, _)      => mentionsIdent(l, targetName) || mentionsIdent(r, targetName)
    case SurfaceExpr.ArrowExpr(ps, b, _, _)        => !ps.exists(_.name == targetName) && mentionsIdent(b, targetName)
    case SurfaceExpr.ExistsExpr(ps, b, _)          => !ps.exists(_.name == targetName) && mentionsIdent(b, targetName)
    case SurfaceExpr.RefinementExpr(n, bt, p, _)   => mentionsIdent(bt, targetName) || (n != targetName && mentionsIdent(p, targetName))
    case SurfaceExpr.BlockExpr(stmts, res, _) =>
      stmts.exists {
        case BlockStatement.LocalVal(_, _, v, _)     => mentionsIdent(v, targetName)
        case BlockStatement.AssertStmt(p, pf, _)     => mentionsIdent(p, targetName) || pf.exists(mentionsIdent(_, targetName))
        case BlockStatement.ExprStmt(e)              => mentionsIdent(e, targetName)
      } || mentionsIdent(res, targetName)
    case SurfaceExpr.IfExpr(c, t, e, _)            => mentionsIdent(c, targetName) || mentionsIdent(t, targetName) || mentionsIdent(e, targetName)
    case SurfaceExpr.MatchExpr(s, m, cs, _) =>
      mentionsIdent(s, targetName) || m.exists(mentionsIdent(_, targetName)) || cs.exists(c => c.guard.exists(mentionsIdent(_, targetName)) || mentionsIdent(c.body, targetName))
    case SurfaceExpr.AscribeExpr(e, t, _)          => mentionsIdent(e, targetName) || mentionsIdent(t, targetName)
    case SurfaceExpr.ListLitExpr(elems, _)         => elems.exists(mentionsIdent(_, targetName))
    case SurfaceExpr.InterpStrExpr(parts, _)       => parts.exists(_.exists(mentionsIdent(_, targetName)))
    case SurfaceExpr.RecordCopyExpr(r, updates, _) => mentionsIdent(r, targetName) || updates.exists(u => mentionsIdent(u._2, targetName))
    case SurfaceExpr.CalcExpr(start, steps, _) =>
      mentionsIdent(start, targetName) || steps.exists(s => mentionsIdent(s.rhs, targetName) || mentionsIdent(s.proof, targetName))
    case _                                         => false
  }

  /**
   * Elaborate a human- and AI-readable `calc { a === b by { ... } === c by { ... } }`
   * equational reasoning block into a pure kernel `Eq` transitivity chain!
   */
  private def elaborateCalc(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    startExpr: SurfaceExpr,
    steps: List[CalcStep],
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = boundary {
    requireSymbol(env, "Eq", span) match {
      case Left(err) => break(Left(err))
      case Right(()) => ()
    }
    val (startTerm, eqTypeRaw, env0) = inferExpr(env, metaCtx, localCtx, startExpr) match {
      case Left(err) => break(Left(err))
      case Right(r)  => r
    }
    val eqType = metaCtx.zonk(eqTypeRaw, localCtx.depth)
    val head = typeOperator(env0, metaCtx, localCtx, "Eq", span, eqType)
    val eq = head.name
    var curEnv = env0
    var curTerm = startTerm
    var accProofOpt: Option[Term] = None

    for (step <- steps) {
      val (nextTerm, env1) = checkExpr(curEnv, metaCtx, localCtx, step.rhs, eqType) match {
        case Left(err) => break(Left(err))
        case Right(r)  => r
      }
      val stepEqType = Term.apps(head, List(eqType, curTerm, nextTerm))
      val (stepProof, env2) = checkExpr(env1, metaCtx, localCtx, step.proof, stepEqType) match {
        case Left(err) => break(Left(err))
        case Right(r)  => r
      }
      accProofOpt = Some(accProofOpt match {
        case None => stepProof
        case Some(prevProof) =>
          // Transitivity via pure kernel Match on Eq: prevProof: start === curTerm, stepProof: curTerm === nextTerm
          val eqType1 = Term.shift(eqType, 1)
          val cur1 = Term.shift(curTerm, 1)
          val eqType2 = Term.shift(eqType, 2)
          val start2 = Term.shift(startTerm, 2)
          val transMotive = Term.Lam(
            "_y",
            eqType,
            Term.Lam(
              "_q",
              Term.apps(head, List(eqType1, cur1, Term.Var(0))),
              Term.apps(head, List(eqType2, start2, Term.Var(1)))
            )
          )
          Term.Match(eq, List(eqType, curTerm), transMotive, stepProof, List(MatchBranch("Refl", Nil, prevProof)))
      })
      curTerm = nextTerm
      curEnv = env2
    }

    val finalProof = accProofOpt.get
    val finalType = Term.apps(head, List(eqType, startTerm, curTerm))
    Right((finalProof, finalType, curEnv))
  }

  private def isUnboundTermBuiltin(env: ElabEnv, localCtx: LocalCtx, name: String): Boolean =
    !localCtx.entries.exists(_.name == name) && !env.kernelEnv.contains(name)

  private def elaborateInterpString(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    parts: List[Either[String, SurfaceExpr]],
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = boundary {
    if (parts.isEmpty) break(Right((Term.StrLit(""), Term.StrType, env)))
    var curEnv = env
    val strTerms = List.newBuilder[Term]
    for (part <- parts) {
      part match {
        case Left(lit) =>
          strTerms += Term.StrLit(lit)
        case Right(expr) =>
          inferExpr(curEnv, metaCtx, localCtx, expr) match {
            case Left(err) => break(Left(err))
            case Right((term, ty, nextEnv)) =>
              curEnv = nextEnv
              val normTy = evalToValue(curEnv.kernelEnv, localCtx, metaCtx.zonk(ty, localCtx.depth))
              normTy match {
                case Value.VStrType =>
                  strTerms += term
                case Value.VZType =>
                  strTerms += Term.StrOp(StrPrimOp.FromZ, List(term))
                case BigUIntType if curEnv.kernelEnv.defs.contains("bigUIntToBigInt") =>
                  strTerms += Term.StrOp(StrPrimOp.FromZ, List(Term.App(Term.Const("bigUIntToBigInt"), term)))
                case Value.VInd("Bool", Nil) =>
                  val motive = Term.Lam("_b", Term.Ind("Bool"), Term.StrType)
                  strTerms += Term.Match(
                    "Bool",
                    Nil,
                    motive,
                    term,
                    List(
                      MatchBranch("True", Nil, Term.StrLit("true")),
                      MatchBranch("False", Nil, Term.StrLit("false"))
                    )
                  )
                case Value.VInd(indName @ ("Int32" | "Int64" | "UInt32" | "UInt64"), Nil)
                    if curEnv.recordFields.contains(indName) =>
                  val fields = curEnv.recordFields(indName)
                  val ctorName = curEnv.kernelEnv.inductives(indName).constructors.head.name
                  val motive = Term.Lam("_m", Term.Ind(indName), Term.ZType)
                  val valProj = Term.Match(
                    indName,
                    Nil,
                    motive,
                    term,
                    List(MatchBranch(ctorName, fields, Term.Var(fields.length - 1)))
                  )
                  strTerms += Term.StrOp(StrPrimOp.FromZ, List(valProj))
                case _ =>
                  break(
                    Left(
                      Diagnostic(
                        Diagnostic.Severity.Error,
                        "E074",
                        s"Cannot interpolate expression of type '${Pretty.show(metaCtx.zonk(ty, localCtx.depth), localCtx.names)}' in s\"...\" (supported: String, BigInt, BigUInt, Bool, Int32/Int64/UInt32/UInt64)",
                        expr.span,
                        hint = Option.when(normTy == BigUIntType)("Add 'import BigUInt.*' to turn a BigUInt into text")
                      )
                    )
                  )
              }
          }
      }
    }
    val combined = strTerms.result().reduceLeft((a, b) => Term.StrOp(StrPrimOp.Concat, List(a, b)))
    Right((combined, Term.StrType, curEnv))
  }

  private def elaborateRecordCopy(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    receiver: SurfaceExpr,
    updates: List[(String, SurfaceExpr)],
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    inferExpr(env, metaCtx, localCtx, receiver).flatMap { case (_, recvType, env1) =>
      val fuel = new NbE.Fuel()
      val evalEnv = NbE.buildEvalEnv(env1.kernelEnv, localCtx, fuel)
      val normRecvType = NbE.evaluate(env1.kernelEnv, evalEnv, metaCtx.zonk(recvType, localCtx.depth), fuel)
      normRecvType match {
        case Value.VInd(indName, allArgs) if env1.recordFields.contains(indName) =>
          val fields = env1.recordFields(indName)
          val updateMap = updates.toMap
          val unknownFields = updates.map(_._1).filterNot(fields.contains)
          if (unknownFields.nonEmpty) {
            Left(
              Diagnostic(
                Diagnostic.Severity.Error,
                "E073",
                s"Unknown field(s) in '$indName.copy(...)': ${unknownFields.mkString(", ")} (available: ${fields.mkString(", ")})",
                span
              )
            )
          } else {
            val ind = env1.kernelEnv.inductives(indName)
            val ctor = ind.constructors.head
            val argExprs = fields.map { fName =>
              updateMap.getOrElse(fName, SurfaceExpr.SelectExpr(receiver, fName, span))
            }
            val typeParamVals = allArgs.take(ind.numParams).map(NbE.quote(env1.kernelEnv, localCtx.depth, _, fuel))
            val ctorTerm = Term.apps(Term.Ctor(indName, ctor.name), typeParamVals)
            val ctorFullTy = ind.ctorType(ctor)
            val instantiatedTy = typeParamVals.foldLeft(ctorFullTy) { (curTy, argT) =>
              NbE.normalize(env1.kernelEnv, localCtx, curTy) match {
                case Term.Pi(_, _, cod) => Term.subst(cod, 0, argT)
                case other              => other
              }
            }
            applyArgsList(env1, metaCtx, localCtx, ctorTerm, instantiatedTy, argExprs, span)
          }
        case other =>
          val quoted = NbE.quote(env1.kernelEnv, localCtx.depth, other, fuel)
          Left(
            Diagnostic(
              Diagnostic.Severity.Error,
              "E073",
              s"'.copy(...)' requires a case class record type, found '${Pretty.show(quoted, localCtx.names)}'",
              span
            )
          )
      }
    }
  }

  /** The name of the type of an operand. The left side of a nested operator decides, so that a long sum is not checked again at every level. */
  private def operandType(env: ElabEnv, localCtx: LocalCtx, e: SurfaceExpr): Option[String] = e match {
    case SurfaceExpr.IntLitExpr(_, _) | SurfaceExpr.LargeLitExpr(_, _) | SurfaceExpr.ZLitExpr(_, _) | SurfaceExpr.StrLitExpr(_, _) => None
    case SurfaceExpr.BinaryOpExpr(op, left, _, _) =>
      for (name <- Methods.ofOperator(op); ty <- operandType(env, localCtx, left); result <- Methods.resultType(env, ty, name)) yield result
    case _ =>
      val probe = new MetaContext()
      inferExpr(env, probe, localCtx, e).toOption.flatMap((_, ty, _) => Methods.typeName(env, probe, localCtx, ty))
  }

  private def isStrOperandHint(env: ElabEnv, metaCtx: MetaContext, localCtx: LocalCtx, e: SurfaceExpr): Boolean = e match {
    case SurfaceExpr.StrLitExpr(_, _) | SurfaceExpr.InterpStrExpr(_, _) => true
    case SurfaceExpr.BinaryOpExpr("+", left, _, _) => isStrOperandHint(env, metaCtx, localCtx, left)
    case _ =>
      val probeMeta = new MetaContext()
      inferExpr(env, probeMeta, localCtx, e) match {
        case Right((_, ty, _)) =>
          evalToValue(env.kernelEnv, localCtx, probeMeta.zonk(ty, localCtx.depth)) == Value.VStrType
        case Left(_) => false
      }
  }

  private def isZOperandHint(env: ElabEnv, metaCtx: MetaContext, localCtx: LocalCtx, e: SurfaceExpr): Boolean = e match {
    case SurfaceExpr.ZLitExpr(_, _)        => true
    case SurfaceExpr.UnaryOpExpr("-", _, _) => true
    // The other side decides.
    case SurfaceExpr.IntLitExpr(_, _) | SurfaceExpr.LargeLitExpr(_, _) => false
    case SurfaceExpr.BinaryOpExpr("+" | "-" | "*", left, right, _) =>
      isZOperandHint(env, metaCtx, localCtx, left) || isZOperandHint(env, metaCtx, localCtx, right)
    case _ =>
      val probeMeta = new MetaContext()
      inferExpr(env, probeMeta, localCtx, e) match {
        case Right((_, ty, _)) =>
          evalToValue(env.kernelEnv, localCtx, probeMeta.zonk(ty, localCtx.depth)) == Value.VZType
        case Left(_) => false
      }
  }

  /** Whether an expression is a `Float64` of stdlib/Float.taut. Costs nothing in files that do not import it. */
  private def isFloatOperand(env: ElabEnv, localCtx: LocalCtx, e: SurfaceExpr): Boolean =
    FloatOperators.values.forall(env.kernelEnv.contains) && (e match {
      case SurfaceExpr.CallExpr(SurfaceExpr.VarExpr("floatDecimal", _), _, _) => true
      case SurfaceExpr.IntLitExpr(_, _) | SurfaceExpr.LargeLitExpr(_, _) | SurfaceExpr.ZLitExpr(_, _) | SurfaceExpr.StrLitExpr(_, _) => false
      // Both sides have the same type, so one that is easy to see saves the work for the other.
      case SurfaceExpr.BinaryOpExpr("+" | "-" | "*" | "/", left, right, _) => isFloatOperand(env, localCtx, left) || isFloatOperand(env, localCtx, right)
      case SurfaceExpr.BinaryOpExpr(_, _, _, _) => false
      case SurfaceExpr.UnaryOpExpr("-", operand, _) => isFloatOperand(env, localCtx, operand)
      case _ =>
        val probe = new MetaContext()
        inferExpr(env, probe, localCtx, e).exists((_, ty, _) =>
          evalToValue(env.kernelEnv, localCtx, probe.zonk(ty, localCtx.depth)) == Value.VInd("Float64", Nil))
    })
  private val FloatOperators = Map("add" -> "floatAdd", "sub" -> "floatSub", "mul" -> "floatMul", "beq" -> "floatEquals",
    "ble" -> "floatAtMost", "blt" -> "floatLess")

  /**
   * Dispatches `+`, `-`, `*`, `<=`, `<`, `>=`, `>`, `==`, `!=` cleanly to primitive `BigInt`
   * when either operand is `BigInt`, otherwise to `BigUInt` stdlib functions (100% backwards-compatible).
   */
  private def elaborateNumOp(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    left: SurfaceExpr,
    right: SurfaceExpr,
    bigUIntFnName: String,
    zOp: ZPrimOp,
    flip: Boolean,
    invert: Boolean,
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    if (isFloatOperand(env, localCtx, left) || isFloatOperand(env, localCtx, right)) {
      val call = SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(FloatOperators(bigUIntFnName), span), if (flip) List(right, left) else List(left, right), span)
      if (invert) elaborateCall(env, metaCtx, localCtx, SurfaceExpr.VarExpr("notBool", span), List(call), span)
      else inferExpr(env, metaCtx, localCtx, call)
    } else if (Numerals.bare(left) && Numerals.bare(right) ||
        isZOperandHint(env, metaCtx, localCtx, left) || isZOperandHint(env, metaCtx, localCtx, right)) {
      val (lhsExpr, rhsExpr) = if (flip) (right, left) else (left, right)
      for {
        r1 <- checkExpr(env, metaCtx, localCtx, lhsExpr, Term.ZType)
        (lTerm, env1) = r1
        r2 <- checkExpr(env1, metaCtx, localCtx, rhsExpr, Term.ZType)
        (rTerm, env2) = r2
        opTerm = Term.ZOp(zOp, List(lTerm, rTerm))
        res <-
          if (invert) {
            requireSymbol(env2, "notBool", span).map(_ => (Term.App(Term.Const("notBool"), opTerm), Term.Ind("Bool"), env2))
          } else {
            val resTy = if (zOp.returnsBool) Term.Ind("Bool") else Term.ZType
            Right((opTerm, resTy, env2))
          }
      } yield res
    } else {
      val (a1, a2) = if (flip) (right, left) else (left, right)
      if (invert) {
        val eqCall = SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(bigUIntFnName, span), List(a1, a2), span)
        elaborateCall(env, metaCtx, localCtx, SurfaceExpr.VarExpr("notBool", span), List(eqCall), span)
      } else {
        elaborateCall(env, metaCtx, localCtx, SurfaceExpr.VarExpr(bigUIntFnName, span), List(a1, a2), span)
      }
    }
  }

  /**
   * Flow-sensitive `if (cond) { thenBranch } else { elseBranch }` in Prop positions:
   * automatically provides `_if_eq : cond === true` in the then branch and
   * `_if_eq : cond === false` in the else branch via a pure 0-axiom `Eq.Refl` motive!
   */
  private def elaborateFlowSensitiveIf(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    cond: SurfaceExpr,
    thenBranch: SurfaceExpr,
    elseBranch: SurfaceExpr,
    expectedType: Term,
    span: Span
  ): Either[Diagnostic, (Term, ElabEnv)] = {
    val boolTy = Term.Ind("Bool")
    for {
      condRes <- checkExpr(env, metaCtx, localCtx, cond, boolTy)
      (condTermRaw, env1) = condRes
      condTerm = metaCtx.zonk(condTermRaw, localCtx.depth)
      eqName = s"_if_eq_${localCtx.depth}"
      trueEqTy = Term.apps(Term.Ind("Eq"), List(boolTy, condTerm, Term.Ctor("Bool", "True")))
      falseEqTy = Term.apps(Term.Ind("Eq"), List(boolTy, condTerm, Term.Ctor("Bool", "False")))
      expectedShifted = Term.shift(expectedType, 1)
      thenRes <- checkExpr(env1, metaCtx, localCtx.push(eqName, trueEqTy), thenBranch, expectedShifted)
      (thenTerm, env2) = thenRes
      elseRes <- checkExpr(env2, metaCtx, localCtx.push(eqName, falseEqTy), elseBranch, expectedShifted)
      (elseTerm, env3) = elseRes
    } yield {
      val motive = Term.Lam(
        "_ifScrut",
        boolTy,
        Term.Pi(
          "_ifEq",
          Term.apps(Term.Ind("Eq"), List(boolTy, Term.shift(condTerm, 1), Term.Var(0))),
          Term.shift(expectedType, 2)
        )
      )
      val matchTerm = Term.Match(
        "Bool",
        Nil,
        motive,
        condTerm,
        List(
          MatchBranch("True", Nil, Term.Lam(eqName, trueEqTy, thenTerm)),
          MatchBranch("False", Nil, Term.Lam(eqName, falseEqTy, elseTerm))
        )
      )
      val reflCond = Term.apps(Term.Ctor("Eq", "Refl"), List(boolTy, condTerm))
      (Term.App(matchTerm, reflCond), env3)
    }
  }

  private def extractInferredEq(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    tyTerm: Term,
    helperName: String,
    span: Span
  ): Either[Diagnostic, (String, Term, Term, Term)] = {
    val fuel = new NbE.Fuel()
    val evalEnv = NbE.buildEvalEnv(env.kernelEnv, localCtx, fuel)
    NbE.evaluate(env.kernelEnv, evalEnv, metaCtx.zonk(tyTerm, localCtx.depth), fuel) match {
      case Value.VInd(name, List(aVal, lhsVal, rhsVal)) if Universes.base(name) == "Eq" =>
        Right(
          (
            name,
            NbE.quote(env.kernelEnv, localCtx.depth, aVal, fuel),
            NbE.quote(env.kernelEnv, localCtx.depth, lhsVal, fuel),
            NbE.quote(env.kernelEnv, localCtx.depth, rhsVal, fuel)
          )
        )
      case _ =>
        Left(
          Diagnostic(
            Diagnostic.Severity.Error,
            "E059",
            s"'$helperName' expects an equality proof ('a === b'), found '${Pretty.show(metaCtx.zonk(tyTerm, localCtx.depth), localCtx.names)}'",
            span
          )
        )
    }
  }

  /** Term-mode `sym(eq)` — infers `A, a, b` and builds a pure 0-axiom `Eq` symmetry `Match`. */
  private def elaborateTermSym(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    eqExpr: SurfaceExpr,
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    for {
      _ <- requireSymbol(env, "Eq", span)
      eqRes <- inferExpr(env, metaCtx, localCtx, eqExpr)
      (eqTerm, eqTyRaw, env1) = eqRes
      eqParts <- extractInferredEq(env1, metaCtx, localCtx, eqTyRaw, "sym", eqExpr.span)
      (eq, aTerm, lhsTerm, rhsTerm) = eqParts
    } yield {
      val a1 = Term.shift(aTerm, 1)
      val lhs1 = Term.shift(lhsTerm, 1)
      val a2 = Term.shift(aTerm, 2)
      val lhs2 = Term.shift(lhsTerm, 2)
      val symMotive = Term.Lam(
        "_y",
        aTerm,
        Term.Lam(
          "_q",
          Term.apps(Term.Ind(eq), List(a1, lhs1, Term.Var(0))),
          Term.apps(Term.Ind(eq), List(a2, Term.Var(1), lhs2))
        )
      )
      val symProof = Term.Match(
        eq,
        List(aTerm, lhsTerm),
        symMotive,
        eqTerm,
        List(MatchBranch("Refl", Nil, Term.apps(Term.Ctor(eq, "Refl"), List(aTerm, lhsTerm))))
      )
      val resultTy = Term.apps(Term.Ind(eq), List(aTerm, rhsTerm, lhsTerm))
      (symProof, resultTy, env1)
    }
  }

  /** Term-mode `trans(eq1, eq2)` — infers types & middle term and builds a pure 0-axiom `Eq` transitivity `Match`. */
  private def elaborateTermTrans(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    eq1Expr: SurfaceExpr,
    eq2Expr: SurfaceExpr,
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    for {
      _ <- requireSymbol(env, "Eq", span)
      r1 <- inferExpr(env, metaCtx, localCtx, eq1Expr)
      (eq1Term, eq1TyRaw, env1) = r1
      p1 <- extractInferredEq(env1, metaCtx, localCtx, eq1TyRaw, "trans", eq1Expr.span)
      (eq, a1Term, xTerm, y1Term) = p1
      r2 <- inferExpr(env1, metaCtx, localCtx, eq2Expr)
      (eq2Term, eq2TyRaw, env2) = r2
      p2 <- extractInferredEq(env2, metaCtx, localCtx, eq2TyRaw, "trans", eq2Expr.span)
      (_, a2Term, y2Term, zTerm) = p2
      _ <- metaCtx.unify(env2.kernelEnv, localCtx, a1Term, a2Term).left.map(err =>
        Diagnostic(Diagnostic.Severity.Error, "E059", s"'trans' type mismatch: $err", span)
      )
      _ <- metaCtx.unify(env2.kernelEnv, localCtx, y1Term, y2Term).left.map(err =>
        Diagnostic(Diagnostic.Severity.Error, "E059", s"'trans' middle-term mismatch: $err", span)
      )
    } yield {
      val aTerm = metaCtx.zonk(a1Term, localCtx.depth)
      val xZ = metaCtx.zonk(xTerm, localCtx.depth)
      val yZ = metaCtx.zonk(y1Term, localCtx.depth)
      val zZ = metaCtx.zonk(zTerm, localCtx.depth)
      val a1 = Term.shift(aTerm, 1)
      val y1 = Term.shift(yZ, 1)
      val a2 = Term.shift(aTerm, 2)
      val x2 = Term.shift(xZ, 2)
      val transMotive = Term.Lam(
        "_y",
        aTerm,
        Term.Lam(
          "_q",
          Term.apps(Term.Ind(eq), List(a1, y1, Term.Var(0))),
          Term.apps(Term.Ind(eq), List(a2, x2, Term.Var(1)))
        )
      )
      val transProof = Term.Match(
        eq,
        List(aTerm, yZ),
        transMotive,
        eq2Term,
        List(MatchBranch("Refl", Nil, eq1Term))
      )
      val resultTy = Term.apps(Term.Ind(eq), List(aTerm, xZ, zZ))
      (transProof, resultTy, env2)
    }
  }

  /** Term-mode `cong(fn, eq)` — supports constructors (`BigUInt.Succ`) and unannotated lambdas (`k => h + k`)! */
  private def elaborateTermCong(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    fnExpr: SurfaceExpr,
    eqExpr: SurfaceExpr,
    span: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = {
    for {
      _ <- requireSymbol(env, "Eq", span)
      eqRes <- inferExpr(env, metaCtx, localCtx, eqExpr)
      (eqTerm, eqTyRaw, env1) = eqRes
      eqParts <- extractInferredEq(env1, metaCtx, localCtx, eqTyRaw, "cong", eqExpr.span)
      (eq, aTerm, lhsTerm, rhsTerm) = eqParts
      codMeta = metaCtx.freshMeta(localCtx.depth, Term.USort(Sort.Type(0)), Some("congCodomain"))
      expectedFnTy = Term.Pi("_x", aTerm, Term.shift(codMeta, 1))
      fnRes <- checkExpr(env1, metaCtx, localCtx, fnExpr, expectedFnTy)
      (fnTermRaw, env2) = fnRes
    } yield {
      val fnTerm = metaCtx.zonk(fnTermRaw, localCtx.depth)
      val bTerm = metaCtx.zonk(codMeta, localCtx.depth)
      val (resultEq, env3) = Universes.equality(env2, localCtx, bTerm)
      val a1 = Term.shift(aTerm, 1)
      val lhs1 = Term.shift(lhsTerm, 1)
      val b2 = Term.shift(bTerm, 2)
      val fn2 = Term.shift(fnTerm, 2)
      val lhs2 = Term.shift(lhsTerm, 2)
      val congMotive = Term.Lam(
        "_y",
        aTerm,
        Term.Lam(
          "_q",
          Term.apps(Term.Ind(eq), List(a1, lhs1, Term.Var(0))),
          Term.apps(Term.Ind(resultEq), List(b2, Term.App(fn2, lhs2), Term.App(fn2, Term.Var(1))))
        )
      )
      val congProof = Term.Match(
        eq,
        List(aTerm, lhsTerm),
        congMotive,
        eqTerm,
        List(MatchBranch("Refl", Nil, Term.apps(Term.Ctor(resultEq, "Refl"), List(bTerm, Term.App(fnTerm, lhsTerm)))))
      )
      val resultTy = Term.apps(Term.Ind(resultEq), List(bTerm, Term.App(fnTerm, lhsTerm), Term.App(fnTerm, rhsTerm)))
      (congProof, resultTy, env3)
    }
  }

  /**
   * Automatically discharges trailing `requires` contract preconditions at call sites
   * using 0-axiom `Tactics.tryAutoProve`!
   */
  private def dischargeContractPreconditions(
    env: ElabEnv,
    metaCtx: MetaContext,
    localCtx: LocalCtx,
    fnName: String,
    initialFn: Term,
    initialType: Term,
    reqCount: Int,
    callSpan: Span
  ): Either[Diagnostic, (Term, Term, ElabEnv)] = boundary {
    // Only auto-discharge if there are at least `reqCount` leading Prop Pi binders remaining
    var curFn = initialFn
    var curType = initialType
    var curEnv = env
    var remaining = reqCount
    while (remaining > 0) {
      val fuel = new NbE.Fuel()
      val evalEnv = NbE.buildEvalEnv(curEnv.kernelEnv, localCtx, fuel)
      val tyVal = NbE.evaluate(curEnv.kernelEnv, evalEnv, metaCtx.zonk(curType, localCtx.depth), fuel)
      tyVal match {
        case Value.VPi(pName, domVal, codClosure) if pName.startsWith("_req_") =>
          val domTerm = metaCtx.zonk(NbE.quote(curEnv.kernelEnv, localCtx.depth, domVal, fuel), localCtx.depth)
          val zonkedCtx = zonkLocalCtx(metaCtx, localCtx)
          Tactics.tryAutoProve(curEnv, zonkedCtx, domTerm, callSpan) match {
            case Right((proofTerm, nextEnv)) =>
              curEnv = nextEnv
              curFn = Term.App(curFn, proofTerm)
              val proofVal = NbE.evaluate(curEnv.kernelEnv, evalEnv, proofTerm, fuel)
              val nextTyVal = NbE.applyClosure(curEnv.kernelEnv, codClosure, proofVal, fuel)
              curType = NbE.quote(curEnv.kernelEnv, localCtx.depth, nextTyVal, fuel)
              remaining -= 1
            case Left(_) =>
              val prettyReq = Pretty.show(NbE.normalize(curEnv.kernelEnv, zonkedCtx, domTerm), localCtx.names)
              break(
                Left(
                  Diagnostic(
                    Diagnostic.Severity.Error,
                    "E066",
                    s"Precondition violation calling '$fnName': could not prove '$prettyReq'",
                    callSpan
                  )
                )
              )
          }
        case _ =>
          // Caller already supplied explicit precondition proof(s), or function is partially applied
          remaining = 0
      }
    }
    Right((curFn, curType, curEnv))
  }

  /**
   * Verifies every `ensures (res => Q(res))` postcondition clause on a `def`, registering
   * a 0-axiom kernel-verified `<fn>_ensures` property (erased to 0 bytes at extraction!).
   */
  private def verifyEnsuresClauses(
    env: ElabEnv,
    decl: TopDecl.DefDecl,
    effectiveValueParams: List[ParamBinder]
  ): Either[Diagnostic, ElabEnv] = boundary {
    var curEnv = env
    val defEntry = env.kernelEnv.defs(decl.name)
    for ((ens, idx) <- decl.ensuresClauses.zipWithIndex) {
      val postName =
        if (decl.ensuresClauses.length == 1) s"${decl.name}_ensures"
        else s"${decl.name}_ensures_$idx"
      val metaCtx = new MetaContext()
      var localCtx = LocalCtx.empty
      val binders = List.newBuilder[Binder]

      // Peel all binders of `decl.name` directly from its kernel-verified type!
      var curTy = defEntry.ty
      val totalParams = decl.typeParams.length + effectiveValueParams.length
      var i = 0
      while (i < totalParams) {
        curTy match {
          case Term.Pi(bName, dom, cod) =>
            binders += Binder(bName, dom)
            localCtx = localCtx.push(bName, dom)
            curTy = cod
            i += 1
          case _ =>
            break(Left(Diagnostic(Diagnostic.Severity.Error, "E069", s"Internal error peeling signature of '${decl.name}' for ensures", ens.span)))
        }
      }
      val retTy = curTy
      val paramVars = (0 until totalParams).toList.map(k => Term.Var(totalParams - 1 - k))
      val fnCall = Term.apps(Term.Const(decl.name), paramVars)

      // Elaborate `ens.predicate` with `ens.resultName` bound to `fnCall : retTy`
      val predCtx = localCtx.push(ens.resultName, retTy, Some(fnCall))
      val predRaw = elaborateType(curEnv, metaCtx, predCtx, ens.predicate) match {
        case Left(err) => break(Left(err))
        case Right(t)  => metaCtx.zonk(t, predCtx.depth)
      }
      val postGoal = Term.subst(predRaw, 0, fnCall)

      // Prove `postGoal` (explicit proof, auto `prove`, or automatic flow-sensitive `if` split + `prove`!)
      val (proofTerm, envAfterProof) = ens.proof match {
        case Some(pfExpr) =>
          checkExpr(curEnv, metaCtx, localCtx, pfExpr, postGoal) match {
            case Left(err) => break(Left(err))
            case Right(r)  => r
          }
        case None =>
          Tactics.tryAutoVerify(curEnv, localCtx, postGoal, ens.span) match {
            case Right(r) => r
            case Left(_) =>
              // If function body is (or ends in) an `if (cond) { ... } else { ... }`, split on `cond` automatically!
              val topIfCondOpt: Option[SurfaceExpr] = decl.body match {
                case SurfaceExpr.IfExpr(cond, _, _, _) => Some(cond)
                case SurfaceExpr.BlockExpr(_, SurfaceExpr.IfExpr(cond, _, _, _), _) => Some(cond)
                case _ => None
              }
              val flowRes = topIfCondOpt.flatMap { condExpr =>
                val verifyExpr = SurfaceExpr.VarExpr("verify", ens.span)
                elaborateFlowSensitiveIf(curEnv, metaCtx, localCtx, condExpr, verifyExpr, verifyExpr, postGoal, ens.span).toOption
              }
              flowRes match {
                case Some(r) => r
                case None =>
                  val ceOpt = tautic.ai.CounterexampleFinder.falsify(curEnv.kernelEnv, localCtx, postGoal)
                  ceOpt match {
                    case Some(ce) =>
                      break(
                        Left(
                          Diagnostic(
                            Diagnostic.Severity.Error,
                            "E090",
                            s"Postcondition in '${decl.name}' refuted by concrete counterexample:\n${ce.formatHuman}",
                            ens.span,
                            hint = Some(s"Fix '${decl.name}' or its ensures postcondition for this input."),
                            aiPayload = Some(ce.toJson)
                          )
                        )
                      )
                    case None =>
                      val prettyGoal = tautic.ai.AiDiagnostics.compactShow(NbE.normalize(curEnv.kernelEnv, localCtx, postGoal), localCtx.names)
                      break(
                        Left(
                          Diagnostic(
                            Diagnostic.Severity.Error,
                            "E069",
                            s"Postcondition violation in '${decl.name}': could not prove '$prettyGoal'",
                            ens.span
                          )
                        )
                      )
                  }
              }
          }
      }

      val allBinders = binders.result()
      val postFullType = Term.pis(allBinders, postGoal)
      val postFullProof = Term.lams(allBinders, metaCtx.zonk(proofTerm, localCtx.depth))

      TypeChecker.checkDef(
        envAfterProof.kernelEnv,
        postName,
        postFullType,
        postFullProof,
        transparent = false,
        isProperty = true,
        isPartial = false
      ) match {
        case Left(kErr) =>
          break(Left(Diagnostic(Diagnostic.Severity.Error, kErr.code, kErr.message, ens.span)))
        case Right(checkedKernel) =>
          val existingPosts = envAfterProof.contractPostconditions.getOrElse(decl.name, Nil)
          curEnv = envAfterProof.copy(
            kernelEnv = checkedKernel,
            implicitParamCounts = envAfterProof.implicitParamCounts + (postName -> decl.typeParams.length),
            contractPreconditions =
              if (decl.requiresClauses.nonEmpty)
                envAfterProof.contractPreconditions + (postName -> decl.requiresClauses.length)
              else envAfterProof.contractPreconditions,
            contractPostconditions = envAfterProof.contractPostconditions + (decl.name -> (postName :: existingPosts))
          )
      }
    }
    Right(curEnv)
  }

  // ===========================================================================
  // First-Class Verified State Machines (`machine Name { state / invariant / action }`)
  // ===========================================================================

  private def elaborateMachine(env: ElabEnv, decl: TopDecl.MachineDecl): Either[Diagnostic, ElabEnv] = {
    val sp = decl.span
    val stateName = decl.name
    if (decl.fields.isEmpty) {
      return Left(Diagnostic(Diagnostic.Severity.Error, "E085", s"Machine '$stateName' must declare at least one field in 'state { ... }'", sp))
    }

    val stateRef = SurfaceExpr.VarExpr(stateName, sp)
    val initName = s"${stateName}_init"
    val invName = s"${stateName}_Inv"
    val initValidName = s"${stateName}_init_valid"
    val actionEnumName = s"${stateName}_Action"
    val stepName = s"${stateName}_step"
    val stepPreservesName = s"${stateName}_step_preserves"
    val runName = s"${stateName}_run"
    val runPreservesName = s"${stateName}_run_preserves"
    val alwaysValidName = s"${stateName}_always_valid"

    def capitalize(s: String): String =
      if (s.isEmpty) "Act" else s.head.toUpper.toString + s.tail

    val synthesized = List.newBuilder[TopDecl]

    // 1. State `case class <Name>(...)`
    val fieldBinders = decl.fields.map(f => ParamBinder(f.name, Some(f.ty), f.span))
    synthesized += TopDecl.CaseClassDecl(Nil, stateName, Nil, fieldBinders, None, sp)

    // 2. Initial state `def <Name>_init: <Name>`
    val initCall = SurfaceExpr.CallExpr(stateRef, decl.fields.map(_.init), sp)
    synthesized += TopDecl.DefDecl(Nil, initName, Nil, Nil, Some(stateRef), initCall, isProperty = false, sp)

    // 3. Invariant `def <Name>_Inv(state: <Name>): Prop`
    val invConj = decl.invariants match {
      case Nil     => SurfaceExpr.VarExpr("True", sp)
      case List(c) => SurfaceExpr.BinaryOpExpr("/\\", c, SurfaceExpr.VarExpr("True", sp), c.span)
      case many    => many.reduceRight((a, b) => SurfaceExpr.BinaryOpExpr("/\\", a, b, a.span.merge(b.span)))
    }
    val invBody = SurfaceExpr.MatchExpr(
      SurfaceExpr.VarExpr("state", sp),
      None,
      List(
        MatchCase(
          Pattern.Ctor(Some(stateName), "Mk", decl.fields.map(f => Pattern.Var(f.name, f.span)), sp),
          invConj,
          sp
        )
      ),
      sp
    )
    synthesized += TopDecl.DefDecl(
      Nil,
      invName,
      Nil,
      List(ParamBinder("state", Some(stateRef), sp)),
      Some(SurfaceExpr.SortExpr(isProp = true, level = 0, sp)),
      invBody,
      isProperty = false,
      sp
    )

    // 4. Initial invariant proof `property <Name>_init_valid: <Name>_Inv(<Name>_init) = verify`
    synthesized += TopDecl.DefDecl(
      Nil,
      initValidName,
      Nil,
      Nil,
      Some(SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(invName, sp), List(SurfaceExpr.VarExpr(initName, sp)), sp)),
      SurfaceExpr.VarExpr("verify", sp),
      isProperty = true,
      sp
    )

    // 5. Actions & automatic per-action invariant preservation properties
    for (act <- decl.actions) {
      val actFnName = s"${stateName}_${act.name}"
      val actSp = act.span
      val paramNameSet = act.params.map(_.name).toSet + "state"
      val fieldLocals = decl.fields.filterNot(f => paramNameSet.contains(f.name)).map { f =>
        BlockStatement.LocalVal(
          f.name,
          None,
          SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr("state", actSp), f.name, actSp),
          f.span
        )
      }
      val actBodyWrapped =
        if (fieldLocals.isEmpty) act.body
        else SurfaceExpr.BlockExpr(fieldLocals, act.body, actSp)

      val fullActParams = ParamBinder("state", Some(stateRef), actSp) :: act.params
      synthesized += TopDecl.DefDecl(Nil, actFnName, Nil, fullActParams, Some(stateRef), actBodyWrapped, isProperty = false, actSp)

      val paramExprs = act.params.map(p => SurfaceExpr.VarExpr(p.name, p.span))
      val nextStateCall = SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(actFnName, actSp), SurfaceExpr.VarExpr("state", actSp) :: paramExprs, actSp)
      val presParams = fullActParams :+ ParamBinder(
        "_hInv",
        Some(SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(invName, actSp), List(SurfaceExpr.VarExpr("state", actSp)), actSp)),
        actSp
      )
      val presRet = SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(invName, actSp), List(nextStateCall), actSp)
      synthesized += TopDecl.DefDecl(
        Nil,
        s"${actFnName}_preserves",
        Nil,
        presParams,
        Some(presRet),
        SurfaceExpr.VarExpr("verify", actSp),
        isProperty = true,
        actSp
      )
    }

    // 6. Unified Action enum, `step`, `step_preserves`, `run`, `always_valid`
    if (decl.actions.nonEmpty) {
      val actionEnumCases = decl.actions.map { act =>
        EnumCaseDecl(capitalize(act.name), act.params, None, act.span)
      }
      val actionEnumRef = SurfaceExpr.VarExpr(actionEnumName, sp)
      synthesized += TopDecl.EnumDecl(Nil, actionEnumName, Nil, Nil, None, actionEnumCases, sp)

      val stepCases = decl.actions.map { act =>
        val ctorName = capitalize(act.name)
        val pat = Pattern.Ctor(Some(actionEnumName), ctorName, act.params.map(p => Pattern.Var(p.name, p.span)), act.span)
        val call = SurfaceExpr.CallExpr(
          SurfaceExpr.VarExpr(s"${stateName}_${act.name}", act.span),
          SurfaceExpr.VarExpr("state", act.span) :: act.params.map(p => SurfaceExpr.VarExpr(p.name, p.span)),
          act.span
        )
        MatchCase(pat, call, act.span)
      }
      val stepBody = SurfaceExpr.MatchExpr(SurfaceExpr.VarExpr("act", sp), None, stepCases, sp)
      synthesized += TopDecl.DefDecl(
        Nil,
        stepName,
        Nil,
        List(ParamBinder("state", Some(stateRef), sp), ParamBinder("act", Some(actionEnumRef), sp)),
        Some(stateRef),
        stepBody,
        isProperty = false,
        sp
      )

      val stepPresCases = decl.actions.map { act =>
        val ctorName = capitalize(act.name)
        val pNames = act.params.map(_.name)
        val presCall = SurfaceExpr.CallExpr(
          SurfaceExpr.VarExpr(s"${stateName}_${act.name}_preserves", act.span),
          (SurfaceExpr.VarExpr("state", act.span) :: act.params.map(p => SurfaceExpr.VarExpr(p.name, p.span))) :+ SurfaceExpr.VarExpr("_hInv", act.span),
          act.span
        )
        TacticCaseBranch(ctorName, pNames, List(TacticStmt.Exact(presCall, act.span)), act.span)
      }
      val stepPresProof = SurfaceExpr.TacticBlockExpr(
        List(TacticStmt.Cases(SurfaceExpr.VarExpr("act", sp), None, stepPresCases, sp)),
        sp
      )
      synthesized += TopDecl.DefDecl(
        Nil,
        stepPreservesName,
        Nil,
        List(
          ParamBinder("state", Some(stateRef), sp),
          ParamBinder("act", Some(actionEnumRef), sp),
          ParamBinder("_hInv", Some(SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(invName, sp), List(SurfaceExpr.VarExpr("state", sp)), sp)), sp)
        ),
        Some(
          SurfaceExpr.CallExpr(
            SurfaceExpr.VarExpr(invName, sp),
            List(SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(stepName, sp), List(SurfaceExpr.VarExpr("state", sp), SurfaceExpr.VarExpr("act", sp)), sp)),
            sp
          )
        ),
        stepPresProof,
        isProperty = true,
        sp
      )

      if (env.kernelEnv.inductives.contains("List")) {
        val listActionTy = SurfaceExpr.TypeAppExpr(SurfaceExpr.VarExpr("List", sp), List(actionEnumRef), sp)
        val runBody = SurfaceExpr.MatchExpr(
          SurfaceExpr.VarExpr("acts", sp),
          None,
          List(
            MatchCase(Pattern.Ctor(Some("List"), "Nil", Nil, sp), SurfaceExpr.VarExpr("state", sp), sp),
            MatchCase(
              Pattern.Ctor(Some("List"), "Cons", List(Pattern.Var("a", sp), Pattern.Var("rest", sp)), sp),
              SurfaceExpr.CallExpr(
                SurfaceExpr.VarExpr(runName, sp),
                List(
                  SurfaceExpr.VarExpr("rest", sp),
                  SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(stepName, sp), List(SurfaceExpr.VarExpr("state", sp), SurfaceExpr.VarExpr("a", sp)), sp)
                ),
                sp
              ),
              sp
            )
          ),
          sp
        )
        synthesized += TopDecl.DefDecl(
          Nil,
          runName,
          Nil,
          List(ParamBinder("acts", Some(listActionTy), sp), ParamBinder("state", Some(stateRef), sp)),
          Some(stateRef),
          runBody,
          isProperty = false,
          sp
        )

        val runPresProof = SurfaceExpr.TacticBlockExpr(
          List(
            TacticStmt.Revert(List("state"), sp),
            TacticStmt.Induction(
              SurfaceExpr.VarExpr("acts", sp),
              List(
                TacticCaseBranch(
                  "Nil",
                  Nil,
                  List(
                    TacticStmt.Intro(List("s", "hs"), sp),
                    TacticStmt.Exact(SurfaceExpr.VarExpr("hs", sp), sp)
                  ),
                  sp
                ),
                TacticCaseBranch(
                  "Cons",
                  List("a", "rest", "ih"),
                  List(
                    TacticStmt.Intro(List("s", "hs"), sp),
                    TacticStmt.Exact(
                      SurfaceExpr.CallExpr(
                        SurfaceExpr.VarExpr("ih", sp),
                        List(
                          SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(stepName, sp), List(SurfaceExpr.VarExpr("s", sp), SurfaceExpr.VarExpr("a", sp)), sp),
                          SurfaceExpr.CallExpr(
                            SurfaceExpr.VarExpr(stepPreservesName, sp),
                            List(SurfaceExpr.VarExpr("s", sp), SurfaceExpr.VarExpr("a", sp), SurfaceExpr.VarExpr("hs", sp)),
                            sp
                          )
                        ),
                        sp
                      ),
                      sp
                    )
                  ),
                  sp
                )
              ),
              sp
            )
          ),
          sp
        )
        synthesized += TopDecl.DefDecl(
          Nil,
          runPreservesName,
          Nil,
          List(
            ParamBinder("acts", Some(listActionTy), sp),
            ParamBinder("state", Some(stateRef), sp),
            ParamBinder("_hInv", Some(SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(invName, sp), List(SurfaceExpr.VarExpr("state", sp)), sp)), sp)
          ),
          Some(
            SurfaceExpr.CallExpr(
              SurfaceExpr.VarExpr(invName, sp),
              List(SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(runName, sp), List(SurfaceExpr.VarExpr("acts", sp), SurfaceExpr.VarExpr("state", sp)), sp)),
              sp
            )
          ),
          runPresProof,
          isProperty = true,
          sp
        )

        synthesized += TopDecl.DefDecl(
          Nil,
          alwaysValidName,
          Nil,
          List(ParamBinder("acts", Some(listActionTy), sp)),
          Some(
            SurfaceExpr.CallExpr(
              SurfaceExpr.VarExpr(invName, sp),
              List(SurfaceExpr.CallExpr(SurfaceExpr.VarExpr(runName, sp), List(SurfaceExpr.VarExpr("acts", sp), SurfaceExpr.VarExpr(initName, sp)), sp)),
              sp
            )
          ),
          SurfaceExpr.TacticBlockExpr(
            List(
              TacticStmt.Exact(
                SurfaceExpr.CallExpr(
                  SurfaceExpr.VarExpr(runPreservesName, sp),
                  List(SurfaceExpr.VarExpr("acts", sp), SurfaceExpr.VarExpr(initName, sp), SurfaceExpr.VarExpr(initValidName, sp)),
                  sp
                ),
                sp
              )
            ),
            sp
          ),
          isProperty = true,
          sp
        )
      }
    }

    elaborateDecls(env, synthesized.result())
  }
}
