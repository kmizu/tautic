package tautic.own

import scala.collection.mutable
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, ExtractedExpr, ExtractedModule}
import tautic.platform.Path
import tautic.syntax.{BlockStatement, LocalNames, SurfaceExpr, TopDecl}
import tautic.util.{Diagnostic, Span}

/** The result for one file. `imported` names the other files with errors. */
final case class OwnershipReport(errors: List[Diagnostic], signatures: List[Signature], imported: List[String])

object OwnershipReport {
  private final class Analysis(val module: ExtractedModule, val check: OwnershipCheck,
                               sites: mutable.Map[String, (Span, Option[SurfaceExpr])]) {
    def file(name: String): String = fileOf(name, sites)
    def show(e: OwnershipError): Diagnostic = diagnostic(e, sites)
  }

  private def fileOf(name: String, sites: mutable.Map[String, (Span, Option[SurfaceExpr])]): String =
    site(name, sites).fold("")(s => Path.of(s._1.file).toAbsolutePath.normalize().toString)

  private def analyze(path: Path, searchPaths: List[Path], options: Erasure.ExtractionOptions): Either[List[Diagnostic], Analysis] = {
    val sites = mutable.Map.empty[String, (Span, Option[SurfaceExpr])]
    val env = ElabEnv(searchPaths = searchPaths, onSource = Some((_, decls) => decls.foreach(collect(_, sites))))
    Elaborator.checkFileAll(path, env).flatMap(analyze(_, sites, options))
  }

  private def analyze(checked: ElabEnv, sites: mutable.Map[String, (Span, Option[SurfaceExpr])],
                      options: Erasure.ExtractionOptions): Either[List[Diagnostic], Analysis] =
    Erasure.extract(checked, options).left.map(m => List(Diagnostic(Diagnostic.Severity.Error, "E120", m, Span.synthetic)))
      .map(module => Analysis(module, new OwnershipCheck(module, fileOf(_, sites)), sites))

  /** Checks the program made of `path` and its imports. Fails if the file has ordinary errors. */
  def of(path: Path, searchPaths: List[Path]): Either[List[Diagnostic], OwnershipReport] =
    analyze(path, searchPaths, Erasure.ExtractionOptions()).map(report(path, _))

  /** The report for a file that is already checked, and the signatures of the whole program.
    * `sources` has the declarations of the file and of every import. */
  def of(path: Path, checked: ElabEnv, sources: List[TopDecl]): Either[List[Diagnostic], (OwnershipReport, List[Signature])] = {
    val sites = mutable.Map.empty[String, (Span, Option[SurfaceExpr])]
    sources.foreach(collect(_, sites))
    analyze(checked, sites, Erasure.ExtractionOptions()).map(a => (report(path, a), a.check.signatures))
  }

  private def report(path: Path, a: Analysis): OwnershipReport = {
    val here = path.toAbsolutePath.normalize().toString
    val (own, others) = a.check.run.partition(e => a.file(e.definition) == here)
    OwnershipReport(
      own.map(a.show).sortBy(_.span.start.offset),
      a.check.signatures.filter(s => a.file(s.name) == here).map(s => s.copy(name = LocalNames.readable(s.name))),
      others.map(e => a.file(e.definition)).distinct.sorted)
  }

  /** The program with explicit moves, ready for a backend without a garbage collector. */
  def compile(path: Path, searchPaths: List[Path], options: Erasure.ExtractionOptions): Either[List[Diagnostic], (ExtractedModule, List[OwnedDef])] =
    analyze(path, searchPaths, options).flatMap(a => a.check.code.left.map(_.map(a.show)).map(a.module -> _))

  private def collect(d: TopDecl, sites: mutable.Map[String, (Span, Option[SurfaceExpr])]): Unit = d match {
    case TopDecl.ModuleDecl(_, inner, _) => inner.foreach(collect(_, sites))
    case TopDecl.MutualDecl(inner, _) => inner.foreach(collect(_, sites))
    case f: TopDecl.DefDecl => sites(f.name) = (f.span, Some(f.body))
    case v: TopDecl.ValDecl => sites(v.name) = (v.span, Some(v.value))
    case e: TopDecl.EnumDecl => sites(e.name) = (e.span, None)
    case c: TopDecl.CaseClassDecl => sites(c.name) = (c.span, None)
    case _ => ()
  }

  // The elaborator puts the body of a definition with `termination_by` into a helper.
  private def site(name: String, sites: mutable.Map[String, (Span, Option[SurfaceExpr])]): Option[(Span, Option[SurfaceExpr])] =
    sites.get(name).orElse(sites.get(name.stripSuffix("_wf")))

  private def diagnostic(e: OwnershipError, sites: mutable.Map[String, (Span, Option[SurfaceExpr])]): Diagnostic = {
    val (whole, body) = site(e.definition, sites).getOrElse((Span.synthetic, None))
    // Erasure drops proofs and sorts the branches of a `match`. An occurrence is certain only
    // if the same role, such as the second argument of `f`, appears once on both sides.
    val exact = for {
      at <- e.at
      source <- body
      (role, _) <- roles(e.body).find(_._2 eq at)
      if roles(e.body).count((r, v) => r == role && v.name == at.name) == 1
      List(span) <- Some(mentions(source, at.name).collect { case (`role`, span) => span }.distinct)
    } yield span
    val in = if (exact.isEmpty) s" (in '${LocalNames.readable(e.definition.stripSuffix("_wf"))}')" else ""
    LocalNames.readable(Diagnostic(Diagnostic.Severity.Error, "E120", e.message + in,
      exact.getOrElse(whole.copy(end = whole.start)), hint = e.hint))
  }

  /** What an expression is used for: an operation and the position of the operand. */
  private type Role = (String, Int)
  private val Returned: Role = ("result", 0)

  private def roles(e: ExtractedExpr, role: Role = Returned): List[(Role, ExtractedExpr.EVar)] = {
    import ExtractedExpr.*
    def all(name: String, args: List[ExtractedExpr]) = args.zipWithIndex.flatMap((a, i) => roles(a, (name, i)))
    def spine(e: ExtractedExpr, args: List[ExtractedExpr]): (ExtractedExpr, List[ExtractedExpr]) = e match {
      case EApp(f, a) => spine(f, a :: args)
      case _ => (e, args)
    }
    e match {
      case v: EVar => List(role -> v)
      case EZOp(_, args) => args.flatMap(roles(_, ("operator", 0)))
      case EStrOp(_, args) => args.flatMap(roles(_, ("operator", 0)))
      case ECtor(ind, ctor, _, args) => all(if (ctor == "Mk") ind else ctor, args)
      case ELam(_, _, body) => roles(body)
      case ELet(_, v, body) => roles(v, ("val", 0)) ++ roles(body, role)
      case EMatch(_, s, List((_, _, EVar(field)))) => roles(s, (field, 0))
      case EMatch(_, s, branches) => roles(s, ("match", 0)) ++ branches.flatMap(b => roles(b._3, role))
      case _: EApp => spine(e, Nil) match {
        case (EConst(n, _), args) => all(n, args)
        case (v @ EVar(n), args) => (("call", 0), v) :: all(n, args)
        case (f, args) => roles(f, ("call", 0)) ++ all("", args)
      }
      case _ => Nil
    }
  }

  private def mentions(tree: SurfaceExpr, name: String): List[(Role, Span)] = {
    import SurfaceExpr.*
    val found = List.newBuilder[(Role, Span)]
    def head(e: SurfaceExpr): Option[String] = e match {
      case VarExpr(n, _) => Some(n)
      case TypeAppExpr(f, _, _) => head(f)
      case SelectExpr(VarExpr(owner, _), "Mk", _) => Some(owner)
      case SelectExpr(VarExpr(owner, _), n, _) if owner.headOption.exists(_.isUpper) => Some(n)
      case _ => None
    }
    def all(n: String, args: List[SurfaceExpr]): Unit = args.zipWithIndex.foreach((a, i) => visit(a, (n, i)))
    def visit(t: Any, role: Role): Unit = t match {
      case VarExpr(`name`, span) => found += role -> span
      case AscribeExpr(e, _, _) => visit(e, role)
      case SelectExpr(e, member, _) => visit(e, (member, 0))
      case CallExpr(TypeAppExpr(SelectExpr(e, member, _), _, _), args, _) if head(SelectExpr(e, member, Span.synthetic)).isEmpty =>
        all(member, e :: args)
      case CallExpr(SelectExpr(e, member, _), args, _) if head(SelectExpr(e, member, Span.synthetic)).isEmpty =>
        all(member, e :: args)
      case CallExpr(f, args, _) =>
        visit(f, ("call", 0))
        all(head(f).getOrElse(""), args)
      case BinaryOpExpr("::", a, b, _) => all("Cons", List(a, b))
      case BinaryOpExpr(_, a, b, _) => List(a, b).foreach(visit(_, ("operator", 0)))
      case InterpStrExpr(parts, _) => parts.foreach(_.foreach(visit(_, ("operator", 0))))
      case ListLitExpr(items, _) => items.foreach(visit(_, ("Cons", 0)))
      case MatchExpr(s, _, cases, _) =>
        visit(s, ("match", 0))
        cases.foreach(c => { c.guard.foreach(visit(_, ("match", 0))); visit(c.body, role) })
      case IfExpr(c, a, b, _) =>
        visit(c, ("match", 0))
        visit(a, role)
        visit(b, role)
      case BlockExpr(statements, result, _) =>
        statements.foreach(visit(_, Returned))
        visit(result, role)
      case BlockStatement.LocalVal(_, _, v, _) => visit(v, ("val", 0))
      case ArrowExpr(_, body, _, _) => visit(body, Returned)
      case p: Product => p.productIterator.foreach(visit(_, Returned))
      case _ => ()
    }
    visit(tree, Returned)
    found.result()
  }
}
