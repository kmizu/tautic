package tautic.own

import scala.collection.mutable
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, ExtractedModule}
import tautic.platform.Path
import tautic.syntax.{LocalNames, TopDecl}
import tautic.util.{Diagnostic, Positions, Span}

/** The result for one file. `imported` names the other files with errors. */
final case class OwnershipReport(errors: List[Diagnostic], signatures: List[Signature], imported: List[String])

object OwnershipReport {
  private final class Analysis(val module: ExtractedModule, val check: OwnershipCheck, val positions: Positions,
                               val sites: mutable.Map[String, Span]) {
    def file(name: String): String = fileOf(name, sites)
    def show(e: OwnershipError): Diagnostic = diagnostic(e, sites)
  }

  private def fileOf(name: String, sites: mutable.Map[String, Span]): String =
    site(name, sites).fold("")(s => Path.of(s.file).toAbsolutePath.normalize().toString)

  private def analyze(path: Path, searchPaths: List[Path], options: Erasure.ExtractionOptions): Either[List[Diagnostic], Analysis] = {
    val sites = mutable.Map.empty[String, Span]
    val positions = new Positions
    val env = ElabEnv(searchPaths = searchPaths, positions = Some(positions), onSource = Some((_, decls) => decls.foreach(collect(_, sites))))
    Elaborator.checkFileAll(path, env).flatMap(analyze(_, positions, sites, options))
  }

  private def analyze(checked: ElabEnv, positions: Positions, sites: mutable.Map[String, Span],
                      options: Erasure.ExtractionOptions): Either[List[Diagnostic], Analysis] =
    Erasure.extract(checked, options).left.map(m => List(Diagnostic(Diagnostic.Severity.Error, "E120", m, Span.synthetic)))
      .map(module => Analysis(module, new OwnershipCheck(module, fileOf(_, sites), Some(positions)), positions, sites))

  /** Checks the program made of `path` and its imports. Fails if the file has ordinary errors. */
  def of(path: Path, searchPaths: List[Path]): Either[List[Diagnostic], OwnershipReport] =
    analyze(path, searchPaths, Erasure.ExtractionOptions()).map(report(path, _))

  /** The report for a file that is already checked, and the signatures of the whole program.
    * `sources` has the declarations of the file and of every import. */
  def of(path: Path, checked: ElabEnv, sources: List[TopDecl]): Either[List[Diagnostic], (OwnershipReport, List[Signature])] = {
    val sites = mutable.Map.empty[String, Span]
    sources.foreach(collect(_, sites))
    analyze(checked, checked.positions.getOrElse(new Positions), sites, Erasure.ExtractionOptions()).map(a => (report(path, a), a.check.signatures))
  }

  private def report(path: Path, a: Analysis): OwnershipReport = {
    val here = path.toAbsolutePath.normalize().toString
    val (own, others) = a.check.run.partition(e => a.file(e.definition) == here)
    OwnershipReport(
      own.map(a.show).sortBy(_.span.start.offset),
      a.check.signatures.filter(s => a.file(s.name) == here).map(s => s.copy(name = LocalNames.readable(s.name))),
      others.map(e => a.file(e.definition)).distinct.sorted)
  }

  /** The program with explicit moves, ready for a backend without a garbage collector.
    * `positions` covers the nodes of `defs`, and `site` finds a definition. */
  final case class Program(module: ExtractedModule, defs: List[OwnedDef], positions: Positions, site: String => Option[Span])

  def compile(path: Path, searchPaths: List[Path], options: Erasure.ExtractionOptions): Either[List[Diagnostic], Program] =
    analyze(path, searchPaths, options).flatMap(a =>
      a.check.code.left.map(_.map(a.show)).map(Program(a.module, _, a.positions, a.sites.get)))

  private def collect(d: TopDecl, sites: mutable.Map[String, Span]): Unit = d match {
    case TopDecl.ModuleDecl(_, inner, _) => inner.foreach(collect(_, sites))
    case TopDecl.MutualDecl(inner, _) => inner.foreach(collect(_, sites))
    case f: TopDecl.DefDecl => sites(f.name) = f.span
    case v: TopDecl.ValDecl => sites(v.name) = v.span
    case e: TopDecl.EnumDecl => sites(e.name) = e.span
    case c: TopDecl.CaseClassDecl => sites(c.name) = c.span
    case _ => ()
  }

  // The elaborator puts the body of a definition with `termination_by` into a helper.
  private def site(name: String, sites: mutable.Map[String, Span]): Option[Span] =
    sites.get(name).orElse(sites.get(name.stripSuffix("_wf")))

  private def diagnostic(e: OwnershipError, sites: mutable.Map[String, Span]): Diagnostic = {
    val in = if (e.at.isEmpty) s" (in '${LocalNames.readable(e.definition.stripSuffix("_wf"))}')" else ""
    val whole = site(e.definition, sites).getOrElse(Span.synthetic)
    LocalNames.readable(Diagnostic(Diagnostic.Severity.Error, "E120", e.message + in,
      e.at.getOrElse(whole.copy(end = whole.start)), hint = e.hint))
  }
}
