package tautic.own

import scala.collection.mutable
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, ExtractedModule, IntegerNumbers}
import tautic.platform.Path
import tautic.syntax.{LocalNames, TopDecl}
import tautic.tooling.ProofStore
import tautic.util.{Diagnostic, Positions, Span}

/** The result for one file. `imported` names the other files with errors. `unwritten` has the errors for
  * parameters of exported functions whose way of passing is only inferred. Callers do not depend on the bodies. */
final case class OwnershipReport(errors: List[Diagnostic], signatures: List[Signature], imported: List[String],
                                 unwritten: List[Diagnostic] = Nil)

object OwnershipReport {
  private[own] final class Analysis(val module: ExtractedModule, val check: OwnershipCheck, val positions: Positions,
                               val sites: mutable.Map[String, Span], val sources: List[TopDecl], val fast: Set[String]) {
    def file(name: String): String = fileOf(name, sites)
    def show(e: OwnershipError): Diagnostic = diagnostic(e, sites)
  }

  private[own] def fileOf(name: String, sites: mutable.Map[String, Span]): String =
    site(name, sites).fold("")(s => Path.of(s.file).toAbsolutePath.normalize().toString)

  private def analyze(path: Path, searchPaths: List[Path], options: Erasure.ExtractionOptions): Either[List[Diagnostic], Analysis] =
    ProofStore.reuse(ElabEnv(searchPaths = searchPaths), options.requireAxiomFree) { start =>
    val sites = mutable.Map.empty[String, Span]
    val positions = new Positions
    val sources = List.newBuilder[TopDecl]
    val env = start.copy(positions = Some(positions), onSource = Some { (_, decls) =>
      decls.foreach(collect(_, sites))
      sources ++= decls
    })
    Elaborator.checkFileAll(path, env).flatMap(analyze(_, positions, sites, sources.result(), options))
  }

  private def analyze(checked: ElabEnv, positions: Positions, sites: mutable.Map[String, Span],
                      sources: List[TopDecl], options: Erasure.ExtractionOptions): Either[List[Diagnostic], Analysis] =
    Erasure.extract(checked, options).left.map(m => List(Diagnostic(Diagnostic.Severity.Error, "E120", m, Span.synthetic)))
      .map(m => IntegerNumbers.lower(checked, TraitValues.share(m, checked.traits, positions)))
      .map(module => Analysis(module, new OwnershipCheck(module, fileOf(_, sites), Some(positions), contracts(sources), exported(checked)),
        positions, sites, sources, tautic.runtime.FastDefinitions.names(checked)))

  /** Checks the program made of `path` and its imports. Fails if the file has ordinary errors. */
  def of(path: Path, searchPaths: List[Path]): Either[List[Diagnostic], OwnershipReport] =
    analyze(path, searchPaths, Erasure.ExtractionOptions()).map(report(path, _))

  /** The report for a file that is already checked, and the signatures of the whole program.
    * `sources` has the declarations of the file and of every import. */
  def of(path: Path, checked: ElabEnv, sources: List[TopDecl]): Either[List[Diagnostic], (OwnershipReport, List[Signature])] = {
    val sites = mutable.Map.empty[String, Span]
    sources.foreach(collect(_, sites))
    analyze(checked, checked.positions.getOrElse(new Positions), sites, sources, Erasure.ExtractionOptions()).map(a => (report(path, a), a.check.signatures))
  }

  /** Whether other files can name a definition. */
  private[own] def exported(checked: ElabEnv)(name: String): Boolean = !LocalNames.isPrivate(name) && !checked.names.unexported(name)

  private[own] def report(path: Path, a: Analysis): OwnershipReport = {
    val here = path.toAbsolutePath.normalize().toString
    val (own, others) = a.check.run.partition(e => a.file(e.definition) == here)
    val missing = unwritten(a, _ == here)
    OwnershipReport(
      (own.map(a.show) ++ missing).sortBy(_.span.start.offset),
      a.check.signatures.filter(s => a.file(s.name) == here).map(s => s.copy(name = LocalNames.readable(s.name))),
      others.map(e => a.file(e.definition)).distinct.sorted,
      missing)
  }

  private[own] def definitions(d: TopDecl): List[TopDecl.DefDecl] = d match {
    case TopDecl.ModuleDecl(_, inner, _) => inner.flatMap(definitions)
    case TopDecl.MutualDecl(inner, _) => inner.flatMap(definitions)
    case f: TopDecl.DefDecl if !f.isProperty => List(f)
    case _ => Nil
  }

  private[own] def contracts(sources: List[TopDecl]): Map[(String, String), Passing] = (for {
    f <- sources.flatMap(definitions)
    p <- f.valueParams
    way <- p.passing
  } yield (f.name, p.name) -> (way match {
    case "own" => Passing.Own
    case "own once" => Passing.OwnOnce
    case "once" => Passing.Once
    case _ => Passing.Borrow
  })).toMap

  private[own] def unwritten(a: Analysis, in: String => Boolean): List[Diagnostic] = {
    val inferred = a.check.signatures.map(s => s.name -> s.params.toMap).toMap
    for {
      f <- a.sources.flatMap(definitions)
      if a.check.exported(f.name) && in(a.file(f.name))
      p <- f.valueParams if p.passing.isEmpty
      way <- inferred.get(f.name).flatMap(_.get(p.name)) if way != Passing.Copy
    } yield Diagnostic(Diagnostic.Severity.Error, "E121",
      s"The way that '${LocalNames.readable(f.name)}' receives '${p.name}' is not written", p.span,
      hint = Some(s"Write '${way.word} ${p.name}'"))
  }

  /** The program with explicit moves, ready for a backend without a garbage collector.
    * `positions` covers the nodes of `defs`, and `site` finds a definition. `fast` has the definitions
    * of [[tautic.runtime.FastDefinitions]], which a backend may replace. */
  final case class Program(module: ExtractedModule, defs: List[OwnedDef], positions: Positions, site: String => Option[Span],
                           check: OwnershipCheck, fast: Set[String])

  def compile(path: Path, searchPaths: List[Path], options: Erasure.ExtractionOptions): Either[List[Diagnostic], Program] =
    analyze(path, searchPaths, options).flatMap(a =>
      a.check.code.left.map(_.map(a.show)).filterOrElse(_ => unwritten(a, _ => true).isEmpty, unwritten(a, _ => true)).map(Program(a.module, _, a.positions, a.sites.get, a.check, a.fast)))

  private[own] def collect(d: TopDecl, sites: mutable.Map[String, Span]): Unit = d match {
    case TopDecl.ModuleDecl(_, inner, _) => inner.foreach(collect(_, sites))
    case TopDecl.MutualDecl(inner, _) => inner.foreach(collect(_, sites))
    case TopDecl.MutualTypes(inner, _) => inner.foreach(collect(_, sites))
    case f: TopDecl.DefDecl => sites(f.name) = f.span
    case v: TopDecl.ValDecl => sites(v.name) = v.span
    case e: TopDecl.EnumDecl => sites(e.name) = e.span
    case c: TopDecl.CaseClassDecl => sites(c.name) = c.span
    case _ => ()
  }

  // The elaborator puts the body of a definition with `termination_by` into a helper.
  private def site(name: String, sites: mutable.Map[String, Span]): Option[Span] =
    sites.get(name).orElse(sites.get(name.stripSuffix("_wf")))

  private[own] def diagnostic(e: OwnershipError, sites: mutable.Map[String, Span]): Diagnostic = {
    val in = if (e.at.isEmpty) s" (in '${LocalNames.readable(e.definition.stripSuffix("_wf"))}')" else ""
    val whole = site(e.definition, sites).getOrElse(Span.synthetic)
    LocalNames.readable(Diagnostic(Diagnostic.Severity.Error, "E120", e.message + in,
      e.at.getOrElse(whole.copy(end = whole.start)), hint = e.hint))
  }
}
