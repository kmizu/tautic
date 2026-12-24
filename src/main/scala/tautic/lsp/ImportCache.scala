package tautic.lsp

import java.nio.file.{Files, Path}
import scala.collection.mutable
import scala.util.Try
import tautic.elab.{ElabEnv, Elaborator}
import tautic.syntax.{ModuleSurface, TopDecl}

/** Keeps the checked imports of each document while none of their sources change, so that
  * an edit only checks the document itself. */
private[lsp] final class ImportCache {
  private final case class Entry(imports: List[String], sources: Map[Path, String], env: Option[ElabEnv],
                                 seen: List[(ModuleSurface, List[TopDecl])])
  private val entries = mutable.LinkedHashMap.empty[String, Entry]

  def remove(file: String): Unit = entries.remove(file)

  /** `env` with the imports at the start of the document loaded. An import with an error is
    * left to the normal check, which reports it. */
  def load(file: String, surface: ModuleSurface, decls: List[TopDecl], env: ElabEnv): ElabEnv = {
    val imports = leading(decls)
    if (imports.isEmpty) return env
    val names = imports.map(_.moduleName)
    val sources = surface.dependencies.iterator.map(p =>
      p -> env.sourceOverrides.getOrElse(p, Try(Files.readString(p)).getOrElse(""))).toMap
    val entry = entries.remove(file).filter(e => e.imports == names && e.sources == sources).getOrElse {
      val seen = List.newBuilder[(ModuleSurface, List[TopDecl])]
      val clean = env.copy(proofTrace = None, log = None, positions = None, onSource = Some((s, ds) => seen += (s -> ds)))
      Entry(names, sources, Elaborator.elaborateDecls(clean, imports).toOption, seen.result())
    }
    entries(file) = entry
    if (entries.size > 32) entries.remove(entries.head._1)
    entry.env.fold(env) { loaded =>
      env.onSource.foreach(f => entry.seen.foreach(f(_, _)))
      loaded.copy(proofTrace = env.proofTrace, log = env.log, positions = env.positions, onSource = env.onSource, operators = env.operators,
        qualifiedOnly = env.qualifiedOnly, sourceOverrides = env.sourceOverrides, searchPaths = env.searchPaths)
    }
  }

  private def leading(decls: List[TopDecl]): List[TopDecl.ImportDecl] = {
    val (imports, rest) = decls.span(_.isInstanceOf[TopDecl.ImportDecl])
    imports.collect { case i: TopDecl.ImportDecl => i } ++ (rest match {
      case TopDecl.ModuleDecl(_, inner, _) :: _ => leading(inner)
      case _ => Nil
    })
  }
}
