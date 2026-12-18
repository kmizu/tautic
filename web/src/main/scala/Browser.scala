package tautic.web

import scala.scalajs.js
import scala.scalajs.js.annotation.JSExportTopLevel
import scala.scalajs.js.typedarray.Uint8Array
import tautic.backend.WasmEmitter
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.Erasure
import tautic.lsp.InfoView
import tautic.platform.Path
import tautic.syntax.{Operator, SurfaceModules, TopDecl}
import tautic.tactic.ProofTrace
import tautic.util.Json

object Browser {
  private var sources = Map.empty[Path, String]
  private var view: Option[InfoView] = None
  private var checked: Option[ElabEnv] = None

  // Retain only the verified imports of the active document, never its local
  // declarations, proof trace or partial results. Compare source text, not hashes.
  private case class ImportKey(file: String, module: Option[String], imports: List[TopDecl],
    operators: Map[String, Operator], otherFiles: Map[Path, String])
  private var cached: Option[(ImportKey, ElabEnv)] = None

  private def checkBuffer(file: String, text: String, initial: ElabEnv) = {
    val paths = SurfaceModules.searchPaths(file, initial.searchPaths)
    val path = Path.of(file)
    SurfaceModules.resolve(file, text, paths, overrides = initial.sourceOverrides).flatMap { surface =>
      surface.parse().flatMap { parsed =>
        val (module, declarations) = parsed match {
          case List(TopDecl.ModuleDecl(name, body, _)) => (Some(name), body)
          case _ => (None, parsed)
        }
        val env = initial.copy(operators = surface.visible, searchPaths = paths, loadedModules = module.toSet)
        val (imports, local) = declarations.span(_.isInstanceOf[TopDecl.ImportDecl])
        if (imports.isEmpty || surface.dependencies.contains(path))
          Elaborator.elaborateDecls(env, declarations)
        else {
          val key = ImportKey(file, module, imports, surface.visible, initial.sourceOverrides.removed(path))
          val prefix = cached match {
            case Some((previous, verified)) if previous == key =>
              Right(verified.copy(proofTrace = initial.proofTrace, sourceOverrides = initial.sourceOverrides))
            case _ =>
              Elaborator.elaborateDecls(env, imports).map { verified =>
                if (verified.holes.isEmpty && verified.kernelEnv.allAxiomsUsed.isEmpty)
                  cached = Some(key -> verified.copy(proofTrace = None, sourceOverrides = Map.empty))
                verified
              }
          }
          prefix.flatMap(Elaborator.elaborateDecls(_, local))
        }
      }
    }
  }

  @JSExportTopLevel("install")
  def install(files: js.Dictionary[String]): Unit =
    sources = files.iterator.map((name, text) => Path.of(name) -> text).toMap

  @JSExportTopLevel("check")
  def check(file: String, text: String): String = {
    checked = None
    view = None
    val trace = new ProofTrace(file)
    val env = ElabEnv(searchPaths = List(Path.of("stdlib"), Path.of("examples")),
      sourceOverrides = sources.updated(Path.of(file), text), proofTrace = Some(trace), holeCollectionMode = true)
    val result = checkBuffer(file, text, env)
    view = Some(new InfoView(trace, result.toOption, result.left.toOption))
    checked = result.toOption.filter(_.holes.isEmpty)
    val steps = trace.entries.toList.flatMap(_.steps.map(_.span.toJson))
    result.fold(d => Json.obj("error" -> d.toJson, "steps" -> Json.Arr(steps)), e => Json.obj(
      "steps" -> Json.Arr(steps),
      "directives" -> Json.Arr(e.directives.filter(_.span.file == file).map(_.toJson)),
      "axiomFree" -> Json.Bool(e.kernelEnv.allAxiomsUsed.isEmpty),
      "holes" -> Json.Arr(e.holes.map(h => h.span.toJson)),
      "properties" -> Json.Num(e.kernelEnv.defs.values.count(_.isProperty))
    )).compact
  }

  @JSExportTopLevel("info")
  def info(line: Int, col: Int): String =
    view.flatMap(_.info(line, col)).getOrElse(Json.Null).compact

  @JSExportTopLevel("compile")
  def compile(): Uint8Array = {
    val env = checked.getOrElse(throw new IllegalArgumentException("Resolve errors and holes before running"))
    val module = Erasure.extract(env, Erasure.ExtractionOptions(requireAxiomFree = true))
      .fold(msg => throw new IllegalArgumentException(msg), identity)
    val bytes = WasmEmitter.emit(module)
    val result = new Uint8Array(bytes.length)
    bytes.indices.foreach(i => result(i) = (bytes(i) & 255).toShort)
    result
  }
}
