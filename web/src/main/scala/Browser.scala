package tautic.web

import scala.scalajs.js
import scala.scalajs.js.annotation.JSExportTopLevel
import scala.scalajs.js.typedarray.Uint8Array
import tautic.backend.WasmEmitter
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.Erasure
import tautic.lsp.InfoView
import tautic.platform.Path
import tautic.tactic.ProofTrace
import tautic.util.Json

object Browser {
  private var sources = Map.empty[Path, String]
  private var view: Option[InfoView] = None
  private var checked: Option[ElabEnv] = None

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
    val result = Elaborator.checkSource(file, text, env)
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
