package tautic.web

import scala.scalajs.js
import scala.scalajs.js.annotation.JSExportTopLevel
import scala.scalajs.js.typedarray.Uint8Array
import tautic.backend.WasmEmitter
import tautic.elab.{ElabEnv, Elaborator, LibraryImage}
import tautic.extract.{Erasure, IntegerNumbers}
import tautic.lsp.InfoView
import tautic.platform.Path
import tautic.syntax.{LocalNames, Operator, SurfaceHeader, SurfaceModules, TopDecl}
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
  private var originals = Map.empty[Path, String]
  private var images = js.Dictionary.empty[js.Any]
  private var hit = false

  @JSExportTopLevel("usedLibrary")
  def usedLibrary(): Boolean = hit

  // Called by the static site builder with only stdlib files in scope. Hands over one image at
  // a time, because all of them together do not fit in memory. The second copy went through
  // `read`, and the builder checks that it equals the first.
  @JSExportTopLevel("buildLibrary")
  def buildLibrary(files: js.Dictionary[String], emit: js.Function3[String, js.Any, js.Any, Unit]): Unit = {
    val lib = files.iterator.collect { case (n, s) if n.startsWith("stdlib/") => Path.of(n) -> s }.toMap
    val names = lib.keys.map(_.value.stripPrefix("/stdlib/").stripSuffix(".taut")).toSet
    val groups = files.iterator.map { case (n, s) =>
      SurfaceHeader.extract(n, s).toOption.toList.flatMap(_.imports.map(_.module)).takeWhile(names)
    }.filter(_.nonEmpty).toSet ++ names.map(List(_))
    val base = ElabEnv(sourceOverrides = lib, searchPaths = List(Path.of("stdlib")), holeCollectionMode = true)
    val prefixes = scala.collection.mutable.Map(List.empty[String] -> base)
    def verify(group: List[String]): ElabEnv = prefixes.getOrElseUpdate(group, {
      val prior = verify(group.init)
      val decl = TopDecl.ImportDecl(group.last, tautic.syntax.ImportSelector.Wildcard, tautic.util.Span.synthetic)
      Elaborator.elaborateDecls(prior, List(decl)).fold(d => throw new Exception(d.toString), identity)
    })
    groups.toList.sortBy(_.mkString(",")).foreach { group =>
      val env = verify(group)
      val raw = LibraryImage.write(env)
      emit(group.mkString(","), raw, LibraryImage.write(LibraryImage.read(raw, base)))
    }
  }

  @JSExportTopLevel("installLibrary")
  def installLibrary(lib: js.Dictionary[String], data: js.Dictionary[js.Any]): Unit = {
    originals = lib.iterator.map((n, s) => Path.of(n) -> s).toMap
    images = data
    cached = None
  }

  private def checkBuffer(file: String, text: String, initial: ElabEnv) = {
    val paths = SurfaceModules.searchPaths(file, initial.searchPaths)
    val path = Path.of(file)
    SurfaceModules.resolve(file, text, paths, overrides = initial.sourceOverrides).flatMap { surface =>
      surface.parse().flatMap { parsed =>
        val (module, declarations) = parsed match {
          case List(TopDecl.ModuleDecl(name, body, _)) => (Some(name), body)
          case _ => (None, parsed)
        }
        val env = initial.in(surface, paths).copy(loadedModules = module.toSet)
        val (imports, local) = declarations.span(_.isInstanceOf[TopDecl.ImportDecl])
        if (imports.isEmpty || surface.dependencies.contains(path))
          Elaborator.elaborateDecls(env, declarations)
        else {
          val key = ImportKey(file, module, imports, surface.visible, initial.sourceOverrides.removed(path))
          val prefix = cached match {
            case Some((previous, verified)) if previous == key =>
              Right(verified.copy(proofTrace = initial.proofTrace, sourceOverrides = initial.sourceOverrides))
            case _ =>
              val names = imports.collect { case d: TopDecl.ImportDecl => d.moduleName }
              val pristine = surface.dependencies.nonEmpty && surface.dependencies.forall { p =>
                originals.get(p).exists(s => initial.sourceOverrides.get(p).contains(s))
              } && module.forall(m => !surface.dependencies.contains(Path.of("stdlib", m + ".taut")))
              val library = surface.dependencies.map(p => p.getFileName.toString.stripPrefix("/").stripSuffix(".taut") -> p).toMap
              // Preserve import order. Never merge independently checked environments.
              val restored = if (!pristine) None else names.inits.filter(_.nonEmpty).collectFirst {
                case group if images.contains(group.mkString(",")) =>
                  (LibraryImage.read(images(group.mkString(",")), env).copy(importedFrom = library), imports.drop(group.size))
              }
              hit = restored.nonEmpty
              val (start, remaining) = restored.getOrElse((env, imports))
              Elaborator.elaborateDecls(start, remaining).map { verified =>
                if (verified.holes.isEmpty && verified.kernelEnv.allAxiomsUsed.isEmpty)
                  cached = Some(key -> verified.copy(proofTrace = None, sourceOverrides = Map.empty))
                verified
              }
          }
          // The qualified names depend on the text after the imports, which the cache key leaves out.
          prefix.flatMap(e => Elaborator.elaborateDecls(e.forFile(env), local))
        }
      }
    }
  }

  @JSExportTopLevel("install")
  def install(files: js.Dictionary[String]): Unit =
    sources = files.iterator.map((name, text) => Path.of(name) -> text).toMap

  @JSExportTopLevel("check")
  def check(file: String, text: String): String = {
    hit = false
    checked = None
    view = None
    val trace = new ProofTrace(file)
    val env = ElabEnv(searchPaths = List(Path.of("stdlib"), Path.of("examples")),
      sourceOverrides = sources.updated(Path.of(file), text), proofTrace = Some(trace), holeCollectionMode = true)
    val result = checkBuffer(file, text, env).left.map(LocalNames.readable)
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
    // The operations of an edited BigUInt.taut may have another meaning.
    val edited = List("BigUInt", "WellFounded").map(m => Path.of("stdlib", m + ".taut")).exists(p => originals.get(p).exists(s => sources.get(p).exists(_ != s)))
    val bytes = WasmEmitter.emit(if (edited) module else IntegerNumbers.lower(env, module))
    val result = new Uint8Array(bytes.length)
    bytes.indices.foreach(i => result(i) = (bytes(i) & 255).toShort)
    result
  }
}
