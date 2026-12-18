package tautic.lsp

import java.net.URI
import java.nio.file.{Files, Path}
import tautic.tooling.ProjectSources
import scala.collection.mutable
import scala.util.{Try, boundary}
import scala.util.boundary.break
import tautic.elab.{ElabEnv, Elaborator}
import tautic.syntax.{Lexer, SurfaceModules, TokenKind}
import tautic.util.{Json, Span}

private[lsp] final case class Buffer(uri: String, text: String, definitions: Definitions)

/** Index only source files below explicit client roots. Open documents shadow disk copies. */
private[lsp] final class Workspace(searchPaths: List[Path]) {
  private var roots = List.empty[Path]
  private def path(uri: String): Option[Path] =
    Try(Path.of(URI.create(uri)).toAbsolutePath.normalize()).toOption

  def initialize(params: Json): Unit = {
    val folders = params.field("workspaceFolders").flatMap(_.asArr).getOrElse(Nil)
      .flatMap(_.field("uri").flatMap(_.asString))
    roots = (if (folders.nonEmpty) folders else params.field("rootUri").flatMap(_.asString).toList)
      .flatMap(path).filter(p => p.getParent != null && Files.isDirectory(p)).distinct
  }

  private def files(bestEffort: Boolean = false): List[Path] =
    ProjectSources.scan(roots, bestEffort)

  // Cache only compact symbol trees, never checked terms or editor buffers.
  private final case class Cached(digest: String, dependencies: Set[Path], outline: List[Outline])
  private val outlines = mutable.Map.empty[Path, Cached]

  def invalidate(changed: Set[Path]): Unit =
    outlines.filterInPlace((p, c) => !changed(p) && !c.dependencies.exists(changed))

  def symbols(open: List[Buffer], query: String): List[(String, String, Outline)] = {
    val active = open.flatMap(b => path(b.uri).map(_ -> b.text)).toMap
    val filesNow = files(bestEffort = true)
    val paths = filesNow.toSet
    outlines.filterInPlace((p, _) => paths(p) && !active.contains(p))
    val key = query.trim.toLowerCase(java.util.Locale.ROOT)
    def matches(uri: String, container: String, entries: List[Outline]): List[(String, String, Outline)] =
      entries.flatMap { item =>
        val full = if (container.isEmpty) item.name else s"$container.${item.name}"
        val hit = if (full.toLowerCase(java.util.Locale.ROOT).contains(key))
          List((uri, container, item)) else Nil
        hit ++ matches(uri, full, item.children)
      }
    val live = open.flatMap(b => matches(b.uri, "", b.definitions.outline))
    val disk = filesNow.filterNot(active.contains).flatMap { p =>
      val uri = p.toUri.toString
      Try(Files.readString(p)).toOption.toList.flatMap { text =>
        val digest = java.util.HexFormat.of().formatHex(java.security.MessageDigest.getInstance("SHA-256")
          .digest(text.getBytes(java.nio.charset.StandardCharsets.UTF_8)))
        val cached = outlines.get(p).filter(_.digest == digest).orElse {
          SurfaceModules.resolve(p.toString, text, searchPaths, overrides = active).toOption.flatMap { surface =>
            surface.parse().toOption.map { decls =>
              val result = Cached(digest, surface.dependencies, new Definitions(Some(surface), decls).outline)
              outlines(p) = result
              result
            }
          }
        }
        cached.toList.flatMap(c => matches(uri, "", c.outline))
      }
    }
    (live ++ disk).sortBy { (uri, _, item) =>
      val n = item.name.toLowerCase(java.util.Locale.ROOT)
      (if (n == key) 0 else if (n.startsWith(key)) 1 else 2, n, uri, item.selection.start.offset)
    }
  }

  def editable(uri: String): Boolean = path(uri).exists { p =>
    !Files.isSymbolicLink(p) && roots.exists { root =>
      p.startsWith(root) && Try(p.toRealPath().startsWith(root.toRealPath())).getOrElse(false)
    }
  }

  private def load(uri: String, text: String, overrides: Map[Path, String]): Option[Buffer] = path(uri).flatMap { p =>
    SurfaceModules.resolve(p.toString, text, searchPaths, overrides = overrides).toOption.flatMap { surface =>
      surface.parse().toOption.map { ds =>
        Buffer(uri, text, new Definitions(Some(surface), ds))
      }
    }
  }

  def read(uri: String, overrides: Map[Path, String]): Option[Buffer] =
    path(uri).flatMap(p => Try(Files.readString(p)).toOption).flatMap(load(uri, _, overrides))

  // A syntax-only pass suffices for references. Never run proof search while scanning the workspace.
  private def mentions(uri: String, text: String, name: String): Boolean =
    text.contains(name) && Lexer.tokenize(uri, text).forall(_.exists(_.kind match {
      case TokenKind.Ident(n) => n == name
      case TokenKind.InterpStr(raw) => raw.contains(name)
      case _ => false
    }))

  def closed(open: List[Buffer], target: Definition, symbol: Option[String], replacement: Option[String]): List[Buffer] = {
    val active = open.flatMap(b => path(b.uri).map(_ -> b.text)).toMap
    files().filterNot(active.contains).flatMap { p =>
      val text = Files.readString(p)
      if (!symbol.exists(text.contains) && !mentions(p.toString, text, target.name) &&
          !replacement.exists(n => n.nonEmpty && mentions(p.toString, text, n))) None
      else {
        val uri = p.toUri.toString
        val buffer = load(uri, text, active)
        if (replacement.isDefined && buffer.isEmpty && mentions(uri, text, target.name)) throw new IllegalArgumentException(s"Cannot parse $p")
        buffer.foreach(_.definitions.link(target))
        buffer
      }
    }
  }

  def rename(name: String, replacement: String, edits: List[(Buffer, List[Span])],
             open: List[Buffer], buffers: List[Buffer], target: Span): Either[String, Unit] = boundary {
    val valid = Lexer.tokenize("<rename>", replacement).toOption.exists { ts =>
      ts.map(_.kind) == Vector(TokenKind.Ident(replacement), TokenKind.Eof)
    }
    if (!valid || replacement == "_" || replacement == name)
      break(Left("Choose a different, non-reserved identifier."))
    for (buffer <- buffers) {
      val defs = buffer.definitions
      if (!defs.parsed && mentions(buffer.uri, buffer.text, name))
        break(Left(s"Cannot safely analyze ${buffer.uri}."))
      if (defs.dependsOn(target.file)) {
        if (defs.hasInterpolation(name))
          break(Left(s"Cannot safely rename inside string interpolation in ${buffer.uri}."))
        if (defs.hasName(replacement))
          break(Left(s"'$replacement' already occurs in ${buffer.uri}."))
      }
    }
    val overrides = mutable.Map.from(open.flatMap(b => path(b.uri).map(_ -> b.text)))
    for ((buffer, spans) <- edits) {
      if (!editable(buffer.uri)) break(Left("Rename would edit a file outside the workspace."))
      if (buffer.definitions.hasName(replacement))
        break(Left(s"'$replacement' already occurs in ${buffer.uri}."))
      if (buffer.definitions.hasInterpolation(name))
        break(Left("Cannot safely rename inside string interpolation."))
      val next = spans.sortBy(_.start.offset).reverse.foldLeft(buffer.text) { (text, s) =>
        if (text.slice(s.start.offset, s.end.offset) != name)
          break(Left("The declaration changed. Refresh the document before renaming."))
        text.patch(s.start.offset, replacement, name.length)
      }
      overrides(path(buffer.uri).get) = next
    }
    val env = ElabEnv(searchPaths = searchPaths, sourceOverrides = overrides.toMap, holeCollectionMode = true)
    for ((buffer, _) <- edits) {
      val p = path(buffer.uri).get
      if (!open.exists(_.uri == buffer.uri) && Files.readString(p) != buffer.text)
        break(Left(s"${p.getFileName} changed on disk. Retry the rename."))
      Elaborator.checkSource(p.toString, overrides(p), env) match {
        case Left(d) => break(Left(s"Rename would fail verification in ${p.getFileName}: ${d.message}"))
        case Right(_) => ()
      }
    }
    Right(())
  }
}
