package tautic.lsp

import java.io.{BufferedInputStream, InputStream, OutputStream}
import java.net.URI
import java.nio.charset.StandardCharsets
import java.nio.file.{Path, Paths}
import scala.collection.mutable
import tautic.explain.Explain
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.Pretty
import tautic.syntax.{LocalNames, Operator, Packages, SurfaceModules, TopDecl}
import tautic.util.{Diagnostic, Json, Span}

/**
 * Zero-dependency Language Server Protocol (LSP 3.17) server over JSON-RPC 2.0 stdio.
 *
 * Supported capabilities:
 * - `textDocument/publishDiagnostics` (live kernel + contract + `?hole` diagnostics)
 * - `textDocument/hover` (verified types for `def`/`property`/`enum`/`case class` and `?hole` goals + tactics)
 * - definition, references, documentHighlight and checked rename for workspace definitions
 * - `textDocument/documentSymbol` (outline of modules, enums, case classes, defs, properties)
 * - `textDocument/completion` (keywords, tactics, and in-scope verified definitions)
 */
final class LspServer(searchPaths: List[Path]) {

  private final case class DocState(
    uri: String,
    fileName: String,
    text: String,
    operators: Map[String, Operator],
    symbolRefs: Vector[(Span, String)],
    env: Option[ElabEnv],
    definitions: Definitions,
    parsed: Boolean,
    infoView: InfoView,
    names: LocalNames,
    ownership: Option[Ownership]
  )

  // Include failed lookup candidates so creating a missing module also repairs importers.
  private val dependencies = mutable.Map.empty[String, Set[Path]]
  private val versions = mutable.Map.empty[String, Json]
  private var documentChanges = false
  private var relatedDiagnostics = false
  private var versionedDiagnostics = false
  private val workspace = new Workspace(searchPaths)
  private val imports = new ImportCache
  private val probes = mutable.Map.empty[String, Probe]
  private var snippets = false
  private var refreshHints = false
  private var settings = Ownership.Settings()
  private val complete = mutable.Map.empty[String, (String, Ownership)]
  private val docs = mutable.Map.empty[String, DocState]
  private var shutdownRequested = false

  /** Run the LSP stdio message loop until `exit` or EOF. */
  def runStdio(in: InputStream = System.in, out: OutputStream = System.out): Unit = {
    val bin = new BufferedInputStream(in)
    var running = true
    while (running) {
      readFrame(bin) match {
        case None =>
          running = false
        case Some(payload) =>
          Json.parse(payload) match {
            case Left(_) => ()
            case Right(msg) =>
              val (responses, shouldExit) = handleMessage(msg)
              responses.foreach(writeFrame(out, _))
              if (shouldExit) running = false
          }
      }
    }
  }

  /** Pure JSON-RPC handler: returns outgoing responses/notifications and whether to exit. */
  def handleMessage(msg: Json): (List[Json], Boolean) = {
    val methodOpt = msg.field("method").flatMap(_.asString)
    val idOpt = msg.field("id")
    val params = msg.field("params").getOrElse(Json.obj())

    methodOpt match {
      case Some("initialize") =>
        workspace.initialize(params)
        val publish = params.field("capabilities").flatMap(_.field("textDocument"))
          .flatMap(_.field("publishDiagnostics"))
        relatedDiagnostics = publish.flatMap(_.field("relatedInformation")).contains(Json.Bool(true))
        versionedDiagnostics = publish.flatMap(_.field("versionSupport")).contains(Json.Bool(true))
        documentChanges = params.field("capabilities").flatMap(_.field("workspace"))
          .flatMap(_.field("workspaceEdit")).flatMap(_.field("documentChanges")).contains(Json.Bool(true))
        params.field("initializationOptions").foreach(o => settings = Ownership.Settings.from(o, settings))
        refreshHints = params.field("capabilities").flatMap(_.field("workspace")).flatMap(_.field("inlayHint"))
          .flatMap(_.field("refreshSupport")).contains(Json.Bool(true))
        snippets = params.field("capabilities").flatMap(_.field("textDocument")).flatMap(_.field("completion"))
          .flatMap(_.field("completionItem")).flatMap(_.field("snippetSupport")).contains(Json.Bool(true))
        val result = Json.obj(
          "serverInfo" -> Json.obj(
            "name" -> Json.Str("tautic-lsp"),
            "version" -> Json.Str(tautic.Main.Version)
          ),
          "capabilities" -> Json.obj(
            "textDocumentSync" -> Json.Num(1), // Full sync
            "experimental" -> Json.obj("tauticInfoView" -> Json.Bool(true)),
            "codeActionProvider" -> Json.obj("codeActionKinds" -> Json.arr(Json.Str("quickfix"))),
            "inlayHintProvider" -> Json.Bool(true),
            "hoverProvider" -> Json.Bool(true),
            "signatureHelpProvider" -> Json.obj("triggerCharacters" -> Json.arr(Json.Str("("), Json.Str(","))),
            "renameProvider" -> Json.obj("prepareProvider" -> Json.Bool(true)),
            "referencesProvider" -> Json.Bool(true),
            "documentHighlightProvider" -> Json.Bool(true),
            "documentFormattingProvider" -> Json.Bool(true),
            "definitionProvider" -> Json.Bool(true),
            "workspaceSymbolProvider" -> Json.Bool(true),
            "documentSymbolProvider" -> Json.Bool(true),
            "completionProvider" -> Json.obj(
              "resolveProvider" -> Json.Bool(true),
              "triggerCharacters" -> Json.Arr(List(Json.Str("."), Json.Str("?")))
            )
          )
        )
        (idOpt.map(id => rpcResult(id, result)).toList, false)

      case Some("initialized") =>
        (Nil, false)

      case Some("shutdown") =>
        shutdownRequested = true
        (idOpt.map(id => rpcResult(id, Json.Null)).toList, false)

      case Some("exit") =>
        (Nil, true)

      case Some("textDocument/didOpen") =>
        val td = params.field("textDocument").getOrElse(Json.obj())
        val uri = td.field("uri").flatMap(_.asString).getOrElse("")
        val text = td.field("text").flatMap(_.asString).getOrElse("")
        versions(uri) = td.field("version").getOrElse(Json.Null)
        (refresh(uri, text), false)

      case Some("textDocument/didChange") =>
        val td = params.field("textDocument").getOrElse(Json.obj())
        val uri = td.field("uri").flatMap(_.asString).getOrElse("")
        val change = params
          .field("contentChanges")
          .flatMap(_.asArr)
          .flatMap(_.lastOption)
          .filter(_.field("range").isEmpty)
          .flatMap(_.field("text"))
          .flatMap(_.asString)
        val version = td.field("version").getOrElse(Json.Null)
        val stale = for {
          previous <- versions.get(uri).flatMap(_.asInt)
          incoming <- version.asInt
        } yield incoming <= previous
        change.filterNot(_ => stale.contains(true)) match {
          case None => (Nil, false)
          case Some(text) =>
            versions(uri) = version
            (refresh(uri, text), false)
        }

      case Some("textDocument/didSave") =>
        val td = params.field("textDocument").getOrElse(Json.obj())
        val uri = td.field("uri").flatMap(_.asString).getOrElse("")
        val textOpt = params.field("text").flatMap(_.asString).orElse(docs.get(uri).map(_.text))
        textOpt match {
          case Some(text) => (refresh(uri, text), false)
          case None       => (Nil, false)
        }

      case Some("textDocument/didClose") =>
        val uri = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).getOrElse("")
        dependencies.remove(uri)
        docs.remove(uri)
        imports.remove(uri)
        complete.remove(uri)
        probes.remove(uri)
        reports.remove(uri)
        versions.remove(uri)
        val clear = rpcNotification(
          "textDocument/publishDiagnostics",
          Json.obj("uri" -> Json.Str(uri), "diagnostics" -> Json.Arr(Nil))
        )
        (clear :: recheck(filePath(uri).toSet), false)

      case Some("workspace/didChangeConfiguration") =>
        val next = params.field("settings").flatMap(_.field("tautic")).fold(settings)(Ownership.Settings.from(_, settings))
        if (next == settings) (Nil, false)
        else {
          settings = next
          (docs.values.toList.sortBy(_.uri).map(d => analyzeAndPublish(d.uri, d.text)) ++ hintRefresh, false)
        }

      case Some("workspace/didChangeWatchedFiles") =>
        val changed = params.field("changes").flatMap(_.asArr).getOrElse(Nil)
          .flatMap(_.field("uri").flatMap(_.asString).flatMap(filePath)).toSet
        (recheck(changed -- openSources.keySet), false)

      case Some(method @ ("textDocument/inlayHint" | "textDocument/codeAction")) =>
        val uri = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).getOrElse("")
        val range = params.field("range").getOrElse(Json.obj())
        val items = docs.get(uri).map { doc =>
          if (method == "textDocument/inlayHint") {
            val own = if (settings.hints) passingHints(doc, range) else Nil
            Json.Arr(doc.infoView.hints(range).asArr.getOrElse(Nil) ++ own)
          } else {
            val only = params.field("context").flatMap(_.field("only")).flatMap(_.asArr)
            if (only.exists(kinds => !kinds.contains(Json.Str("quickfix")))) Json.arr()
            else Json.Arr(doc.infoView.actions(uri, range, versions.get(uri).filter(_ => documentChanges),
              (span, replacement) => validatesFix(doc, span, replacement)).asArr.getOrElse(Nil) ++ cloneFixes(doc, range) ++ nameFixes(doc, range))
          }
        }
        (idOpt.map(id => rpcResult(id, items.getOrElse(Json.Arr(Nil)))).toList, false)

      case Some("textDocument/formatting") =>
        // A file with a lexical error stays as it is. Its diagnostics say why.
        val edits = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).flatMap(docs.get).toList.flatMap { doc =>
          tautic.tooling.Formatter.format(doc.fileName, doc.text).toOption.filter(_ != doc.text).map { text =>
            val lines = doc.text.split("\n", -1)
            Json.obj("range" -> Json.obj(
              "start" -> Json.obj("line" -> Json.Num(0), "character" -> Json.Num(0)),
              "end" -> Json.obj("line" -> Json.Num(lines.length - 1), "character" -> Json.Num(lines.last.length))),
              "newText" -> Json.Str(text))
          }
        }
        (idOpt.map(id => rpcResult(id, Json.Arr(edits))).toList, false)

      case Some(method @ ("textDocument/hover" | "tautic/infoview")) =>
        val uri = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).getOrElse("")
        val pos = params.field("position").getOrElse(Json.obj())
        val line0 = pos.field("line").flatMap(_.asInt).getOrElse(0)
        val char0 = pos.field("character").flatMap(_.asInt).getOrElse(0)
        val hoverJson = docs.get(uri).flatMap { doc =>
          scala.util.Try {
            if (method == "tautic/infoview") doc.infoView.info(line0, char0).orElse(computeHover(uri, line0, char0))
            else doc.infoView.hover(line0, char0).orElse(localHover(doc, line0, char0)).orElse(computeHover(uri, line0, char0))
          }.toOption.flatten
        }.getOrElse(Json.Null)
        (idOpt.map(id => rpcResult(id, hoverJson)).toList, false)

      case Some(method @ ("textDocument/definition" | "textDocument/references" |
          "textDocument/documentHighlight" | "textDocument/prepareRename" | "textDocument/rename")) =>
        val answer = try navigation(method, params) catch {
          case scala.util.control.NonFatal(e) => Left(Option(e.getMessage).getOrElse("Cannot read workspace"))
        }
        (idOpt.map(id => answer.fold(reason => Json.obj("jsonrpc" -> Json.Str("2.0"), "id" -> id,
          "error" -> Json.obj("code" -> Json.Num(-32803), "message" -> Json.Str(reason))),
          rpcResult(id, _))).toList, false)

      case Some("workspace/symbol") =>
        val query = params.field("query").flatMap(_.asString).getOrElse("")
        val symbols = workspace.symbols(openBuffers, query).map { (uri, container, item) =>
          Json.obj("name" -> Json.Str(item.name), "kind" -> Json.Num(item.kind),
            "containerName" -> Json.Str(container), "location" -> location(uri -> item.selection))
        }
        (idOpt.map(id => rpcResult(id, Json.Arr(symbols))).toList, false)

      case Some("textDocument/documentSymbol") =>
        val uri = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).getOrElse("")
        val syms = docs.get(uri).map(d => d.definitions.outline.map(documentSymbol)).getOrElse(Nil)
        (idOpt.map(id => rpcResult(id, Json.Arr(syms))).toList, false)

      case Some("tautic/surface") =>
        val uri = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).getOrElse("")
        val file = uriToFileName(uri)
        val surface = docs.get(uri) match {
          case Some(doc) => SurfaceModules.resolve(file, doc.text, searchPaths, overrides = openSources)
          case None => SurfaceModules.fromFile(Paths.get(file), searchPaths, openSources)
        }
        (idOpt.map(id => rpcResult(id, surface.fold(_.toJson, _.json))).toList, false)

      case Some("textDocument/signatureHelp") =>
        val help = for {
          uri <- params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString)
          doc <- docs.get(uri)
          pos <- params.field("position")
          line <- pos.field("line").flatMap(_.asInt)
          col <- pos.field("character").flatMap(_.asInt)
          value <- SignatureHelp(doc.fileName, doc.text, line, col, Option.when(doc.parsed)(doc.definitions),
            prefix => recoverSignatures(doc.fileName, prefix))
        } yield value
        (idOpt.map(id => rpcResult(id, help.getOrElse(Json.Null))).toList, false)

      case Some("textDocument/completion") =>
        val uri = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).getOrElse("")
        val at = for {
          pos <- params.field("position")
          line <- pos.field("line").flatMap(_.asInt)
          col <- pos.field("character").flatMap(_.asInt)
          doc <- docs.get(uri)
          offset <- offsetAt(doc.text, line, col)
        } yield (doc, offset)
        val (items, partial) = at.fold(computeCompletions(uri) -> false)((doc, offset) => completions(doc, offset))
        (idOpt.map(id => rpcResult(id, Json.obj("isIncomplete" -> Json.Bool(partial), "items" -> Json.Arr(items)))).toList, false)

      case Some("completionItem/resolve") =>
        val item = params match { case Json.Obj(fields) => fields; case _ => Nil }
        val comment = params.field("data").flatMap(documentation)
        (idOpt.map(id => rpcResult(id, Json.Obj(item ++ comment.map(c =>
          "documentation" -> Json.obj("kind" -> Json.Str("markdown"), "value" -> Json.Str(c)))))).toList, false)

      case Some(_) =>
        // Unknown request: reply with null if it had an id, ignore notifications
        (idOpt.map(id => rpcResult(id, Json.Null)).toList, false)

      case None =>
        (Nil, false)
    }
  }

  private def navigation(method: String, params: Json): Either[String, Json] = {
    val highlight = method == "textDocument/documentHighlight"
    val rename = method == "textDocument/rename"
    val prepare = method == "textDocument/prepareRename"
    val cursor = for {
      uri <- params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString)
      doc <- docs.get(uri)
      pos <- params.field("position")
      line <- pos.field("line").flatMap(_.asInt)
      col <- pos.field("character").flatMap(_.asInt)
      definition <- doc.definitions.lookup(line, col)
      target <- currentLocation(uri, definition)
    } yield (doc, line, col, definition.name, target)

    if (cursor.isEmpty) {
      if (rename) return Left("No unambiguous definition here.")
      return Right(if (highlight || method == "textDocument/references") Json.Arr(Nil) else Json.Null)
    }
    val (doc, line, col, name, target) = cursor.get
    if (method == "textDocument/definition") return Right(location(target))
    val open = openBuffers
    val owner = open.find(_.uri == target._1).orElse(workspace.read(target._1, openSources))
    if (prepare || rename) {
      val at = doc.definitions.identifierAt(line, col)
      if (!workspace.editable(target._1) || !owner.exists(_.definitions.canRename(name, target._2)) || at.isEmpty)
        return if (prepare) Right(Json.Null) else Left("Choose a function, property, type, constructor, value or local binding of the workspace. Operator declarations cannot be renamed.")
      if (prepare) return Right(spanToLspRange(at.get))
    }

    val global = owner.exists(_.definitions.unique(name).contains(target._2))
    val newName = params.field("newName").flatMap(_.asString).filter(_ => rename)
    val closed = if (highlight || !global) Nil else
      workspace.closed(open, Definition(name, target._2), doc.operators.get(name).flatMap(_.symbol), newName)
    val buffers = if (highlight || !global) open.filter(_.uri == doc.uri) else open ++ closed
    val refs = for {
      buffer <- buffers
      (span, candidate) <- buffer.definitions.candidates(name)
      if currentLocation(buffer.uri, candidate).contains(target)
      if span != target._2
    } yield (buffer.uri, span)
    val include = highlight || rename || params.field("context").flatMap(_.field("includeDeclaration")).contains(Json.Bool(true))
    val all = if (include && (!highlight || target._1 == doc.uri)) target :: refs else refs
    if (rename) {
      val replacement = newName.getOrElse("")
      val byUri = all.groupMap(_._1)(_._2)
      val edits = buffers.flatMap(b => byUri.get(b.uri).map(b -> _))
      if (edits.size != byUri.size) return Left("Cannot edit the whole reference set.")
      workspace.rename(name, replacement, edits, open, buffers, target._2).map { _ =>
        val changes = edits.map { (buffer, spans) =>
          buffer.uri -> Json.Arr(spans.map(s => Json.obj(
            "range" -> spanToLspRange(s), "newText" -> Json.Str(replacement))))
        }
        if (!documentChanges) Json.obj("changes" -> Json.Obj(changes))
        else Json.obj("documentChanges" -> Json.Arr(changes.map { (uri, replacements) =>
          Json.obj("textDocument" -> Json.obj("uri" -> Json.Str(uri),
            "version" -> versions.getOrElse(uri, Json.Null)), "edits" -> replacements)
        }))
      }
    } else Right(Json.Arr(all.map { ref =>
      if (highlight) Json.obj("range" -> spanToLspRange(ref._2)) else location(ref)
    }))
  }

  private def location(target: (String, Span)): Json =
    Json.obj("uri" -> Json.Str(target._1), "range" -> spanToLspRange(target._2))

  // A dependency can have unsaved edits. Never use a stale disk offset in its buffer.
  private def currentLocation(uri: String, target: Definition): Option[(String, Span)] =
    if (uriToFileName(uri) == target.file) Some(uri -> target.span)
    else docs.valuesIterator.find(_.fileName == target.file) match {
      case Some(other) => other.definitions.unique(target.name).map(other.uri -> _)
      case None => scala.util.Try(Path.of(target.file).toUri.toString -> target.span).toOption
    }

  private def uriToFileName(uri: String): String =
    try {
      if (uri.startsWith("file://")) Paths.get(URI.create(uri)).toString
      else uri
    } catch {
      case _: Throwable => uri
    }

  private def filePath(uri: String): Option[Path] =
    scala.util.Try(Path.of(URI.create(uri)).toAbsolutePath.normalize()).toOption

  private def openBuffers: List[Buffer] =
    docs.valuesIterator.map(d => Buffer(d.uri, d.text, d.definitions)).toList.sortBy(_.uri)

  private def openSources: Map[Path, String] =
    docs.valuesIterator.flatMap(d => filePath(d.uri).map(_ -> d.text)).toMap

  private def refresh(uri: String, text: String): List[Json] = {
    val changed = !docs.get(uri).exists(_.text == text)
    val first = analyzeAndPublish(uri, text)
    if (!changed) List(first)
    else recheck(filePath(uri).toSet, Some(uri)) match {
      case Nil => List(first)
      case others => (first :: others) ++ hintRefresh
    }
  }

  private def recheck(changed: Set[Path], except: Option[String] = None): List[Json] = {
    // Surface resolution reports the full transitive closure, including paths tried
    // before an error. Take a snapshot before analysis replaces dependency sets.
    workspace.invalidate(changed)
    val affected = dependencies.iterator.collect {
      case (uri, paths) if !except.contains(uri) && paths.exists(changed) => uri
    }.toList.sorted
    affected.flatMap(uri => docs.get(uri).map(d => analyzeAndPublish(uri, d.text)))
  }

  private def hintRefresh: List[Json] =
    Option.when(refreshHints)(Json.obj("jsonrpc" -> Json.Str("2.0"), "id" -> Json.Str("tautic-hints"),
      "method" -> Json.Str("workspace/inlayHint/refresh"))).toList

  private def overlaps(range: Json, span: Span): Boolean = {
    import scala.math.Ordering.Implicits.*
    def point(key: String) = range.field(key).map(p =>
      (p.field("line").flatMap(_.asInt).getOrElse(0) + 1, p.field("character").flatMap(_.asInt).getOrElse(0) + 1))
    point("start").forall(_ <= (span.end.line, span.end.col)) && point("end").forall((span.start.line, span.start.col) <= _)
  }

  /** Writes the present names of the library everywhere in the file. */
  private def nameFixes(doc: DocState, range: Json): List[Json] = {
    val names = doc.definitions.outdated
    if (!names.exists((span, _) => overlaps(range, span))) Nil
    else {
      val edits = Json.Arr(names.map((span, now) => Json.obj("range" -> spanToLspRange(span), "newText" -> Json.Str(now))))
      List(Json.obj("title" -> Json.Str("Use the present names of the library in this file"), "kind" -> Json.Str("quickfix"), "isPreferred" -> Json.Bool(true),
        "diagnostics" -> Json.Arr(doc.definitions.outdatedWarnings.map(diagnosticToLsp(_, None))), "edit" -> edit(doc, edits)))
    }
  }

  private def edit(doc: DocState, edits: Json): Json =
    versions.get(doc.uri).filter(_ => documentChanges).fold(Json.obj("changes" -> Json.obj(doc.uri -> edits))) { v =>
      Json.obj("documentChanges" -> Json.arr(Json.obj("textDocument" -> Json.obj("uri" -> Json.Str(doc.uri), "version" -> v), "edits" -> edits)))
    }

  /** Offers a `clone` that removes an ownership error, tried out in memory. The nearest place before the error comes first. */
  private def cloneFixes(doc: DocState, range: Json): List[Json] = for {
    own <- doc.ownership.filter(_ => settings.severity.nonEmpty).toList
    errors = own.errors
    error <- errors if overlaps(range, error.span)
    name <- error.hint.flatMap("Write '([^'.]+)\\.clone'".r.findFirstMatchIn(_)).map(_.group(1)).toList
    (before, after) = doc.definitions.usesAround(name, error.span.start.offset).partition(_.start.offset < error.span.start.offset)
    span <- (after.take(1) ++ before.reverse).filterNot(s => doc.text.startsWith(".clone", s.end.offset)).take(8).find { s =>
      val source = doc.text.patch(s.end.offset, ".clone", 0)
      load(doc.uri, doc.fileName, source).exists { l =>
        Elaborator.elaborateDecls(l.env, l.decls).exists { env =>
          val next = new Ownership(doc.fileName, env, l.decls ++ l.imported, l.definitions)
          next.known && next.errors.size < errors.size
        }
      }
    }.toList
  } yield {
    val at = spanToLspRange(span).field("end").get
    val edits = Json.arr(Json.obj("range" -> Json.obj("start" -> at, "end" -> at), "newText" -> Json.Str(".clone")))
    Json.obj("title" -> Json.Str(s"Pass a copy: $name.clone (line ${span.start.line})"), "kind" -> Json.Str("quickfix"),
      "isPreferred" -> Json.Bool(true), "diagnostics" -> Json.arr(diagnosticToLsp(shown(error), None)), "edit" -> edit(doc, edits))
  }

  /** While the text has an error or a hole, the marks of the last complete version stay, so lines do not jump during typing. */
  private def passingHints(doc: DocState, range: Json): List[Json] = {
    doc.ownership.filter(_.known).foreach(own => complete(doc.uri) = doc.text -> own)
    for {
      (text, own) <- complete.get(doc.uri).toList
      (span, passing) <- own.hints
      offset <- Ownership.moved(text, doc.text, span.start.offset)
      before = doc.text.take(offset)
      line = before.count(_ == '\n')
      character = offset - (before.lastIndexOf('\n') + 1)
      if within(range, line, character)
    } yield Ownership.inlay(Json.obj("line" -> Json.Num(line), "character" -> Json.Num(character)), passing)
  }

  private def within(range: Json, line: Int, character: Int): Boolean = {
    import scala.math.Ordering.Implicits.*
    def point(key: String) = range.field(key).map(p =>
      (p.field("line").flatMap(_.asInt).getOrElse(0), p.field("character").flatMap(_.asInt).getOrElse(0)))
    point("start").forall(_ <= (line, character)) && point("end").forall((line, character) <= _)
  }

  private def shown(error: Diagnostic): Diagnostic = error.copy(severity = settings.severity match {
    case Some(1) => Diagnostic.Severity.Error
    case Some(2) => Diagnostic.Severity.Warning
    case _ => Diagnostic.Severity.Info
  })

  private def validatesFix(doc: DocState, span: Span, replacement: String): Boolean = doc.env.exists { before =>
    val start = span.start.offset
    val length = span.end.offset - start
    val remaining = before.holes.filterNot(_.span == span)
    val source = doc.text.patch(start, replacement, length)
    val initial = ElabEnv(searchPaths = searchPaths, holeCollectionMode = remaining.nonEmpty,
      sourceOverrides = openSources ++ filePath(doc.uri).map(_ -> source))
    scala.util.Try(Elaborator.checkSource(doc.fileName, source, initial)).toOption.exists(_.exists { after =>
      val expected = remaining.map { h =>
        val shift = if (h.span.file == doc.fileName && h.span.start.offset >= span.end.offset)
          replacement.length - length else 0
        (h.span.file, h.span.start.offset + shift, h.name)
      }
      before.holes.size == remaining.size + 1 &&
        after.holes.map(h => (h.span.file, h.span.start.offset, h.name)) == expected
    })
  }

  private def recoverSignatures(file: String, prefix: String): Option[Definitions] = {
    val paths = SurfaceModules.searchPaths(file, searchPaths)
    val sources = openSources
    for {
      module <- SurfaceModules.resolve(file, prefix, paths, overrides = sources).toOption
      decls <- module.parse().toOption
    } yield {
      val index = new Definitions(Some(module), decls)
      module.dependencies.foreach { path =>
        val imported = sources.get(path) match {
          case Some(text) => SurfaceModules.resolve(path.toString, text, paths, overrides = sources)
          case None => SurfaceModules.fromFile(path, paths, sources)
        }
        imported.foreach(m => m.parse().foreach(index.addImport(m, _)))
      }
      index
    }
  }

  private def analyzeAndPublish(uri: String, text: String): Json = {
    val fileName = uriToFileName(uri)
    val docPaths =
      try {
        if (uri.startsWith("file://")) {
          val p = Paths.get(URI.create(uri))
          Option(p.getParent).toList ++ searchPaths
        } else searchPaths
      } catch {
        case _: Throwable => searchPaths
      }

    val overrides = openSources ++ filePath(uri).map(_ -> text)
    val sites = mutable.Map.empty[Path, Span]
    val surface = SurfaceModules.resolve(fileName, text, docPaths, overrides = overrides,
      onLookup = (p, site) => sites.getOrElseUpdate(p, site))
    dependencies(uri) = sites.keySet.toSet
    val operators = surface.toOption.map(_.visible).getOrElse(Map.empty[String, Operator])
    val names = surface.fold(_ => LocalNames.none, _.names)
    val parsed = surface.left.map(List(_)).flatMap(_.parseAll())
    val parsedDecls = parsed.getOrElse(Nil)
    val trace = new tautic.tactic.ProofTrace(fileName)
    val definitions = new Definitions(surface.toOption, parsedDecls)
    val imported = mutable.ListBuffer.empty[TopDecl]
    val initEnv = ElabEnv(searchPaths = docPaths.distinct, positions = Some(new tautic.util.Positions), holeCollectionMode = true,
      sourceOverrides = overrides.filter((path, _) => sites.contains(path)),
      proofTrace = Some(trace), onSource = Some { (s, ds) => definitions.addImport(s, ds); imported ++= ds })
    val diags = mutable.ListBuffer.empty[Json]

    val checked = for {
      module <- surface.left.map(List(_))
      ds <- parsed
      env = imports.load(uri, module, ds, initEnv.in(module, docPaths.distinct))
      result <- Elaborator.collectErrors(env, fileName)(Elaborator.elaborateDecls(_, ds))
    } yield {
      reports.request(uri, text, ds, env, result)
      result
    }
    checked match {
      case Left(errors) =>
        docs(uri) = DocState(uri, fileName, text, operators, Vector.empty, None, definitions, parsed.isRight, new InfoView(trace, None, Some(errors.head)), names, None)
        for (diag <- errors) {
          val imported = scala.util.Try(Path.of(diag.span.file).toAbsolutePath.normalize()).toOption
            .filterNot(p => filePath(uri).contains(p)).flatMap(p => sites.get(p).map(site => p -> site))
          val visible = imported.fold(diag) { (path, site) =>
            diag.copy(span = site, message = s"${path.getFileName}:${diag.span.start.line}: ${diag.message}")
          }
          val related = imported.filter(_ => relatedDiagnostics).map { (path, _) =>
            val target = docs.keysIterator.find(u => filePath(u).contains(path)).getOrElse(path.toUri.toString)
            Json.obj("location" -> location(target -> diag.span), "message" -> Json.Str(diag.message))
          }
          diags += diagnosticToLsp(visible, related)
        }

      case Right(env) =>
        val info = new InfoView(trace, Some(env), None)
        val ownership = new Ownership(fileName, env, parsedDecls ++ imported, definitions)
        docs(uri) = DocState(uri, fileName, text, operators,
          surface.toOption.map(_.symbolReferences).getOrElse(Vector.empty), Some(env), definitions, true, info, names, Some(ownership))
        diags ++= env.warnings.map(diagnosticToLsp(_, None))
        if (settings.severity.nonEmpty) diags ++= ownership.errors.map(e => diagnosticToLsp(shown(e), None))
        // Publish informational diagnostics for open `?holes` with tactic suggestions
        for (h <- env.holes if h.span.file == fileName) {
          val sugs = info.suggestionsAt(h.span).take(3).mkString(", ")
          val goalStr = LocalNames.readable(Pretty.show(h.expectedType, h.localCtx.names))
          val msg = s"Open proof hole ?${h.name.getOrElse("_")} : $goalStr" +
            (if (sugs.nonEmpty) s" (try: $sugs)" else "")
          diags += Json.obj(
            "range" -> spanToLspRange(h.span),
            "severity" -> Json.Num(3), // Information
            "code" -> Json.Str("HOLE"),
            "source" -> Json.Str("tautic"),
            "message" -> Json.Str(msg)
          )
        }
    }

    rpcNotification(
      "textDocument/publishDiagnostics",
      Json.Obj(List(
        "uri" -> Json.Str(uri),
        "diagnostics" -> Json.Arr(diags.toList)
      ) ++ versions.get(uri).filter(v => versionedDiagnostics && v.asInt.nonEmpty).map("version" -> _))
    )
  }

  /** The type of a local value or of a selected field or method. */
  private def localHover(doc: DocState, line0: Int, char0: Int): Option[Json] = for {
    span <- doc.definitions.identifierAt(line0, char0)
    name = doc.text.slice(span.start.offset, span.end.offset)
    selected = doc.text.take(span.start.offset).reverseIterator.dropWhile(_.isWhitespace).nextOption().contains('.')
    if selected || !doc.definitions.isGlobal(line0, char0)
    completion = new Completion(false, new ModuleIndex(Nil, Map.empty))
    item <- completion.items(probe(doc).at(doc.text, span.start.offset, span.end.offset), doc.text, "", false, Nil)
      .find(i => i.label == name && (selected || i.kind == Completion.Kind.Variable))
    if item.detail.nonEmpty && item.symbol.isEmpty
  } yield Json.obj("contents" -> Json.obj("kind" -> Json.Str("markdown"), "value" -> Json.Str(s"```tautic\n${item.detail}\n```")))

  private val reports = new Reports

  /** The statement in words at once, and the findings of the search as soon as they are there. */
  private def explained(doc: DocState, global: String, name: String): String =
    Explain.statement(doc.text, doc.definitions.decls, name).fold("") { said =>
      val findings = reports.of(doc.uri, doc.text) match {
        case Some(report) => report.flatMap(_.property(name)).getOrElse("")
        case None if tautic.explain.Lang.of(doc.text) == tautic.explain.Lang.Ja => "\n\n*間違いに気づけるかを調べています…*"
        case None => "\n\n*Looking for mistakes that go unnoticed…*"
      }
      s"**${said.replace("\n", "**\n\n**")}**$findings${proofOutline(doc, global)}\n\n---\n\n"
    }

  private def proofOutline(doc: DocState, name: String): String = {
    val lang = tautic.explain.Lang.of(doc.text)
    val title = if (lang == tautic.explain.Lang.Ja) "証明の流れ" else "Proof"
    doc.definitions.find(name).filter(_.file == doc.fileName)
      .flatMap(d => doc.definitions.around(d.span.start.offset)).flatMap(whole => doc.infoView.outline(whole, Explain.proofWords(doc.text, doc.definitions.decls, name)))
      .fold("")(o => s"\n\n$title\n\n$o")
  }

  private def computeHover(uri: String, line0: Int, char0: Int): Option[Json] = {
    docs.get(uri).flatMap { doc =>
      doc.env.flatMap { env =>
        val line1 = line0 + 1
        val col1 = char0 + 1

        val word = doc.symbolRefs.collectFirst {
          case (span, name) if span.start.line == line1 && span.start.col <= col1 && col1 < span.end.col => name
        }.getOrElse(wordAt(doc.text, line0, char0))
        if (word.isEmpty) None
        else {
          val global = doc.definitions.globalAt(line0, char0).getOrElse(doc.names.global(word))
          env.kernelEnv.defs.get(global).map { entry =>
            val kw = if (entry.isProperty) "property" else if (entry.isPartial) "partial def" else "def"
            val tyStr = LocalNames.readable(Pretty.show(entry.ty))
            val axNote =
              if (entry.axiomsUsed.isEmpty) "axiom-free"
              else s"axioms: ${entry.axiomsUsed.toList.sorted.mkString(", ")}"
            val label = doc.operators.get(word).flatMap(_.symbol).fold(LocalNames.readable(word))(sym => s"$sym alias ${LocalNames.readable(word)}")
            val passing = doc.ownership.flatMap(_.describe(LocalNames.readable(word))).fold("")("\n\n" + _)
            val comment = commentOf(doc, global).fold("")("\n\n" + _)
            val words = if (entry.isProperty) explained(doc, global, LocalNames.readable(word)) else ""
            val md = s"$words```tautic\n$kw $label : $tyStr\n```\n*Kernel-verified ($axNote)*$passing$comment"
            Json.obj("contents" -> Json.obj("kind" -> Json.Str("markdown"), "value" -> Json.Str(md)))
          }.orElse {
            env.kernelEnv.inductives.get(global).map { ind =>
              val ctors = ind.constructors.map(_.name).mkString(", ")
              val md = s"```tautic\nenum ${LocalNames.readable(ind.name)} : ${ind.sort}\n```\nConstructors: `$ctors`"
              Json.obj("contents" -> Json.obj("kind" -> Json.Str("markdown"), "value" -> Json.Str(md)))
            }
          }
        }
      }
    }
  }

  private def documentSymbol(item: Outline): Json = {
    val base = List("name" -> Json.Str(item.name), "kind" -> Json.Num(item.kind),
      "range" -> spanToLspRange(item.span), "selectionRange" -> spanToLspRange(item.selection))
    Json.Obj(if (item.children.isEmpty) base else base :+ ("children" -> Json.Arr(item.children.map(documentSymbol))))
  }

  /** Names for the cursor at `offset`, and whether typing more can add others. */
  private def completions(doc: DocState, offset: Int): (List[Json], Boolean) = {
    def part(c: Char) = c.isLetterOrDigit || c == '_' || c == '\''
    val before = doc.text.take(offset).reverseIterator.takeWhile(part).size
    val after = doc.text.drop(offset).takeWhile(part).length
    val word = doc.text.slice(offset - before, offset)
    if (word.headOption.exists(_.isDigit)) return (Nil, false)
    val paths = SurfaceModules.searchPaths(doc.fileName, searchPaths)
    val completion = new Completion(snippets, new ModuleIndex(paths, openSources, packagesOf(doc.fileName)))
    val position = probe(doc).at(doc.text, offset - before, offset + after)
    val items = completion.items(position, doc.text, word, doc.text.drop(offset + after).startsWith("("), Nil)
    val general = position match {
      case Probe.Position.Expression(s) if !s.tactic => computeCompletions(doc.uri, Some(completion.tacticItems(9)))
      case Probe.Position.Unknown(None) => computeCompletions(doc.uri)
      case _ => Nil
    }
    (items.map(_.json(doc.uri)) ++ general, word.isEmpty)
  }

  private def probe(doc: DocState): Probe = probes.getOrElseUpdate(doc.uri, new Probe(doc.fileName, load(doc.uri, doc.fileName, _)))

  /** Parses a variant of an open document and loads its imports, without checking the rest. */
  private def load(uri: String, fileName: String, text: String): Option[Loaded] = {
    val paths = SurfaceModules.searchPaths(fileName, searchPaths)
    val overrides = openSources
    SurfaceModules.resolve(fileName, text, paths, overrides = overrides).toOption.map { surface =>
      val decls = surface.parseKnown()
      val definitions = new Definitions(Some(surface), decls)
      val imported = List.newBuilder[TopDecl]
      val env = ElabEnv(searchPaths = paths, positions = Some(new tautic.util.Positions), holeCollectionMode = true, sourceOverrides = overrides,
        onSource = Some { (s, ds) => definitions.addImport(s, ds); imported ++= ds }).in(surface, paths)
      val loaded = imports.load(uri, surface, decls, env)
      Loaded(surface, decls, loaded, definitions, imported.result())
    }
  }

  private def offsetAt(text: String, line: Int, col: Int): Option[Int] = {
    var start = 0
    var row = 0
    while (row < line && start >= 0) {
      val next = text.indexOf('\n', start)
      start = if (next < 0) -1 else next + 1
      row += 1
    }
    Option.when(start >= 0 && line >= 0 && col >= 0)(start + col).filter { at =>
      at <= text.length && !text.substring(start, at).contains('\n')
    }
  }

  /** The comment above the declaration that a completion item names. */
  private def documentation(data: Json): Option[String] = for {
    uri <- data.field("uri").flatMap(_.asString)
    name <- data.field("name").flatMap(_.asString)
    doc <- docs.get(uri)
    comment <- data.field("module").flatMap(_.asString) match {
      case Some(module) =>
        val index = new ModuleIndex(SurfaceModules.searchPaths(doc.fileName, searchPaths), openSources, packagesOf(doc.fileName))
        index.text(module).flatMap { text =>
          val declaration = ("(?m)^.*\\b(?:def|property|enum|class|val|axiom)\\s+" + java.util.regex.Pattern.quote(name) + "\\b").r
          declaration.findFirstMatchIn(text).flatMap(m => Comments.above(text, text.take(m.end).count(_ == '\n')))
        }
      case None => commentOf(doc, name)
    }
  } yield comment

  private def packagesOf(file: String): Packages =
    scala.util.Try(tautic.platform.ProjectPackages.of(Some(Path.of(file)))).getOrElse(Packages.none)

  private def commentOf(doc: DocState, name: String): Option[String] =
    doc.definitions.find(name).flatMap { d =>
      val text = if (d.file == doc.fileName) Some(doc.text)
        else filePath(Path.of(d.file).toUri.toString).flatMap(p => openSources.get(p).orElse(scala.util.Try(java.nio.file.Files.readString(p)).toOption))
      text.flatMap(Comments.above(_, d.span.start.line - 1))
    }

  /** Everything that a file can contain. `types` is given if names come from elsewhere. */
  private def computeCompletions(uri: String, precise: Option[List[Completion.Item]] = None): List[Json] = {
    val keywords = List(
      "def", "property", "enum", "case class", "import", "requires", "ensures",
      "assert", "refine", "prove", "refl", "by", "calc", "match", "if", "else",
      "termination_by", "decreasing_by", "partial def", "private", "mutual", "forall", "exists", "and", "or", "BigInt"
    ).map { kw =>
      Json.obj("label" -> Json.Str(kw), "kind" -> Json.Num(14), "sortText" -> Json.Str("7" + kw)) // Keyword = 14
    }

    val tactics = precise.getOrElse(new Completion(snippets, new ModuleIndex(Nil, Map.empty)).tacticItems(8)).map(_.json(uri))

    val envItems = if (precise.nonEmpty) Nil else docs.get(uri).flatMap(d => d.env.map(d.names -> _)).toList.flatMap { (names, env) =>
      val defs = env.declared.defs.values.toList.filterNot { d =>
        d.name.startsWith("$") || (LocalNames.isLocal(d.name) && names.global(LocalNames.readable(d.name)) != d.name)
      }.sortBy(_.name).map { d =>
        Json.obj(
          "label" -> Json.Str(LocalNames.readable(d.name)),
          "kind" -> Json.Num(3), // Function = 3
          "detail" -> Json.Str(env.argumentModes(d.name) match {
            case Nil => LocalNames.readable(Pretty.show(d.ty))
            case modes => modes.mkString("(", ", ", ") ") + LocalNames.readable(Pretty.show(d.ty))
          })
        )
      }
      val inds = env.declared.inductives.values.toList.filter(i => names.sees(i.name)).sortBy(_.name).map { ind =>
        Json.obj(
          "label" -> Json.Str(LocalNames.readable(ind.name)),
          "kind" -> Json.Num(7), // Class = 7
          "detail" -> Json.Str(ind.sort.toString)
        )
      }
      defs ++ inds
    }

    val examples = tautic.syntax.SyntaxGuide.templates.map { t =>
      Json.obj("label" -> Json.Str(t.label), "kind" -> Json.Num(15), "sortText" -> Json.Str("8" + t.label),
        "insertText" -> Json.Str(t.text), "detail" -> Json.Str(t.detail))
    }
    val operators = docs.get(uri).toList.flatMap(_.operators.values).sortBy(_.name).flatMap { op =>
      (op.name :: op.symbol.toList).map { label =>
        Json.obj("label" -> Json.Str(label), "kind" -> Json.Num(24), "sortText" -> Json.Str("7" + label),
          "detail" -> Json.Str(s"${op.fixity} ${op.precedence} ${op.associativity} (${op.origin}.${op.name})"))
      }
    }
    examples ++ operators ++ keywords ++ tactics ++ envItems
  }

  private def wordAt(text: String, line0: Int, char0: Int): String = {
    val lines = text.split("\r?\n", -1)
    if (line0 < 0 || line0 >= lines.length) return ""
    val line = lines(line0)
    if (line.isEmpty) return ""
    val idx = math.max(0, math.min(char0, line.length - 1))
    def isIdent(c: Char): Boolean = c.isLetterOrDigit || c == '_'
    val anchor =
      if (isIdent(line.charAt(idx))) idx
      else if (idx > 0 && isIdent(line.charAt(idx - 1))) idx - 1
      else return ""
    var s = anchor
    while (s > 0 && isIdent(line.charAt(s - 1))) s -= 1
    var e = anchor
    while (e + 1 < line.length && isIdent(line.charAt(e + 1))) e += 1
    line.substring(s, e + 1)
  }

  private def spanToLspRange(span: Span): Json = {
    val sLine = math.max(0, span.start.line - 1)
    val sCol = math.max(0, span.start.col - 1)
    val eLine = math.max(sLine, span.end.line - 1)
    val eCol = math.max(if (eLine == sLine) sCol + 1 else 0, span.end.col - 1)
    Json.obj(
      "start" -> Json.obj("line" -> Json.Num(sLine), "character" -> Json.Num(sCol)),
      "end" -> Json.obj("line" -> Json.Num(eLine), "character" -> Json.Num(eCol))
    )
  }

  private def diagnosticToLsp(diag: Diagnostic, related: Option[Json]): Json = {
    val sev = diag.severity match {
      case Diagnostic.Severity.Error   => 1
      case Diagnostic.Severity.Warning => 2
      case Diagnostic.Severity.Info    => 3
    }
    val message = List(diag.message) ++ diag.expected.map("expected: " + _) ++
      diag.found.map("found: " + _) ++ diag.hint.map("hint: " + _)
    Json.Obj(List(
      "range" -> spanToLspRange(diag.span),
      "severity" -> Json.Num(sev),
      "code" -> Json.Str(diag.code),
      "source" -> Json.Str("tautic"),
      "message" -> Json.Str(message.mkString("\n")),
      "data" -> diag.aiPayload.getOrElse(Json.Null)
    ) ++ related.map(info => "relatedInformation" -> Json.arr(info)))
  }

  private def rpcResult(id: Json, result: Json): Json =
    Json.obj("jsonrpc" -> Json.Str("2.0"), "id" -> id, "result" -> result)

  private def rpcNotification(method: String, params: Json): Json =
    Json.obj("jsonrpc" -> Json.Str("2.0"), "method" -> Json.Str(method), "params" -> params)

  private def readFrame(in: BufferedInputStream): Option[String] = {
    var contentLength = -1
    var doneHeaders = false
    while (!doneHeaders) {
      val lineOpt = readAsciiLine(in)
      lineOpt match {
        case None => return None
        case Some("") =>
          doneHeaders = true
        case Some(line) =>
          val lower = line.toLowerCase
          if (lower.startsWith("content-length:")) {
            contentLength = line.substring("content-length:".length).trim.toIntOption.getOrElse(-1)
          }
      }
    }
    if (contentLength <= 0) return None
    val buf = new Array[Byte](contentLength)
    var read = 0
    while (read < contentLength) {
      val n = in.read(buf, read, contentLength - read)
      if (n < 0) return None
      read += n
    }
    Some(new String(buf, StandardCharsets.UTF_8))
  }

  private def readAsciiLine(in: BufferedInputStream): Option[String] = {
    val sb = new StringBuilder
    var ch = in.read()
    if (ch == -1) return None
    while (ch != -1 && ch != '\n') {
      if (ch != '\r') sb.append(ch.toChar)
      ch = in.read()
    }
    Some(sb.toString)
  }

  private def writeFrame(out: OutputStream, json: Json): Unit = {
    val body = LocalNames.written(json.compact).getBytes(StandardCharsets.UTF_8)
    val header = s"Content-Length: ${body.length}\r\n\r\n".getBytes(StandardCharsets.US_ASCII)
    out.write(header)
    out.write(body)
    out.flush()
  }
}
