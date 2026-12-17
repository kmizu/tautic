package tautic.lsp

import java.io.{BufferedInputStream, InputStream, OutputStream}
import java.net.URI
import java.nio.charset.StandardCharsets
import java.nio.file.{Path, Paths}
import scala.collection.mutable
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.Pretty
import tautic.syntax.{Operator, SurfaceModules, TopDecl}
import tautic.tactic.{ProofGoal, ProofSearch}
import tautic.util.{Diagnostic, Json, Span}

/**
 * Zero-dependency Language Server Protocol (LSP 3.17) server over JSON-RPC 2.0 stdio.
 *
 * Supported capabilities:
 * - `textDocument/publishDiagnostics` (live kernel + contract + `?hole` diagnostics)
 * - `textDocument/hover` (verified types for `def`/`property`/`enum`/`case class` and `?hole` goals + tactics)
 * - `textDocument/documentSymbol` (outline of modules, enums, case classes, defs, properties)
 * - `textDocument/completion` (keywords, tactics, and in-scope verified definitions)
 */
final class LspServer(searchPaths: List[Path]) {

  private final case class DocState(
    uri: String,
    fileName: String,
    text: String,
    decls: List[TopDecl],
    operators: Map[String, Operator],
    symbolRefs: Vector[(Span, String)],
    env: Option[ElabEnv],
    infoView: InfoView
  )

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
            "documentSymbolProvider" -> Json.Bool(true),
            "completionProvider" -> Json.obj(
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
        (List(analyzeAndPublish(uri, text)), false)

      case Some("textDocument/didChange") =>
        val td = params.field("textDocument").getOrElse(Json.obj())
        val uri = td.field("uri").flatMap(_.asString).getOrElse("")
        val text = params
          .field("contentChanges")
          .flatMap(_.asArr)
          .flatMap(_.lastOption)
          .flatMap(_.field("text"))
          .flatMap(_.asString)
          .getOrElse("")
        (List(analyzeAndPublish(uri, text)), false)

      case Some("textDocument/didSave") =>
        val td = params.field("textDocument").getOrElse(Json.obj())
        val uri = td.field("uri").flatMap(_.asString).getOrElse("")
        val textOpt = params.field("text").flatMap(_.asString).orElse(docs.get(uri).map(_.text))
        textOpt match {
          case Some(text) => (List(analyzeAndPublish(uri, text)), false)
          case None       => (Nil, false)
        }

      case Some("textDocument/didClose") =>
        val uri = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).getOrElse("")
        docs.remove(uri)
        val clear = rpcNotification(
          "textDocument/publishDiagnostics",
          Json.obj("uri" -> Json.Str(uri), "diagnostics" -> Json.Arr(Nil))
        )
        (List(clear), false)

      case Some(method @ ("textDocument/inlayHint" | "textDocument/codeAction")) =>
        val uri = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).getOrElse("")
        val range = params.field("range").getOrElse(Json.obj())
        val items = docs.get(uri).map { doc =>
          if (method == "textDocument/inlayHint") doc.infoView.hints(range)
          else doc.infoView.actions(uri, range)
        }
        (idOpt.map(id => rpcResult(id, items.getOrElse(Json.Arr(Nil)))).toList, false)

      case Some(method @ ("textDocument/hover" | "tautic/infoview")) =>
        val uri = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).getOrElse("")
        val pos = params.field("position").getOrElse(Json.obj())
        val line0 = pos.field("line").flatMap(_.asInt).getOrElse(0)
        val char0 = pos.field("character").flatMap(_.asInt).getOrElse(0)
        val hoverJson = docs.get(uri).flatMap { doc =>
          scala.util.Try {
            if (method == "tautic/infoview") doc.infoView.info(line0, char0).orElse(computeHover(uri, line0, char0))
            else doc.infoView.hover(line0, char0).orElse(computeHover(uri, line0, char0))
          }.toOption.flatten
        }.getOrElse(Json.Null)
        (idOpt.map(id => rpcResult(id, hoverJson)).toList, false)

      case Some("textDocument/documentSymbol") =>
        val uri = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).getOrElse("")
        val syms = docs.get(uri).map(d => collectDocumentSymbols(d.decls)).getOrElse(Nil)
        (idOpt.map(id => rpcResult(id, Json.Arr(syms))).toList, false)

      case Some("tautic/surface") =>
        val uri = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).getOrElse("")
        val file = uriToFileName(uri)
        val surface = docs.get(uri) match {
          case Some(doc) => SurfaceModules.resolve(file, doc.text, searchPaths)
          case None => SurfaceModules.fromFile(Paths.get(file), searchPaths)
        }
        (idOpt.map(id => rpcResult(id, surface.fold(_.toJson, _.json))).toList, false)

      case Some("textDocument/completion") =>
        val uri = params.field("textDocument").flatMap(_.field("uri")).flatMap(_.asString).getOrElse("")
        val items = computeCompletions(uri)
        (idOpt.map(id => rpcResult(id, Json.Arr(items))).toList, false)

      case Some(_) =>
        // Unknown request: reply with null if it had an id, ignore notifications
        (idOpt.map(id => rpcResult(id, Json.Null)).toList, false)

      case None =>
        (Nil, false)
    }
  }

  private def uriToFileName(uri: String): String =
    try {
      if (uri.startsWith("file://")) Paths.get(URI.create(uri)).toString
      else uri
    } catch {
      case _: Throwable => uri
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

    val surface = SurfaceModules.resolve(fileName, text, docPaths)
    val operators = surface.toOption.map(_.visible).getOrElse(Map.empty[String, Operator])
    val parsed = surface.flatMap(_.parse())
    val parsedDecls = parsed.getOrElse(Nil)
    val trace = new tautic.tactic.ProofTrace(fileName)
    val initEnv = ElabEnv(searchPaths = docPaths.distinct, holeCollectionMode = true, proofTrace = Some(trace))
    val diags = mutable.ListBuffer.empty[Json]

    parsed.flatMap(ds => Elaborator.elaborateDecls(initEnv.copy(operators = operators), ds)) match {
      case Left(diag) =>
        docs(uri) = DocState(uri, fileName, text, parsedDecls, operators, Vector.empty, None, new InfoView(trace, None, Some(diag)))
        diags += diagnosticToLsp(diag)

      case Right(env) =>
        docs(uri) = DocState(uri, fileName, text, parsedDecls, operators,
          surface.toOption.map(_.symbolReferences).getOrElse(Vector.empty), Some(env), new InfoView(trace, Some(env), None))
        // Publish informational diagnostics for open `?holes` with tactic suggestions
        for ((h, idx) <- env.holes.zipWithIndex) {
          val goal = ProofGoal(idx, h.name.getOrElse(s"hole_$idx"), h.localCtx, h.expectedType)
          val sugs = ProofSearch.suggest(env, goal).take(3).map(_.tactic).mkString(", ")
          val goalStr = Pretty.show(h.expectedType, h.localCtx.names)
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
      Json.obj(
        "uri" -> Json.Str(uri),
        "diagnostics" -> Json.Arr(diags.toList)
      )
    )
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
          env.kernelEnv.defs.get(word).map { entry =>
            val kw = if (entry.isProperty) "property" else if (entry.isPartial) "partial def" else "def"
            val tyStr = Pretty.show(entry.ty)
            val axNote =
              if (entry.axiomsUsed.isEmpty) "axiom-free"
              else s"axioms: ${entry.axiomsUsed.toList.sorted.mkString(", ")}"
            val label = doc.operators.get(word).flatMap(_.symbol).fold(word)(sym => s"$sym alias $word")
            val md = s"```tautic\n$kw $label : $tyStr\n```\n*Kernel-verified ($axNote)*"
            Json.obj("contents" -> Json.obj("kind" -> Json.Str("markdown"), "value" -> Json.Str(md)))
          }.orElse {
            env.kernelEnv.inductives.get(word).map { ind =>
              val ctors = ind.constructors.map(_.name).mkString(", ")
              val md = s"```tautic\nenum ${ind.name} : ${ind.sort}\n```\nConstructors: `$ctors`"
              Json.obj("contents" -> Json.obj("kind" -> Json.Str("markdown"), "value" -> Json.Str(md)))
            }
          }
        }
      }
    }
  }

  private def collectDocumentSymbols(decls: List[TopDecl]): List[Json] = {
    def sym(name: String, kind: Int, span: Span, children: List[Json] = Nil): Json = {
      val r = spanToLspRange(span)
      val base = List(
        "name" -> Json.Str(name),
        "kind" -> Json.Num(kind),
        "range" -> r,
        "selectionRange" -> r
      )
      Json.Obj(if (children.nonEmpty) base :+ ("children" -> Json.Arr(children)) else base)
    }

    decls.flatMap {
      case TopDecl.ModuleDecl(name, inner, span) =>
        List(sym(name, 2, span, collectDocumentSymbols(inner))) // Module = 2
      case TopDecl.EnumDecl(_, name, _, _, _, _, span) =>
        List(sym(name, 10, span)) // Enum = 10
      case TopDecl.CaseClassDecl(_, name, _, _, _, span) =>
        List(sym(name, 23, span)) // Struct = 23
      case d: TopDecl.DefDecl if !d.isAnonymous =>
        List(sym(d.name, 12, d.span)) // Function = 12
      case TopDecl.MutualDecl(defs, _) =>
        defs.map(d => sym(d.name, 12, d.span))
      case TopDecl.ValDecl(_, name, _, _, span) =>
        List(sym(name, 13, span)) // Variable = 13
      case TopDecl.AxiomDecl(_, name, _, _, _, span) =>
        List(sym(name, 14, span)) // Constant = 14
      case _ =>
        Nil
    }
  }

  private def computeCompletions(uri: String): List[Json] = {
    val keywords = List(
      "def", "property", "enum", "case class", "import", "requires", "ensures",
      "assert", "refine", "prove", "refl", "by", "calc", "match", "if", "else",
      "termination_by", "decreasing_by", "partial def", "mutual", "forall", "exists", "and", "or", "BigInt"
    ).map { kw =>
      Json.obj("label" -> Json.Str(kw), "kind" -> Json.Num(14)) // Keyword = 14
    }

    val tactics = List(
      "omega", "arith", "simp", "cc", "tauto", "decide", "reflexivity", "induction",
      "cases", "rewrite", "rewriteRev", "obtain", "intros", "exact", "apply", "split",
      "left", "right", "contradiction", "discriminate", "injection", "revert", "have"
    ).map { tac =>
      Json.obj("label" -> Json.Str(tac), "kind" -> Json.Num(15), "detail" -> Json.Str("tactic")) // Snippet/tactic
    }

    val envItems = docs.get(uri).flatMap(_.env).toList.flatMap { env =>
      val defs = env.kernelEnv.defs.values.toList.filterNot(_.name.startsWith("$")).sortBy(_.name).map { d =>
        Json.obj(
          "label" -> Json.Str(d.name),
          "kind" -> Json.Num(3), // Function = 3
          "detail" -> Json.Str(env.argumentModes(d.name) match {
            case Nil => Pretty.show(d.ty)
            case modes => modes.mkString("(", ", ", ") ") + Pretty.show(d.ty)
          })
        )
      }
      val inds = env.kernelEnv.inductives.values.toList.sortBy(_.name).map { ind =>
        Json.obj(
          "label" -> Json.Str(ind.name),
          "kind" -> Json.Num(7), // Class = 7
          "detail" -> Json.Str(ind.sort.toString)
        )
      }
      defs ++ inds
    }

    val examples = tautic.syntax.SyntaxGuide.templates.map { t =>
      Json.obj("label" -> Json.Str(t.label), "kind" -> Json.Num(15),
        "insertText" -> Json.Str(t.text), "detail" -> Json.Str(t.detail))
    }
    val operators = docs.get(uri).toList.flatMap(_.operators.values).sortBy(_.name).flatMap { op =>
      (op.name :: op.symbol.toList).map { label =>
        Json.obj("label" -> Json.Str(label), "kind" -> Json.Num(24),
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

  private def diagnosticToLsp(diag: Diagnostic): Json = {
    val sev = diag.severity match {
      case Diagnostic.Severity.Error   => 1
      case Diagnostic.Severity.Warning => 2
      case Diagnostic.Severity.Info    => 3
    }
    Json.obj(
      "range" -> spanToLspRange(diag.span),
      "severity" -> Json.Num(sev),
      "code" -> Json.Str(diag.code),
      "source" -> Json.Str("tautic"),
      "message" -> Json.Str((List(diag.message) ++ diag.found ++ diag.hint).mkString("\n")),
      "data" -> diag.aiPayload.getOrElse(Json.Null)
    )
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
    val body = json.compact.getBytes(StandardCharsets.UTF_8)
    val header = s"Content-Length: ${body.length}\r\n\r\n".getBytes(StandardCharsets.US_ASCII)
    out.write(header)
    out.write(body)
    out.flush()
  }
}
