package tautic.syntax

import java.nio.file.{Files, Path, StandardCopyOption}
import java.nio.charset.StandardCharsets.UTF_8
import java.security.MessageDigest
import scala.collection.mutable
import scala.util.boundary
import scala.util.boundary.break
import scala.util.control.NonFatal
import tautic.util.{Diagnostic, Json, Pos, Span}

final class ModuleSurface private[syntax] (
  val header: ModuleHeader, val visible: Map[String, Operator],
  file: String, source: String, tokens: Vector[Token], val dependencies: Set[Path]
) {
  def json: Json = Json.Obj(header.fields :+
    ("visibleOperators" -> Json.Arr(visible.values.toList.sortBy(_.name).map(_.json))))

  // Keep the opaque token stream from the header pass. No second lex or disk read.
  private lazy val resolved = SymbolOperators.resolve(tokens, visible)

  private[tautic] def editorTokens: Vector[Token] = resolved.getOrElse(tokens)
  private[tautic] def spelling(span: Span): String = source.slice(span.start.offset, span.end.offset)

  def parse(): Either[Diagnostic, List[TopDecl]] = Parser.parseResolved(file, source, resolved, visible)

  /** Editor positions use the same longest match as the parser, including adjacent symbols. */
  def symbolReferences: Vector[(Span, String)] =
    if (!visible.valuesIterator.exists(_.symbol.isDefined)) Vector.empty
    else resolved.toOption.toVector.flatMap(_.collect {
      case Token(TokenKind.SymbolRef(name), span) => (span, name)
    })
}

/** Resolves syntax without calling the full parser, elaborator or kernel. */
object SurfaceModules {
  def find(paths: List[Path], name: String, overrides: Map[Path, String] = Map.empty,
           observe: Path => Unit = _ => ()): Option[Path] =
    paths.iterator.flatMap(p => List(p.resolve(s"$name.taut"), p.resolve("stdlib").resolve(s"$name.taut")))
      .map(_.toAbsolutePath.normalize()).find { p =>
        observe(p)
        overrides.contains(p) || Files.isRegularFile(p)
      }

  def searchPaths(file: String, paths: List[Path]): List[Path] =
    try (Option(Path.of(file).toAbsolutePath.normalize().getParent).toList ++ paths).map(_.toAbsolutePath.normalize()).distinct
    catch { case NonFatal(_) => paths }

  def fromFile(path: Path, paths: List[Path], overrides: Map[Path, String] = Map.empty): Either[Diagnostic, ModuleSurface] = {
    val source = try Files.readString(path) catch {
      case NonFatal(e) => return Left(Diagnostic(Diagnostic.Severity.Error, "E001", s"Cannot read $path: ${e.getMessage}", Span.synthetic))
    }
    resolve(path.toString, source, paths, overrides = overrides)
  }

  def resolve(file: String, source: String, paths: List[Path], inherited: Map[String, Operator] = Map.empty,
              cache: Path = Path.of("target", "interfaces"), overrides: Map[Path, String] = Map.empty,
              onLookup: (Path, Span) => Unit = (_, _) => ()): Either[Diagnostic, ModuleSurface] = boundary {
    val done = mutable.Map.empty[Path, Map[String, Operator]]
    def fail(code: String, message: String, at: Span): Nothing =
      break(Left(Diagnostic(Diagnostic.Severity.Error, code, message, at)))
    def visit(h: ModuleHeader, dirs: List[Path], stack: List[String],
              base: Map[String, Operator], origin: Option[Span]): Map[String, Operator] = {
      val table = mutable.LinkedHashMap.from(base)
      def enter(op: Operator): Unit = table.get(op.name) match {
        case Some(other) if other.origin != op.origin || other.span.file != op.span.file =>
          fail("P085", s"Conflicting operator '${op.name}' from ${other.origin} (${other.span}) and ${op.origin} (${op.span})", op.span)
        case _ =>
          op.symbol.foreach { s =>
            table.values.find(other => other.name != op.name && other.symbol.contains(s)).foreach { other =>
              fail("P085", s"Conflicting operator '$s' from ${other.origin} (${other.name}) and ${op.origin} (${op.name})", op.span)
            }
          }
          table(op.name) = op
      }
      for (imp <- h.imports) {
        if (stack.contains(imp.module))
          fail("P086", "Cyclic import: " + (imp.module :: stack).reverse.mkString(" -> "), imp.span)
        val site = origin.getOrElse(imp.span)
        val path = find(dirs, imp.module, overrides, p => onLookup(p, site)).getOrElse(fail("E002", s"Cannot find module '${imp.module}' in search paths: ${dirs.mkString(", ")}", imp.span))
        val dependency = done.getOrElseUpdate(path, {
          val text = try overrides.getOrElse(path, Files.readString(path)) catch {
            case NonFatal(e) => fail("E001", s"Cannot read $path: ${e.getMessage}", imp.span)
          }
          // An editor buffer must never publish its header to the on-disk cache.
          val header = if (overrides.contains(path)) SurfaceHeader.extract(path.toString, text)
                       else InterfaceCache.header(path, text, cache)
          val dep = header.fold(d => break(Left(d)), identity)
          visit(dep, (path.getParent :: dirs).distinct, imp.module :: stack, Map.empty, Some(site))
        })
        dependency.values.filter(op => imp.only.forall(ns => ns.contains(op.name) || op.symbol.exists(ns.contains))).foreach(enter)
      }
      h.operators.foreach(enter)
      table.toMap
    }
    val tokens = Lexer.tokenize(file, source).fold(d => break(Left(d)), identity)
    val own = SurfaceHeader.scan(file, tokens).fold(d => break(Left(d)), identity)
    // Virtual buffers must not replace an on-disk module's interface.
    val path = try Some(Path.of(file).toAbsolutePath.normalize()) catch { case NonFatal(_) => None }
    path.filter(p => Files.isRegularFile(p)).foreach { p =>
      if (scala.util.Try(Files.readString(p) == source).getOrElse(false))
        InterfaceCache.publish(p, source, own, cache)
    }
    val table = visit(own, searchPaths(file, paths), List(own.module), inherited, None)
    Right(new ModuleSurface(own, table, file, source, tokens, done.keySet.toSet))
  }
}

/** Content-addressed validation, including the absolute source path. The persisted
  * data is a syntax index only. A normal check still parses and checks each module.
  */
private object InterfaceCache {
  private val version = 4
  private def hash(s: String): String =
    java.util.HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(s.getBytes(UTF_8)))
  private def location(path: Path, cache: Path): Path =
    cache.resolve(path.getFileName.toString.stripSuffix(".taut") + ".tauti")

  private def encode(h: ModuleHeader, path: Path, digest: String): String = {
    def at(span: Span): Json = Json.arr(Json.Num(span.start.line), Json.Num(span.start.col), Json.Num(span.start.offset), Json.Num(span.end.offset - span.start.offset))
    val fields = List(
      "version" -> Json.Num(version), "source" -> Json.Str(path.toString), "digest" -> Json.Str(digest),
      "module" -> Json.Str(h.module), "declarations" -> Json.Arr(h.declarations.map(Json.Str(_))),
      "imports" -> Json.Arr(h.imports.map(i => Json.obj("module" -> Json.Str(i.module),
        "only" -> i.only.map(ns => Json.Arr(ns.map(Json.Str(_)))).getOrElse(Json.Null), "at" -> at(i.span)))),
      "operators" -> Json.Arr(h.operators.map(_.json)), "locations" -> Json.Arr(h.operators.map(o => at(o.span))))
    Json.Obj(fields :+ ("checksum" -> Json.Str(hash(Json.Obj(fields).compact)))).compact
  }

  private def decode(raw: String, path: Path, digest: String): ModuleHeader = {
    val obj = Json.parse(raw).toOption.get
    def str(j: Json, key: String): String = j.field(key).flatMap(_.asString).get
    def list(key: String): List[Json] = obj.field(key).flatMap(_.asArr).get
    def at(j: Json): Span = {
      val ps = j.asArr.get.map(_.asInt.get)
      val start = Pos(ps(0), ps(1), ps(2))
      Span(path.toString, start, start.copy(col = start.col + ps(3), offset = start.offset + ps(3)))
    }
    require(obj.field("version").flatMap(_.asInt).contains(version))
    require(str(obj,"source") == path.toString && str(obj,"digest") == digest)
    val names = list("declarations").map(_.asString.get)
    val imports = list("imports").map(j => HeaderImport(str(j,"module"),
      j.field("only").flatMap(_.asArr).map(_.map(_.asString.get)), at(j.field("at").get)))
    val ops = list("operators").zip(list("locations")).map { case (j, pos) =>
      Operator(str(j,"name"), str(j,"fixity"), j.field("precedence").flatMap(_.asInt).get,
        str(j,"associativity"), str(j,"origin"), at(pos), j.field("symbol").flatMap(_.asString))
    }
    val h = ModuleHeader(str(obj,"module"), imports, names, ops)
    require(encode(h, path, digest) == raw)
    h
  }

  def publish(path: Path, source: String, h: ModuleHeader, cache: Path): Unit = {
    // Read-only projects and interrupted writes must not block verification.
    try {
      val dest = location(path, cache)
      val data = encode(h, path, hash(source))
      if (!Files.isRegularFile(dest) || !scala.util.Try(Files.readString(dest) == data).getOrElse(false)) {
        Files.createDirectories(cache)
        val temp = Files.createTempFile(cache, "interface-", ".tmp")
        try {
          Files.writeString(temp, data)
          Files.move(temp, dest, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING)
        } finally Files.deleteIfExists(temp)
      }
    } catch { case NonFatal(_) => () }
  }

  def header(path: Path, text: String, cache: Path): Either[Diagnostic, ModuleHeader] = {
    val file = location(path, cache)
    try Right(decode(Files.readString(file), path, hash(text)))
    catch {
      case NonFatal(_) => SurfaceHeader.extract(path.toString, text).map { h =>
        publish(path, text, h, cache)
        h
      }
    }
  }
}
