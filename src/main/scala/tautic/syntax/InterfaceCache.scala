package tautic.syntax

import java.nio.file.{Files, Path, StandardCopyOption}
import java.nio.charset.StandardCharsets.UTF_8
import java.security.MessageDigest
import scala.util.control.NonFatal
import tautic.util.{Diagnostic, Json, Pos, Span}

/** Content-addressed validation, including the absolute source path. The persisted
  * data is a syntax index only. A normal check still parses and checks each module.
  */
private object InterfaceCache {
  private val version = 5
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
        "only" -> i.only.map(ns => Json.Arr(ns.map(Json.Str(_)))).getOrElse(Json.Null),
        "alias" -> i.alias.map(Json.Str(_)).getOrElse(Json.Null), "at" -> at(i.span)))),
      "hidden" -> Json.Arr(h.hidden.toList.sorted.map(Json.Str(_))),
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
      j.field("only").flatMap(_.asArr).map(_.map(_.asString.get)), at(j.field("at").get),
      j.field("alias").flatMap(_.asString)))
    val ops = list("operators").zip(list("locations")).map { case (j, pos) =>
      Operator(str(j,"name"), str(j,"fixity"), j.field("precedence").flatMap(_.asInt).get,
        str(j,"associativity"), str(j,"origin"), at(pos), j.field("symbol").flatMap(_.asString))
    }
    val h = ModuleHeader(str(obj,"module"), imports, names, ops, list("hidden").map(_.asString.get).toSet)
    require(encode(h, path, digest) == raw)
    h
  }

  /** The names of the standard library, computed again when the listing of its files changes. */
  def names(files: List[(Path, Long)], cache: Path)(compute: => Set[String]): Set[String] = {
    val file = cache.resolve("library-names")
    val listing = hash(files.map((f, time) => s"$f $time").mkString(s"$version\n", "\n", ""))
    def sealedBy(names: String) = hash(listing + names)
    scala.util.Try(Files.readString(file)).toOption.map(_.split("\n", 2)).collect {
      case Array(seal, names) if seal == sealedBy(names) => names.split("\n").toSet
    }.getOrElse {
      val found = compute
      val names = found.toList.sorted.mkString("\n")
      write(file, sealedBy(names) + "\n" + names)
      found
    }
  }

  def publish(path: Path, source: String, h: ModuleHeader, cache: Path): Unit =
    write(location(path, cache), encode(h, path, hash(source)))

  private def write(dest: Path, data: String): Unit = {
    // Read-only projects and interrupted writes must not block verification.
    try {
      val cache = dest.getParent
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
