package tautic.syntax

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import scala.util.Random
import tautic.util.{Diagnostic, Span}

/**
 * Writes how the Scala parser reads some files, for the comparison in `rust/syntax/src/trace.rs`.
 *
 * Usage: `SyntaxExport OUT MUTANTS FILE...`. Of a `.scala` file, the programs in triple quotes are read.
 * MUTANTS copies of each source with small mistakes are read too.
 *
 * `SyntaxExport --show FILE START END TEXT` prints what one source gives, after replacing a part of it.
 */
object SyntaxExport {
  private def hash(s: String): String = {
    var h = 0xcbf29ce484222325L
    for (b <- s.getBytes(UTF_8)) h = (h ^ (b & 0xff)) * 0x100000001b3L
    java.lang.Long.toHexString(h)
  }

  def escape(s: String): String = s.replace("\\", "\\\\").replace("\n", "\\n").replace("\r", "\\r")
  private def quoted(s: String): String = "\"" + s.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", "\\n") + "\""

  /** The text form of `rust/syntax/src/show.rs`. */
  final class Show(source: String) {
    private val out = new StringBuilder
    private var hidden = false

    private def place(s: Span): String = if (hidden) "@" else s"@${s.start.offset}-${s.end.offset}"

    def apply(x: Any): String = { out.clear(); show(x); out.toString }

    private def node(name: String, span: Option[Span], parts: Iterator[Any]): Unit = {
      out ++= name
      span.foreach(s => out ++= place(s))
      out += '('
      parts.foreach { p => show(p); out += ' ' }
      out += ')'
    }

    private def show(x: Any): Unit = x match {
      case s: String => out ++= quoted(s)
      case None => out += '~'
      case Some(y) => show(y)
      case Left(y) => show(y)
      case Right(y) => show(y)
      case xs: List[?] => out += '['; xs.foreach { y => show(y); out += ' ' }; out += ']'
      case s: Span => out ++= place(s)
      case (a, b) => node("", None, Iterator(a, b))
      case ImportSelector.Wildcard => out += '*'
      case ImportSelector.Single(n) => show(n)
      case ImportSelector.Multiple(ns) => show(ns)
      case s: BlockStatement => node(s.productPrefix, None, s.productIterator)
      case d: TopDecl.DefDecl =>
        out ++= s"DefDecl${place(d.span)}("
        node("Def", Some(d.span), d.productIterator.filterNot(_.isInstanceOf[Span]))
        out ++= " )"
      case e @ SurfaceExpr.InterpStrExpr(_, span) if !hidden && source.slice(span.start.offset, span.end.offset).contains('\\') =>
        out ++= s"InterpStr${place(span)}("
        hidden = true
        show(e.parts)
        hidden = false
        out ++= " )"
      case p: Product =>
        val name = if (p.isInstanceOf[SurfaceAnnotation]) "Mark" else p.productPrefix.stripSuffix("Expr")
        val (spans, parts) = p.productIterator.toList.partition(_.isInstanceOf[Span])
        node(name, spans.headOption.map(_.asInstanceOf[Span]), parts.iterator)
      case other => out ++= other.toString
    }
  }

  private def map(m: Iterable[(String, String)]): String = m.map((k, v) => s"$k=$v").toList.sorted.mkString("\n")

  /** The text forms of everything that the front says about one source, each with a name. */
  private def answers(file: String, source: String): List[(String, String)] = {
    val show = new Show(source)
    def problem(d: Diagnostic) = "error" -> s"${d.code} ${d.span.start.offset}-${d.span.end.offset} ${d.message}"
    SurfaceModules.resolve(file, source, List(Path.of("."))) match {
      case Left(d) => List(problem(d))
      case Right(m) =>
        val h = m.header
        val n = m.names
        val header = "header" -> (s"${h.module}\n${h.declarations.mkString(" ")}\n${h.exports.toList.sorted.mkString(" ")}\n" +
          h.reexports.map((r, at) => s"$r${at.start.offset}").mkString(" ") + "\n" +
          h.imports.map(i => s"${i.module} ${i.alias.getOrElse("~")} ${i.only.fold("*")(_.mkString(","))} ${i.span.start.offset}").mkString("\n"))
        val names = List(
          "aliases" -> map(n.aliases), "renames" -> map(n.renames),
          "members" -> map(n.members.map((k, v) => k -> (v.key + "\n" + map(v.names)))),
          "clashes" -> map(n.clashes.map((k, v) => k -> v.mkString(","))), "former" -> map(n.former),
          "unexported" -> n.unexported.toList.sorted.mkString("\n"), "unopened" -> n.unopened.toList.sorted.mkString("\n"),
          "targets" -> map(m.targets.map((k, v) => k -> v.key)))
        val decls = m.parseAll() match {
          case Left(ds) => ds.map(problem)
          case Right(_) => Nil
        }
        header :: names ::: decls ::: m.parseKnown().map(d => "decl" -> show(d))
    }
  }

  private val characters = "\"'{}()[],;.:_=<>+-*/%!~?#@$&|\\\n 0z9e∧∨¬∀∃→≤é漢√x"

  /** A random small mistake: the part of the source to replace, and the new text. */
  private def mistake(random: Random, source: String, tokens: Vector[Token], pool: Vector[String]): (Int, Int, String) = {
    def token = tokens(random.nextInt(tokens.length))
    def text(t: Token) = source.substring(t.span.start.offset, t.span.end.offset)
    val t = token
    val (from, to) = (t.span.start.offset, t.span.end.offset)
    random.nextInt(8) match {
      case 0 => (from, to, "")
      case 1 => (from, to, pool(random.nextInt(pool.length)))
      case 2 => (from, from, pool(random.nextInt(pool.length)) + " ")
      case 3 => (from, to, text(token))
      case 4 => (from, to, text(t) + " " + text(t))
      case 5 => val u = tokens((tokens.indexOf(t) + 1 + random.nextInt(6)).min(tokens.length - 1)); (from, from max u.span.start.offset, "")
      case 6 => (from, from, characters(random.nextInt(characters.length)).toString)
      case _ => val at = random.nextInt(source.length + 1); (at, (at + 1).min(source.length), characters(random.nextInt(characters.length)).toString)
    }
  }

  private val program = "(?s)\"\"\"(.*?)\"\"\"".r

  private def sources(file: String): List[(String, String)] = {
    val text = Files.readString(Path.of(file))
    if (!file.endsWith(".scala")) List(file -> text)
    else program.findAllMatchIn(text).map(_.group(1).stripMargin).toList.distinct
      .filter(s => "\\b(def|val|property|import|enum|class|machine|object) ".r.findFirstIn(s).nonEmpty).map("Snippet.taut" -> _)
  }

  def main(args: Array[String]): Unit =
    if (args(0) == "--show") {
      val Array(_, file, from, to, text) = args: @unchecked
      val source = Files.readString(Path.of(file))
      for ((name, answer) <- answers(file, source.take(from.toInt) + text + source.drop(to.toInt))) println(s"$name $answer")
    } else {
      val all = args.drop(2).toList.flatMap(sources)
      val random = new Random(1)
      val pool = all.flatMap((f, s) => Lexer.tokenize(f, s).toOption.toList.flatten.map(t => s.substring(t.span.start.offset, t.span.end.offset)))
        .groupBy(identity).toVector.sortBy(-_._2.size).take(600).map(_._1).sorted
      Files.createDirectories(Path.of(args(0)).toAbsolutePath.getParent)
      val out = new java.io.PrintWriter(Files.newBufferedWriter(Path.of(args(0))))
      for ((file, source) <- all) {
        out.println(s"source $file ${if (file == "Snippet.taut") escape(source) else ""}")
        val tokens = Lexer.tokenize(file, source).getOrElse(Vector.empty)
        val edits = (0, 0, "") :: (if (tokens.isEmpty) Nil else List.fill(args(1).toInt)(mistake(random, source, tokens, pool)))
        for ((from, to, text) <- edits) {
          out.println(s"edit $from $to ${escape(text)}")
          val changed = source.take(from) + text + source.drop(to)
          for ((name, answer) <- answers(file, changed)) out.println(s"$name ${if (name == "error") escape(answer) else hash(answer)}")
        }
      }
      out.close()
    }
}
