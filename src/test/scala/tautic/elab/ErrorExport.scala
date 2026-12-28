package tautic.elab

import java.nio.file.{Files, Path}
import scala.jdk.CollectionConverters.*
import scala.util.Random
import tautic.syntax.*
import tautic.syntax.SyntaxExport.escape

/**
 * Writes the errors of the Scala elaborator, or the answers of the directives where there are none, for the comparison in `rust/elab/src/errors.rs`.
 *
 * Usage: `ErrorExport OUT MUTANTS FILE...`. Of a `.scala` file, the programs in triple quotes are checked, and of other files
 * each file and MUTANTS copies of it with one mistake each.
 */
object ErrorExport {
  private val program = "(?s)\"\"\"(.*?)\"\"\"".r

  private def programs(file: String): List[(String, String)] =
    program.findAllMatchIn(Files.readString(Path.of(file))).map(_.group(1).stripMargin).toList.distinct
      .filter(s => "\\b(def|val|property|import|enum|class|machine|object) ".r.findFirstIn(s).nonEmpty).map("Snippet.taut" -> _)

  /** A copy with a token replaced by another one of the same kind, or without a token or a line. */
  private def mistake(random: Random, source: String, tokens: Vector[Token]): String = {
    val t = tokens(random.nextInt(tokens.length))
    val (from, to) = (t.span.start.offset, t.span.end.offset)
    def isName(t: Token) = t.kind.isInstanceOf[TokenKind.Ident]
    val same = tokens.filter(u => u.kind != t.kind && isName(u) == isName(t) && u.kind.getClass == t.kind.getClass)
    random.nextInt(5) match {
      case 0 => source.take(source.lastIndexOf('\n', from) max 0) + source.drop(source.indexOf('\n', to) max to)
      case 1 => source.take(from) + source.drop(to)
      case _ if same.nonEmpty =>
        val u = same(random.nextInt(same.length))
        source.take(from) + source.substring(u.span.start.offset, u.span.end.offset) + source.drop(to)
      case _ => source.take(from) + source.drop(to)
    }
  }

  private def errors(file: String, source: String): List[String] = {
    val env = ElabEnv(searchPaths = List(Path.of("."), Path.of("stdlib")))
    def line(kind: String, fields: List[String]) = (kind :: fields.map(f => escape(f.replace("\t", " ")))).mkString("\t")
    val found = try Elaborator.collectErrors(env, file)(Elaborator.checkSource(file, source, _)) match {
      case Right(done) => done.directives.map(d => line("report", List(d.directive, d.output)))
      case Left(errors) => errors.map(d => line("error",
        List(d.code, s"${d.span.start.offset}-${d.span.end.offset}", d.message) ++ List(d.hint, d.expected, d.found).map(_.getOrElse("~"))))
    } catch { case e: Throwable => List(s"error\tcrash\t${escape(e.toString.take(200))}") }
    s"source\t$file\t${escape(source).replace("\t", "    ")}" :: found
  }

  def main(args: Array[String]): Unit = {
    val random = new Random(1)
    val all = args.drop(2).toList.flatMap { file =>
      if (file.endsWith(".scala")) programs(file)
      else {
        val source = Files.readString(Path.of(file))
        val tokens = Lexer.tokenize(file, source).getOrElse(Vector.empty).filter(t => t.span.end.offset > t.span.start.offset)
        (file -> source) :: List.fill(args(1).toInt)(file -> mistake(random, source, tokens))
      }
    }
    val lines = all.filterNot(_._2.contains('\t')).asJava.parallelStream.map((file, source) => errors(file, source)).toList.asScala
    Files.createDirectories(Path.of(args(0)).toAbsolutePath.getParent)
    Files.writeString(Path.of(args(0)), lines.flatten.mkString("", "\n", "\n"))
  }
}
