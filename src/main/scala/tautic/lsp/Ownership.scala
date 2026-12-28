package tautic.lsp

import java.nio.file.Path
import scala.util.Try
import tautic.elab.ElabEnv
import tautic.own.{OwnershipReport, Passing, Signature as Conventions}
import tautic.syntax.{LocalNames, TokenKind, TopDecl}
import tautic.util.{Diagnostic, Json, Span}

/** How a checked document uses its run-time values. Nothing is computed until an editor asks. */
private[lsp] final class Ownership(file: String, env: ElabEnv, sources: => List[TopDecl], definitions: Definitions) {
  import Ownership.*

  // A hole has no code, so the program is not complete enough to say anything.
  private lazy val result: Option[(OwnershipReport, Map[String, Conventions])] =
    if (env.holes.nonEmpty) None
    else Try(OwnershipReport.of(Path.of(file), env, sources).toOption).toOption.flatten
      .map((r, all) => (r, all.map(s => LocalNames.readable(s.name) -> s).toMap))

  def known: Boolean = result.nonEmpty

  /** Errors with a place in this document. */
  def errors: List[Diagnostic] = result.toList.flatMap(_._1.errors).filter(_.span != Span.synthetic)

  /** Marks parameters that are not simply copied, unless the source already says so. */
  def hints: List[(Span, Passing)] = {
    val found = result.fold(Map.empty[String, Conventions])(_._1.signatures.map(s => s.name -> s).toMap)
    for {
      (function, params) <- definitions.parameters
      signature <- found.get(function).toList
      (name, span, before) <- params
      written = before.collect { case TokenKind.Ident(n) => Written(n) }.contains(true)
      passing <- signature.params.collectFirst { case (`name`, p) if p != Passing.Copy && !written => p }
    } yield span -> passing
  }

  /** One line for the hover of a function, if it does more than copy its arguments. */
  def describe(function: String): Option[String] =
    result.flatMap(_._2.get(function)).map(_.params.filter(_._1 != "$unit")).filter(_.exists(_._2 != Passing.Copy)).map { params =>
      "Arguments: " + params.map((n, p) => s"`${p.word} $n`").mkString(", ")
    }
}

private[lsp] object Ownership {
  private val Written = Set("own", "borrow", "once")

  def inlay(position: Json, passing: Passing): Json =
    Json.obj("position" -> position, "label" -> Json.Str(passing.word), "paddingRight" -> Json.Bool(true),
      "tooltip" -> Json.obj("kind" -> Json.Str("markdown"), "value" -> Json.Str(explain(passing))))

  /** Follows places through one edit from `before` to `after`. Places inside the edited part are left out. */
  def moved(before: String, after: String, offset: Int): Option[Int] = {
    val shorter = before.length.min(after.length)
    val start = (0 until shorter).find(i => before(i) != after(i)).getOrElse(shorter)
    val end = (0 until shorter - start).find(i => before(before.length - 1 - i) != after(after.length - 1 - i)).getOrElse(shorter - start)
    if (offset < start) Some(offset)
    else Option.when(offset >= before.length - end)(offset + after.length - before.length)
  }

  private def explain(p: Passing): String = p match {
    case Passing.Own => "**own**: the function keeps or returns this value. The caller cannot use it afterwards, unless it passes a `clone`."
    case Passing.OwnOnce => "**own once**: the function keeps this argument and calls it at most once, so the argument may give away what it captured."
    case Passing.Borrow => "**borrow**: the function only reads this value. The caller keeps it."
    case Passing.Once => "**once**: the function calls this argument at most once, so the argument may give away what it captured."
    case Passing.Copy => "**copy**: a small value that is copied automatically."
  }

  /** Editor settings. Programs run without this check on the JVM, so its errors are information by default. */
  final case class Settings(severity: Option[Int] = Some(3), hints: Boolean = true)
  object Settings {
    def from(json: Json, current: Settings): Settings = json.field("ownership").fold(current) { o =>
      val severity = o.field("diagnostics").flatMap(_.asString).fold(current.severity) {
        case "off" => None
        case "error" => Some(1)
        case "warning" => Some(2)
        case _ => Some(3)
      }
      Settings(severity, o.field("hints").flatMap(_.asBool).getOrElse(current.hints))
    }
  }
}
