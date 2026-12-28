package tautic.elab

import scala.collection.mutable
import tautic.syntax.{LocalNames, SurfaceExpr, TopDecl}
import tautic.util.{Diagnostic, Span}

/**
 * Collects the errors of one check, so a file reports every independent mistake at once.
 *
 * A declaration that uses a name from a failed one is skipped: its own errors would
 * mostly repeat the first mistake. A check that logged an error never succeeds.
 *
 * It also collects the warnings about `file`, but not those about the files that it imports.
 */
final class DiagnosticLog(file: String) {
  private val found = mutable.ListBuffer.empty[Diagnostic]
  private val doubts = mutable.LinkedHashSet.empty[Diagnostic]
  private val broken = mutable.Set.empty[String]

  private var rest: Option[ElabEnv] = None

  def all: List[Diagnostic] = found.toList

  /** The declarations without errors, when every error is in an isolated declaration of the file itself. */
  def usable: Option[ElabEnv] = rest.filter(_ => found.forall(_.span.file == file))

  // The declarations inside an object end before the object does.
  private[elab] def keep(env: ElabEnv): Unit = if (rest.isEmpty) rest = Some(env)

  /** The warnings in source order. */
  def warnings: List[Diagnostic] = doubts.toList.sortBy(_.span.start.offset)

  // An expression can be elaborated more than once.
  private[elab] def warn(diagnostic: Diagnostic): Unit =
    if (diagnostic.span.file == file) doubts += LocalNames.readable(diagnostic)

  private[elab] def add(diagnostic: Diagnostic): Unit = {
    // An error inside an object or import reaches the enclosing declaration too.
    val readable = LocalNames.readable(diagnostic)
    if (!found.contains(readable)) found += readable
  }

  private[elab] def fail(decl: TopDecl): Unit = broken ++= DiagnosticLog.names(decl)

  private[elab] def follows(decl: TopDecl): Boolean =
    broken.nonEmpty && DiagnosticLog.mentions(decl, broken)
}

private object DiagnosticLog {
  // These register rules for automation. Later proofs can need them without naming them.
  private val automation = Set("simp", "hint", "wf", "method")

  /** Whether the declarations after a failed one can still be checked fairly. */
  def isolated(decl: TopDecl): Boolean = {
    val annotations = decl match {
      case d: TopDecl.MutualTypes => return d.declarations.forall(isolated)
      case _: (TopDecl.ModuleDecl | TopDecl.ImportDecl | TopDecl.MachineDecl) => return false
      case d: TopDecl.DefDecl => d.annotations
      case d: TopDecl.MutualDecl => d.declarations.flatMap(_.annotations)
      case d: TopDecl.EnumDecl => d.annotations
      case d: TopDecl.CaseClassDecl => d.annotations
      case d: TopDecl.ValDecl => d.annotations
      case d: TopDecl.AxiomDecl => d.annotations
      case _: TopDecl.DirectiveDecl => Nil
    }
    !annotations.exists(a => automation(a.name))
  }

  def names(decl: TopDecl): List[String] = decl match {
    case d: TopDecl.DefDecl => List(d.name)
    case d: TopDecl.MutualDecl => d.declarations.map(_.name)
    case d: TopDecl.MutualTypes => d.declarations.flatMap(names)
    case d: TopDecl.EnumDecl => d.name :: d.cases.map(_.name)
    case d: TopDecl.CaseClassDecl => d.name :: d.fields.map(_.name)
    case d: TopDecl.ValDecl => List(d.name)
    case d: TopDecl.AxiomDecl => List(d.name)
    case _ => Nil
  }

  private val Undefined = "Undefined identifier '(.+)'".r

  /** Says how to use a name that the file declares further down. */
  def withLaterDeclaration(error: Diagnostic, user: TopDecl, later: List[TopDecl]): Diagnostic = {
    val hint = LocalNames.readable(error).message match {
      case Undefined(name) =>
        later.find(names(_).exists(LocalNames.readable(_) == name)).map { found =>
          val users = names(user).toSet
          val change =
            if (mentions(found, users)) "The two use each other, so put them in one 'mutual' block"
            else "Move it above this use"
          s"'$name' is declared later, on line ${found.span.start.line}. $change"
        }
      case _ => None
    }
    hint.fold(error)(text => error.copy(hint = Some(text)))
  }

  // Names occur in expressions, patterns, tactics and selections. A local variable
  // with the same name only postpones that declaration to the next check.
  def mentions(value: Any, names: String => Boolean): Boolean = value match {
    case s: String => names(s)
    case _: Span => false
    case _: SurfaceExpr.StrLitExpr => false
    case xs: Iterable[?] => xs.exists(mentions(_, names))
    case p: Product => p.productIterator.exists(mentions(_, names))
    case _ => false
  }
}
