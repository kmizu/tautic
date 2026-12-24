package tautic.syntax

import tautic.platform.{Files, Path}
import scala.collection.mutable
import scala.util.boundary
import scala.util.boundary.break
import scala.util.control.NonFatal
import tautic.util.{Diagnostic, Json, Span}

final class ModuleSurface private[syntax] (
  val header: ModuleHeader, val visible: Map[String, Operator],
  file: String, source: String, tokens: Vector[Token], val dependencies: Set[Path],
  unopened: Map[String, String]
) {
  private[tautic] val names: LocalNames =
    if (header.hidden.isEmpty && header.imports.forall(_.alias.isEmpty)) LocalNames.none
    else LocalNames(SurfaceModules.stem(file), header.hidden, header.imports.flatMap(i => i.alias.map(_ -> i.module)).toMap)

  /** Unqualified uses, by position, of names that this file imports only under an alias. */
  private[tautic] lazy val qualifiedOnly: Map[(Int, String), String] =
    if (unopened.isEmpty) Map.empty
    else tokens.indices.iterator.flatMap { i =>
      tokens(i).kind match {
        case TokenKind.Ident(n) if unopened.contains(n) && (i == 0 || tokens(i - 1).kind != TokenKind.Dot) =>
          Some((tokens(i).span.start.offset, n) -> s"${unopened(n)}.$n")
        case _ => None
      }
    }.toMap

  def json: Json = Json.Obj(header.fields :+
    ("visibleOperators" -> Json.Arr(visible.values.toList.sortBy(_.name).map(_.json))))

  // Keep the opaque token stream from the header pass. No second lex or disk read.
  private lazy val resolved = SymbolOperators.resolve(tokens, visible)

  private[tautic] def editorTokens: Vector[Token] = resolved.getOrElse(tokens)
  private[tautic] def spelling(span: Span): String = source.slice(span.start.offset, span.end.offset)

  def parse(): Either[Diagnostic, List[TopDecl]] = parseAll().left.map(_.head)

  /** Like `parse`, with one syntax error for each broken declaration. */
  def parseAll(): Either[List[Diagnostic], List[TopDecl]] = Parser.parseResolved(file, source, resolved, visible, names)

  /** The declarations without syntax errors. */
  private[tautic] def parseKnown(): List[TopDecl] =
    parseAll().getOrElse(Parser.parseKnown(editorTokens, visible, names))

  /** Editor positions use the same longest match as the parser, including adjacent symbols. */
  def symbolReferences: Vector[(Span, String)] =
    if (!visible.valuesIterator.exists(_.symbol.isDefined)) Vector.empty
    else resolved.toOption.toVector.flatMap(_.collect {
      case Token(TokenKind.SymbolRef(name), span) => (span, name)
    })
}

/** Resolves syntax without calling the full parser, elaborator or kernel. */
object SurfaceModules {
  private[syntax] def stem(file: String): String =
    file.replace('\\', '/').split('/').lastOption.getOrElse(file).stripSuffix(".taut")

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
    val declared = mutable.Map.empty[Path, Set[String]]
    // Names a module brings into scope, including those of its own imports.
    val exported = mutable.Map.empty[Path, Set[String]]
    val located = mutable.Map.empty[(List[String], String), Path]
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
        located((stack, imp.module)) = path
        val dependency = done.getOrElseUpdate(path, {
          val text = try overrides.getOrElse(path, Files.readString(path)) catch {
            case NonFatal(e) => fail("E001", s"Cannot read $path: ${e.getMessage}", imp.span)
          }
          // An editor buffer must never publish its header to the on-disk cache.
          val header = if (overrides.contains(path)) SurfaceHeader.extract(path.toString, text)
                       else InterfaceCache.header(path, text, cache)
          val dep = header.fold(d => break(Left(d)), identity)
          val ops = visit(dep, (path.getParent :: dirs).distinct, imp.module :: stack, Map.empty, Some(site))
          declared(path) = dep.declarations.toSet
          exported(path) = declared(path) ++ dep.imports.flatMap(i =>
            located.get((imp.module :: stack, i.module)).flatMap(exported.get).getOrElse(Set.empty))
          ops
        })
        if (imp.alias.isEmpty) dependency.values.filter(op => imp.only.forall(ns => ns.contains(op.name) || op.symbol.exists(ns.contains))).foreach(enter)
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
    val (aliased, opened) = own.imports.partition(_.alias.nonEmpty)
    val unopened = if (aliased.isEmpty) Map.empty[String, String] else {
      def target(i: HeaderImport) = located((List(own.module), i.module))
      val open = opened.flatMap(i => exported(target(i))).toSet ++ own.declarations ++ own.hidden
      aliased.flatMap(i => (declared(target(i)) -- open).map(_ -> i.alias.get)).toMap
    }
    Right(new ModuleSurface(own, table, file, source, tokens, done.keySet.toSet, unopened))
  }
}
