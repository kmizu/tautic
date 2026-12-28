package tautic.syntax

import tautic.platform.{Files, Path}
import scala.collection.mutable
import scala.util.boundary
import scala.util.boundary.break
import scala.util.control.NonFatal
import tautic.util.{Diagnostic, Json, Pos, Span}

/** A module as one file imports it. `key` identifies it in the whole build and `offers` has the names that a selector can list. */
final case class ImportTarget(key: String, path: Path, offers: Set[String] = Set.empty)

final class ModuleSurface private[syntax] (
  val header: ModuleHeader, val visible: Map[String, Operator],
  file: String, source: String, tokens: Vector[Token], val dependencies: Set[Path],
  unopened: Map[String, String], private[tautic] val names: LocalNames,
  val targets: Map[String, ImportTarget], val packages: Packages
) {
  /** Uses of names that the library has changed, in source order, with the present names. */
  private[tautic] lazy val outdated: Vector[(Token, String)] =
    if (names.former.isEmpty) Vector.empty
    else {
      def now(t: Token) = t.kind match { case TokenKind.Ident(n) => names.former.get(n).map(t -> _); case _ => None }
      def used(in: Vector[Token]) = names.resolve(in).flatMap(t => now(t).filter((_, name) => t.global.contains(name)))
      // The parser reads the names of an import as they are written.
      val imports = tokens.indices.toVector.filter(tokens(_).kind == TokenKind.KwImport).flatMap { i =>
        val one = Option.when(tokens.lift(i + 2).exists(_.kind == TokenKind.Dot))(tokens.lift(i + 3)).flatten
        (tokens.lift(i + 1) ++ one).flatMap(now)
      }
      val strings = tokens.filter(_.kind.isInstanceOf[TokenKind.InterpStr]).flatMap(t => used(interpolated(t.span)._1))
      (imports ++ used(tokens) ++ strings).distinctBy(_._1.span.start.offset).sortBy(_._1.span.start.offset)
    }

  /** One warning for each former name, at its first use. */
  private[tautic] def warnings: List[Diagnostic] =
    outdated.groupBy((t, _) => t.kind).values.map { uses =>
      val (token, now) = uses.head
      val more = if (uses.size == 1) "" else s" The file uses the old name ${uses.size} times."
      Diagnostic(Diagnostic.Severity.Warning, "W002", s"'${spelling(token.span)}' is now called '$now'", token.span,
        hint = Some(s"Write '$now'.$more A later version removes the old name"))
    }.toList

  /** The names in the `${...}` parts of a string, at their place in the file, and the parts whose places are not known. */
  private[tautic] def interpolated(whole: Span): (Vector[Token], List[String]) = {
    val text = spelling(whole)
    val found = Vector.newBuilder[Token]
    val opaque = List.newBuilder[String]
    var i = 0
    while (i < text.length) {
      if (text.startsWith("$$", i) || text(i) == '\\') i += 2
      else if (text.startsWith("${", i)) {
        var depth = 1
        var j = i + 2
        while (j < text.length && depth > 0) {
          if (text(j) == '{') depth += 1 else if (text(j) == '}') depth -= 1
          j += 1
        }
        val inner = text.slice(i + 2, j - 1)
        val (line, col, offset) = (whole.start.line, whole.start.col + i + 2, whole.start.offset + i + 2)
        def at(p: Pos) = Pos(line, col + p.offset, offset + p.offset)
        // Escapes, line breaks and binders do not fit this simple mapping.
        val simple = !text.take(j).exists(_ == '\n') && !inner.contains('\\') && !inner.contains("=>")
        Lexer.tokenize(whole.file, inner).toOption.filter(_ => simple) match {
          case Some(ts) => found ++= ts.filterNot(_.kind == TokenKind.Eof)
            .map(t => t.copy(span = Span(whole.file, at(t.span.start), at(t.span.end))))
          case None => opaque += inner
        }
        i = j
      } else i += 1
    }
    (found.result(), opaque.result())
  }

  /** Unqualified uses, by position, of names that need a module in front, with the spelling. Several entries are the modules of an unclear name. */
  private[tautic] lazy val qualifiedOnly: Map[(Int, String), List[String]] =
    if (unopened.isEmpty && names.clashes.isEmpty) Map.empty
    else tokens.indices.iterator.flatMap { i =>
      tokens(i).kind match {
        case TokenKind.Ident(n) if i == 0 || tokens(i - 1).kind != TokenKind.Dot =>
          names.clashes.get(n).orElse(unopened.get(n).map(a => List(s"$a.$n"))).map((tokens(i).span.start.offset, n) -> _)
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
      case Token(TokenKind.SymbolRef(name), span, _) => (span, name)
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
              onLookup: (Path, Span) => Unit = (_, _) => (), project: Option[Packages] = None, earlier: Map[String, String] = Map.empty): Either[Diagnostic, ModuleSurface] = boundary {
    /** What the importers of a module need. */
    final class Loaded(val key: String, val pkg: String, val header: ModuleHeader, val operators: Map[String, Operator],
                       val exported: Map[String, String], val declared: Map[String, String], val library: Boolean)
    val done = mutable.Map.empty[Path, Loaded]
    def fail(code: String, message: String, at: Span): Nothing =
      break(Left(Diagnostic(Diagnostic.Severity.Error, code, message, at)))
    val here = try Some(Path.of(file).toAbsolutePath.normalize()) catch { case NonFatal(_) => None }
    val packages = project.getOrElse(tautic.platform.ProjectPackages.of(here))
    packages.outdated.foreach(why => fail("E131", why, Span(file, Pos(1, 1, 0), Pos(1, 1, 0))))

    val reachable = searchPaths(file, paths)
    val library = StandardNames.of(reachable, overrides, cache)
    val formerModules = library.fold(Map.empty[String, String])(_.formerModules)
    val formerNames = library.fold(Map.empty[String, String])(_.former)
    /** Whether a module of a project lives beside the library, and does not replace a part of it. */
    def shares(h: ModuleHeader, inLibrary: Boolean): Boolean = !inLibrary && !h.declarations.exists(StandardNames.Core)
    /** The global name of a public declaration in a file. */
    def global(n: String, pkg: String, shared: Boolean): String =
      if (pkg.nonEmpty) LocalNames.packaged(n, pkg)
      else if (shared && library.exists(_.names(n))) LocalNames.owned(n)
      else n
    def declared(h: ModuleHeader, pkg: String, inLibrary: Boolean): Map[String, String] =
      h.declarations.iterator.map(n => n -> global(n, pkg, shares(h, inLibrary))).toMap
    def keyOf(owner: String, module: String, path: Option[Path]): String =
      if (owner.isEmpty && !path.exists(inLibrary)) library.fold(module)(_.module(module)) else Packages.key(owner, module)
    def inLibrary(path: Path): Boolean = library.exists(l => path.getParent == l.directory)
    /** The names of the module itself that a selector leaves out. */
    def unlisted(imp: HeaderImport, dep: Loaded): Set[String] =
      imp.only.fold(Set.empty[String])(dep.header.declarations.toSet -- _ -- symbolNames(imp, dep))
    /** `import Symbols.<+>` also brings the alphabetic name of the operator. */
    def symbolNames(imp: HeaderImport, dep: Loaded): Set[String] =
      dep.header.operators.iterator.filter(o => imp.only.exists(ns => o.symbol.exists(ns.contains))).map(_.name).toSet
    /** The names of a dependency that one import makes available. */
    def imported(imp: HeaderImport, from: String, dep: Loaded): Map[String, String] =
      // A package shows only what the imported module declares, not what that module imports.
      if (dep.pkg == from || dep.pkg.isEmpty) {
        val left = unlisted(imp, dep)
        dep.exported.filterNot((n, _) => left(n))
      }
      else dep.declared.filter((n, _) => imp.only.forall(_.contains(n)))

    def visit(h: ModuleHeader, pkg: String, standard: Boolean, dirs: List[Path], stack: List[String], base: Map[String, Operator],
              origin: Option[Span]): (Map[String, Operator], List[(HeaderImport, Loaded, Path)]) = {
      val table = mutable.LinkedHashMap.from(base)
      def ofLibrary(op: Operator) = library.exists(l => Path.of(op.span.file).toAbsolutePath.normalize().getParent == l.directory)
      /** An operator of the library gives way to one of a project or package with the same spelling. */
      def enter(op: Operator): Unit = {
        val same = table.values.filter(o => o.name != op.name && o.symbol.exists(op.symbol.contains) && ofLibrary(o) != ofLibrary(op)).toList
        if (same.isEmpty) add(op)
        else if (!ofLibrary(op)) { same.foreach(o => table.remove(o.name)); add(op) }
      }
      def add(op: Operator): Unit = table.get(op.name) match {
        case Some(other) if other.origin != op.origin || other.span.file != op.span.file =>
          fail("P085", s"Conflicting operator '${LocalNames.readable(op.name)}' from ${other.origin} (${other.span}) and ${op.origin} (${op.span})", op.span)
        case _ =>
          op.symbol.foreach { s =>
            table.values.find(other => other.name != op.name && other.symbol.contains(s)).foreach { other =>
              fail("P085", s"Conflicting operator '$s' from ${other.origin} (${LocalNames.readable(other.name)}) and ${op.origin} (${LocalNames.readable(op.name)})", op.span)
            }
          }
          table(op.name) = op
      }
      val loaded = for (imp <- h.imports) yield {
        val site = origin.getOrElse(imp.span)
        def look(ds: List[Path], module: String) = find(ds, module, overrides, p => onLookup(p, site))
        val (owner, path) = Packages.split(imp.module) match {
          case Some((name, module)) =>
            packages.problem.foreach(p => fail("E130", p, imp.span))
            if (!packages.uses.getOrElse(pkg, Set.empty).contains(name))
              fail("E130", s"Unknown package '$name'. Add it to [dependencies] in ${if (pkg.isEmpty) "tautic.toml" else s"the tautic.toml of '$pkg'"}", imp.span)
            name -> look(List(packages.sources(name)), module).getOrElse(fail("E002", s"Package '$name' has no module '$module'", imp.span))
          case None =>
            val path = look(dirs, imp.module).orElse(formerModules.get(imp.module).flatMap(look(dirs, _))).getOrElse(fail("E002", s"Cannot find module '${imp.module}' in search paths: ${dirs.mkString(", ")}", imp.span))
            packages.owner(path) -> path
        }
        val key = keyOf(owner, stem(path.toString), Some(path))
        if (stack.contains(key))
          fail("P086", "Cyclic import: " + (key :: stack).reverse.map(LocalNames.readable).mkString(" -> "), imp.span)
        val dependency = done.getOrElseUpdate(path, {
          val text = try overrides.getOrElse(path, Files.readString(path)) catch {
            case NonFatal(e) => fail("E001", s"Cannot read $path: ${e.getMessage}", imp.span)
          }
          // An editor buffer must never publish its header to the on-disk cache.
          val header = if (overrides.contains(path)) SurfaceHeader.extract(path.toString, text)
                       else InterfaceCache.header(path, text, cache)
          val dep = header.fold(d => break(Left(d)), identity)
          val next = if (owner == pkg) dirs else packages.directories(owner, dirs)
          val (ops, inner) = visit(dep, owner, inLibrary(path), (path.getParent :: next).distinct, key :: stack, Map.empty, Some(site))
          // Names of the project or package come before those of the standard library.
          val through = inner.collect { case (_, d, _) if d.library || d.pkg == owner || d.pkg.isEmpty => d }
            .sortBy(d => if (d.library) 0 else if (d.pkg == owner) 2 else 1).map(_.exported)
          val names = declared(dep, owner, inLibrary(path))
          new Loaded(key, owner, dep, ops, through.foldLeft(Map.empty[String, String])(_ ++ _) ++ names, names, inLibrary(path))
        })
        if (imp.alias.isEmpty) dependency.operators.values.filter { op =>
          (dependency.pkg == pkg || dependency.pkg.isEmpty || op.span.file == path.toString) &&
            imp.only.forall(ns => ns.contains(LocalNames.readable(op.name)) || op.symbol.exists(ns.contains))
        }.foreach(enter)
        // From here on a selector has the present names.
        val now = if (!dependency.library) imp
                  else imp.copy(only = imp.only.map(_.map(n => if (dependency.exported.contains(n)) n else formerNames.getOrElse(n, n))))
        (now, dependency, path)
      }
      h.operators.foreach(op => enter(op.copy(name = global(op.name, pkg, shares(h, standard)))))
      (table.toMap, loaded)
    }

    val tokens = Lexer.tokenize(file, source).fold(d => break(Left(d)), identity)
    val own = SurfaceHeader.scan(file, tokens).fold(d => break(Left(d)), identity)
    // Virtual buffers must not replace an on-disk module's interface.
    here.filter(p => Files.isRegularFile(p)).foreach { p =>
      if (scala.util.Try(Files.readString(p) == source).getOrElse(false))
        InterfaceCache.publish(p, source, own, cache)
    }
    val pkg = here.fold("")(packages.owner)
    val dirs = packages.directories(pkg, reachable)
    val self = keyOf(pkg, own.module, here)
    val (table, loaded) = visit(own, pkg, here.exists(inLibrary), dirs, List(self), inherited, None)
    val (aliased, opened) = loaded.partition(_._1.alias.nonEmpty)
    val mine = declared(own, pkg, here.exists(inLibrary))

    val open = opened.map((imp, dep, _) => imp -> imported(imp, pkg, dep))
    val selected = opened.filter((imp, dep, _) => imp.only.nonEmpty && (dep.pkg == pkg || dep.pkg.isEmpty))
    val unopened = if (aliased.isEmpty && selected.isEmpty) Map.empty[String, String] else {
      val known = open.flatMap(_._2.keys).toSet ++ own.declarations ++ own.hidden
      (selected.flatMap((imp, dep, path) => (unlisted(imp, dep) -- known).map(_ -> stem(path.toString))) ++
        aliased.flatMap((imp, dep, _) => (dep.header.declarations.toSet -- known).map(_ -> imp.alias.get))).toMap
    }
    // A name from two packages needs a module in front. The file's own declarations come first,
    // and those of the standard library last, so that a new library function changes no program.
    val foreign = open.exists(_._2.exists((n, g) => n != g))
    val meanings = if (!foreign) Map.empty[String, List[(String, String)]]
                   else open.flatMap((imp, ns) => ns.toList.map((n, g) => (n, g, imp.module))).groupBy(_._1).view
                     .mapValues { all =>
                       val distinct = all.map((_, g, m) => (g, m)).distinctBy(_._1)
                       val others = distinct.filterNot((g, _) => library.exists(_.names(g)))
                       if (others.isEmpty) distinct else others
                     }.toMap -- own.declarations -- own.hidden
    val clashes = meanings.collect { case (n, all) if all.size > 1 =>
      n -> all.map(_._2)
    }
    // A former name means the present one, unless the file or one of its imports declares it.
    val former = if (here.exists(inLibrary)) Map.empty[String, String] else {
      val known = own.declarations.toSet ++ own.hidden ++ open.flatMap(_._2.keys) ++ earlier.keys ++
        loaded.collect { case (imp, _, path) if stem(path.toString) == imp.module => imp.module } ++ aliased.flatMap(_._1.alias)
      (formerModules ++ formerNames) -- known
    }
    val offered = open.flatMap(_._2.values).toSet
    val renames = (earlier -- own.declarations -- own.hidden) ++ former.filter((_, g) => offered(g)) ++ meanings.collect { case (n, List((g, _))) if g != n => n -> g } ++ mine.filter((n, g) => n != g)
    // `Util.name` is unclear if two opened modules are called Util.
    val spelled = loaded.map((imp, _, path) => imp.alias.getOrElse(stem(path.toString)))
    /** The names after `Module.`, also the former ones of a library module. */
    def inside(dep: Loaded) = dep.declared ++ (if (dep.library) former.filter((_, g) => dep.declared.contains(g)) else Nil)
    val members = loaded.zip(spelled).collect { case ((_, dep, _), word) if (dep.pkg.nonEmpty || inside(dep).exists((n, g) => n != g || renames.contains(n)) || dep.key != word) && spelled.count(_ == word) == 1 =>
      word -> LocalNames.Members(dep.key, inside(dep))
    }.toMap ++ loaded.collect { case (imp, dep, path) if imp.alias.isEmpty && former.get(imp.module).contains(dep.key) =>
      imp.module -> LocalNames.Members(dep.key, inside(dep))
    } ++ (if (self == own.module && mine.forall((n, g) => n == g)) None else Some(own.module -> LocalNames.Members(self, mine)))
    val aliases = aliased.map((imp, dep, _) => imp.alias.get -> dep.key).toMap
    val names = if (own.hidden.isEmpty && aliases.isEmpty && renames.isEmpty && members.isEmpty && clashes.isEmpty && former.isEmpty) LocalNames.none
                else LocalNames(stem(file), own.hidden, aliases, pkg, renames, members, clashes, former)
    val targets = loaded.map((imp, dep, path) => imp.module -> ImportTarget(dep.key, path,
      dep.exported.keySet ++ dep.header.declarations ++ former.keysIterator.filter(n => dep.exported.contains(former(n))) ++ dep.operators.valuesIterator.flatMap(o => LocalNames.readable(o.name) :: o.symbol.toList))).toMap
    Right(new ModuleSurface(own, table, file, source, tokens, done.keySet.toSet, unopened, names, targets, packages))
  }
}
