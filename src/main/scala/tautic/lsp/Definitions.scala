package tautic.lsp

import scala.collection.mutable
import tautic.syntax.*
import tautic.util.{Pos, Span}

private[lsp] final case class Definition(name: String, span: Span) {
  def file: String = span.file
}

/** Both LSP symbol requests use the declaration range and the precise name token. */
private[lsp] final case class Outline(name: String, kind: Int, span: Span, selection: Span,
                                      children: List[Outline] = Nil)

/** Source locations only. Nothing from this index participates in checking. */
private[lsp] final class Definitions(source: Option[ModuleSurface], val decls: List[TopDecl]) {
  // Interpolated expressions whose names have no known position.
  private val opaque = mutable.ListBuffer.empty[String]
  private val tokens = source.toVector.flatMap(m => m.names.resolve(m.editorTokens).flatMap(t => t.kind match {
    case TokenKind.InterpStr(_) => t +: m.names.resolve(interpolated(m, t.span))
    case _ => Vector(t)
  }))

  /** The name tokens of the parameters of each function in this file, with the token before each. */
  def parameters: List[(String, List[(String, Span, Option[TokenKind])])] = {
    def visit(d: TopDecl): List[(String, List[(String, Span, Option[TokenKind])])] = d match {
      case TopDecl.ModuleDecl(_, inner, _) => inner.flatMap(visit)
      case TopDecl.MutualDecl(inner, _) => inner.flatMap(visit)
      case TopDecl.MutualTypes(inner, _) => inner.flatMap(visit)
      case d: TopDecl.DefDecl if !d.isProperty => List(LocalNames.readable(d.name) -> d.valueParams.flatMap(p =>
        identifier(tokens, p.name, p.span).map(s => (p.name, s, tokens.lift(tokens.indexWhere(_.span == s) - 1).map(_.kind)))))
      case _ => Nil
    }
    decls.flatMap(visit)
  }

  /** The whole declaration around `offset`. */
  def around(offset: Int): Option[Span] = {
    def inner(ds: List[TopDecl]): Option[Span] = ds.find(d => d.span.start.offset <= offset && offset < d.span.end.offset).flatMap {
      case TopDecl.ModuleDecl(_, more, _) => inner(more)
      case d => Some(d.span)
    }
    inner(decls)
  }

  /** The uses of a name in the declaration around `offset`, in source order. */
  def usesAround(name: String, offset: Int): List[Span] = {
    around(offset).toList.flatMap(region => tokens.collect {
      case Token(TokenKind.Ident(`name`), s, _) if region.start.offset <= s.start.offset && s.end.offset <= region.end.offset => s
    })
  }

  /** The names in the `${...}` parts of a string, at their place in the file. */
  private def interpolated(module: ModuleSurface, whole: Span): Vector[Token] = {
    val text = module.spelling(whole)
    val found = Vector.newBuilder[Token]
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
    found.result()
  }
  private val local = mutable.Map.empty[String, List[Span]]
  private val renamable = mutable.Set.empty[Span]
  // Declarations of other files have their global names here.
  private val imported = mutable.Map.empty[String, List[Span]]
  private val signatures = mutable.Map.empty[Span, Signature]
  def signature(line: Int, col: Int): Option[Signature] =
    lookup(line, col).flatMap(d => signatures.get(d.span))

  /** The declaration of a global name, if only one is visible. */
  def find(name: String): Option[Definition] = {
    val visible = LocalNames.readable(name)
    // The name may mean a declaration of the library that this file declares again.
    val here = source.forall(_.names.global(visible) == name)
    (if (here) unique(visible) else None)
      .orElse(imported.get(name).collect { case List(s) => s }).map(Definition(visible, _))
  }
  def declares(name: String): Boolean = local.contains(name)
  /** The module behind a name from `import Module as Name`. */
  def alias(name: String): Option[String] =
    source.flatMap(_.header.imports.find(_.alias.contains(name)).map(_.module))
  def signatureOf(name: String): Option[Signature] = find(name).flatMap(d => signatures.get(d.span))

  /** The span of an expression leaves out a parenthesis at its start or end. */
  private def spelling(module: ModuleSurface, span: Span): String = {
    val text = module.spelling(span)
    var depth = 0
    var missing = 0
    text.foreach { case '(' => depth += 1; case ')' => if (depth > 0) depth -= 1 else missing += 1; case _ => () }
    "(" * missing + text + ")" * depth
  }

  private def index(module: ModuleSurface, ds: List[TopDecl], dest: mutable.Map[String, List[Span]]): List[Outline] = {
    val ts = module.editorTokens
    def callable(item: Outline, types: List[ParamBinder], params: List[ParamBinder],
                 result: Option[SurfaceExpr]): Outline = {
      def label(b: ParamBinder) = b.callbackMode.fold("")(_ + " ") + module.spelling(b.span)
      val suffix = if (types.isEmpty) "" else types.map(label).mkString("[", ", ", "]")
      signatures(item.selection) = Signature(item.name + suffix,
        params.filterNot(_.name == "$unit").map(label), result.map(e => spelling(module, e.span)))
      item
    }
    def entry(name: String, kind: Int, region: Span, children: List[Outline] = Nil): Outline =
      Outline(name, kind, region, identifier(ts, name, region).getOrElse(region), children)

    def add(name: String, kind: Int, region: Span, children: List[Outline] = Nil): Outline = {
      val item = entry(LocalNames.readable(name), kind, region, children)
      val key = if (dest eq local) item.name else name
      dest(key) = item.selection :: dest.getOrElse(key, Nil)
      item
    }

    def own(item: Outline): Outline = {
      if ((dest eq local) && !source.exists(_.visible.contains(item.name))) renamable.add(item.selection)
      item
    }

    def visit(d: TopDecl): List[Outline] = d match {
      case d: TopDecl.DefDecl if (dest eq imported) && LocalNames.isPrivate(d.name) => Nil
      case d: TopDecl.ValDecl if (dest eq imported) && LocalNames.isPrivate(d.name) => Nil
      case TopDecl.ModuleDecl(n, inner, s) => List(add(n, 2, s, inner.flatMap(visit)))
      case TopDecl.MutualDecl(inner, _) => inner.flatMap(visit)
      case TopDecl.MutualTypes(inner, _) => inner.flatMap(visit)
      case d: TopDecl.DefDecl if !d.isAnonymous =>
        val item = callable(add(d.name, 12, d.span), d.typeParams, d.valueParams, d.returnType)
        List(own(item))
      case d: TopDecl.MachineDecl =>
        val fields = d.fields.map(f => entry(f.name, 8, f.span))
        val actions = d.actions.map(a => entry(a.name, 6, a.span))
        List(add(d.name, 5, d.span, fields ++ actions))
      case d: TopDecl.ValDecl => List(own(add(d.name, 13, d.span)))
      case d: TopDecl.AxiomDecl =>
        List(callable(add(d.name, 14, d.span), d.typeParams, d.valueParams, Some(d.returnType)))
      case d: TopDecl.EnumDecl =>
        List(own(add(d.name, 10, d.span, d.cases.map(c =>
          callable(own(add(c.name, 22, c.span)), d.typeParams, c.fields, c.resultType)))))
      case d: TopDecl.CaseClassDecl =>
        List(callable(own(add(d.name, 23, d.span, d.fields.map(f => entry(f.name, 8, f.span)))),
          d.typeParams, d.fields, None))
      case _ => Nil
    }
    ds.flatMap(visit)
  }

  val outline: List[Outline] = source.toList.flatMap(index(_, decls, local))
  def addImport(surface: ModuleSurface, ds: List[TopDecl]): Unit = {
    index(surface, ds, imported)
    ()
  }

  val parsed: Boolean = source.isDefined && (decls.nonEmpty || tokens.size <= 1)
  def dependsOn(file: String): Boolean =
    source.exists(_.dependencies.contains(java.nio.file.Path.of(file)))

  def link(target: Definition): Unit =
    if (dependsOn(target.file)) {
      val globals = tokens.iterator.flatMap(_.global).filter(n => !LocalNames.isPrivate(n) && LocalNames.readable(n) == target.name).toSet
      (if (globals.isEmpty) Set(target.name) else globals).foreach(imported(_) = List(target.span))
    }

  def unique(name: String): Option[Span] = local.get(name).collect { case List(s) => s }

  private def identifier(ts: Vector[Token], name: String, region: Span): Option[Span] = {
    var lo = 0
    var hi = ts.length
    while (lo < hi) {
      val mid = (lo + hi) >>> 1
      if (ts(mid).span.start.offset < region.start.offset) lo = mid + 1 else hi = mid
    }
    ts.iterator.drop(lo).takeWhile(_.span.start.offset < region.end.offset)
      .collectFirst { case Token(TokenKind.Ident(`name`), span, _) => span }
  }

  // Walk only the declaration and nested expressions enclosing this cursor.
  private def binder(name: String, offset: Int): Option[Span] = {
    var result = Option.empty[Span]
    def contains(s: Span) = s.start.offset <= offset && offset < s.end.offset
    def bind(n: String, s: Span): Unit =
      if (name == n && s.start.offset <= offset) identifier(tokens, n, s).foreach(x => result = Some(x))
    def visit(node: Any): Unit = node match {
      case _: Span => ()
      case d: TopDecl if !contains(d.span) => ()
      case e: SurfaceExpr if !contains(e.span) => ()
      case m: MatchCase if !contains(m.span) => ()
      case p: ParamBinder =>
        // A parameter is not in scope in its own type.
        if (p.typeAnnotation.exists(t => contains(t.span))) visit(p.typeAnnotation)
        else bind(p.name, p.span)
      case SurfaceExpr.RefinementExpr(n, base, predicate, s) =>
        if (contains(base.span)) visit(base)
        else {
          bind(n, s)
          visit(predicate)
        }
      case Pattern.Var(n, s) => bind(n, s)
      case BlockStatement.LocalVal(n, annotation, value, s) =>
        if (s.end.offset <= offset || identifier(tokens, n, s).exists(contains)) bind(n, s)
        else {
          visit(annotation)
          visit(value)
        }
      case xs: List[?] => xs.foreach(visit)
      case p: Product => p.productIterator.foreach(visit)
      case _ => ()
    }
    visit(decls)
    result
  }

  def canRename(name: String, span: Span): Boolean = {
    // Record fields and constructor parameters are visible outside their declaring file.
    // Only accept lexically bound names inside a function or property.
    def insideFunction(ds: List[TopDecl]): Boolean = ds.exists {
      case TopDecl.ModuleDecl(_, inner, _) => insideFunction(inner)
      case TopDecl.MutualDecl(inner, _) => insideFunction(inner)
      case d: TopDecl.DefDecl =>
        d.span.start.offset <= span.start.offset && span.end.offset <= d.span.end.offset
      case _ => false
    }
    renamable.contains(span) || (insideFunction(decls) && binder(name, span.start.offset).contains(span))
  }
  def hasName(name: String): Boolean =
    tokens.exists(_.kind == TokenKind.Ident(name)) || imported.contains(name) ||
      source.exists(_.names.renames.contains(name))
  def hasInterpolation(name: String): Boolean = opaque.exists(_.contains(name))

  def identifierAt(line: Int, col: Int): Option[Span] = tokens.collectFirst {
    case Token(TokenKind.Ident(_), s, _) if s.start.line == line + 1 &&
      s.start.col <= col + 1 && col + 1 < s.end.col => s
  }

  /** The global name at the position, if the source spells it differently. */
  def globalAt(line: Int, col: Int): Option[String] =
    tokens.find(t => t.span.start.line == line + 1 && t.span.start.col <= col + 1 && col + 1 < t.span.end.col).flatMap(_.global)

  /** Whether the name at the position is a declaration and not a local value. */
  def isGlobal(line: Int, col: Int): Boolean =
    lookup(line, col).exists(d => local.valuesIterator.contains(List(d.span)) || imported.valuesIterator.contains(List(d.span)))

  def lookup(line: Int, col: Int): Option[Definition] = {
    val index = tokens.indexWhere(t => t.span.start.line == line + 1 &&
      t.span.start.col <= col + 1 && col + 1 < t.span.end.col)
    if (index < 0) None else resolve(index)
  }

  private def resolve(index: Int): Option[Definition] = {
    val token = tokens(index)
    val name = token.kind match {
      case TokenKind.Ident(n) => n
      case TokenKind.SymbolRef(n) => LocalNames.readable(n)
      case _ => return None
    }
    val qualified = index > 0 && tokens(index - 1).kind == TokenKind.Dot
    val bound = if (qualified || token.kind.isInstanceOf[TokenKind.SymbolRef]) None
      else binder(name, token.span.start.offset)
    bound.map(Definition(name, _)).orElse(token.global.orElse(source.map(_.names.global(name))).flatMap(find)).orElse(unique(name).map(Definition(name, _)))
  }

  // Resolve only occurrences of the requested spelling, including operator aliases.
  private val occurrences = mutable.Map.empty[String, List[(Span, Definition)]]
  def candidates(name: String): List[(Span, Definition)] = occurrences.getOrElseUpdate(name, {
    tokens.indices.iterator.filter { i =>
      tokens(i).kind match {
        case TokenKind.Ident(n) => n == name
        case TokenKind.SymbolRef(n) => LocalNames.readable(n) == name
        case _ => false
      }
    }.flatMap(i => resolve(i).map(tokens(i).span -> _)).toList
  })
}
