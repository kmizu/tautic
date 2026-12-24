package tautic.lsp

import scala.collection.mutable
import tautic.syntax.*
import tautic.util.Span

private[lsp] final case class Definition(name: String, span: Span) {
  def file: String = span.file
}

/** Both LSP symbol requests use the declaration range and the precise name token. */
private[lsp] final case class Outline(name: String, kind: Int, span: Span, selection: Span,
                                      children: List[Outline] = Nil)

/** Source locations only. Nothing from this index participates in checking. */
private[lsp] final class Definitions(source: Option[ModuleSurface], decls: List[TopDecl]) {
  private val tokens = source.toVector.flatMap(_.editorTokens)
  private val local = mutable.Map.empty[String, List[Span]]
  private val functions = mutable.Set.empty[Span]
  private val imported = mutable.Map.empty[String, List[Span]]
  private val signatures = mutable.Map.empty[Span, Signature]
  def signature(line: Int, col: Int): Option[Signature] =
    lookup(line, col).flatMap(d => signatures.get(d.span))

  private def index(module: ModuleSurface, ds: List[TopDecl], dest: mutable.Map[String, List[Span]]): List[Outline] = {
    val ts = module.editorTokens
    def callable(item: Outline, types: List[ParamBinder], params: List[ParamBinder],
                 result: Option[SurfaceExpr]): Outline = {
      def label(b: ParamBinder) = b.callbackMode.fold("")(_ + " ") + module.spelling(b.span)
      val suffix = if (types.isEmpty) "" else types.map(label).mkString("[", ", ", "]")
      signatures(item.selection) = Signature(item.name + suffix,
        params.filterNot(_.name == "$unit").map(label), result.map(e => module.spelling(e.span)))
      item
    }
    def entry(name: String, kind: Int, region: Span, children: List[Outline] = Nil): Outline =
      Outline(name, kind, region, identifier(ts, name, region).getOrElse(region), children)

    def add(name: String, kind: Int, region: Span, children: List[Outline] = Nil): Outline = {
      val item = entry(name, kind, region, children)
      dest(name) = item.selection :: dest.getOrElse(name, Nil)
      item
    }

    def visit(d: TopDecl): List[Outline] = d match {
      case d: TopDecl.DefDecl if (dest eq imported) && LocalNames.isPrivate(d.name) => Nil
      case d: TopDecl.ValDecl if (dest eq imported) && LocalNames.isPrivate(d.name) => Nil
      case TopDecl.ModuleDecl(n, inner, s) => List(add(n, 2, s, inner.flatMap(visit)))
      case TopDecl.MutualDecl(inner, _) => inner.flatMap(visit)
      case d: TopDecl.DefDecl if !d.isAnonymous =>
        val item = callable(add(LocalNames.readable(d.name), 12, d.span), d.typeParams, d.valueParams, d.returnType)
        if ((dest eq local) && !source.exists(_.visible.contains(d.name)))
          functions.add(item.selection)
        List(item)
      case d: TopDecl.MachineDecl =>
        val fields = d.fields.map(f => entry(f.name, 8, f.span))
        val actions = d.actions.map(a => entry(a.name, 6, a.span))
        List(add(d.name, 5, d.span, fields ++ actions))
      case d: TopDecl.ValDecl => List(add(LocalNames.readable(d.name), 13, d.span))
      case d: TopDecl.AxiomDecl =>
        List(callable(add(d.name, 14, d.span), d.typeParams, d.valueParams, Some(d.returnType)))
      case d: TopDecl.EnumDecl =>
        List(add(d.name, 10, d.span, d.cases.map(c =>
          callable(add(c.name, 22, c.span), d.typeParams, c.fields, c.resultType))))
      case d: TopDecl.CaseClassDecl =>
        List(callable(add(d.name, 23, d.span, d.fields.map(f => entry(f.name, 8, f.span))),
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
    if (dependsOn(target.file))
      imported(target.name) = List(target.span)

  def unique(name: String): Option[Span] = local.get(name).collect { case List(s) => s }

  private def identifier(ts: Vector[Token], name: String, region: Span): Option[Span] = {
    var lo = 0
    var hi = ts.length
    while (lo < hi) {
      val mid = (lo + hi) >>> 1
      if (ts(mid).span.start.offset < region.start.offset) lo = mid + 1 else hi = mid
    }
    ts.iterator.drop(lo).takeWhile(_.span.start.offset < region.end.offset)
      .collectFirst { case Token(TokenKind.Ident(`name`), span) => span }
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
    functions.contains(span) || (insideFunction(decls) && binder(name, span.start.offset).contains(span))
  }
  def hasName(name: String): Boolean =
    tokens.exists(_.kind == TokenKind.Ident(name)) || imported.contains(name)
  def hasInterpolation(name: String): Boolean = tokens.exists(_.kind match {
    case TokenKind.InterpStr(raw) => raw.contains(name)
    case _ => false
  })

  def identifierAt(line: Int, col: Int): Option[Span] = tokens.collectFirst {
    case Token(TokenKind.Ident(_), s) if s.start.line == line + 1 &&
      s.start.col <= col + 1 && col + 1 < s.end.col => s
  }

  def lookup(line: Int, col: Int): Option[Definition] = {
    val index = tokens.indexWhere(t => t.span.start.line == line + 1 &&
      t.span.start.col <= col + 1 && col + 1 < t.span.end.col)
    if (index < 0) None else resolve(index)
  }

  private def resolve(index: Int): Option[Definition] = {
    val token = tokens(index)
    val name = token.kind match {
      case TokenKind.Ident(n) => n
      case TokenKind.SymbolRef(n) => n
      case _ => return None
    }
    val qualified = index > 0 && tokens(index - 1).kind == TokenKind.Dot
    val bound = if (qualified || token.kind.isInstanceOf[TokenKind.SymbolRef]) None
      else binder(name, token.span.start.offset)
    bound.orElse(unique(name)).orElse(imported.get(name).collect { case List(s) => s })
      .map(Definition(name, _))
  }

  // Resolve only occurrences of the requested spelling, including operator aliases.
  private val occurrences = mutable.Map.empty[String, List[(Span, Definition)]]
  def candidates(name: String): List[(Span, Definition)] = occurrences.getOrElseUpdate(name, {
    tokens.indices.iterator.filter { i =>
      tokens(i).kind match {
        case TokenKind.Ident(`name`) | TokenKind.SymbolRef(`name`) => true
        case _ => false
      }
    }.flatMap(i => resolve(i).map(tokens(i).span -> _)).toList
  })
}
