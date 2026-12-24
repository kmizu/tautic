package tautic.lsp

import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.{LocalCtx, Sort, Term}
import tautic.syntax.*
import tautic.tactic.ProofTrace
import tautic.util.Span

/** A parsed document whose imports are already checked. `imported` has their declarations. */
private[lsp] final case class Loaded(surface: ModuleSurface, decls: List[TopDecl], env: ElabEnv, definitions: Definitions,
                                     imported: List[TopDecl])

/** What the checker knows at one position. `receiver` is the type of the expression before
  * the dot, or of the value that a `match` inspects. */
private[lsp] final case class Scope(env: ElabEnv, ctx: LocalCtx, expected: Option[Term], receiver: Option[Term],
                                    tactic: Boolean, definitions: Definitions)

/** Finds the scope at a position in a document that may be incomplete.
  *
  * It puts a hole at the position and lets the elaborator report the context of that hole. To
  * learn the type of `e` in `e.|`, the hole goes into `{ val it = e; ?hole }`. The normal check
  * is the only source of types, and nothing found here is added to the document. */
private[lsp] final class Probe(file: String, load: String => Option[Loaded]) {
  import Probe.*

  // The declarations before the cursor rarely change between two requests.
  private var before = Option.empty[(String, Loaded, ElabEnv)]

  /** Replaces the text from `start` to `end`. The kind of position depends on the tokens before it. */
  def at(text: String, start: Int, end: Int): Position = {
    val prefix = text.take(start)
    val rest = text.drop(end)
    // Inside a comment or a string the marker is not a token.
    val lexed = Lexer.tokenize(file, prefix + Marker)
    if (lexed.isLeft) return interpolated(text, start, end).fold(Position.Nothing)(at.tupled)
    val tokens = lexed.getOrElse(Vector.empty).filterNot(_.kind == TokenKind.Eof)
    if (!tokens.lastOption.exists(_.kind == TokenKind.Ident(Marker))) return Position.Nothing
    val context = tokens.dropRight(1)
    val last = context.lastOption.map(_.kind)
    import TokenKind.*
    last match {
      case Some(KwImport) => return Position.Module
      case Some(KwDef | KwProperty | KwVal | KwEnum | KwClass | KwObject) => return Position.Nothing
      case _ => ()
    }
    context.lastIndexWhere(_.kind == KwImport) match {
      case i if i >= 0 => (context.drop(i + 1).map(_.kind).toList, last) match {
        case (Ident(m) :: Dot :: Nil, _) => return Position.Imported(m)
        case (Ident(m) :: Dot :: LBrace :: names, _) if !names.contains(RBrace) => return Position.Imported(m)
        case _ => ()
      }
      case _ => ()
    }
    val member = last.contains(Dot)
    val marker = if (member || last.contains(KwCase)) Marker else "?" + Marker
    val sources = List(marker + rest, marker + "\n?rest\n" + rest, marker + " => ?rest\n" + rest, marker + closing(tokens))
    val found = sources.iterator.map(s => prefix + s).flatMap(s => load(s).map(s -> _)).flatMap { (source, loaded) =>
      find(source, loaded, start)
    }.nextOption()
    found.getOrElse {
      if (!member && load(prefix + s"def $Marker: BigInt = { 0 }\n" + rest).exists(l => declares(l.decls))) Position.Declaration
      else Position.Unknown(context.lift(context.size - 2).map(_.kind).collect { case Ident(n) if member => n })
    }
  }

  private def declares(ds: List[TopDecl]): Boolean = ds.exists {
    case m: TopDecl.ModuleDecl => declares(m.declarations)
    case d: TopDecl.DefDecl => d.name == Marker
    case _ => false
  }

  /** For a position in `${...}` of a string, the document with that expression instead of the string. */
  private def interpolated(text: String, start: Int, end: Int): Option[(String, Int, Int)] = {
    val open = text.lastIndexOf("${", start - 1)
    val quote = if (open < 0) -1 else text.lastIndexOf("s\"", open)
    if (quote < 0 || text.substring(quote, start).contains('\n') || text.substring(open, start).contains('}')) None
    else {
      val line = text.indexOf('\n', end) match { case -1 => text.length; case n => n }
      val close = text.indexOf('}', end) match { case n if n >= 0 && n < line => n; case _ => end }
      val after = text.indexOf('"', close) match { case n if n >= 0 && n < line => n + 1; case _ => line }
      val shift = open + 2 - quote
      Some((text.take(quote) + text.substring(open + 2, close) + text.drop(after), start - shift, end - shift))
    }
  }

  private def find(source: String, loaded: Loaded, start: Int): Option[Position] = {
    def covers(s: Span, at: Int) = s.start.offset <= at && at < s.end.offset
    def contains(s: Span) = covers(s, start)
    def path(ds: List[TopDecl], at: Int): Option[(List[TopDecl], TopDecl)] = {
      val (earlier, from) = ds.span(d => !covers(d.span, at))
      from.headOption.map {
        case m: TopDecl.ModuleDecl => path(m.declarations, at).fold(earlier -> m)((ds, d) => (earlier :+ m.copy(declarations = ds), d))
        case d => (earlier, d)
      }
    }
    path(loaded.decls, start).filterNot(_._2.isInstanceOf[TopDecl.ModuleDecl]).flatMap { (earlier, target) =>
      val nodes = enclosing(target, contains)
      val patterns = nodes.collect { case p: Pattern => p }
      val expressions = nodes.collect { case e: SurfaceExpr => e }
      // Innermost first. Either `receiver.marker` or the marker itself.
      val receiver: Option[SurfaceExpr] =
        if (patterns.nonEmpty) expressions.collectFirst { case SurfaceExpr.MatchExpr(s, _, _, _) => s }
        else expressions.collectFirst { case SurfaceExpr.SelectExpr(r, Marker, _) => r }
      val qualifier = patterns.collectFirst { case Pattern.Ctor(Some(q), Marker, _, _) => q }.orElse(
        receiver.collect { case SurfaceExpr.VarExpr(n, _) if patterns.isEmpty => n })
      val covered = nodes.collectFirst { case SurfaceExpr.MatchExpr(_, _, cases, _) if patterns.nonEmpty =>
        cases.filterNot(c => contains(c.pattern.span)).filter(_.guard.isEmpty).map(_.pattern).collect { case Pattern.Ctor(_, n, _, _) => n }
      }.getOrElse(Nil)
      val env = earlierEnv(source.take(target.span.start.offset), loaded, earlier)

      def scope(e: ElabEnv, ctx: LocalCtx, goal: Term, tactic: Boolean): Scope = {
        val bound = receiver.nonEmpty && ctx.entries.headOption.exists(_.name == Receiver)
        val untyped = target match { case d: TopDecl.DefDecl => d.returnType.isEmpty; case _ => false }
        Scope(e, if (bound) LocalCtx(ctx.entries.tail) else ctx, Option.when(!untyped)(goal),
          Option.when(bound)(ctx.entries.head.ty), tactic, loaded.definitions)
      }
      def run(decl: TopDecl, at: Int => Boolean): Option[Scope] = {
        val trace = new ProofTrace(file)
        Elaborator.elaborateDecls(env.copy(proofTrace = Some(trace)), List(typed(decl)))
        trace.holes.collectFirst { case (span, s) if at(span.start.offset) && s.goals.nonEmpty =>
          scope(s.env, s.goals.head.localCtx, s.goals.head.targetType, tactic = false)
        }.orElse {
          val steps = trace.entries.flatMap(_.steps)
          if (receiver.nonEmpty) None
          else steps.filter(s => s.span.start.offset <= start && start < s.span.end.offset)
            .minByOption(s => s.span.end.offset - s.span.start.offset).flatMap { s =>
              s.before.goals.headOption.map(g => scope(s.before.env, g.localCtx, g.targetType, at(s.span.start.offset)))
            }
        }
      }
      def replaced(e: SurfaceExpr): Option[Scope] = {
        // The earlier statements of a block bring names into scope. Its type is known even where a `val` has none.
        val (from, until) = e match {
          case SurfaceExpr.BlockExpr(statements, result, _) =>
            statements.map { case BlockStatement.LocalVal(_, _, _, s) => s; case BlockStatement.AssertStmt(_, _, s) => s; case BlockStatement.ExprStmt(e) => e.span }.find(contains).getOrElse(result.span).start.offset -> result.span.end.offset
          case _ => (e.span.start.offset, e.span.end.offset)
        }
        val head = receiver.fold("")(r => s"{ val $Receiver = ${source.slice(r.span.start.offset, r.span.end.offset)}\n")
        val text = source.take(from) + head + "?" + Marker + (if (receiver.isEmpty) "" else " }") + source.drop(until)
        val hole = from + head.length
        load(text).flatMap(l => path(l.decls, hole)).flatMap((_, d) => run(d, _ == hole))
      }
      val direct = if (receiver.isEmpty) run(target, _ == start) else None
      val local = direct.orElse(expressions.iterator.filter(e => receiver.forall(r => e.span.start.offset <= r.span.start.offset &&
        r.span.end.offset <= e.span.end.offset && (e ne r))).distinctBy(_.span).take(6).flatMap(replaced).nextOption())
      // In the statement of a property, a block cannot stand for a part of the type. The
      // parameters are in scope of the body too.
      def inBody: Option[Scope] = target match {
        case d: TopDecl.DefDecl if receiver.nonEmpty || d.isProperty =>
          val hole = SurfaceExpr.HoleExpr(Some(Marker), d.span)
          val body = receiver.fold(hole)(r => SurfaceExpr.BlockExpr(List(BlockStatement.LocalVal(Receiver, None, r, r.span)), hole, d.span))
          run(d.copy(body = body, returnType = None, requiresClauses = Nil, ensuresClauses = Nil, isProperty = false),
            _ == d.span.start.offset).map(_.copy(expected = None))
        case _ => None
      }
      val result = local.orElse(inBody)
      val inner = target match {
        case TopDecl.MutualTypes(ds, _) => ds.find(d => contains(d.span)).getOrElse(target)
        case TopDecl.MutualDecl(ds, _) => ds.find(d => contains(d.span)).getOrElse(target)
        case _ => target
      }
      val types = inner match {
        case d: TopDecl.DefDecl => d.typeParams.flatMap(_.typeAnnotation) ++ d.valueParams.flatMap(_.typeAnnotation) ++ d.returnType
        case d: TopDecl.EnumDecl => d.cases.flatMap(c => c.fields.flatMap(_.typeAnnotation) ++ c.resultType)
        case d: TopDecl.CaseClassDecl => d.fields.flatMap(_.typeAnnotation)
        case d: TopDecl.ValDecl => d.typeAnnotation.toList
        case _ => Nil
      }
      if (result.isEmpty && receiver.isEmpty && types.exists(t => contains(t.span))) {
        val params = inner match {
          case d: TopDecl.DefDecl => d.typeParams
          case d: TopDecl.EnumDecl => d.typeParams
          case d: TopDecl.CaseClassDecl => d.typeParams
          case _ => Nil
        }
        val ctx = params.foldLeft(LocalCtx.empty)((c, p) => c.push(p.name, Term.USort(Sort.Type(0))))
        Some(Position.Type(Scope(env, ctx, Some(Term.USort(Sort.Type(0))), None, false, loaded.definitions)))
      }
      else if (patterns.nonEmpty) result.map(Position.Case(_, covered, qualifier))
      else qualifier.map(q => Position.Member(result.getOrElse(Scope(env, LocalCtx.empty, None, None, false, loaded.definitions)), Some(q)))
        .orElse(result.map(s => if (receiver.nonEmpty) Position.Member(s, None) else Position.Expression(s)))
    }
  }

  /** Checks what precedes the declaration at the cursor. Proofs cannot matter there. */
  private def earlierEnv(source: String, loaded: Loaded, decls: List[TopDecl]): ElabEnv = {
    def check(env: ElabEnv, ds: List[TopDecl]): ElabEnv = ds.foldLeft(env) {
      case (e, TopDecl.ModuleDecl(n, inner, _)) => check(e.copy(loadedModules = e.loadedModules + n), inner)
      case (e, d) => Elaborator.elaborateDecls(e, List(unproved(d))).getOrElse(e)
    }
    before.collect { case (s, l, env) if s == source && (l.env.kernelEnv eq loaded.env.kernelEnv) => env }.getOrElse {
      val env = check(loaded.env.copy(proofTrace = None, onSource = None), decls)
      before = Some((source, loaded, env))
      env
    }.forFile(loaded.env)
  }

  private def unproved(d: TopDecl): TopDecl = d match {
    case p: TopDecl.DefDecl if p.isProperty => p.copy(body = SurfaceExpr.SorryExpr(p.body.span))
    case _ => d
  }

  /** A body that is only a hole needs a result type, whose value does not matter. */
  private def typed(d: TopDecl): TopDecl = d match {
    case f: TopDecl.DefDecl if f.returnType.isEmpty => f.copy(returnType = Some(SurfaceExpr.VarExpr("BigInt", f.span)))
    case _ => d
  }

  /** Expressions and patterns around the position, innermost first. */
  private def enclosing(root: Any, contains: Span => Boolean): List[Any] = {
    var found = List.empty[Any]
    def visit(node: Any): Unit = node match {
      case _: Span => ()
      case e: SurfaceExpr => if (contains(e.span)) { found ::= e; e.productIterator.foreach(visit) }
      case p: Pattern => if (contains(p.span)) { found ::= p; p.productIterator.foreach(visit) }
      case xs: Iterable[?] => xs.foreach(visit)
      case p: Product => p.productIterator.foreach(visit)
      case _ => ()
    }
    visit(root)
    found
  }

  /** Text that completes the constructs still open at the end of `tokens`. */
  private def closing(tokens: Vector[Token]): String = {
    import TokenKind.*
    final class Frame(val open: TokenKind, val before: Option[TokenKind], val opener: Option[TokenKind]) {
      var statement = Option.empty[TokenKind]
      var binds = false
      var pattern = false
      var unfinished = false
      var closed = Option.empty[Frame]
    }
    var stack = List(Frame(Eof, None, None))
    tokens.indices.foreach { i =>
      val top = stack.head
      val fresh = i > 0 && tokens(i).span.start.line > tokens(i - 1).span.end.line || i > 0 && Set[TokenKind](Semi, LBrace)(tokens(i - 1).kind)
      if (fresh) { top.statement = Some(tokens(i).kind); top.binds = false }
      tokens(i).kind match {
        case open @ (LParen | LBrace | LBracket) =>
          stack ::= Frame(open, tokens.lift(i - 1).map(_.kind), top.closed.filter(_ => i > 0 && tokens(i - 1).kind == RParen).flatMap(_.before))
        case RParen | RBrace | RBracket =>
          if (stack.tail.nonEmpty) { val f = stack.head; stack = stack.tail; stack.head.closed = Some(f) }
        // A `case` of an enum has no arrow.
        case KwCase => top.pattern = top.before.exists(k => k == KwMatch || k == RParen)
        case FatArrow => top.pattern = false
        case LeftArrow => top.binds = true
        case KwDef | KwProperty => top.unfinished = true
        case Eq => top.unfinished = false
        case _ => ()
      }
    }
    val text = new StringBuilder
    for (f <- stack) {
      if (f.pattern) text ++= " => ?rest"
      if (f.unfinished) text ++= " = ?rest"
      f.open match {
        case LParen => text ++= ")"; if (f.before.contains(KwIf)) text ++= " ?rest else ?rest"
        case LBracket => text ++= "]"
        case LBrace =>
          if (f.before.contains(Ident("do"))) text ++= "\nyield ?rest"
          else if (f.binds || f.statement.contains(KwVal)) text ++= "\n?rest"
          text ++= "\n}"
          if (f.opener.contains(KwIf)) text ++= " else { ?rest }"
        case _ => ()
      }
    }
    text.toString
  }
}

private[lsp] object Probe {
  val Marker = "tautic__cursor"
  private val Receiver = "tautic__receiver"

  enum Position {
    /** No name can be completed here. */
    case Nothing
    case Module
    case Imported(module: String)
    case Declaration
    case Member(scope: Scope, qualifier: Option[String])
    case Case(scope: Scope, covered: List[String], qualifier: Option[String])
    case Expression(scope: Scope)
    case Type(scope: Scope)
    case Unknown(qualifier: Option[String])
  }
}
