package tautic.lsp

import java.nio.file.{Files, Path}
import scala.collection.mutable
import scala.util.Try
import tautic.elab.{ElabEnv, MetaContext, Methods}
import tautic.kernel.*
import tautic.lsp.Probe.Position
import tautic.syntax.*
import tautic.tactic.{ProofGoal, ProofSearch}
import tautic.util.Json

/** Completion items for a [[Probe.Position]], best first. */
private[lsp] final class Completion(snippets: Boolean, modules: ModuleIndex) {
  import Completion.*

  /** `word` is the part of the name before the cursor. `call` says that arguments follow already. */
  def items(position: Position, text: String, word: String, call: Boolean, fallback: => List[Item]): List[Item] = position match {
    case Position.Nothing => Nil
    case Position.Module => modules.names.map(m => Item(m, Kind.Module))
    case Position.Imported(m) => Item("*", Kind.Keyword) ::
      modules.header(m).toList.flatMap(_.declarations).distinct.map(Item(_, Kind.Reference))
    case Position.Declaration => declarations
    case Position.Member(s, q) => members(s, q, call)
    case Position.Case(s, covered, q) => cases(s, covered, q)
    case Position.Expression(s) if s.tactic => tactics(s)
    case Position.Type(s) => expression(s, call = true) ++ imports(s.env, text, word)
    case Position.Expression(s) => expression(s, call) ++ imports(s.env, text, word) ++ fallback
    case Position.Unknown(q) => q.flatMap(modules.header).fold(fallback)(_.declarations.distinct.map(Item(_, Kind.Reference)))
  }

  /** What the documentation request looks up. */
  private def symbol(name: String) = if (LocalNames.isPackaged(name)) name else LocalNames.readable(name)

  private def function(name: String, params: List[String], call: Boolean): (String, Boolean) =
    if (!snippets || call || params.isEmpty) name -> false
    else params match {
      case List(p) if arrow.matches(p) => s"$name { $${1:x} => $$0 }" -> true
      case _ => s"$name($$1)$$0" -> true
    }

  private def detail(scope: Scope, name: String, ty: => Term): String =
    scope.definitions.signatureOf(name).map(_.spelling)
      .getOrElse(LocalNames.readable(name + ": " + Pretty.show(ty)))

  private final case class Fn(name: String, entry: DefEntry, implicits: Int, params: List[Binder], result: Term)
  private def functions(env: ElabEnv): Iterator[Fn] =
    env.declared.defs.valuesIterator.filterNot(d => d.name.startsWith("$") || d.name.endsWith("_wf")).map { d =>
      val n = env.implicitParamCounts.getOrElse(d.name, 0)
      val (binders, result) = pis(d.ty)
      Fn(d.name, d, n, binders.drop(n).filterNot(_.name == "$unit"), result)
    }
  private def explicit(scope: Scope, f: Fn): List[String] =
    scope.definitions.signatureOf(f.name).map(_.params).filter(_.size == f.params.size)
      .getOrElse(f.params.map(b => b.name + ": " + (if (b.ty.isInstanceOf[Term.Pi]) "_ => _" else "_")))
  private def kind(d: DefEntry) = if (d.isProperty) Kind.Property else Kind.Function

  // ---- After a dot ----

  private def members(scope: Scope, qualifier: Option[String], call: Boolean): List[Item] = {
    val env = scope.env
    val shadowed = qualifier.exists(q => scope.ctx.names.contains(q))
    val named = qualifier.filterNot(_ => shadowed).toList.flatMap { q =>
      val ctors = env.kernelEnv.inductives.get(q).toList.flatMap(i => i.constructors.map(c => constructor(i, c, c.name, call)))
      val packaged = env.names.members.get(q).orElse(env.names.members.values.find(_.key == q))
      val module = packaged.map(_.key).orElse(scope.definitions.alias(q)).getOrElse(q)
      val inside = if (!env.loadedModules(module)) Nil else modules.header(module).toList.flatMap(_.declarations)
        .orElseNil(scope.definitions.outline.filter(_.name == module).flatMap(_.children.map(_.name)))
      val names = packaged.fold(Map.empty[String, String])(_.names)
      ctors ++ inside.distinct.flatMap(n => global(scope, names.getOrElse(n, n), call))
    }
    if (named.nonEmpty) named.distinctBy(_.label) else scope.receiver.toList.flatMap(methods(scope, _, call))
  }

  private def global(scope: Scope, name: String, call: Boolean): Option[Item] = {
    val env = scope.env
    env.kernelEnv.defs.get(name).map { d =>
      val f = Fn(name, d, env.implicitParamCounts.getOrElse(name, 0), Nil, d.ty)
      val visible = LocalNames.readable(name)
      val params = scope.definitions.signatureOf(name).fold(List.empty[String])(_.params)
      val (insert, snippet) = function(visible, params, call || d.isProperty)
      Item(visible, kind(f.entry), detail(scope, name, d.ty), insert, snippet, symbol = Some(symbol(name)))
    }.orElse(env.kernelEnv.inductives.get(name).map(typeItem))
  }

  private def methods(scope: Scope, receiver: Term, call: Boolean): List[Item] = {
    val env = scope.env
    val ty = Try(NbE.normalize(env.kernelEnv, scope.ctx, receiver)).getOrElse(receiver)
    val (head, args) = Term.splitApps(ty)
    val names = scope.ctx.names
    def show(t: Term, extra: List[String] = Nil) = LocalNames.readable(Pretty.show(t, extra ++ names))
    val fields = head match {
      case Term.Ind(ind) if env.recordFields.contains(ind) =>
        val entry = env.kernelEnv.inductives(ind)
        val typed = entry.instantiateFields(entry.constructors.head, args.take(entry.numParams))
        val items = typed.zipWithIndex.map((b, i) => Item(b.name, Kind.Field,
          b.name + ": " + show(b.ty, typed.take(i).map(_.name).reverse)))
        val first = typed.headOption.fold("")(_.name)
        items :+ Item("copy", Kind.Method, s"copy($first = ...): ${LocalNames.readable(ind)}", if (snippets && !call) s"copy($${1:$first} = $$2)$$0" else "copy",
          snippets && !call, rank = 1)
      case _ => Nil
    }
    def builtin(name: String, params: List[String], result: String) = {
      val (insert, snippet) = function(name, params, call)
      Item(name, Kind.Method, name + (if (params.isEmpty) "" else params.mkString("(", ", ", ")")) + ": " + result, insert, snippet, rank = 1)
    }
    val special = head match {
      case Term.StrType => List(
        builtin("length", Nil, "BigInt"), builtin("trim", Nil, "String"),
        builtin("contains", List("part: String"), "Bool"), builtin("startsWith", List("prefix: String"), "Bool"),
        builtin("indexOf", List("part: String"), "BigInt"), builtin("slice", List("start: BigInt", "end: BigInt"), "String"),
        builtin("replace", List("from: String", "to: String"), "String"))
      case Term.ZType => List(builtin("toString", Nil, "String"))
      case Term.Ind("List") if env.loadedModules("List") =>
        val a = args.headOption.fold("A")(show(_))
        List(builtin("map", List(s"transform: $a => B"), "List[B]"), builtin("filter", List(s"keep: $a => Bool"), s"List[$a]"))
      case _ => Nil
    }
    val offered = (fields ++ special).map(_.label).toSet
    // `@method(sum) def listSum…` is `sum` after a dot.
    val annotated = Methods.typeName(env, new MetaContext(), scope.ctx, ty).toList.flatMap { owner =>
      val named = env.methods.collect { case ((`owner`, label), m) if label != "pure" && !offered(label) => m.function -> (label, m.receiver) }
      functions(env).filter(f => named.contains(f.name)).map { f =>
        val (label, place) = named(f.name)
        val (insert, snippet) = function(label, explicit(scope, f).patch(place, Nil, 1), call)
        Item(label, Kind.Method, detail(scope, f.name, f.entry.ty), insert, snippet, rank = 1, symbol = Some(symbol(f.name)))
      }
    }.sortBy(_.label)
    val taken = offered ++ annotated.map(_.label)
    val calls = functions(env).flatMap { f =>
      val visible = LocalNames.readable(f.name)
      f.params.headOption.filter(_ => !f.entry.isProperty && !taken(visible) && env.names.sees(f.name)).flatMap { first =>
        val generic = first.ty match { case Term.Var(i) => i < f.implicits; case _ => false }
        Option.when(matches(first.ty, ty, f.implicits)) {
          val rest = explicit(scope, f).drop(1)
          val (insert, snippet) = function(visible, rest, call)
          Item(visible, Kind.Method, detail(scope, f.name, f.entry.ty), insert, snippet, rank = if (generic) 3 else 2, symbol = Some(symbol(f.name)))
        }
      }
    }.toList
    fields ++ special ++ annotated ++ calls
  }

  // ---- Branches of a match ----

  private def cases(scope: Scope, covered: List[String], qualifier: Option[String]): List[Item] = {
    val head = scope.receiver.map(t => Term.splitApps(Try(NbE.normalize(scope.env.kernelEnv, scope.ctx, t)).getOrElse(t))._1)
    val ind = head.collect { case Term.Ind(n) => n }.orElse(qualifier).flatMap(scope.env.kernelEnv.inductives.get)
    ind.toList.flatMap { i =>
      val left = i.constructors.filterNot(c => covered.contains(c.name) || covered.contains(shortName(i, c.name)))
      def pattern(c: CtorEntry): String = {
        val name = if (qualifier.nonEmpty) shortName(i, c.name) else patternName(i, c, scope.env)
        name + (if (c.fields.isEmpty) "" else c.fields.zipWithIndex.map((f, n) => if (f.name.startsWith("_")) s"x$n" else f.name).mkString("(", ", ", ")"))
      }
      val each = left.map(c => Item(pattern(c), Kind.EnumMember, i.name, if (snippets) pattern(c) + " => $0" else pattern(c), snippets))
      val all = Option.when(snippets && qualifier.isEmpty && left.size > 1) {
        val body = left.zipWithIndex.map((c, n) => (if (n == 0) "" else "case ") + pattern(c) + s" => $${${n + 1}:?}").mkString("\n")
        Item("all remaining cases", Kind.Snippet, left.map(c => shortName(i, c.name)).mkString(", "), body, true, rank = 1)
      }
      each ++ all
    }
  }

  private def shortName(ind: IndEntry, ctor: String): String = (ind.name, ctor) match {
    case ("Or", "Inl") => "Left"
    case ("Or", "Inr") => "Right"
    case _ => ctor
  }
  private def patternName(ind: IndEntry, c: CtorEntry, env: ElabEnv): String =
    if (env.recordFields.contains(ind.name) || ind.name == "And") LocalNames.readable(ind.name) else LocalNames.readable(ind.name) + "." + shortName(ind, c.name)

  private def constructor(ind: IndEntry, c: CtorEntry, label: String, call: Boolean, rank: Int = 0): Item = {
    val names = ind.params.map(_.name)
    val fields = c.fields.zipWithIndex.map((f, i) =>
      f.name + ": " + LocalNames.readable(Pretty.show(f.ty, c.fields.take(i).map(_.name).reverse ++ names.reverse)))
    val (insert, snippet) = function(label, fields.map(_.takeWhile(_ != ':')), call)
    Item(label, Kind.EnumMember, c.name + (if (fields.isEmpty) "" else fields.mkString("(", ", ", ")")) + ": " + LocalNames.readable(ind.name), insert, snippet, rank)
  }

  private def typeItem(i: IndEntry): Item = {
    val name = LocalNames.readable(i.name)
    Item(name, Kind.Class, name + (if (i.params.isEmpty) "" else i.params.map(_.name).mkString("[", ", ", "]")) + ": " + i.sort, symbol = Some(i.name))
  }

  // ---- Expressions, types and proofs ----

  private def expression(scope: Scope, call: Boolean): List[Item] = {
    val env = scope.env
    val goal = scope.expected.map(t => Try(NbE.normalize(env.kernelEnv, scope.ctx, t)).getOrElse(t))
    val isType = goal.exists(_.isInstanceOf[Term.USort])
    val isProof = goal.exists(g => Try(TypeChecker.inferSort(env.kernelEnv, scope.ctx, g).contains(Sort.Prop)).getOrElse(false))
    val wanted = goal.map(g => Term.splitApps(g)._1)
    // The result of calling something of type `t` has the wanted type.
    def fits(t: Term): Boolean = wanted.exists { w =>
      (Term.splitApps(pis(t)._2)._1, w) match {
        case (Term.Var(_), _) | (_, Term.Var(_)) => false
        case (a, b) => Term.alphaEq(a, b)
      }
    }
    val names = scope.ctx.names
    val locals = scope.ctx.entries.zipWithIndex.collect {
      case (e, i) if !e.name.startsWith("_") && !e.name.startsWith("$") && !e.name.startsWith("tautic__") && names.indexOf(e.name) == i =>
        val ty = Try(NbE.normalize(env.kernelEnv, LocalCtx(scope.ctx.entries.drop(i + 1)), e.ty)).getOrElse(e.ty)
        val exact = goal.exists(g => Term.alphaEq(Term.shift(ty, i + 1), g))
        Item(e.name, Kind.Variable, e.name + ": " + LocalNames.readable(Pretty.show(e.ty, names.drop(i + 1))), rank = if (exact) 0 else 1)
    }
    val types = env.declared.inductives.valuesIterator.filter(i => env.names.sees(i.name)).map(i => typeItem(i).copy(rank = if (isType) 1 else 5)).toList ++
      List("BigInt", "String", "Type", "Prop").map(Item(_, Kind.Class, rank = if (isType) 1 else 5))
    val ctors = wanted.collect { case Term.Ind(n) => n }.flatMap(env.kernelEnv.inductives.get).toList.flatMap(i =>
      i.constructors.map(c => constructor(i, c, patternName(i, c, env), call, 2)))
    val defs = functions(env).filter(f => !f.entry.isProperty || isProof).filterNot(f =>
      !env.names.sees(f.name) || (LocalNames.isPrivate(f.name) && !scope.definitions.declares(LocalNames.readable(f.name)))).map { f =>
      val visible = LocalNames.readable(f.name)
      val (insert, snippet) = function(visible, if (goal.exists(_.isInstanceOf[Term.Pi])) Nil else explicit(scope, f), call)
      val near = if (scope.definitions.declares(visible)) 0 else 1
      Item(visible, kind(f.entry), detail(scope, f.name, f.entry.ty), insert, snippet, rank = (if (fits(f.entry.ty)) 2 else 4) + near, symbol = Some(symbol(f.name)))
    }.toList
    locals ++ ctors ++ defs ++ types
  }

  private def tactics(scope: Scope): List[Item] = {
    val suggested = scope.expected.toList.flatMap { t =>
      Try(ProofSearch.suggest(scope.env, ProofGoal(0, "", scope.ctx, t)).take(5)).getOrElse(Nil)
        .map(s => Item(s.tactic, Kind.Event, s.rationale))
    }
    suggested ++ tacticItems(1)
  }

  def tacticItems(rank: Int): List[Item] = Tactics.map { (name, args) =>
    val (insert, snippet) = if (args) function(name, List("_"), call = false) else name -> false
    Item(name, Kind.Event, "tactic", insert, snippet, rank)
  }

  private def declarations: List[Item] =
    List("def", "property", "enum", "case class", "object", "import", "val", "partial def", "private def", "mutual", "machine", "axiom", "trait", "given", "foreign")
      .map(Item(_, Kind.Keyword)) ++
      SyntaxGuide.templates.filter(t => DeclarationTemplates(t.label)).map(t => Item(t.label, Kind.Snippet, t.detail, t.text, rank = 1))

  // ---- Names from modules that are not imported yet ----

  private def imports(env: ElabEnv, text: String, word: String): List[Item] =
    if (word.isEmpty) Nil
    else {
      lazy val edit = importEdit(text)
      for {
        m <- modules.names if !env.loadedModules(m)
        h <- modules.header(m).toList
        n <- h.declarations.distinct if n.regionMatches(true, 0, word, 0, word.length) && !env.kernelEnv.contains(n)
        make <- edit
      } yield Item(n, Kind.Reference, s"import $m.*", rank = 6, importing = Some(make(m)), source = Some(m))
    }

  /** Adds an import below the others, or at the start of the object or file. */
  private def importEdit(text: String): Option[String => Json] = Lexer.tokenize("", text).toOption.orElse {
    // An unfinished document can still have complete lines at the start.
    val head = text.linesIterator.takeWhile(l => l.isBlank || l.trim.startsWith("import") || l.trim.startsWith("object") || l.trim.startsWith("//"))
    Lexer.tokenize("", head.mkString("\n")).toOption
  }.map { ts =>
    val last = ts.lastIndexWhere(_.kind == TokenKind.KwImport)
    def at(line: Int, col: Int, text: String) = Json.obj("range" -> Json.obj("start" -> pos(line, col), "end" -> pos(line, col)), "newText" -> Json.Str(text))
    def pos(line: Int, col: Int) = Json.obj("line" -> Json.Num(line), "character" -> Json.Num(col))
    if (last >= 0) {
      val start = ts(last).span.start
      m => at(start.line - 1, start.col - 1, s"import $m.*\n" + " " * (start.col - 1))
    } else ts.take(3).map(_.kind).toList match {
      case List(TokenKind.KwObject, _, TokenKind.LBrace) =>
        val end = ts(2).span.end
        m => at(end.line - 1, end.col - 1, s"\n  import $m.*")
      case _ => m => at(0, 0, s"import $m.*\n")
    }
  }
}

private[lsp] object Completion {
  /** The LSP numbers of the item kinds in use. */
  object Kind {
    val Method = 2; val Function = 3; val Field = 5; val Variable = 6; val Class = 7; val Module = 9; val Property = 10
    val Keyword = 14; val Snippet = 15; val Reference = 18; val EnumMember = 20; val Event = 23; val Operator = 24
  }

  final case class Item(label: String, kind: Int, detail: String = "", insert: String = "", snippet: Boolean = false,
                        rank: Int = 0, symbol: Option[String] = None, importing: Option[Json] = None, source: Option[String] = None) {
    def json(uri: String): Json = Json.Obj(List("label" -> Json.Str(label), "kind" -> Json.Num(kind),
      "sortText" -> Json.Str(s"$rank$label")) ++
      Option.when(detail.nonEmpty)("detail" -> Json.Str(detail)) ++
      Option.when(insert.nonEmpty && insert != label)("insertText" -> Json.Str(insert)) ++
      Option.when(snippet)("insertTextFormat" -> Json.Num(2)) ++
      source.map(m => "labelDetails" -> Json.obj("description" -> Json.Str(m))) ++
      importing.map(e => "additionalTextEdits" -> Json.arr(e)) ++
      symbol.orElse(source.map(_ => label)).map(s => "data" -> Json.Obj(List("uri" -> Json.Str(uri), "name" -> Json.Str(s)) ++
        source.map(m => "module" -> Json.Str(m)))))
  }

  /** Tactics in the preferred spelling, and whether they take arguments. */
  val Tactics: List[(String, Boolean)] =
    List("omega", "arith", "simp", "cc", "tauto", "decide", "refl", "auto", "trivial", "assumption", "split", "left", "right",
      "contradiction", "exfalso", "symmetry", "congr", "auto_cases", "auto_verify").map(_ -> false) ++
    List("intro", "intros", "exact", "apply", "refine", "rewrite", "rewriteRev", "induct", "induction", "cases", "by_cases", "obtain", "have",
      "exists", "discriminate", "injection", "revert", "subst", "specialize", "trans", "unfold", "rename").map(_ -> true)

  private val DeclarationTemplates = Set("def", "prefix", "infix", "alias", "object", "foreign")
  private val arrow = "[^:]*:.*=>.*".r

  extension [A](xs: List[A]) private def orElseNil(other: => List[A]): List[A] = if (xs.nonEmpty) xs else other

  def pis(t: Term): (List[Binder], Term) = t match {
    case Term.Pi(n, a, b) => val (bs, r) = pis(b); (Binder(n, a) :: bs, r)
    case _ => (Nil, t)
  }

  /** Whether `actual` is an instance of `pattern`, whose first `implicits` variables stand for any type. */
  def matches(pattern: Term, actual: Term, implicits: Int): Boolean = pattern match {
    case Term.Var(i) => i < implicits
    case Term.App(f, a) => actual match {
      case Term.App(g, b) => matches(f, g, implicits) && matches(a, b, implicits)
      case _ => false
    }
    case _: Term.Pi | _: Term.Lam => actual.getClass == pattern.getClass
    case _ => Term.alphaEq(pattern, actual)
  }
}

/** The names that each reachable module declares. */
private[lsp] final class ModuleIndex(paths: List[Path], overrides: Map[Path, String], packages: Packages = Packages.none) {
  private lazy val files: Map[String, Path] = paths.flatMap(p => List(p, p.resolve("stdlib"))).distinct.reverseIterator
    .filter(Files.isDirectory(_)).flatMap { dir =>
      Try(scala.util.Using.resource(Files.list(dir))(_.toArray.toList.map(_.asInstanceOf[Path]))).getOrElse(Nil)
        .filter(p => p.getFileName.toString.endsWith(".taut"))
        .map(p => p.getFileName.toString.stripSuffix(".taut") -> p.toAbsolutePath.normalize())
    }.toMap ++ packages.uses.getOrElse("", Set.empty).flatMap { name =>
      new ModuleIndex(packages.sources.get(name).toList, overrides).files.map((m, p) => Packages.key(name, m) -> p)
    }

  def names: List[String] = files.keys.toList.sorted
  def file(module: String): Option[Path] = files.get(module)
  def text(module: String): Option[String] = file(module).flatMap(p => overrides.get(p).orElse(Try(Files.readString(p)).toOption))
  def header(module: String): Option[ModuleHeader] = file(module).flatMap(p => ModuleIndex.header(p, overrides.get(p)))
}

private object ModuleIndex {
  private val cache = mutable.Map.empty[Path, (Long, Long, Option[ModuleHeader])]

  def header(path: Path, open: Option[String]): Option[ModuleHeader] = open match {
    case Some(text) => SurfaceHeader.extract(path.toString, text).toOption
    case None => Try {
      val (time, size) = (Files.getLastModifiedTime(path).toMillis, Files.size(path))
      cache.get(path).collect { case (`time`, `size`, h) => h }.getOrElse {
        val h = SurfaceHeader.extract(path.toString, Files.readString(path)).toOption
        cache(path) = (time, size, h)
        h
      }
    }.toOption.flatten
  }
}
