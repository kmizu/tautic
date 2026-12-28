package tautic.syntax

import tautic.util.{Diagnostic, Pos, Span}

/**
 * Recursive-descent + precedence-climbing parser for Tautic.
 *
 * Strictly Scala 3 brace-delimited syntax (no indentation-sensitive rules).
 * A file formatted across multiple lines or minified onto a single line parses identically.
 */
object Parser {

  private[tautic] final case class Binding(name: String, power: Int, assoc: String = "left", named: Boolean = false)
  private[tautic] val builtins: Map[TokenKind, Binding] = {
    import TokenKind.*
    Map(
      FatArrow -> Binding("=>", 10, "right"), ThinArrow -> Binding("->", 10, "right"),
      LogicOr -> Binding("\\/", 20), LogicAnd -> Binding("/\\", 30),
      PipePipe -> Binding("||", 45), AmpAmp -> Binding("&&", 46),
      EqEqEq -> Binding("===", 50, "none"), BangEqEq -> Binding("!==", 50, "none"),
      PipeGt -> Binding("|>", 55), EqEq -> Binding("==", 60, "none"), BangEq -> Binding("!=", 60, "none"),
      Lt -> Binding("<", 60, "none"), LtEq -> Binding("<=", 60, "none"),
      Gt -> Binding(">", 60, "none"), GtEq -> Binding(">=", 60, "none"),
      ColonColon -> Binding("::", 65, "right"), PlusPlus -> Binding("++", 65, "right"),
      Plus -> Binding("+", 70), Minus -> Binding("-", 70), Star -> Binding("*", 80),
      Slash -> Binding("/", 80), Percent -> Binding("%", 80)
    )
  }

  // Only untyped trees. Dependency offsets and bodies do not affect parsing.
  private case class ParseKey(file: String, source: String, names: LocalNames, operators: Map[String, (String, Int, String, String, Option[String])])
  private val trees = scala.collection.mutable.LinkedHashMap.empty[ParseKey, List[TopDecl]]

  def parseFile(file: String, source: String): Either[Diagnostic, List[TopDecl]] =
    parseFile(file, source, List(tautic.platform.Path.of(".")))

  def parseFile(file: String, source: String, paths: List[tautic.platform.Path]): Either[Diagnostic, List[TopDecl]] =
    SurfaceModules.resolve(file, source, paths).flatMap(_.parse())

  private[syntax] def parseResolved(file: String, source: String, tokens: => Either[Diagnostic, Vector[Token]],
                                    operators: Map[String, Operator],
                                    names: LocalNames): Either[List[Diagnostic], List[TopDecl]] = {
    val key = ParseKey(file, source, names, operators.map { case (name, op) =>
      name -> ((op.fixity, op.precedence, op.associativity, op.origin, op.symbol))
    })
    trees.synchronized(trees.get(key)) match {
      case Some(ds) => Right(ds)
      case None =>
        tokens.left.map(List(_)).flatMap(ts => new ParserState(names.resolve(ts), operators, names).parseTopDecls()).map { ds =>
          trees.synchronized {
            if (trees.size >= 128) trees.remove(trees.head._1)
            trees(key) = ds
          }
          ds
        }
    }
  }

  /** The declarations that parse on their own, for editor features in unfinished documents. */
  private[syntax] def parseKnown(tokens: Vector[Token], operators: Map[String, Operator], names: LocalNames): List[TopDecl] =
    new ParserState(names.resolve(tokens), operators, names).parseKnown()

  def parseExprString(file: String, source: String): Either[Diagnostic, SurfaceExpr] =
    parseExprString(file, source, Map.empty)

  def parseExprString(file: String, source: String, operators: Map[String, Operator]): Either[Diagnostic, SurfaceExpr] =
    parseExprString(file, source, operators, LocalNames.none)

  private[tautic] def parseExprString(file: String, source: String, operators: Map[String, Operator],
                              names: LocalNames, place: Pos => Pos = identity): Either[Diagnostic, SurfaceExpr] =
    Lexer.tokenize(file, source).flatMap(SymbolOperators.resolve(_, operators)).flatMap { tokens =>
      val placed = tokens.map(t => t.copy(span = t.span.copy(start = place(t.span.start), end = place(t.span.end))))
      val state = new ParserState(names.resolve(placed), operators, names)
      for {
        expr <- state.parseExpr()
        _    <- state.expectEof()
      } yield expr
    }

  def parseTacticString(file: String, source: String): Either[Diagnostic, List[TacticStmt]] =
    parseTacticString(file, source, Map.empty)

  def parseTacticString(file: String, source: String, operators: Map[String, Operator],
                        names: LocalNames = LocalNames.none): Either[Diagnostic, List[TacticStmt]] =
    Lexer.tokenize(file, source).flatMap(SymbolOperators.resolve(_, operators)).flatMap { tokens =>
      val state = new ParserState(names.resolve(tokens), operators, names)
      state.parseTacticListUntil(TokenKind.Eof)
    }

  /** The annotations that source text can use. */
  private[tautic] val annotationNames: Set[String] =
    Set("simp", "hint", "wf", "opaque", "ground", "noextract", "decreasing", "owned", "borrowed", "takes", "observes", "method")

  /** Stands for the record in the body of a `given` that lists its members. */
  private[tautic] val givenMembers = "$given"

  private final class LostSync extends RuntimeException
  private final class ParseAbort(val diagnostic: Diagnostic) extends RuntimeException(diagnostic.message)

  private final class ParserState(tokens: Vector[Token], operators: Map[String, Operator],
                                  names: LocalNames = LocalNames.none) {
    private var position: Int = 0

    private def current: Token =
      if (position < tokens.length) tokens(position) else tokens.last

    private def peek(offset: Int): Token =
      if (position + offset < tokens.length) tokens(position + offset) else tokens.last

    private def advance(): Token = {
      val tok = current
      if (position < tokens.length - 1) position += 1
      tok
    }

    private def fail(code: String, message: String, span: Span = current.span): Nothing =
      throw new ParseAbort(Diagnostic(Diagnostic.Severity.Error, code, message, span))

    private def expect(kind: TokenKind, label: String): Token = {
      if (current.kind == kind) advance()
      else fail("P001", s"Expected $label, found ${current.kind}")
    }

    /** Positions in the file for an expression at `from` in an interpolated string. Escapes before it shift the column. */
    private def inside(literal: Span, raw: String, from: Int): Pos => Pos = {
      val quotes = literal.end.offset - literal.start.offset - raw.length
      val opening = if (quotes == 2 || quotes == 3 || quotes == 7) quotes - quotes / 2 else 2
      val before = raw.take(from)
      val lines = before.count(_ == '\n')
      val base = literal.start
      val col = if (lines == 0) base.col + opening + from else from - before.lastIndexOf('\n')
      pos => Pos(base.line + lines + pos.line - 1, if (pos.line == 1) col + pos.col - 1 else pos.col, base.offset + opening + from + pos.offset)
    }

    private def expectIdent(context: String): (String, Span) = current.kind match {
      case TokenKind.Ident(name) =>
        val tok = advance()
        (tok.global.getOrElse(name), tok.span)
      case TokenKind.Underscore =>
        val tok = advance()
        ("_", tok.span)
      case other =>
        fail("P002", s"Expected identifier for $context, found $other")
    }

    /** An identifier that belongs to a type, such as a constructor. No declaration of the file renames it. */
    private def expectMember(context: String): (String, Span) = {
      val written = current.kind
      val (name, span) = expectIdent(context)
      (written match { case TokenKind.Ident(n) => n; case _ => name }, span)
    }

    private def skipSemis(): Unit = {
      while (current.kind == TokenKind.Semi) advance()
    }

    def expectEof(): Either[Diagnostic, Unit] =
      if (current.kind == TokenKind.Eof) Right(())
      else Left(Diagnostic(Diagnostic.Severity.Error, "P003", s"Unexpected trailing token ${current.kind}", current.span))

    private val syntaxErrors = scala.collection.mutable.ListBuffer.empty[Diagnostic]

    /** Parse the whole file. A syntax error skips to the next declaration, so
     *  the list on the left holds the first error of each broken declaration. */
    def parseTopDecls(): Either[List[Diagnostic], List[TopDecl]] = {
      val decls = parseKnown()
      if (syntaxErrors.isEmpty) Right(decls) else Left(syntaxErrors.toList)
    }

    def parseKnown(): List[TopDecl] = {
      val decls = List.newBuilder[TopDecl]
      try {
        skipSemis()
        while (current.kind != TokenKind.Eof) {
          decls ++= declOrSkip()
          skipSemis()
        }
      } catch {
        case _: LostSync => ()
      }
      decls.result()
    }

    private def declOrSkip(): Option[TopDecl] = {
      val start = position
      try Some(parseTopDecl())
      catch {
        case abort: ParseAbort =>
          syntaxErrors += abort.diagnostic
          position = nextDeclaration(start, position).getOrElse(throw new LostSync)
          None
      }
    }

    /** The declaration after a broken one, or the brace closing its object.
     *  Nothing after an unbalanced declaration can be trusted. */
    private def nextDeclaration(start: Int, failedAt: Int): Option[Int] = {
      var depth = 0
      var i = start
      while (tokens(i).kind != TokenKind.Eof) {
        val beyond = i > start && i >= failedAt
        if (beyond && depth == 0 && (tokens(i).kind == TokenKind.RBrace || startsDeclaration(i))) return Some(i)
        tokens(i).kind match {
          case TokenKind.LBrace | TokenKind.LParen | TokenKind.LBracket => depth += 1
          case TokenKind.RBrace | TokenKind.RParen | TokenKind.RBracket => depth -= 1
          case _ => ()
        }
        i += 1
      }
      Option.when(depth == 0)(i)
    }

    private def startsDeclaration(i: Int): Boolean =
      tokens(i - 1).span.end.line < tokens(i).span.start.line && (tokens(i).kind match {
        case TokenKind.KwObject | TokenKind.KwImport | TokenKind.KwEnum | TokenKind.KwDef | TokenKind.KwPartial |
             TokenKind.KwMutual | TokenKind.KwProperty | TokenKind.KwSpec | TokenKind.KwVal | TokenKind.KwAxiom |
             TokenKind.Annotation(_) | TokenKind.Directive(_) |
             TokenKind.Ident("prefix" | "infix" | "machine" | "private" | "trait" | "given" | "foreign") => true
        case TokenKind.KwCase => tokens(math.min(i + 1, tokens.length - 1)).kind == TokenKind.KwClass
        case _ => false
      })

    def parseExpr(): Either[Diagnostic, SurfaceExpr] = {
      try {
        Right(expr())
      } catch {
        case abort: ParseAbort => Left(abort.diagnostic)
      }
    }

    def parseTacticListUntil(endToken: TokenKind): Either[Diagnostic, List[TacticStmt]] = {
      try {
        val stmts = parseTacticsUntil(endToken)
        Right(stmts)
      } catch {
        case abort: ParseAbort => Left(abort.diagnostic)
      }
    }

    private def parseAnnotations(): List[SurfaceAnnotation] = {
      val anns = List.newBuilder[SurfaceAnnotation]
      while (current.kind.isInstanceOf[TokenKind.Annotation]) {
        val tok = advance()
        val annName = tok.kind.asInstanceOf[TokenKind.Annotation].name
        val args =
          if (current.kind == TokenKind.LParen) parseParenExprList()
          else Nil
        anns += SurfaceAnnotation(annName, args, tok.span)
      }
      anns.result()
    }

    /** An annotation without an effect is an error, so that a misspelled one does not go unnoticed. */
    private def checkAnnotations(annotations: List[SurfaceAnnotation]): Unit = {
      val allowed = current.kind match {
        case TokenKind.KwEnum | TokenKind.KwCase => Set("noextract")
        case TokenKind.KwAxiom | TokenKind.Directive(_) | TokenKind.Ident("trait" | "foreign" | "machine") => Set.empty[String]
        case _ => Parser.annotationNames
      }
      annotations.find(a => !allowed(a.name)).foreach { a =>
        fail("P095",
          if (Parser.annotationNames(a.name)) s"'@${a.name}' has no effect on this declaration"
          else s"Unknown annotation '@${a.name}'. Use one of ${Parser.annotationNames.toList.sorted.map("@" + _).mkString(", ")}", a.span)
      }
    }

    /** One list of parameters or one pattern gives each name only once. */
    private def rejectRepeated(names: List[(String, Span)]): Unit = {
      val seen = scala.collection.mutable.Set.empty[String]
      names.find((name, _) => name != "_" && !seen.add(name)).foreach { (name, at) =>
        fail("P096", s"'${LocalNames.readable(name)}' is already the name of another part. Choose a different name", at)
      }
    }

    private def variables(pattern: Pattern): List[(String, Span)] = pattern match {
      case Pattern.Var(name, at) => List(name -> at)
      case Pattern.Ctor(_, _, args, _) => args.flatMap(variables)
      case Pattern.Cons(head, tail, _) => variables(head) ++ variables(tail)
      case Pattern.ListLit(elements, _) => elements.flatMap(variables)
      case _ => Nil
    }

    private def parseOperator(annotations: List[SurfaceAnnotation]): TopDecl.DefDecl = {
      val start = advance()
      expect(TokenKind.LParen, "'(' after operator fixity")
      val prec = advance()
      if (start.kind == TokenKind.Ident("infix")) {
        expect(TokenKind.Comma, "',' before associativity")
        expectIdent("associativity")
      }
      expect(TokenKind.RParen, "')' after operator attributes")
      if (current.kind != TokenKind.KwDef) fail("P083", "Expected def after operator attributes")
      val decl = parseDefDecl(annotations, false, false, Some(start.span))
      val op = operators.getOrElse(decl.name, fail("P083", "Missing operator header", prec.span))
      if (decl.valueParams.size != op.arity) fail("P084", "Wrong operator arity", start.span)
      decl
    }

    private def parseTopDecl(): TopDecl = {
      val annotations = parseAnnotations()
      checkAnnotations(annotations)
      current.kind match {
        case TokenKind.KwObject =>
          if (annotations.nonEmpty) fail("P004", "Annotations are not supported on object declarations")
          parseObjectDecl()
        case TokenKind.KwImport =>
          if (annotations.nonEmpty) fail("P004", "Annotations are not supported on import declarations")
          parseImportDecl()
        case TokenKind.KwEnum =>
          parseEnumDecl(annotations)
        case TokenKind.KwCase =>
          parseCaseClassDecl(annotations)
        case TokenKind.Ident("prefix" | "infix") => parseOperator(annotations)
        case TokenKind.Ident("trait") => parseTrait(annotations)
        case TokenKind.Ident("given") => parseGiven(annotations)
        case TokenKind.Ident("foreign") => parseForeign(annotations)
        case TokenKind.Ident("private") =>
          val at = advance()
          current.kind match {
            case TokenKind.KwDef | TokenKind.KwPartial | TokenKind.KwProperty | TokenKind.KwSpec | TokenKind.KwVal =>
              parseDeclaration(annotations)
            case _ => fail("P091", "Only 'def', 'partial def', 'property' and 'val' declarations can be private", at.span)
          }
        case _ => parseDeclaration(annotations)
      }
    }

    private def parseDeclaration(annotations: List[SurfaceAnnotation]): TopDecl = {
      current.kind match {
        case TokenKind.KwDef =>
          parseDefDecl(annotations, isProperty = false, isPartial = false)
        case TokenKind.KwPartial =>
          val partialTok = advance()
          current.kind match {
            case TokenKind.KwDef =>
              parseDefDecl(annotations, isProperty = false, isPartial = true, startOverride = Some(partialTok.span))
            case _ =>
              fail("P007", "Only 'def' declarations can be marked 'partial' (properties and rules must be total)", partialTok.span)
          }
        case TokenKind.KwMutual =>
          if (annotations.nonEmpty) fail("P004", "Annotations are not supported directly on 'mutual' blocks; place them on individual 'def's")
          parseMutualDecl()
        case TokenKind.KwProperty | TokenKind.KwSpec =>
          parseDefDecl(annotations, isProperty = true, isPartial = false)
        case TokenKind.KwVal =>
          parseValDecl(annotations)
        case TokenKind.KwAxiom =>
          parseAxiomDecl(annotations)
        case TokenKind.Ident("machine") if peek(1).kind.isInstanceOf[TokenKind.Ident] && peek(2).kind == TokenKind.LBrace =>
          parseMachineDecl(annotations)
        case TokenKind.Directive(dirName) =>
          val startTok = advance()
          val target = expr()
          TopDecl.DirectiveDecl(dirName, target, startTok.span.merge(target.span))
        case other =>
          fail("P005", s"Expected top-level declaration, found $other")
      }
    }

    private def parseObjectDecl(): TopDecl.ModuleDecl = {
      val start = advance()
      val (moduleName, _) = expectIdent("object name")
      expect(TokenKind.LBrace, "'{' to open object body")
      val decls = List.newBuilder[TopDecl]
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        decls ++= declOrSkip()
        skipSemis()
      }
      val end = expect(TokenKind.RBrace, "'}' to close object body")
      TopDecl.ModuleDecl(moduleName, decls.result(), start.span.merge(end.span))
    }

    private def parseImportDecl(): TopDecl.ImportDecl = {
      val start = expect(TokenKind.KwImport, "'import'")
      val (first, firstSpan) = expectIdent("module name")
      // `csvkit.Table` names a module of a package.
      val (moduleName, modSpan) = (peek(0).kind, peek(1).kind) match {
        case (TokenKind.Dot, TokenKind.Ident(m)) if SurfaceHeader.packaged(first, m) =>
          advance()
          (s"$first.$m", firstSpan.merge(advance().span))
        case _ => (first, firstSpan)
      }
      if (current.kind == TokenKind.Ident("as")) {
        advance()
        val (alias, end) = expectMember("import alias")
        TopDecl.ImportDecl(moduleName, ImportSelector.Wildcard, start.span.merge(end), Some(alias))
      } else if (current.kind == TokenKind.Dot) {
        advance()
        current.kind match {
          case TokenKind.Star =>
            val end = advance()
            TopDecl.ImportDecl(moduleName, ImportSelector.Wildcard, start.span.merge(end.span))
          case TokenKind.LBrace =>
            advance()
            val names = List.newBuilder[String]
            while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
              current.kind match {
                case TokenKind.Ident(n) => names += n; advance()
                case TokenKind.SymbolRef(n) => names += LocalNames.readable(n); advance()
                case _ => fail("P006", "Expected an imported name or symbol")
              }
              if (current.kind == TokenKind.Comma) advance()
            }
            val end = expect(TokenKind.RBrace, "'}' in import selector")
            TopDecl.ImportDecl(moduleName, ImportSelector.Multiple(names.result()), start.span.merge(end.span))
          case TokenKind.Ident(_) | TokenKind.SymbolRef(_) =>
            val sym = LocalNames.readable(current.name.get)
            val end = advance()
            TopDecl.ImportDecl(moduleName, ImportSelector.Single(sym), start.span.merge(end.span))
          case other =>
            fail("P006", s"Expected '*', identifier, or '{...}' after 'import $moduleName.', found $other")
        }
      } else {
        TopDecl.ImportDecl(moduleName, ImportSelector.Wildcard, start.span.merge(modSpan))
      }
    }

    private def parseEnumDecl(annotations: List[SurfaceAnnotation]): TopDecl.EnumDecl = {
      val start = expect(TokenKind.KwEnum, "'enum'")
      val (enumName, _) = expectIdent("enum name")
      val typeParams = if (current.kind == TokenKind.LBracket) parseBracketBinders() else Nil
      val indexParams = if (current.kind == TokenKind.LParen) parseParenBinders() else Nil
      val sortAnn =
        if (current.kind == TokenKind.Colon) {
          advance()
          Some(expr())
        } else None

      expect(TokenKind.LBrace, "'{' to open enum body")
      val cases = List.newBuilder[EnumCaseDecl]
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        val first = parseEnumCase()
        cases += first
        if (first.fields.isEmpty && first.resultType.isEmpty) {
          while (current.kind == TokenKind.Comma) {
            advance()
            val (name, at) = expectMember("enum case")
            cases += EnumCaseDecl(name, Nil, None, at)
          }
        }
        skipSemis()
      }
      val end = expect(TokenKind.RBrace, "'}' to close enum body")
      TopDecl.EnumDecl(annotations, enumName, typeParams, indexParams, sortAnn, cases.result(), start.span.merge(end.span))
    }

    private def parseEnumCase(): EnumCaseDecl = {
      val start = expect(TokenKind.KwCase, "'case'")
      val (ctorName, nameSpan) = expectMember("constructor name")
      val fields = if (current.kind == TokenKind.LParen) parseParenBinders() else Nil
      val (resultType, endSpan) =
        if (current.kind == TokenKind.Colon) {
          advance()
          val ret = expr()
          (Some(ret), ret.span)
        } else {
          (None, fields.lastOption.map(_.span).getOrElse(nameSpan))
        }
      EnumCaseDecl(ctorName, fields, resultType, start.span.merge(endSpan))
    }

    private def parseCaseClassDecl(annotations: List[SurfaceAnnotation]): TopDecl.CaseClassDecl = {
      val start = expect(TokenKind.KwCase, "'case'")
      expect(TokenKind.KwClass, "'class'")
      val (className, nameSpan) = expectIdent("case class name")
      val typeParams = if (current.kind == TokenKind.LBracket) parseBracketBinders() else Nil
      val fields = if (current.kind == TokenKind.LParen) parseParenBinders() else Nil
      val (sortAnn, endSpan) =
        if (current.kind == TokenKind.Colon) {
          advance()
          val s = expr()
          (Some(s), s.span)
        } else {
          (None, fields.lastOption.map(_.span).getOrElse(nameSpan))
        }
      rejectPrivateFields(fields.map(f => f.name -> f.span))
      TopDecl.CaseClassDecl(annotations, className, typeParams, fields, sortAnn, start.span.merge(endSpan))
    }

    // Other files select fields by name, so a field cannot share a private name.
    private def rejectPrivateFields(fields: List[(String, Span)]): Unit =
      fields.find(f => LocalNames.isPrivate(f._1)).foreach { (name, at) =>
        fail("P097", s"Rename the field '${LocalNames.readable(name)}'. This file has a private declaration with the same name", at)
      }

    /** A trait is a case class whose values can be left out where a parameter says `using`. */
    private def parseTrait(annotations: List[SurfaceAnnotation]): TopDecl.CaseClassDecl = {
      val start = advance()
      val (name, _) = expectIdent("trait name")
      val typeParams = if (current.kind == TokenKind.LBracket) parseBracketBinders() else Nil
      val sort = if (current.kind == TokenKind.Colon) { advance(); Some(expr()) } else None
      val (members, end) = parseMembers { at =>
        val (member, params, _) = memberHead(at)
        expect(TokenKind.Colon, "':' and the type of the member")
        val ty = expr()
        val span = at.span.merge(ty.span)
        ParamBinder(member, Some(if (params.isEmpty) ty else SurfaceExpr.ArrowExpr(params, ty, alwaysPi = true, span)), span)
      }
      rejectPrivateFields(members.map(m => m.name -> m.span))
      TopDecl.CaseClassDecl(SurfaceAnnotation("trait", Nil, start.span) :: annotations, name, typeParams, members, sort, start.span.merge(end))
    }

    /** `foreign "lib" type T closed by f` or `foreign "lib" def f(...): T`. Foreign.scala gives them their meaning. */
    private def parseForeign(annotations: List[SurfaceAnnotation]): TopDecl = {
      val start = advance()
      def word(w: String): Boolean = current.kind == TokenKind.Ident(w)
      def clause(w: String): Option[SurfaceExpr] = Option.when(word(w)) {
        advance()
        expect(TokenKind.KwBy, s"'by' after '$w'")
        val (name, at) = expectIdent("name of a C function")
        SurfaceExpr.StrLitExpr(LocalNames.readable(name), at)
      }
      val library = current.kind match {
        case TokenKind.StrLit(name) => SurfaceExpr.StrLitExpr(name, advance().span)
        case _ => fail("P094", "Expected the name of a C library in quotes, such as foreign \"sqlite3\"")
      }
      if (word("type")) {
        advance()
        val (name, nameSpan) = expectIdent("type name")
        val closer = clause("closed")
        val span = start.span.merge(closer.fold(nameSpan)(_.span))
        val number = ParamBinder("handle", Some(SurfaceExpr.VarExpr("BigInt", nameSpan)), nameSpan)
        TopDecl.CaseClassDecl(SurfaceAnnotation("foreign", library :: closer.toList, span) :: annotations, name, Nil, List(number), None, span)
      } else {
        expect(TokenKind.KwDef, "'def' or 'type' after the library")
        val (name, nameSpan) = expectIdent("function name")
        val (params, roles) = parseForeignParams().unzip
        expect(TokenKind.Colon, "':' and the type of the result")
        val result = expr()
        val sized = clause("sized")
        // The name in C, where the function has another one here.
        val symbol = if (current.kind != TokenKind.Eq) SurfaceExpr.StrLitExpr(LocalNames.readable(name), nameSpan) else {
          advance()
          current.kind match {
            case TokenKind.StrLit(s) => SurfaceExpr.StrLitExpr(s, advance().span)
            case _ => fail("P094", "Expected the name of the C function in quotes")
          }
        }
        val span = start.span.merge(sized.fold(result.span)(_.span)).merge(symbol.span)
        val size = sized.getOrElse(SurfaceExpr.StrLitExpr("", span))
        new TopDecl.DefDecl(SurfaceAnnotation("foreign", library :: size :: roles, span) :: annotations, name, Nil, params, Some(result),
          symbol, isProperty = false, span = span)
      }
    }

    /** The parameters of a C function and the role of each: `in`, `out` or a constant. */
    private def parseForeignParams(): List[(ParamBinder, SurfaceExpr)] = {
      expect(TokenKind.LParen, "'('")
      val params = List.newBuilder[(ParamBinder, SurfaceExpr)]
      var more = current.kind != TokenKind.RParen
      while (more) {
        val at = current.span
        val mode = current.kind match {
          case TokenKind.Ident(m @ ("out" | "own" | "borrow")) if peek(1).kind.isInstanceOf[TokenKind.Ident] => advance(); Some(m)
          case _ => None
        }
        val (name, _) = expectIdent("parameter name")
        expect(TokenKind.Colon, "':' and the type of the parameter")
        val ty = expr()
        val role =
          if (current.kind == TokenKind.Eq) {
            if (mode.nonEmpty) fail("P094", "A parameter with a constant has no 'own', 'borrow' or 'out'")
            advance()
            expr()
          } else SurfaceExpr.VarExpr(if (mode.contains("out")) "out" else "in", at)
        params += ParamBinder(name, Some(ty), at.merge(ty.span), passing = mode.filter(_ != "out")) -> role
        more = current.kind == TokenKind.Comma
        if (more) { advance(); more = current.kind != TokenKind.RParen }
      }
      expect(TokenKind.RParen, "')'")
      params.result()
    }

    private def parseGiven(annotations: List[SurfaceAnnotation]): TopDecl.DefDecl = {
      val start = advance()
      val (name, _) = expectIdent("name of the given value")
      val typeParams = (if (current.kind == TokenKind.LBracket) parseBracketBinders() else Nil) ++ parseUsing()
      expect(TokenKind.Colon, "':' and the type of the given value")
      val ty = expr()
      val body = if (current.kind == TokenKind.Eq) {
        advance()
        if (current.kind != TokenKind.LBrace) fail("P082", s"Expected '{' after '=' in given $name")
        parseBlockContents(advance())
      } else {
        val open = current.span
        val (members, end) = parseMembers { at =>
          val (member, params, property) = memberHead(at)
          val result = if (current.kind == TokenKind.Colon) { advance(); Some(expr()) } else None
          expect(TokenKind.Eq, "'='")
          val value = if (property || current.kind != TokenKind.LBrace) expr() else parseBlockContents(advance())
          val typed = result.fold(value)(SurfaceExpr.AscribeExpr(value, _, value.span))
          member -> (if (params.isEmpty) typed else SurfaceExpr.ArrowExpr(params, typed, alwaysPi = false, at.span.merge(value.span)))
        }
        SurfaceExpr.RecordCopyExpr(SurfaceExpr.VarExpr(givenMembers, open), members, open.merge(end))
      }
      new TopDecl.DefDecl(SurfaceAnnotation("given", Nil, start.span) :: annotations, name, typeParams, Nil, Some(ty), body,
        isProperty = false, span = start.span.merge(tokens(position - 1).span))
    }

    private def parseMembers[A](member: Token => A): (List[A], Span) = {
      expect(TokenKind.LBrace, "'{'")
      val all = List.newBuilder[A]
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        current.kind match {
          case TokenKind.KwDef | TokenKind.KwProperty | TokenKind.KwSpec => all += member(advance())
          case other => fail("P005", s"Expected 'def' or 'property', found $other")
        }
        skipSemis()
      }
      (all.result(), expect(TokenKind.RBrace, "'}'").span)
    }

    private def memberHead(at: Token): (String, List[ParamBinder], Boolean) =
      (expectMember("member name")._1, parseRepeatedParenBinders(), at.kind != TokenKind.KwDef)

    /** `(using m: Monoid[A])` or `(using Monoid[A])`. The parameters join the ones in brackets. */
    private def parseUsing(): List[ParamBinder] = {
      val all = List.newBuilder[ParamBinder]
      while (current.kind == TokenKind.LParen && peek(1).kind == TokenKind.Ident("using") && peek(2).kind != TokenKind.Colon) {
        advance()
        advance()
        var more = true
        while (more) {
          val at = current.span
          val named = current.kind.isInstanceOf[TokenKind.Ident] && peek(1).kind == TokenKind.Colon
          val name = if (named) { val n = expectIdent("parameter name")._1; advance(); n } else s"_using_${at.start.offset}"
          val ty = expr()
          all += ParamBinder(name, Some(ty), at.merge(ty.span))
          if (current.kind == TokenKind.Comma) advance() else more = false
        }
        expect(TokenKind.RParen, "')'")
      }
      all.result()
    }

    private def parseMutualDecl(): TopDecl = {
      val start = expect(TokenKind.KwMutual, "'mutual'")
      expect(TokenKind.LBrace, "'{' to open mutual block")
      val defs = List.newBuilder[TopDecl.DefDecl]
      val types = List.newBuilder[TopDecl]
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        val annotations = parseAnnotations()
        checkAnnotations(annotations)
        current.kind match {
          case TokenKind.Ident("prefix" | "infix") => defs += parseOperator(annotations)
          case TokenKind.KwDef =>
            defs += parseDefDecl(annotations, isProperty = false, isPartial = false)
          case TokenKind.KwPartial =>
            val partialTok = advance()
            if (current.kind != TokenKind.KwDef) {
              fail("P007", "Only 'def' declarations can be marked 'partial' inside 'mutual'", partialTok.span)
            }
            defs += parseDefDecl(annotations, isProperty = false, isPartial = true, startOverride = Some(partialTok.span))
          case TokenKind.KwProperty | TokenKind.KwSpec =>
            defs += parseDefDecl(annotations, isProperty = true, isPartial = false)
          case TokenKind.KwEnum => types += parseEnumDecl(annotations)
          case TokenKind.KwCase => types += parseCaseClassDecl(annotations)
          case other =>
            fail("P008", s"Expected 'def', 'property', 'enum' or 'case class' inside 'mutual { ... }', found $other")
        }
        skipSemis()
      }
      val end = expect(TokenKind.RBrace, "'}' to close mutual block")
      val span = start.span.merge(end.span)
      (defs.result(), types.result()) match {
        case (fs, Nil) => TopDecl.MutualDecl(fs, span)
        case (Nil, ts) => TopDecl.MutualTypes(ts, span)
        case _ => fail("P008", "Put the types and the functions in separate 'mutual' blocks", start.span)
      }
    }

    private def parseDefDecl(
      annotations: List[SurfaceAnnotation],
      isProperty: Boolean,
      isPartial: Boolean,
      startOverride: Option[Span] = None
    ): TopDecl.DefDecl = {
      val start = advance() // def | property | spec
      val declStart = startOverride.getOrElse(start.span)
      current.kind match {
        case TokenKind.SymbolRef(alias) if startOverride.nonEmpty && !isPartial =>
          advance()
          expect(TokenKind.Ident("alias"), "'alias' after symbol")
          if (!current.name.contains(alias)) fail("P088", "Mismatched operator alias")
        case _ => ()
      }
      val (defName, isAnonymous) =
        if (isProperty && (current.kind == TokenKind.Colon || current.kind == TokenKind.LParen || current.kind == TokenKind.LBracket)) {
          (s"_anon_prop_${declStart.start.line}_${declStart.start.col}", true)
        } else {
          (expectIdent(if (isProperty) "property name" else "function name")._1, false)
        }
      val typeParams = (if (current.kind == TokenKind.LBracket) parseBracketBinders() else Nil) ++ parseUsing()
      val found = List.newBuilder[SurfaceAnnotation]
      val params = parseRepeatedParenBinders(Some(a => found += a))
      // `takes`, `observes` and the annotations select the older rules with explicit `move` and `release`.
      rejectRepeated((typeParams ++ params).map(p => p.name -> p.span))
      val explicitMoves = found.result().exists(a => a.name == "takes" || a.name == "observes") ||
        annotations.exists(a => Set("owned", "borrowed", "takes", "observes")(a.name))
      for (a <- found.result() if isProperty || explicitMoves && a.name == "once")
        fail("P092", if (isProperty) "A property has no run-time arguments to pass" else "'once' cannot be combined with 'takes' or 'observes'", a.span)
      val modes = if (explicitMoves) found.result() else Nil
      val valueParams = if (explicitMoves) params.map(_.copy(passing = None)) else params
      val returnType =
        if (current.kind == TokenKind.Colon) {
          advance()
          Some(expr())
        } else None

      val requiresBuilder = List.newBuilder[SurfaceExpr]
      val ensuresBuilder = List.newBuilder[EnsuresClause]
      while (current.kind == TokenKind.Ident("requires") || current.kind == TokenKind.Ident("ensures")) {
        current.kind match {
          case TokenKind.Ident("requires") =>
            advance()
            for (reqExpr <- parseParenExprList()) {
              requiresBuilder += reqExpr
            }
          case TokenKind.Ident("ensures") =>
            val ensStart = advance()
            expect(TokenKind.LParen, "'(' after 'ensures'")
            val (resName, predExpr) =
              current.kind match {
                case TokenKind.Ident(name) if peek(1).kind == TokenKind.FatArrow =>
                  val binder = advance().global.getOrElse(name)
                  advance()
                  (binder, expr())
                case TokenKind.LParen if looksLikeArrowParamList() =>
                  val binders = parseParenBinders()
                  expect(TokenKind.FatArrow, "'=>' in ensures clause")
                  val name = binders.headOption.map(_.name).getOrElse("result")
                  (name, expr())
                case _ =>
                  ("result", expr())
              }
            val closeParen = expect(TokenKind.RParen, "')' after ensures clause")
            val proofOpt = current.kind match {
              case TokenKind.KwBy => Some(parseTacticBlock())
              case TokenKind.Ident("using") =>
                advance()
                Some(parseComparison())
              case _ => None
            }
            val ensEnd = proofOpt.map(_.span).getOrElse(closeParen.span)
            ensuresBuilder += EnsuresClause(resName, predExpr, proofOpt, ensStart.span.merge(ensEnd))
          case _ => ()
        }
      }

      expect(TokenKind.Eq, "'='")
      val body =
        if (isProperty) expr()
        else {
          if (current.kind != TokenKind.LBrace)
            fail("P082", s"Expected '{' after '=' in def $defName. Wrap the entire body in { ... }, even for a single expression.")
          parseBlockContents(advance())
        }
      var endSpan = tokens(position - 1).span

      val terminationBy =
        if (current.kind == TokenKind.KwTerminationBy) {
          advance()
          expect(TokenKind.LBrace, "'{' after 'termination_by'")
          val measureExpr = expr()
          val closeBrace = expect(TokenKind.RBrace, "'}' after termination_by measure")
          endSpan = closeBrace.span
          Some(measureExpr)
        } else None

      val decreasingBy =
        if (current.kind == TokenKind.KwDecreasingBy) {
          advance()
          expect(TokenKind.LBrace, "'{' after 'decreasing_by'")
          val tactics = parseTacticsUntil(TokenKind.RBrace)
          val closeBrace = expect(TokenKind.RBrace, "'}' after decreasing_by tactics")
          endSpan = closeBrace.span
          Some(tactics)
        } else None

      new TopDecl.DefDecl(
        annotations = annotations ++ modes,
        name = defName,
        typeParams = typeParams,
        valueParams = valueParams,
        returnType = returnType,
        body = body,
        isProperty = isProperty,
        span = declStart.merge(endSpan),
        isPartial = isPartial,
        terminationBy = terminationBy,
        decreasingBy = decreasingBy,
        requiresClauses = requiresBuilder.result(),
        ensuresClauses = ensuresBuilder.result(),
        isAnonymous = isAnonymous
      )
    }

    private def parseValDecl(annotations: List[SurfaceAnnotation]): TopDecl.ValDecl = {
      val start = expect(TokenKind.KwVal, "'val'")
      val (valName, _) = expectIdent("val name")
      val typeAnn =
        if (current.kind == TokenKind.Colon) {
          advance()
          Some(expr())
        } else None
      expect(TokenKind.Eq, "'='")
      val value = expr()
      TopDecl.ValDecl(annotations, valName, typeAnn, value, start.span.merge(value.span))
    }

    private def parseAxiomDecl(annotations: List[SurfaceAnnotation]): TopDecl.AxiomDecl = {
      val start = expect(TokenKind.KwAxiom, "'axiom'")
      val (axiomName, _) = expectIdent("axiom name")
      val typeParams = if (current.kind == TokenKind.LBracket) parseBracketBinders() else Nil
      val valueParams = parseRepeatedParenBinders()
      expect(TokenKind.Colon, "':' and axiom type")
      val returnType = expr()
      TopDecl.AxiomDecl(annotations, axiomName, typeParams, valueParams, returnType, start.span.merge(returnType.span))
    }

    private def parseMachineDecl(annotations: List[SurfaceAnnotation]): TopDecl.MachineDecl = {
      val start = advance() // 'machine'
      val (name, _) = expectIdent("machine name")
      expect(TokenKind.LBrace, "'{' to open machine body")
      val fields = List.newBuilder[MachineFieldDecl]
      val invariants = List.newBuilder[SurfaceExpr]
      val actions = List.newBuilder[MachineActionDecl]
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        current.kind match {
          case TokenKind.Ident("state") =>
            advance()
            expect(TokenKind.LBrace, "'{' after 'state' in machine")
            skipSemis()
            while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
              val (fName, fSpan) = expectIdent("state field name")
              expect(TokenKind.Colon, "':' after state field name")
              val fTy = expr()
              expect(TokenKind.Eq, "'=' for state field initializer")
              val fInit = expr()
              fields += MachineFieldDecl(fName, fTy, fInit, fSpan.merge(fInit.span))
              if (current.kind == TokenKind.Comma) advance()
              skipSemis()
            }
            expect(TokenKind.RBrace, "'}' closing 'state' block")

          case TokenKind.Ident("invariant") =>
            advance()
            if (current.kind.isInstanceOf[TokenKind.Ident] && peek(1).kind == TokenKind.LBrace) {
              advance() // optional invariant label
            }
            if (current.kind == TokenKind.LParen) {
              invariants += parseSingleParenExpr("invariant")
            } else {
              expect(TokenKind.LBrace, "'{' or '(' after 'invariant'")
              skipSemis()
              while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
                invariants += expr()
                if (current.kind == TokenKind.Comma) advance()
                skipSemis()
              }
              expect(TokenKind.RBrace, "'}' closing 'invariant' block")
            }

          case TokenKind.Ident("action") =>
            val aStart = advance()
            val (aName, _) = expectIdent("action name")
            val params = if (current.kind == TokenKind.LParen) parseParenBinders() else Nil
            val body =
              if (current.kind == TokenKind.Eq) {
                advance()
                expr()
              } else {
                parseBlockExpr()
              }
            actions += MachineActionDecl(aName, params, body, aStart.span.merge(body.span))

          case other =>
            fail("P022", s"Expected 'state', 'invariant', or 'action' inside machine '$name', found $other")
        }
        skipSemis()
      }
      val end = expect(TokenKind.RBrace, "'}' closing machine")
      TopDecl.MachineDecl(annotations, name, fields.result(), invariants.result(), actions.result(), start.span.merge(end.span))
    }

    private def parseBracketBinders(): List[ParamBinder] = {
      expect(TokenKind.LBracket, "'['")
      val binders = List.newBuilder[ParamBinder]
      if (current.kind != TokenKind.RBracket) {
        var more = true
        while (more) {
          val (name, nameSpan) = expectIdent("type parameter")
          val (typeAnn, endSpan) =
            if (current.kind == TokenKind.Colon) {
              advance()
              val t = expr()
              (Some(t), t.span)
            } else (None, nameSpan)
          binders += ParamBinder(name, typeAnn, nameSpan.merge(endSpan))
          if (current.kind == TokenKind.Comma) advance()
          else more = false
        }
      }
      expect(TokenKind.RBracket, "']'")
      binders.result()
    }

    private def parseRepeatedParenBinders(mode: Option[SurfaceAnnotation => Unit] = None): List[ParamBinder] = {
      val all = List.newBuilder[ParamBinder]
      while (current.kind == TokenKind.LParen) {
        all ++= parseParenBinders(mode)
      }
      all.result()
    }

    private def parseParenBinders(mode: Option[SurfaceAnnotation => Unit] = None, callback: Boolean = false): List[ParamBinder] = {
      expect(TokenKind.LParen, "'('")
      if (current.kind == TokenKind.Ident("using") && peek(1).kind != TokenKind.Colon)
        fail("P093", "Put '(using ...)' right after the type parameters, before the other parameters")
      val binders = List.newBuilder[ParamBinder]
      if (current.kind != TokenKind.RParen) {
        var more = true
        while (more) {
          val modifier = current.kind match {
            case TokenKind.Ident(m @ ("own" | "borrow" | "once" | "takes" | "observes")) if (mode.nonEmpty || (callback && (m == "own" || m == "borrow"))) && peek(1).kind.isInstanceOf[TokenKind.Ident] =>
              val tok = advance()
              val annotation = m match {
                case "own" => "owned"
                case "borrow" => "borrowed"
                case other => other
              }
              Some((annotation, tok.span))
            case _ => None
          }
          val (name, nameSpan) = expectIdent("parameter name")
          modifier.foreach { (m, at) =>
            mode.foreach(_(SurfaceAnnotation(m, List(SurfaceExpr.VarExpr(name, nameSpan)), at)))
          }
          val (typeAnn, endSpan) =
            if (current.kind == TokenKind.Colon) {
              advance()
              val t = if (modifier.exists(m => m._1 == "takes" || m._1 == "observes") &&
                  current.kind == TokenKind.LParen && peek(1).kind.isInstanceOf[TokenKind.Ident] &&
                  (peek(2).kind == TokenKind.Colon || peek(2).kind.isInstanceOf[TokenKind.Ident])) {
                val start = current.span
                val inputs = parseParenBinders(callback = true)
                val pi = current.kind == TokenKind.ThinArrow
                if (pi) advance() else expect(TokenKind.FatArrow, "'=>'")
                val result = parseArrow()
                SurfaceExpr.ArrowExpr(inputs, result, pi, start.merge(result.span))
              } else expr()
              (Some(t), t.span)
            } else (None, nameSpan)
          binders += ParamBinder(name, typeAnn, nameSpan.merge(endSpan),
            callbackMode = if (callback) modifier.map(_._1) else None,
            passing = modifier.map(_._1).filter(_ => mode.nonEmpty).collect { case "owned" => "own"; case "borrowed" => "borrow"; case "once" => "once" })
          if (current.kind == TokenKind.Comma) { advance(); more = current.kind != TokenKind.RParen }
          else more = false
        }
      }
      expect(TokenKind.RParen, "')'")
      // Without a type, `(String, String) => A` may still be a function type.
      rejectRepeated(binders.result().filter(_.typeAnnotation.nonEmpty).map(p => p.name -> p.span))
      binders.result()
    }

    private def parseParenExprList(): List[SurfaceExpr] = {
      expect(TokenKind.LParen, "'('")
      val args = List.newBuilder[SurfaceExpr]
      if (current.kind != TokenKind.RParen) {
        var more = true
        while (more) {
          args += expr()
          if (current.kind == TokenKind.Comma) { advance(); more = current.kind != TokenKind.RParen }
          else more = false
        }
      }
      expect(TokenKind.RParen, "')'")
      args.result()
    }

    private def parseBracketExprList(): List[SurfaceExpr] = {
      expect(TokenKind.LBracket, "'['")
      val args = List.newBuilder[SurfaceExpr]
      if (current.kind != TokenKind.RBracket) {
        var more = true
        while (more) {
          args += expr()
          if (current.kind == TokenKind.Comma) advance()
          else more = false
        }
      }
      expect(TokenKind.RBracket, "']'")
      args.result()
    }

    // =========================================================================
    // Expression Grammar (Precedence Climbing, 100% Brace-Delimited)
    // =========================================================================

    private def expr(): SurfaceExpr = parseArrow()

    private def parseArrow(): SurfaceExpr = expression(1)

    private def parseBinder(): SurfaceExpr = {
      // Check for `forall (x: A, ...) => body` or `forall [A] (x: A) => body`
      if (current.kind == TokenKind.KwForall) {
        val start = advance()
        val typeBinders = if (current.kind == TokenKind.LBracket) parseBracketBinders() else Nil
        val valueBinders = parseRepeatedParenBinders()
        val allBinders = typeBinders ++ valueBinders
        if (allBinders.isEmpty) {
          fail("P009", "Expected parameter list after 'forall'")
        }
        if (current.kind == TokenKind.FatArrow || current.kind == TokenKind.ThinArrow || current.kind == TokenKind.Comma) {
          advance()
        } else {
          fail("P010", "Expected '=>' or '->' after forall binders")
        }
        val body = parseArrow()
        return SurfaceExpr.ArrowExpr(allBinders, body, alwaysPi = true, start.span.merge(body.span))
      }

      // Check for `exists (x: A, ...) => body`
      if (current.kind == TokenKind.KwExists) {
        val start = advance()
        val binders = parseRepeatedParenBinders()
        if (binders.isEmpty) fail("P009", "Expected parameter list after 'exists'")
        if (current.kind == TokenKind.FatArrow || current.kind == TokenKind.Comma) advance()
        else fail("P010", "Expected '=>' after exists binders")
        val body = parseArrow()
        return SurfaceExpr.ExistsExpr(binders, body, start.span.merge(body.span))
      }

      // Check for parenthesized binder list `(x: A, y: B) => body` or `(x, y) => body` or `(x: A) -> body`
      if (current.kind == TokenKind.LParen && looksLikeArrowParamList()) {
        val start = current.span
        val params = parseParenBinders()
        val binders = if (params.isEmpty && current.kind == TokenKind.FatArrow)
          List(ParamBinder("$unit", Some(SurfaceExpr.VarExpr("Unit", start)), start))
        else params
        val arrowTok = advance() // FatArrow or ThinArrow
        val alwaysPi = arrowTok.kind == TokenKind.ThinArrow
        val body = parseArrow()
        return SurfaceExpr.ArrowExpr(binders, body, alwaysPi, start.merge(body.span))
      }

      fail("P009", "Expected an arrow binder")
    }

    private def looksLikeArrowParamList(): Boolean = {
      val saved = position
      try {
        if (current.kind != TokenKind.LParen) return false
        advance()
        if (current.kind == TokenKind.RParen) {
          advance()
          return current.kind == TokenKind.FatArrow || current.kind == TokenKind.ThinArrow
        }
        var valid = true
        var more = true
        while (more && valid) {
          current.kind match {
            case TokenKind.Ident(_) | TokenKind.Underscore =>
              advance()
              if (current.kind == TokenKind.Colon) {
                advance()
                // Skip balanced tokens until ',' or ')' at depth 0
                var depth = 0
                while (
                  current.kind != TokenKind.Eof &&
                  !(depth == 0 && (current.kind == TokenKind.Comma || current.kind == TokenKind.RParen))
                ) {
                  current.kind match {
                    case TokenKind.LParen | TokenKind.LBracket | TokenKind.LBrace => depth += 1
                    case TokenKind.RParen | TokenKind.RBracket | TokenKind.RBrace => depth -= 1
                    case _ => ()
                  }
                  advance()
                }
              }
              if (current.kind == TokenKind.Comma) advance()
              else if (current.kind == TokenKind.RParen) {
                advance()
                more = false
              } else {
                valid = false
              }
            case _ =>
              valid = false
          }
        }
        valid && (current.kind == TokenKind.FatArrow || current.kind == TokenKind.ThinArrow)
      } finally {
        position = saved
      }
    }

    // Keep the match guard's arrow and calc's equality delimiter out of operands.
    private def parseGuard(): SurfaceExpr = expression(11)
    private def parseComparison(): SurfaceExpr = expression(56)

    // A symbol denotes its alias only in reference positions, never as a local binder.
    private object Reference {
      def unapply(token: Token): Option[String] = token.name
    }

    private def infixAt: Option[Binding] = current match {
      case Reference(n) => operators.get(n).filter(_.fixity == "infix")
        .map(o => Binding(n, o.precedence, o.associativity, named = true))
      case t => builtins.get(t.kind)
    }

    // Parentheses start afresh. Check the enclosing right-associative
    // operator too, so that a right/left tie cannot slip through.
    private def expression(min: Int, parent: Option[Binding] = None): SurfaceExpr = {
      import SurfaceExpr.*
      var left: SurfaceExpr = current.kind match {
        case TokenKind.KwForall | TokenKind.KwExists => parseBinder()
        case TokenKind.LParen if min <= 10 && looksLikeArrowParamList() => parseBinder()
        case _ if current.name.flatMap(operators.get).exists(_.fixity == "prefix") &&
            (canStartOperand(peek(1).kind) || (peek(1).kind == TokenKind.LBracket &&
              current.span.end.offset < peek(1).span.start.offset)) =>
          val op = advance()
          val (n, at) = (op.name.get, op.span)
          val arg = expression(operators(n).precedence)
          CallExpr(VarExpr(n, at), List(arg), at.merge(arg.span))
        case TokenKind.Bang | TokenKind.Tilde | TokenKind.Minus =>
          val tok = advance()
          val operand = expression(90)
          val at = tok.span.merge(operand.span)
          (tok.kind, operand) match {
            case (TokenKind.Minus, ZLitExpr(v, _)) => ZLitExpr(-v, at)
            case (TokenKind.Minus, LargeLitExpr(v, _)) => ZLitExpr(-v, at)
            case (TokenKind.Minus, _) => UnaryOpExpr("-", operand, at)
            case (TokenKind.Bang, _) => UnaryOpExpr("!", operand, at)
            case _ => UnaryOpExpr("~", operand, at)
          }
        case _ => parsePostfix()
      }
      var previous = parent
      var more = true
      while (more) infixAt match {
        case Some(op) if op.power >= min =>
          previous.filter(_.power == op.power).foreach { prev =>
            if (prev.assoc != op.assoc || op.assoc == "none")
              fail("P087", s"Parenthesize '${prev.name}' and '${op.name}' at precedence ${op.power}")
          }
          val tok = advance()
          val effects = if (tok.kind == TokenKind.Plus && current.kind == TokenKind.LParen)
            effectArguments() else None
          effects match {
            case Some((es, end)) => left = EffectTypeExpr(left, es, left.span.merge(end))
            case None =>
              val right = if (op.assoc == "right") expression(op.power, Some(op))
                          else expression(op.power + 1)
              val at = left.span.merge(right.span)
              left = tok.kind match {
                case TokenKind.Plus if current.kind == TokenKind.Bang =>
                  EffectTypeExpr(left, List(right), left.span.merge(advance().span))
                case TokenKind.FatArrow | TokenKind.ThinArrow =>
                  val pi = tok.kind == TokenKind.ThinArrow
                  ArrowExpr(List(ParamBinder("_", Some(left), left.span, isBareArrowLeft = !pi)), right, pi, at)
                case TokenKind.PipeGt => CallExpr(right, List(left), at)
                case _ if op.named => CallExpr(VarExpr(op.name, tok.span), List(left, right), at)
                case _ => BinaryOpExpr(op.name, left, right, at)
              }
          }
          previous = Some(op)
        case _ => more = false
      }
      left
    }

    private def canStartOperand(k: TokenKind): Boolean = k match {
      case TokenKind.Ident(_) | TokenKind.SymbolRef(_) | TokenKind.IntLit(_) | TokenKind.LargeLit(_) | TokenKind.ZLit(_) | TokenKind.FloatLit(_, _) | TokenKind.StrLit(_) |
           TokenKind.InterpStr(_) | TokenKind.Hole(_) | TokenKind.TypeLevel(_) | TokenKind.KwTrue |
           TokenKind.KwFalse | TokenKind.KwProp | TokenKind.KwType | TokenKind.KwIf |
           TokenKind.KwForall | TokenKind.KwExists | TokenKind.LBrace | TokenKind.Minus |
           TokenKind.Bang | TokenKind.Tilde | TokenKind.Underscore => true
      case _ => false
    }

    private def effectArguments(): Option[(List[SurfaceExpr], Span)] = {
      val saved = position
      val args = try {
        val es = parseParenExprList()
        if (current.kind == TokenKind.Bang) Some((es, advance().span)) else None
      } catch { case _: ParseAbort => None }
      if (args.isEmpty) position = saved
      args
    }

    // Only the outer map of a parallel.checked argument belongs to the job parser.
    private var jobStart = -1
    private def isMappedJob(e: SurfaceExpr): Boolean = e match {
      case SurfaceExpr.SelectExpr(_, "map", at) => at.start.offset == jobStart
      case _ => false
    }

    private def startsLambdaBlock: Boolean = {
      val saved = position
      try {
        advance()
        peek(0).kind match {
          case TokenKind.Ident(_) | TokenKind.Underscore => peek(1).kind == TokenKind.FatArrow
          case TokenKind.LParen => looksLikeArrowParamList()
          case _ => false
        }
      } finally position = saved
    }

    private def parseLambdaBlock(): SurfaceExpr = {
      val start = advance()
      val inputs = if (current.kind == TokenKind.LParen) parseParenBinders()
      else {
        val (name, at) = expectIdent("lambda parameter")
        List(ParamBinder(name, None, at))
      }
      expect(TokenKind.FatArrow, "'=>' after lambda parameters")
      val body = parseBlockContents(start)
      val params = if (inputs.nonEmpty) inputs else
        List(ParamBinder("$unit", Some(SurfaceExpr.VarExpr("Unit", start.span)), start.span))
      SurfaceExpr.ArrowExpr(params, body, false, start.span.merge(peek(-1).span))
    }

    private def parsePostfix(): SurfaceExpr = {
      var currentExpr = parseAtom()
      var continuing = true
      while (continuing) {
        current.kind match {
          case TokenKind.Dot =>
            advance()
            val (member, memSpan) = expectIdent("member name")
            if (member == "copy" && current.kind == TokenKind.LParen) {
              advance() // '('
              val updates = List.newBuilder[(String, SurfaceExpr)]
              if (current.kind != TokenKind.RParen) {
                var more = true
                while (more) {
                  val (fieldName, _) = expectMember("field name in .copy(...)")
                  expect(TokenKind.Eq, "'=' after field name in .copy(...)")
                  val valueExpr = expr()
                  updates += (fieldName -> valueExpr)
                  if (current.kind == TokenKind.Comma) advance()
                  else more = false
                }
              }
              val endTok = expect(TokenKind.RParen, "')' closing .copy(...)")
              currentExpr = SurfaceExpr.RecordCopyExpr(currentExpr, updates.result(), currentExpr.span.merge(endTok.span))
            } else {
              val selected = currentExpr match {
                case SurfaceExpr.VarExpr("Or", _) => orConstructor(member)
                case _ => member
              }
              currentExpr = SurfaceExpr.SelectExpr(currentExpr, selected, currentExpr.span.merge(memSpan))
            }
          // A bracket or parenthesis at the start of a line begins the next expression.
          case TokenKind.LBracket | TokenKind.LParen if current.span.start.line > peek(-1).span.end.line =>
            continuing = false
          case TokenKind.LBracket =>
            val typeArgs = parseBracketExprList()
            val endSpan = peek(-1).span
            currentExpr = SurfaceExpr.TypeAppExpr(currentExpr, typeArgs, currentExpr.span.merge(endSpan))
          case TokenKind.LParen =>
            val args = parseParenExprList()
            val endSpan = peek(-1).span
            currentExpr = SurfaceExpr.CallExpr(currentExpr, args, currentExpr.span.merge(endSpan))
          case TokenKind.LBrace if startsLambdaBlock && isRegionBuilder(currentExpr) =>
            currentExpr = parseRegionBlock(currentExpr)
          case TokenKind.LBrace if startsLambdaBlock && !isMappedJob(currentExpr) =>
            val arg = parseLambdaBlock()
            val at = currentExpr.span.merge(arg.span)
            currentExpr = currentExpr match {
              case SurfaceExpr.CallExpr(fn, args, _) => SurfaceExpr.CallExpr(fn, args :+ arg, at)
              case _ => SurfaceExpr.CallExpr(currentExpr, List(arg), at)
            }
          case TokenKind.KwMatch =>
            currentExpr = parseMatchSuffix(currentExpr)
          case _ =>
            continuing = false
        }
      }
      currentExpr
    }

    private def parseMatchSuffix(scrutinee: SurfaceExpr): SurfaceExpr.MatchExpr = {
      expect(TokenKind.KwMatch, "'match'")
      val motive =
        if (current.kind == TokenKind.KwReturning) {
          advance()
          Some(expr())
        } else None
      expect(TokenKind.LBrace, "'{' to open match expression")
      val cases = List.newBuilder[MatchCase]
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        cases += parseMatchCase()
        skipSemis()
      }
      val end = expect(TokenKind.RBrace, "'}' to close match expression")
      SurfaceExpr.MatchExpr(scrutinee, motive, cases.result(), scrutinee.span.merge(end.span))
    }

    private def parseMatchCase(): MatchCase = {
      val start = expect(TokenKind.KwCase, "'case'")
      val pattern = parsePattern()
      rejectRepeated(variables(pattern))
      val guard =
        if (current.kind == TokenKind.KwIf) {
          advance()
          Some(parseGuard())
        } else None
      expect(TokenKind.FatArrow, "'=>' in match case")
      val body = expr()
      MatchCase(pattern, body, start.span.merge(body.span), guard)
    }

    // Constructors share their surface names in expressions and patterns.
    // And[A, B] remains a type application; only And(...) builds a value.
    private def orConstructor(member: String): String = member match {
      case "Left" => "Inl"
      case "Right" => "Inr"
      case other => other
    }

    private def parsePattern(): Pattern = {
      val left = parseAtomicPattern()
      if (current.kind == TokenKind.ColonColon) {
        advance()
        val right = parsePattern()
        Pattern.Cons(left, right, left.span.merge(right.span))
      } else {
        left
      }
    }

    private def parseAtomicPattern(): Pattern = current.kind match {
      case TokenKind.Underscore =>
        val tok = advance()
        Pattern.Wildcard(tok.span)
      case TokenKind.IntLit(v) =>
        val tok = advance()
        Pattern.BigUIntLit(v, tok.span)
      case TokenKind.ZLit(v) =>
        val tok = advance()
        Pattern.ZLit(v, tok.span)
      case TokenKind.LargeLit(v) =>
        val tok = advance()
        Pattern.ZLit(v, tok.span)
      case TokenKind.Minus =>
        val minusTok = advance()
        current.kind match {
          case TokenKind.ZLit(v) =>
            val litTok = advance()
            Pattern.ZLit(-v, minusTok.span.merge(litTok.span))
          case TokenKind.LargeLit(v) =>
            val litTok = advance()
            Pattern.ZLit(-v, minusTok.span.merge(litTok.span))
          case TokenKind.IntLit(v) =>
            val litTok = advance()
            Pattern.ZLit(BigInt(-v), minusTok.span.merge(litTok.span))
          case other =>
            fail("P011", s"Expected integer literal after '-' in pattern, found $other")
        }
      case TokenKind.StrLit(s) =>
        val tok = advance()
        Pattern.StrLit(s, tok.span)
      case TokenKind.KwTrue =>
        val tok = advance()
        Pattern.BoolLit(true, tok.span)
      case TokenKind.KwFalse =>
        val tok = advance()
        Pattern.BoolLit(false, tok.span)
      case TokenKind.LParen =>
        advance()
        val inner = parsePattern()
        expect(TokenKind.RParen, "')' in pattern")
        inner
      case TokenKind.LBracket =>
        val start = advance()
        val elems = List.newBuilder[Pattern]
        if (current.kind != TokenKind.RBracket) {
          var more = true
          while (more) {
            elems += parsePattern()
            if (current.kind == TokenKind.Comma) advance()
            else more = false
          }
        }
        val end = expect(TokenKind.RBracket, "']' in list pattern")
        Pattern.ListLit(elems.result(), start.span.merge(end.span))
      case TokenKind.Ident(written) =>
        val startTok = advance()
        val first = startTok.global.getOrElse(written)
        if (current.kind == TokenKind.Dot) {
          advance()
          val (ctorName, ctorSpan) = expectMember("constructor name in pattern")
          val (args, endSpan) = parsePatternArgs(ctorSpan)
          val ctor = if (first == "Or") orConstructor(ctorName) else ctorName
          Pattern.Ctor(Some(first), ctor, args, startTok.span.merge(endSpan))
        } else if (current.kind == TokenKind.LParen) {
          val (args, endSpan) = parsePatternArgs(startTok.span)
          if (first == "And") Pattern.Ctor(Some("And"), "Intro", args, startTok.span.merge(endSpan))
          else Pattern.Ctor(None, written, args, startTok.span.merge(endSpan))
        } else if (written.headOption.exists(_.isUpper)) {
          // Uppercase bare identifier in pattern is a nullary constructor (e.g. Zero, Nil, Refl)
          Pattern.Ctor(None, written, Nil, startTok.span)
        } else {
          Pattern.Var(first, startTok.span)
        }
      case other =>
        fail("P011", s"Expected pattern, found $other")
    }

    private def parsePatternArgs(defaultEnd: Span): (List[Pattern], Span) = {
      if (current.kind != TokenKind.LParen) return (Nil, defaultEnd)
      advance()
      val args = List.newBuilder[Pattern]
      if (current.kind != TokenKind.RParen) {
        var more = true
        while (more) {
          args += parsePattern()
          if (current.kind == TokenKind.Comma) { advance(); more = current.kind != TokenKind.RParen }
          else more = false
        }
      }
      val end = expect(TokenKind.RParen, "')' in pattern arguments")
      (args.result(), end.span)
    }

    private def parseAtom(): SurfaceExpr = current.kind match {
      case TokenKind.KwProp =>
        val tok = advance()
        SurfaceExpr.SortExpr(isProp = true, level = 0, tok.span)

      case TokenKind.KwType =>
        val tok = advance()
        SurfaceExpr.SortExpr(isProp = false, level = 0, tok.span)

      case TokenKind.TypeLevel(level) =>
        val tok = advance()
        SurfaceExpr.SortExpr(isProp = false, level = level, tok.span)

      case TokenKind.Ident("And") if peek(1).kind == TokenKind.LParen =>
        val at = advance().span
        SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr("And", at), "Intro", at)

      case TokenKind.Ident("own") if peek(1).kind == TokenKind.LParen &&
          (peek(3).kind == TokenKind.Eq || peek(3).kind == TokenKind.Colon) =>
        parseOwnerBlock()
      case TokenKind.Ident("job") if peek(1).kind == TokenKind.LBrace =>
        parseJob(advance().span)
      case TokenKind.Ident("parallel") if peek(1).kind == TokenKind.Dot &&
          Set("dynamic", "pooled", "group").exists(n => peek(2).kind == TokenKind.Ident(n)) =>
        parseGroupCall()
      case TokenKind.Ident("parallel") if
          (peek(1).kind == TokenKind.LParen && peek(2).kind.isInstanceOf[TokenKind.Ident] &&
            peek(3).kind == TokenKind.Eq) ||
          (peek(1).kind == TokenKind.Dot && peek(3).kind == TokenKind.LParen &&
            (peek(2).kind == TokenKind.Ident("map") || peek(2).kind == TokenKind.Ident("checked"))) =>
        parseParallelCall()
      case TokenKind.Ident("parallel") if peek(1).kind == TokenKind.Ident("in") ||
          (peek(1).kind == TokenKind.Ident("checked") && peek(2).kind == TokenKind.Ident("in")) =>
        parseLegacyParallel()
      case TokenKind.Ident("do") if peek(1).kind == TokenKind.LBrace =>
        parseDoBlock()

      case TokenKind.Ident("verify") if peek(1).kind == TokenKind.LBrace =>
        parseVerifyBlock()

      case TokenKind.Ident(_) | TokenKind.SymbolRef(_) =>
        val tok = advance()
        SurfaceExpr.VarExpr(tok.name.get, tok.span)

      case TokenKind.Underscore =>
        val tok = advance()
        SurfaceExpr.HoleExpr(None, tok.span)

      case TokenKind.IntLit(v) =>
        val tok = advance()
        SurfaceExpr.IntLitExpr(v, tok.span)

      case TokenKind.ZLit(v) =>
        val tok = advance()
        SurfaceExpr.ZLitExpr(v, tok.span)

      case TokenKind.LargeLit(v) =>
        val tok = advance()
        SurfaceExpr.LargeLitExpr(v, tok.span)

      case TokenKind.FloatLit(digits, power) =>
        val at = advance().span
        SurfaceExpr.CallExpr(SurfaceExpr.VarExpr("floatDecimal", at),
          List(SurfaceExpr.ZLitExpr(digits, at), SurfaceExpr.ZLitExpr(BigInt(power), at)), at)

      case TokenKind.StrLit(s) =>
        val tok = advance()
        SurfaceExpr.StrLitExpr(s, tok.span)

      case TokenKind.InterpStr(raw) =>
        val tok = advance()
        parseInterpStringParts(raw, tok.span)

      case TokenKind.KwTrue =>
        val tok = advance()
        SurfaceExpr.BoolLitExpr(true, tok.span)

      case TokenKind.KwFalse =>
        val tok = advance()
        SurfaceExpr.BoolLitExpr(false, tok.span)

      case TokenKind.Hole(name) =>
        val tok = advance()
        SurfaceExpr.HoleExpr(name, tok.span)

      case TokenKind.KwSorry =>
        val tok = advance()
        SurfaceExpr.SorryExpr(tok.span)

      case TokenKind.LParen =>
        val start = advance()
        if (current.kind == TokenKind.RParen) {
          val end = advance()
          return SurfaceExpr.SelectExpr(SurfaceExpr.VarExpr("Unit", start.span), "Mk", start.span.merge(end.span))
        }
        val inner = expr()
        if (current.kind == TokenKind.Comma) {
          val types = List.newBuilder[SurfaceExpr]
          types += inner
          while (current.kind == TokenKind.Comma) { advance(); types += expr() }
          expect(TokenKind.RParen, "')' after parameter types")
          expect(TokenKind.FatArrow, "'=>' after parameter types")
          val result = parseArrow()
          return SurfaceExpr.ArrowExpr(types.result().map(t => ParamBinder("_", Some(t), t.span)),
            result, false, start.span.merge(result.span))
        }
        val result =
          if (current.kind == TokenKind.Colon) {
            advance()
            val ascribedTy = expr()
            SurfaceExpr.AscribeExpr(inner, ascribedTy, start.span.merge(ascribedTy.span))
          } else inner
        expect(TokenKind.RParen, "')'")
        result

      case TokenKind.LBracket =>
        val start = advance()
        val elems = List.newBuilder[SurfaceExpr]
        if (current.kind != TokenKind.RBracket) {
          var more = true
          while (more) {
            elems += expr()
            if (current.kind == TokenKind.Comma) { advance(); more = current.kind != TokenKind.RBracket }
            else more = false
          }
        }
        val end = expect(TokenKind.RBracket, "']' closing list literal")
        SurfaceExpr.ListLitExpr(elems.result(), start.span.merge(end.span))

      case TokenKind.LBrace =>
        parseBlockExpr()

      case TokenKind.KwIf =>
        parseIfExpr()

      case TokenKind.KwBy =>
        parseTacticBlock()

      case TokenKind.KwCalc =>
        parseCalcBlock()

      case other =>
        fail("P012", s"Expected expression, found $other")
    }

    // Contextual keywords leave existing identifiers and parallel[E](...) intact.
    private def parseOwnerBlock(): SurfaceExpr = {
      import SurfaceExpr.*
      val start = advance().span
      expect(TokenKind.LParen, "'('")
      val bs = List.newBuilder[ParamBinder]
      val values = List.newBuilder[SurfaceExpr]
      var more = true
      while (more) {
        val (name, at) = expectIdent("owner")
        val ty = if (current.kind == TokenKind.Colon) { advance(); Some(expr()) } else None
        expect(TokenKind.Eq, "'=' in own (name = value)")
        bs += ParamBinder(name, ty, at)
        values += expr()
        more = current.kind == TokenKind.Comma
        if (more) advance()
      }
      expect(TokenKind.RParen, "')' before owner body")
      val body = parseBlockExpr()
      CallExpr(VarExpr("withOwners", start), values.result() :+ ArrowExpr(bs.result(), body, false, body.span),
        start.merge(body.span))
    }

    private def isRegionBuilder(e: SurfaceExpr): Boolean = {
      import SurfaceExpr.*
      e match {
        case VarExpr("Region", _) => true
        case CallExpr(VarExpr("localMemory", _), List(_), _) => true
        case CallExpr(TypeAppExpr(VarExpr("localMemory", _), _, _), List(_), _) => true
        case _ => false
      }
    }

    // The array name is syntax only. No mutable reference or new kernel
    // primitive is introduced. Build the continuation from right to left.
    private def parseRegionBlock(builder: SurfaceExpr): SurfaceExpr = {
      import SurfaceExpr.*
      advance()
      val (name, _) = expectIdent("array name")
      expect(TokenKind.FatArrow, "'=>' after array name")
      def ctor(op: String, args: List[SurfaceExpr], pos: Span) =
        CallExpr(SelectExpr(VarExpr("Region", pos), op, pos), args, pos.merge(args.last.span))
      def plain(value: SurfaceExpr): SurfaceExpr = {
        def check(v: Any): Unit = v match {
          case VarExpr(n, sp) if n == name =>
            fail("P081", s"Read a cell with val value = $name(index). The array cannot escape", sp)
          case p: Product => p.productIterator.foreach(check)
          case _ => ()
        }
        check(value)
        value
      }
      def read(index: SurfaceExpr, binding: ParamBinder, next: SurfaceExpr, pos: Span) =
        ctor("Read", List(plain(index), ArrowExpr(List(binding), next, false, pos.merge(next.span))), pos)
      var steps = List.empty[SurfaceExpr => SurfaceExpr]
      // Lower reads in strict expressions left-to-right. Never hoist a
      // read across a lambda, a branch or a short-circuiting operator.
      val atOffset = builder.span.start.offset
      var reads = 0
      def valueExpr(e: SurfaceExpr): SurfaceExpr = e match {
        case CallExpr(VarExpr(key, _), List(i), sp) if key == name =>
          reads += 1
          val temp = "$cell" + atOffset + "_" + reads
          steps ::= ((next: SurfaceExpr) => read(i, ParamBinder(temp, None, sp), next, sp))
          VarExpr(temp, sp)
        case CallExpr(fn, args, sp) => CallExpr(valueExpr(fn), args.map(valueExpr), sp)
        case SelectExpr(receiver, member, sp) => SelectExpr(valueExpr(receiver), member, sp)
        case BinaryOpExpr(op @ ("+" | "++" | "-" | "*" | "==" | "!="), lhs, rhs, sp) =>
          BinaryOpExpr(op, valueExpr(lhs), valueExpr(rhs), sp)
        case InterpStrExpr(parts, sp) => InterpStrExpr(parts.map(_.map(valueExpr)), sp)
        case other => plain(other)
      }
      var result = Option.empty[SurfaceExpr]
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        val pos = current.span
        if (result.nonEmpty) fail("P081", "The region result must be the last expression")
        if (current.kind == TokenKind.KwVal) {
          advance()
          val (n, ns) = expectIdent("local value")
          if (n == name) fail("P081", s"Cannot shadow array '$name'", ns)
          val ty = if (current.kind == TokenKind.Colon) { advance(); Some(plain(expr())) } else None
          expect(TokenKind.Eq, "'=' after val")
          expr() match {
            case CallExpr(VarExpr(key, _), List(i), _) if key == name =>
              steps ::= ((next: SurfaceExpr) => read(i, ParamBinder(n, ty, ns), next, pos))
            case value =>
              val v = BlockStatement.LocalVal(n, ty, valueExpr(value), pos.merge(value.span))
              steps ::= ((next: SurfaceExpr) => BlockExpr(List(v), next, pos.merge(next.span)))
          }
        } else expr() match {
          case CallExpr(VarExpr(key, _), List(i), _) if key == name && current.kind == TokenKind.Eq =>
            advance()
            val value = valueExpr(expr())
            steps ::= ((next: SurfaceExpr) => ctor("Write", List(plain(i), value, next), pos))
          case CallExpr(SelectExpr(VarExpr(key, _), "swap", _), List(i, j), _) if key == name =>
            steps ::= ((next: SurfaceExpr) => CallExpr(VarExpr("swapCells", pos),
              List(plain(i), plain(j), next), pos.merge(next.span)))
          case value => result = Some(ctor("Done", List(valueExpr(value)), pos))
        }
        skipSemis()
      }
      val end = expect(TokenKind.RBrace, "'}' after region").span
      val code = steps.foldLeft(result.getOrElse(fail("P081", "End the region with a String result", end)))(
        (next, step) => step(next))
      builder match {
        case CallExpr(fn, init, sp) => CallExpr(fn, init :+ code, sp.merge(end))
        case _ => code
      }
    }

    // Scala-style grouped argument lists. These are ordinary Parallel
    // values, separate from the resource-checked Job grammar.
    private def parseGroupCall(): SurfaceExpr = {
      import SurfaceExpr.*
      val start = advance().span
      advance()
      val (op, at) = expectIdent("parallel operation")
      val row = if (current.kind == TokenKind.LBracket) parseBracketExprList() match {
        case List(t) => t
        case _ => fail("P079", "Specify one effect row", at)
      } else VarExpr("ResourceRow", at)
      expect(TokenKind.LParen, "'(' before parallel options")
      val input = if (current.kind == TokenKind.RParen || peek(1).kind == TokenKind.Eq) None
      else {
        val list = expr()
        expect(TokenKind.Comma, "',' before limit")
        Some(list)
      }
      val allowed = if (op == "group") Set("limit", "onComplete") else Set("limit")
      val options = parallelOptions(allowed)
      val values = input.getOrElse {
        val open = current.span
        val jobs = parseParenExprList()
        ListLitExpr(jobs, open.merge(peek(-1).span))
      }
      val fn = op match {
        case "dynamic" => "dynamicPool"
        case "pooled" => "pooled"
        case _ => "parallel"
      }
      val args = List(options("limit"), values) ++
        (if (op == "group") List(options.getOrElse("onComplete", VarExpr("printTaskResults", at))) else Nil)
      CallExpr(TypeAppExpr(VarExpr(fn, at), List(row), at), args, start.merge(peek(-1).span))
    }

    private def parallelOptions(allowed: Set[String]): Map[String, SurfaceExpr] = {
      var options = Map.empty[String, SurfaceExpr]
      while (current.kind != TokenKind.RParen) {
        val (name, at) = expectIdent("parallel option")
        if (!allowed(name))
          fail("P079", s"Unknown parallel option '$name'. Expected ${allowed.toList.sorted.mkString(", ")}", at)
        if (options.contains(name)) fail("P079", s"Repeated parallel option '$name'", at)
        expect(TokenKind.Eq, "'=' after option name")
        options += name -> expr()
        if (current.kind == TokenKind.Comma) advance()
        else if (current.kind != TokenKind.RParen) fail("P079", "Separate parallel options with commas")
      }
      val close = advance()
      if (!options.contains("limit")) fail("P079", "Specify limit = 1 to 64", close.span)
      options
    }

    // Only named options select this grammar. Generic parallel[E](...) and
    // ordinary positional calls keep the regular postfix parser.
    private def parseParallelCall(): SurfaceExpr = {
      import SurfaceExpr.*
      val start = advance().span
      val method = if (current.kind == TokenKind.Dot) {
        advance()
        expectIdent("parallel operation")._1
      } else ""
      val dynamic = method.nonEmpty
      expect(TokenKind.LParen, "'(' before parallel options")
      val input = if (method == "map") {
        val keys = expr()
        if (current.kind != TokenKind.Comma) fail("P079", "Use parallel.map(names, limit = 2) { name => ... }")
        advance()
        Some(keys)
      } else None
      val options = parallelOptions(Set("limit", "dir", "onComplete"))
      val close = peek(-1)
      val limit = options("limit")
      val directory = options.getOrElse("dir", StrLitExpr(".", start))
      val finish = options.getOrElse("onComplete", VarExpr("printTaskResults", close.span))

      def jobExpr(): SurfaceExpr =
        if (current.kind == TokenKind.Ident("do") && peek(1).kind == TokenKind.LBrace)
          parseJob(advance().span)
        else {
          val saved = jobStart
          jobStart = current.span.start.offset
          try expr() finally jobStart = saved
        }

      def child(job: SurfaceExpr, index: Int, each: Option[(ParamBinder, SurfaceExpr)]) = {
        val base = job match {
          case CallExpr(VarExpr(n, _), _, _) if n != "tasks:job" => n
          case VarExpr(n, _) => n
          case _ => each.map(_._1.name).getOrElse("job")
        }
        val label = if (method == "map") base else s"$base#$index"
        TaskSyntax.Child(StrLitExpr(label, job.span), job, each)
      }
      def mapped(keys: SurfaceExpr, index: Int) = {
        expect(TokenKind.LBrace, "'{ name => job }' after map")
        val (name, at) = expectIdent("element name")
        expect(TokenKind.FatArrow, "'=>' after the element name")
        val key = ParamBinder(name, Some(VarExpr("String", at)), at)
        val job = jobExpr()
        skipSemis()
        expect(TokenKind.RBrace, "'}' after the mapped job")
        child(job, index, Some((key, keys)))
      }

      val children = List.newBuilder[TaskSyntax.Child]
      input match {
        case Some(keys) => children += mapped(keys, 1)
        case None =>
          expect(TokenKind.LParen, "'(' before comma-separated parallel jobs")
          var index = 1
          while (current.kind != TokenKind.RParen) {
            children += (jobExpr() match {
              case SelectExpr(keys, "map", at) if current.kind == TokenKind.LBrace =>
                if (!dynamic) fail("P078", "Use parallel.checked for a mixture of mapped and fixed jobs", at)
                mapped(keys, index)
              case job => child(job, index, None)
            })
            index += 1
            if (current.kind == TokenKind.Comma) advance()
            else if (current.kind != TokenKind.RParen) fail("P080", "Separate parallel jobs with commas")
          }
          advance()
      }
      TaskSyntax.parallelGroup(start, peek(-1).span, directory, limit, finish, dynamic, children.result())
    }

    // Kept for existing source files. New code and completion use parseParallelCall.
    private def parseLegacyParallel(): SurfaceExpr = {
      import SurfaceExpr.*
      val start = advance().span
      val dynamic = current.kind == TokenKind.Ident("checked")
      if (dynamic) advance()
      advance() // in
      val directory = expr()
      expect(TokenKind.Ident("limit"), "'limit' followed by a concurrency bound")
      val width = expr()
      expect(TokenKind.LBrace, "'{' before named tasks")
      val tasks = List.newBuilder[TaskSyntax.Child]
      var seen = Set.empty[String]
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        expect(TokenKind.Ident("task"), "'task name { ... }' or 'task name = expression'")
        val (name, at) = expectIdent("task name")
        if (seen(name) || name == "_") fail("P070", s"Expected a unique task name, got '$name'", at)
        seen += name
        val each = if (current.kind == TokenKind.Ident("each")) {
          if (!dynamic) fail("P078", "Use parallel.map for a runtime list or parallel.checked for mixed jobs", current.span)
          advance()
          val (key, keyAt) = expectIdent("loop variable")
          expect(TokenKind.Ident("in"), "'in' before a list of strings")
          Some((ParamBinder(key, Some(VarExpr("String", keyAt)), keyAt), expr()))
        } else None
        val job = if (current.kind == TokenKind.Eq) { advance(); expr() } else parseJob(at)
        tasks += TaskSyntax.Child(StrLitExpr(name, at), job, each)
        skipSemis()
      }
      val end = expect(TokenKind.RBrace, "'}' after tasks")
      val finish = if (current.kind == TokenKind.Ident("then")) { advance(); expr() }
        else VarExpr("printTaskResults", end.span)
      TaskSyntax.parallelGroup(start, finish.span, directory, width, finish, dynamic, tasks.result())
    }

    private def isYield: Boolean =
      current.kind == TokenKind.Ident("yield") &&
        (peek(1).kind != TokenKind.LParen || current.span.end.offset < peek(1).span.start.offset) &&
        peek(1).kind != TokenKind.RBrace && peek(1).kind != TokenKind.Semi &&
        peek(1).kind != TokenKind.LeftArrow

    // A guard applies to the rest of the current block. Ordinary if/else
    // expressions keep their existing grammar, including nested do blocks.
    private case class Exit(condition: Option[SurfaceExpr], value: SurfaceExpr, at: Span)
    private def parseExit(job: Boolean = false): Option[Exit] = {
      import SurfaceExpr.*
      val saved = position
      val at = current.span
      def branch(): SurfaceExpr = {
        val braces = current.kind == TokenKind.LBrace
        if (braces) { advance(); skipSemis() }
        expect(TokenKind.Ident("yield"), "'yield' in an exit branch")
        val value = expr()
        if (braces) { skipSemis(); expect(TokenKind.RBrace, "'}' after yield") }
        value
      }
      if (isYield || (job && current.kind == TokenKind.Ident("yield"))) Some(Exit(None, branch(), at))
      else if (current.kind == TokenKind.KwIf) {
        advance()
        expect(TokenKind.LParen, "'(' after 'if'")
        val cond = expr()
        expect(TokenKind.RParen, "')' after if condition")
        if (!isYield && !(current.kind == TokenKind.LBrace && peek(1).kind == TokenKind.Ident("yield"))) {
          position = saved
          None
        } else {
          val yes = branch()
          if (current.kind == TokenKind.KwElse) {
            advance()
            val no = branch()
            Some(Exit(None, IfExpr(cond, yes, no, at.merge(no.span)), at))
          } else Some(Exit(Some(cond), yes, at))
        }
      } else None
    }

    private def parseJob(start: Span): SurfaceExpr = {
      import TaskSyntax.*
      expect(TokenKind.LBrace, "'{' before task steps")
      val steps = List.newBuilder[Step]
      var bound = Set.empty[String]
      var static = Set.empty[String]
      var started = false
      var result: Option[SurfaceExpr] = None
      var fallback: Option[SurfaceExpr] = None
      var failing = false
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        if (current.kind == TokenKind.Ident("fail")) {
          advance()
          result = Some(expr())
          failing = true
          skipSemis()
          if (current.kind != TokenKind.RBrace) fail("P071", "fail must end the job")
        } else parseExit(job = true) match {
          case Some(Exit(Some(cond), value, at)) =>
            steps += Early(cond, value, at)
          case Some(Exit(None, value, at)) =>
            skipSemis()
            if (current.kind == TokenKind.RBrace) result = Some(value)
            else {
              val name = "$yield" + at.start.offset
              val ref = SurfaceExpr.VarExpr(name, at)
              steps += Let(name, value, at)
              steps += Early(SurfaceExpr.BoolLitExpr(true, at), ref, at)
              fallback = Some(ref)
            }
          case None =>
            val at = current.span
            val binding = if (current.kind == TokenKind.KwVal || peek(1).kind == TokenKind.LeftArrow) {
              if (current.kind == TokenKind.KwVal) advance()
              val (name, pos) = expectIdent("task binding")
              if (name == "_" || bound(name)) fail("P072", "Choose a fresh task binding name", pos)
              Some(name)
            } else None
            if (binding.nonEmpty && current.kind == TokenKind.Eq) {
              advance()
              steps += Let(binding.get, expr(), at)
              if (!started) static += binding.get
            } else {
              if (binding.nonEmpty) expect(TokenKind.LeftArrow, "'<-' before a task operation")
              val (op, pos) = expectIdent("task operation")
              val (arity, binds) = operations.getOrElse(op,
                fail("P073", s"Unknown task operation '$op'. Use load, lines, save, receive, send or arguments", pos))
              if (binding.nonEmpty != binds)
                fail("P074", if (binds) s"Use 'value <- $op(...)'" else s"Use '$op(...)' without a binding", pos)
              val inputs = parseParenExprList()
              val args = if (op == "lines" && current.kind == TokenKind.LBrace && startsLambdaBlock)
                inputs :+ parseLambdaBlock()
              else inputs
              if (args.length != arity) fail("P075", s"$op expects $arity arguments, got ${args.size}", pos)
              if (Set("load", "save", "lines")(op) && dependsOn(args.head, bound -- static))
                fail("P076", "A resource key must be known before the task starts. Pass it to the job as a parameter", args.head.span)
              started = true
              steps += Operation(binding, op, args, pos)
            }
            bound ++= binding
        }
        skipSemis()
      }
      val close = expect(TokenKind.RBrace, "'}' after job steps")
      // Read the old suffix form only if the block still needs a result.
      val end = if (result.isEmpty && (current.kind == TokenKind.Ident("yield") || current.kind == TokenKind.Ident("fail"))) {
        failing = advance().kind == TokenKind.Ident("fail")
        val value = expr()
        result = Some(value)
        value.span
      } else close.span
      val value = result.orElse(fallback).getOrElse(
        fail("P071", "A job needs a final yield or fail on every path", close.span))
      lower(steps.result(), failing, value, start.merge(end))
    }

    private sealed trait DoStep {
      def span: Span
    }
    private object DoStep {
      final case class Bind(name: String, typeAnn: Option[SurfaceExpr], action: SurfaceExpr, span: Span) extends DoStep
      final case class LetVal(name: String, typeAnn: Option[SurfaceExpr], value: SurfaceExpr, span: Span) extends DoStep
      final case class LetPair(p1: Pattern, p2: Pattern, value: SurfaceExpr, span: Span) extends DoStep
      final case class Early(cond: Option[SurfaceExpr], result: SurfaceExpr, span: Span) extends DoStep
      final case class Action(expr: SurfaceExpr, span: Span) extends DoStep
    }

    /**
     * Parse monadic `do { val x <- act; val y = pureExpr; sideEffect; result }` block
     * and desugar cleanly into `bind` calls and `BlockExpr` local `val`s (0 kernel changes!).
     */
    private var doDepth = 0
    private def parseDoBlock(): SurfaceExpr = {
      doDepth += 1
      try parseDoBody() finally doDepth -= 1
    }

    private def parseDoBody(): SurfaceExpr = {
      val start = advance()
      expect(TokenKind.LBrace, "'{' after 'do'")
      val steps = List.newBuilder[DoStep]
      var finalYield = false
      var fallback: Option[SurfaceExpr] = None
      def pure(value: SurfaceExpr, at: Span): SurfaceExpr =
        SurfaceExpr.CallExpr(SurfaceExpr.VarExpr("pure", at), List(value), at.merge(value.span))
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        if (current.kind.isInstanceOf[TokenKind.Ident] && peek(1).kind == TokenKind.LeftArrow) {
          val (name, at) = expectIdent("binding")
          advance()
          val action = expr()
          steps += DoStep.Bind(name, None, action, at.merge(action.span))
        } else if (current.kind == TokenKind.KwVal) {
          val valTok = advance()
          if (current.kind == TokenKind.LParen) {
            val (p1, p2) = parsePairDestructBinders()
            expect(TokenKind.Eq, "'=' after pair destructuring in 'do' block")
            val rhs = expr()
            steps += DoStep.LetPair(p1, p2, rhs, valTok.span.merge(rhs.span))
          } else {
            val (rawName, _) =
              if (current.kind == TokenKind.Underscore) {
                val u = advance()
                ("_", u.span)
              } else expectIdent("variable name in 'do' block")
            val typeAnn =
              if (current.kind == TokenKind.Colon) {
                advance()
                Some(expr())
              } else None
            if (current.kind == TokenKind.LeftArrow) {
              advance()
              val action = expr()
              steps += DoStep.Bind(rawName, typeAnn, action, valTok.span.merge(action.span))
            } else {
              expect(TokenKind.Eq, "'<-' or '=' after 'val' in 'do' block")
              val rhs = expr()
              steps += DoStep.LetVal(rawName, typeAnn, rhs, valTok.span.merge(rhs.span))
            }
          }
        } else parseExit() match {
          case Some(Exit(Some(cond), value, at)) =>
            steps += DoStep.Early(Some(cond), pure(value, at), at.merge(value.span))
          case Some(Exit(None, value, at)) =>
            skipSemis()
            if (current.kind == TokenKind.RBrace) {
              finalYield = true
              steps += DoStep.Action(pure(value, at), at.merge(value.span))
            } else {
              // Check even unreachable code, but never execute its effects.
              val name = "$yield" + at.start.offset
              val ref = SurfaceExpr.VarExpr(name, at)
              steps += DoStep.LetVal(name, None, value, at.merge(value.span))
              steps += DoStep.Early(None, pure(ref, at), at)
              fallback = Some(ref)
            }
          case None =>
            val e = expr()
            steps += DoStep.Action(e, e.span)
        }
        skipSemis()
      }
      val end = expect(TokenKind.RBrace, "'}' closing 'do' block")
      if (isYield && (!finalYield || doDepth == 1)) {
        if (finalYield) fail("P077", "A block ending in yield already has a result")
        val at = advance().span
        val value = expr()
        steps += DoStep.Action(pure(value, at), at.merge(value.span))
      } else if (!finalYield) {
        fallback.foreach(ref => steps += DoStep.Action(pure(ref, ref.span), end.span))
      }
      val stepList = steps.result()
      if (stepList.isEmpty) {
        fail("P020", "'do' block cannot be empty", start.span.merge(end.span))
      }

      def desugar(rem: List[DoStep], idx: Int): SurfaceExpr = rem match {
        case List(DoStep.Action(finalExpr, _)) =>
          finalExpr
        case List(DoStep.Early(_, _, at)) =>
          fail("P077", "Add a result for the path where the yield condition is false", at)
        case DoStep.Early(cond, value, at) :: rest =>
          val tail = desugar(rest, idx + 1)
          cond match {
            case Some(test) => SurfaceExpr.IfExpr(test, value, tail, at.merge(tail.span))
            case None =>
              // Avoid introducing an impossible equality (true === false)
              // into the scope used to check the unreachable continuation.
              SurfaceExpr.MatchExpr(SurfaceExpr.BoolLitExpr(true, at), None, List(
                MatchCase(Pattern.BoolLit(true, at), value, value.span),
                MatchCase(Pattern.BoolLit(false, at), tail, tail.span)), at.merge(tail.span))
          }
        case List(last) =>
          fail("P021", "Last statement in 'do' block must be an expression (not a 'val' binding)", last.span)
        case DoStep.LetVal(rawName, typeAnn, value, sp) :: rest =>
          val binderName = if (rawName == "_") s"_doLet$idx" else rawName
          val tailExpr = desugar(rest, idx + 1)
          SurfaceExpr.BlockExpr(List(BlockStatement.LocalVal(binderName, typeAnn, value, sp)), tailExpr, sp.merge(tailExpr.span))
        case DoStep.LetPair(p1, p2, value, sp) :: rest =>
          val tailExpr = desugar(rest, idx + 1)
          val pat = Pattern.Ctor(Some("Pair"), "Mk", List(p1, p2), sp)
          SurfaceExpr.MatchExpr(value, None, List(MatchCase(pat, tailExpr, sp.merge(tailExpr.span))), sp.merge(tailExpr.span))
        case DoStep.Bind(rawName, typeAnn, action, sp) :: rest =>
          val binderName = if (rawName == "_") s"_doBind$idx" else rawName
          val tailExpr = desugar(rest, idx + 1)
          val contLam = SurfaceExpr.ArrowExpr(
            List(ParamBinder(binderName, typeAnn, sp)),
            tailExpr,
            alwaysPi = false,
            sp.merge(tailExpr.span)
          )
          SurfaceExpr.CallExpr(SurfaceExpr.VarExpr("bind", sp), List(action, contLam), sp.merge(tailExpr.span))
        case DoStep.Action(action, sp) :: rest =>
          val binderName = s"_doIgnored$idx"
          val tailExpr = desugar(rest, idx + 1)
          val contLam = SurfaceExpr.ArrowExpr(
            List(ParamBinder(binderName, None, sp)),
            tailExpr,
            alwaysPi = false,
            sp.merge(tailExpr.span)
          )
          SurfaceExpr.CallExpr(SurfaceExpr.VarExpr("bind", sp), List(action, contLam), sp.merge(tailExpr.span))
        case Nil =>
          fail("P020", "'do' block cannot be empty", start.span.merge(end.span))
      }

      desugar(stepList, 0)
    }

    private def looksLikeRefinementType(): Boolean = {
      val saved = position
      try {
        if (!current.kind.isInstanceOf[TokenKind.Ident] || peek(1).kind != TokenKind.Colon) return false
        advance(); advance() // ident :
        var depth = 0
        while (current.kind != TokenKind.Eof) {
          current.kind match {
            case TokenKind.LParen | TokenKind.LBracket | TokenKind.LBrace => depth += 1
            case TokenKind.RParen | TokenKind.RBracket => depth -= 1
            case TokenKind.RBrace =>
              if (depth == 0) return false
              depth -= 1
            case TokenKind.Pipe if depth == 0 => return true
            case _ => ()
          }
          advance()
        }
        false
      } finally {
        position = saved
      }
    }

    private def parsePairDestructBinders(): (Pattern, Pattern) = {
      expect(TokenKind.LParen, "'(' in pair destructuring")
      def parseSlot(label: String): Pattern =
        if (current.kind == TokenKind.Underscore) {
          val u = advance()
          Pattern.Wildcard(u.span)
        } else {
          val (n, sp) = expectIdent(label)
          Pattern.Var(n, sp)
        }
      val p1 = parseSlot("first variable in pair destructuring")
      expect(TokenKind.Comma, "',' in pair destructuring 'val (a, b) = ...'")
      val p2 = parseSlot("second variable in pair destructuring")
      expect(TokenKind.RParen, "')' in pair destructuring")
      (p1, p2)
    }

    private sealed trait ParsedBlockItem {
      def span: Span
    }
    private object ParsedBlockItem {
      final case class Stmt(stmt: BlockStatement, span: Span) extends ParsedBlockItem
      final case class PairBind(p1: Pattern, p2: Pattern, value: SurfaceExpr, span: Span) extends ParsedBlockItem
      final case class Expr(expr: SurfaceExpr) extends ParsedBlockItem {
        def span: Span = expr.span
      }
    }

    private def parseBlockExpr(): SurfaceExpr = {
      val start = expect(TokenKind.LBrace, "'{'")
      // Refinement type `{ x: T | P(x) }` (desugars to `Subset[T, (x: T) => P(x)]`)
      if (looksLikeRefinementType()) {
        val (binderName, _) = expectIdent("refinement binder name")
        expect(TokenKind.Colon, "':' in refinement type")
        val baseType = expr()
        expect(TokenKind.Pipe, "'|' in refinement type")
        val predExpr = expr()
        val end = expect(TokenKind.RBrace, "'}' to close refinement type")
        return SurfaceExpr.RefinementExpr(binderName, baseType, predExpr, start.span.merge(end.span))
      }

      parseBlockContents(start)
    }

    private def parseBlockContents(start: Token): SurfaceExpr = {
      val items = List.newBuilder[ParsedBlockItem]
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        if (current.kind == TokenKind.KwVal) {
          val valStart = advance()
          if (current.kind == TokenKind.LParen) {
            val (p1, p2) = parsePairDestructBinders()
            expect(TokenKind.Eq, "'=' after pair destructuring")
            val value = expr()
            items += ParsedBlockItem.PairBind(p1, p2, value, valStart.span.merge(value.span))
          } else {
            val (name, _) = expectIdent("local val name")
            val typeAnn =
              if (current.kind == TokenKind.Colon) {
                advance()
                Some(expr())
              } else None
            expect(TokenKind.Eq, "'=' in local val")
            val value = expr()
            val stmtSpan = valStart.span.merge(value.span)
            val stmt = BlockStatement.LocalVal(name, typeAnn, value, stmtSpan)
            items += ParsedBlockItem.Stmt(stmt, stmtSpan)
          }
        } else if (current.kind == TokenKind.Ident("assert") && peek(1).kind == TokenKind.LParen) {
          val assertStart = advance()
          expect(TokenKind.LParen, "'(' after 'assert'")
          val propExpr = expr()
          val closeParen = expect(TokenKind.RParen, "')' after assert condition")
          val proofOpt = current.kind match {
            case TokenKind.KwBy => Some(parseTacticBlock())
            case TokenKind.Ident("using") =>
              advance()
              Some(parseComparison())
            case _ => None
          }
          val endSp = proofOpt.map(_.span).getOrElse(closeParen.span)
          val stmtSpan = assertStart.span.merge(endSp)
          val stmt = BlockStatement.AssertStmt(propExpr, proofOpt, stmtSpan)
          items += ParsedBlockItem.Stmt(stmt, stmtSpan)
        } else {
          val e = expr()
          items += ParsedBlockItem.Expr(e)
        }
        skipSemis()
      }
      val end = expect(TokenKind.RBrace, "'}'")
      val allItems = items.result()
      allItems match {
        case Nil =>
          fail("P013", "Empty block expression '{}' is not allowed", start.span.merge(end.span))
        case list =>
          val finalExpr = list.last match {
            case ParsedBlockItem.Expr(e) => e
            case ParsedBlockItem.Stmt(BlockStatement.LocalVal(_, _, _, valSpan), _) =>
              fail("P014", "Block must end with a result expression, not a 'val' binding", valSpan)
            case ParsedBlockItem.Stmt(BlockStatement.AssertStmt(_, _, assertSpan), _) =>
              fail("P014", "Block must end with a result expression, not an 'assert' statement", assertSpan)
            case ParsedBlockItem.Stmt(BlockStatement.ExprStmt(e), _) =>
              e
            case ParsedBlockItem.PairBind(_, _, _, pSpan) =>
              fail("P014", "Block must end with a result expression, not a 'val' destructuring", pSpan)
          }

          var curExpr: SurfaceExpr = finalExpr
          var pendingStmts: List[BlockStatement] = Nil
          def flushStmts(): Unit = {
            if (pendingStmts.nonEmpty) {
              curExpr = SurfaceExpr.BlockExpr(pendingStmts, curExpr, start.span.merge(end.span))
              pendingStmts = Nil
            }
          }

          for (item <- list.init.reverse) {
            item match {
              case ParsedBlockItem.Stmt(stmt, _) =>
                pendingStmts = stmt :: pendingStmts
              case ParsedBlockItem.Expr(e) =>
                pendingStmts = BlockStatement.ExprStmt(e) :: pendingStmts
              case ParsedBlockItem.PairBind(p1, p2, rhs, pSpan) =>
                flushStmts()
                val pat = Pattern.Ctor(Some("Pair"), "Mk", List(p1, p2), pSpan)
                curExpr = SurfaceExpr.MatchExpr(
                  rhs,
                  None,
                  List(MatchCase(pat, curExpr, pSpan.merge(curExpr.span))),
                  pSpan.merge(curExpr.span)
                )
            }
          }
          flushStmts()
          curExpr
      }
    }

    private def parseInterpStringParts(raw: String, span: Span): SurfaceExpr.InterpStrExpr = {
      val parts = List.newBuilder[Either[String, SurfaceExpr]]
      val litBuf = new StringBuilder
      var i = 0
      val n = raw.length

      def flushLit(): Unit = {
        if (litBuf.nonEmpty) {
          parts += Left(litBuf.toString)
          litBuf.clear()
        }
      }

      while (i < n) {
        val c = raw.charAt(i)
        if (c == '$') {
          if (i + 1 < n && raw.charAt(i + 1) == '$') {
            litBuf.append('$')
            i += 2
          } else if (i + 1 < n && raw.charAt(i + 1) == '{') {
            flushLit()
            var depth = 1
            var j = i + 2
            while (j < n && depth > 0) {
              if (raw.charAt(j) == '{') depth += 1
              else if (raw.charAt(j) == '}') depth -= 1
              j += 1
            }
            val innerSrc = raw.substring(i + 2, j - 1)
            Parser.parseExprString(span.file, innerSrc, operators, names, inside(span, raw, i + 2)) match {
              case Left(diag) => throw new ParseAbort(diag.copy(span = span))
              case Right(e)   => parts += Right(e)
            }
            i = j
          } else if (i + 1 < n && (raw.charAt(i + 1).isLetter || raw.charAt(i + 1) == '_')) {
            flushLit()
            var j = i + 1
            while (j < n && (raw.charAt(j).isLetterOrDigit || raw.charAt(j) == '_')) j += 1
            val ident = raw.substring(i + 1, j)
            parts += Right(SurfaceExpr.VarExpr(names.global(ident), span))
            i = j
          } else {
            litBuf.append('$')
            i += 1
          }
        } else {
          litBuf.append(c)
          i += 1
        }
      }
      flushLit()
      SurfaceExpr.InterpStrExpr(parts.result(), span)
    }

    private def parseIfExpr(): SurfaceExpr.IfExpr = {
      val start = expect(TokenKind.KwIf, "'if'")
      expect(TokenKind.LParen, "'(' after 'if'")
      val condition = expr()
      expect(TokenKind.RParen, "')' after if condition")
      val thenBranch = expr()
      expect(TokenKind.KwElse, "'else'")
      val elseBranch = expr()
      SurfaceExpr.IfExpr(condition, thenBranch, elseBranch, start.span.merge(elseBranch.span))
    }

    // =========================================================================
    // Tactic Block Grammar: `by { ... }` (100% Brace-Delimited)
    // =========================================================================

    private def parseTacticBlock(): SurfaceExpr.TacticBlockExpr = {
      val start = expect(TokenKind.KwBy, "'by'")
      expect(TokenKind.LBrace, "'{' to open tactic block")
      val tactics = parseTacticsUntil(TokenKind.RBrace)
      val end = expect(TokenKind.RBrace, "'}' to close tactic block")
      SurfaceExpr.TacticBlockExpr(tactics, start.span.merge(end.span))
    }

    /**
     * AI-native declarative verification block:
     *   verify {
     *     use(lemma1, lemma2)
     *     induct(xs)
     *     claim(h: P)
     *   }
     * Automatically finishes remaining goals with `auto_verify(...)` (or reports counterexample E090).
     */
    private def parseVerifyBlock(): SurfaceExpr.TacticBlockExpr = {
      val start = advance() // 'verify'
      expect(TokenKind.LBrace, "'{' after 'verify'")
      val stmts = List.newBuilder[TacticStmt]
      val usedLemmas = List.newBuilder[SurfaceExpr]
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        current.kind match {
          case TokenKind.Ident("use") if peek(1).kind == TokenKind.LParen =>
            advance()
            usedLemmas ++= parseParenExprList()
          case TokenKind.Ident("claim") if peek(1).kind == TokenKind.LParen =>
            val cStart = advance()
            expect(TokenKind.LParen, "'(' for claim")
            val (cName, _) = expectIdent("claim hypothesis name")
            expect(TokenKind.Colon, "':' in claim(name: Prop)")
            val propTy = expr()
            val rp = expect(TokenKind.RParen, "')' for claim")
            val proofBody =
              if (current.kind == TokenKind.LBrace) {
                advance()
                val body = parseTacticsUntil(TokenKind.RBrace)
                expect(TokenKind.RBrace, "'}' closing claim proof block")
                body
              } else {
                List(TacticStmt.AutoVerify(usedLemmas.result(), None, rp.span))
              }
            stmts += TacticStmt.Have(cName, propTy, proofBody, cStart.span.merge(peek(-1).span))
          case TokenKind.Ident("split_on") if peek(1).kind == TokenKind.LParen =>
            val sStart = advance()
            val target = parseSingleParenExpr("split_on")
            stmts += TacticStmt.Cases(target, Some("_splitEq"), Nil, sStart.span.merge(peek(-1).span))
          case _ =>
            stmts += parseTacticStmt()
        }
        skipSemis()
      }
      val end = expect(TokenKind.RBrace, "'}' closing 'verify' block")
      val allStmts = stmts.result() :+ TacticStmt.AllGoals(List(TacticStmt.AutoVerify(usedLemmas.result(), None, end.span)), end.span)
      SurfaceExpr.TacticBlockExpr(allStmts, start.span.merge(end.span))
    }

    private def parseCalcBlock(): SurfaceExpr.CalcExpr = {
      val start = expect(TokenKind.KwCalc, "'calc'")
      expect(TokenKind.LBrace, "'{' to open calc block")
      skipSemis()
      val initialExpr = parseComparison()
      val steps = List.newBuilder[CalcStep]
      skipSemis()
      while (current.kind == TokenKind.EqEqEq) {
        val eqTok = advance()
        val nextRhs = parseComparison()
        val proofExpr = current.kind match {
          case TokenKind.KwBy => parseTacticBlock()
          case TokenKind.Eq =>
            advance()
            parseComparison()
          case TokenKind.Ident("using") =>
            advance()
            parseComparison()
          case TokenKind.LBrace => parseBlockExpr()
          case TokenKind.EqEqEq | TokenKind.RBrace | TokenKind.Semi =>
            SurfaceExpr.VarExpr("refl", eqTok.span)
          case other =>
            fail("P018", s"Expected 'by {{ ... }}', 'using proof', '= proof', or next '===' after calc step, found $other")
        }
        steps += CalcStep(nextRhs, proofExpr, eqTok.span.merge(proofExpr.span))
        skipSemis()
      }
      val end = expect(TokenKind.RBrace, "'}' to close calc block")
      val stepList = steps.result()
      if (stepList.isEmpty) {
        fail("P019", "'calc' block must contain at least one '=== rhs by { ... }' step", start.span.merge(end.span))
      }
      SurfaceExpr.CalcExpr(initialExpr, stepList, start.span.merge(end.span))
    }

    private def parseTacticsUntil(endToken: TokenKind): List[TacticStmt] = {
      val stmts = List.newBuilder[TacticStmt]
      skipSemis()
      while (current.kind != endToken && current.kind != TokenKind.Eof) {
        stmts += parseTacticStmt()
        skipSemis()
      }
      stmts.result()
    }

    private def parseOptionalInTarget(): Option[String] = {
      current.kind match {
        case TokenKind.Ident("in") =>
          advance()
          if (current.kind == TokenKind.Star) {
            advance()
            Some("*")
          } else {
            Some(expectIdent("hypothesis name or '*' after 'in'")._1)
          }
        case _ => None
      }
    }

    private def parseTacticBlockOrSingle(): List[TacticStmt] = {
      if (current.kind == TokenKind.LBrace) {
        advance()
        val inner = parseTacticsUntil(TokenKind.RBrace)
        expect(TokenKind.RBrace, "'}' closing tactic block")
        inner
      } else {
        List(parseTacticStmt())
      }
    }

    private def parseTacticStmt(): TacticStmt = {
      var left = parseAtomicTacticStmt()
      while (current.kind == TokenKind.SeqAll) {
        advance()
        val right = parseAtomicTacticStmt()
        left = TacticStmt.SeqAll(left, right, left.span.merge(right.span))
      }
      left
    }

    private def parseAtomicTacticStmt(): TacticStmt = current.kind match {
      case TokenKind.LBrace =>
        val start = advance()
        val inner = parseTacticsUntil(TokenKind.RBrace)
        val end = expect(TokenKind.RBrace, "'}' closing tactic block")
        TacticStmt.Block(inner, start.span.merge(end.span))

      case TokenKind.KwSorry =>
        val tok = advance()
        TacticStmt.Sorry(tok.span)

      case TokenKind.Hole(name) =>
        val tok = advance()
        TacticStmt.Hole(name, tok.span)

      case TokenKind.Ident(tacticName) =>
        val start = advance()
        tacticName match {
          case "intro" | "intros" =>
            val names =
              if (current.kind == TokenKind.LParen) parseParenIdentList()
              else Nil
            TacticStmt.Intro(names, start.span.merge(peek(-1).span))

          case "exact" =>
            val arg = parseSingleParenExpr("exact")
            TacticStmt.Exact(arg, start.span.merge(peek(-1).span))

          case "apply" =>
            val arg = parseSingleParenExpr("apply")
            TacticStmt.Apply(arg, start.span.merge(peek(-1).span))

          case "refine" =>
            val arg = parseSingleParenExpr("refine")
            TacticStmt.Refine(arg, start.span.merge(peek(-1).span))

          case "refl" | "reflexivity" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.Refl(start.span)

          case "symmetry" | "sym" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.Symmetry(start.span)

          case "trans" | "transitivity" =>
            val mid = parseSingleParenExpr("trans")
            TacticStmt.Trans(mid, start.span.merge(peek(-1).span))

          case "rewrite" =>
            val rules = parseParenExprList()
            if (rules.isEmpty) fail("P015", "'rewrite' requires at least one spec argument", start.span)
            val target = parseOptionalInTarget()
            TacticStmt.Rewrite(rules, reverse = false, target, start.span.merge(peek(-1).span))

          case "rewriteRev" | "rewriteBack" =>
            val rules = parseParenExprList()
            if (rules.isEmpty) fail("P015", "'rewriteRev' requires at least one spec argument", start.span)
            val target = parseOptionalInTarget()
            TacticStmt.Rewrite(rules, reverse = true, target, start.span.merge(peek(-1).span))

          case "congr" | "congruence" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.Congr(start.span)

          case "induction" =>
            val target = parseSingleParenExpr("induction")
            val cases = if (current.kind == TokenKind.LBrace) parseTacticCasesBlock() else Nil
            TacticStmt.Induction(target, cases, start.span.merge(peek(-1).span))

          case "induct" =>
            val target = parseSingleParenExpr("induct")
            TacticStmt.SmartInduction(target, start.span.merge(peek(-1).span))

          case "cases" | "destruct" =>
            expect(TokenKind.LParen, "'(' for cases")
            val target = expr()
            val eqName =
              if (current.kind == TokenKind.Comma) {
                advance()
                Some(expectIdent("equation hypothesis name")._1)
              } else None
            expect(TokenKind.RParen, "')' for cases")
            val cases = if (current.kind == TokenKind.LBrace) parseTacticCasesBlock() else Nil
            TacticStmt.Cases(target, eqName, cases, start.span.merge(peek(-1).span))

          case "by_cases" | "byCases" =>
            expect(TokenKind.LParen, "'(' for by_cases")
            val cond = expr()
            val eqName =
              if (current.kind == TokenKind.Comma) {
                advance()
                Some(expectIdent("equation hypothesis name")._1)
              } else None
            expect(TokenKind.RParen, "')' for by_cases")
            val cases = if (current.kind == TokenKind.LBrace) parseTacticCasesBlock() else Nil
            TacticStmt.ByCases(cond, eqName, cases, start.span.merge(peek(-1).span))

          case "obtain" =>
            val binders = parseParenIdentList()
            if (binders.isEmpty) fail("P015", "'obtain' requires at least one binder name", start.span)
            expect(TokenKind.Eq, "'=' in obtain(x, y) = expr")
            val src = expr()
            TacticStmt.Obtain(binders, src, start.span.merge(src.span))

          case "revert" | "generalize" =>
            val names = parseParenIdentList()
            TacticStmt.Revert(names, start.span.merge(peek(-1).span))

          case "rename" =>
            expect(TokenKind.LParen, "'(' for rename")
            val (oldName, _) = expectIdent("existing hypothesis name")
            expect(TokenKind.Comma, "',' in rename(oldName, newName)")
            val (newName, _) = expectIdent("new hypothesis name")
            val end = expect(TokenKind.RParen, "')' for rename")
            TacticStmt.Rename(oldName, newName, start.span.merge(end.span))

          case "exfalso" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.Exfalso(start.span)

          case "subst" =>
            val hyp = parseSingleParenExpr("subst")
            TacticStmt.Subst(hyp, start.span.merge(peek(-1).span))

          case "specialize" =>
            expect(TokenKind.LParen, "'(' for specialize")
            val (hypName, _) = expectIdent("hypothesis name")
            val args = List.newBuilder[SurfaceExpr]
            while (current.kind == TokenKind.Comma) {
              advance()
              args += expr()
            }
            val end = expect(TokenKind.RParen, "')' for specialize")
            TacticStmt.Specialize(hypName, args.result(), start.span.merge(end.span))

          case "split" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.Split(start.span)

          case "left" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.LeftBranch(start.span)

          case "right" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.RightBranch(start.span)

          case "exists" | "witness" =>
            val witness = parseSingleParenExpr("exists")
            TacticStmt.ExistsWitness(witness, start.span.merge(peek(-1).span))

          case "contradiction" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.Contradiction(start.span)

          case "discriminate" =>
            val hyp =
              if (current.kind == TokenKind.LParen) {
                val args = parseParenExprList()
                args.headOption
              } else None
            TacticStmt.Discriminate(hyp, start.span.merge(peek(-1).span))

          case "injection" =>
            expect(TokenKind.LParen, "'(' for injection")
            val hyp = expr()
            val names = List.newBuilder[String]
            while (current.kind == TokenKind.Comma) {
              advance()
              val (n, _) = expectIdent("injected hypothesis name")
              names += n
            }
            val end = expect(TokenKind.RParen, "')' for injection")
            TacticStmt.Injection(hyp, names.result(), start.span.merge(end.span))

          case "have" =>
            expect(TokenKind.LParen, "'(' for have")
            val (hypName, _) = expectIdent("have hypothesis name")
            expect(TokenKind.Colon, "':' in have(name: Type)")
            val propTy = expr()
            expect(TokenKind.RParen, "')' in have")
            expect(TokenKind.LBrace, "'{' for have proof block")
            val proofBody = parseTacticsUntil(TokenKind.RBrace)
            val end = expect(TokenKind.RBrace, "'}' closing have proof block")
            TacticStmt.Have(hypName, propTy, proofBody, start.span.merge(end.span))

          case "unfold" =>
            expect(TokenKind.LParen, "'(' for unfold")
            val (defName, _) = expectIdent("definition name to unfold")
            val end = expect(TokenKind.RParen, "')' for unfold")
            TacticStmt.Unfold(defName, start.span.merge(end.span))

          case "simp" =>
            val (extras, includeLocals) =
              if (current.kind == TokenKind.LParen) {
                expect(TokenKind.LParen, "'('")
                var inc = false
                val ex = List.newBuilder[SurfaceExpr]
                if (current.kind != TokenKind.RParen) {
                  var more = true
                  while (more) {
                    if (current.kind == TokenKind.Star) {
                      advance()
                      inc = true
                    } else {
                      ex += expr()
                    }
                    if (current.kind == TokenKind.Comma) advance()
                    else more = false
                  }
                }
                expect(TokenKind.RParen, "')'")
                (ex.result(), inc)
              } else (Nil, false)
            val target = parseOptionalInTarget()
            TacticStmt.Simp(extras, includeLocals, target, start.span.merge(peek(-1).span))

          case "arith" | "ring" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.Arith(start.span)

          case "omega" | "lia" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.Omega(start.span, written = true)

          case "cc" | "congruence_closure" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.CongruenceClosure(start.span)

          case "tauto" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.Tauto(start.span)

          case "auto_cases" | "autoCases" =>
            val maxDepth =
              if (current.kind == TokenKind.LParen) {
                expect(TokenKind.LParen, "'('")
                val n = current.kind match {
                  case TokenKind.IntLit(v) => advance(); Some(v)
                  case other               => fail("P015", s"Expected integer depth bound in auto_cases(...), found $other")
                }
                expect(TokenKind.RParen, "')'")
                n
              } else None
            TacticStmt.AutoCases(maxDepth, start.span.merge(peek(-1).span))

          case "auto_verify" | "autoVerify" =>
            val lemmas =
              if (current.kind == TokenKind.LParen) parseParenExprList()
              else Nil
            TacticStmt.AutoVerify(lemmas, None, start.span.merge(peek(-1).span))

          case "try" =>
            val body = parseTacticBlockOrSingle()
            TacticStmt.Try(body, start.span.merge(peek(-1).span))

          case "repeat" =>
            val maxSteps =
              if (current.kind == TokenKind.LParen) {
                expect(TokenKind.LParen, "'('")
                val n = current.kind match {
                  case TokenKind.IntLit(v) => advance(); Some(v)
                  case other               => fail("P015", s"Expected integer iteration bound in repeat(...), found $other")
                }
                expect(TokenKind.RParen, "')'")
                n
              } else None
            val body = parseTacticBlockOrSingle()
            TacticStmt.Repeat(body, maxSteps, start.span.merge(peek(-1).span))

          case "all" | "all_goals" =>
            val body = parseTacticBlockOrSingle()
            TacticStmt.AllGoals(body, start.span.merge(peek(-1).span))

          case "first" =>
            expect(TokenKind.LBrace, "'{' for first { ... | ... }")
            val branches = List.newBuilder[List[TacticStmt]]
            skipSemis()
            while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
              val branch = List.newBuilder[TacticStmt]
              while (current.kind != TokenKind.Pipe && current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
                branch += parseTacticStmt()
                skipSemis()
              }
              val bList = branch.result()
              if (bList.nonEmpty) branches += bList
              if (current.kind == TokenKind.Pipe) {
                advance()
                skipSemis()
              }
            }
            val end = expect(TokenKind.RBrace, "'}' closing first")
            TacticStmt.First(branches.result(), start.span.merge(end.span))

          case "trivial" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.Trivial(start.span)

          case "auto" | "tautic" =>
            val depthOpt =
              if (current.kind == TokenKind.LParen) {
                expect(TokenKind.LParen, "'('")
                val d = current.kind match {
                  case TokenKind.IntLit(v) => advance(); Some(v)
                  case TokenKind.RParen    => None
                  case other               => fail("P015", s"Expected optional integer depth in auto(...), found $other")
                }
                expect(TokenKind.RParen, "')'")
                d
              } else None
            TacticStmt.Auto(depthOpt, start.span.merge(peek(-1).span))

          case "decide" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.Decide(start.span)

          case "assumption" =>
            if (current.kind == TokenKind.LParen) { advance(); expect(TokenKind.RParen, "')'") }
            TacticStmt.Assumption(start.span)

          case unknown =>
            fail("P016", s"Unknown tactic '$unknown'", start.span)
        }

      case TokenKind.KwExists =>
        val start = advance()
        val witness = parseSingleParenExpr("exists")
        TacticStmt.ExistsWitness(witness, start.span.merge(peek(-1).span))

      case other =>
        fail("P017", s"Expected tactic statement, found $other")
    }

    private def parseSingleParenExpr(tacticName: String): SurfaceExpr = {
      expect(TokenKind.LParen, s"'(' for tactic '$tacticName'")
      val arg = expr()
      expect(TokenKind.RParen, s"')' for tactic '$tacticName'")
      arg
    }

    private def parseParenIdentList(): List[String] = {
      expect(TokenKind.LParen, "'('")
      val names = List.newBuilder[String]
      if (current.kind != TokenKind.RParen) {
        var more = true
        while (more) {
          val (n, _) = expectIdent("identifier")
          names += n
          if (current.kind == TokenKind.Comma) advance()
          else more = false
        }
      }
      expect(TokenKind.RParen, "')'")
      names.result()
    }

    private def parseTacticCasesBlock(): List[TacticCaseBranch] = {
      expect(TokenKind.LBrace, "'{' for tactic cases")
      val branches = List.newBuilder[TacticCaseBranch]
      skipSemis()
      while (current.kind != TokenKind.RBrace && current.kind != TokenKind.Eof) {
        val start = expect(TokenKind.KwCase, "'case'")
        val (firstIdent, _) = expectMember("constructor name in tactic case")
        // Allow optional qualified name like `BigUInt.Succ(k, ih)` or unqualified `Succ(k, ih)`
        val ctorName =
          if (current.kind == TokenKind.Dot) {
            advance()
            expectMember("constructor name")._1
          } else firstIdent
        val binders = if (current.kind == TokenKind.LParen) parseParenIdentList() else Nil
        expect(TokenKind.FatArrow, "'=>' in tactic case")
        val body =
          if (current.kind == TokenKind.LBrace) {
            advance()
            val inner = parseTacticsUntil(TokenKind.RBrace)
            expect(TokenKind.RBrace, "'}' closing tactic case")
            inner
          } else {
            List(parseTacticStmt())
          }
        branches += TacticCaseBranch(ctorName, binders, body, start.span.merge(peek(-1).span))
        skipSemis()
      }
      expect(TokenKind.RBrace, "'}' closing tactic cases")
      branches.result()
    }
  }
}
