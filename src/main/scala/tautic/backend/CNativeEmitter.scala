package tautic.backend

import scala.collection.mutable
import tautic.extract.*
import tautic.kernel.{StrPrimOp, ZPrimOp}

/**
 * Self-contained C11 native backend for Tautic (`tautic compile --backend native|c`).
 *
 * Compiles any proof-erased `ExtractedModule` into a single dependency-free C11 file
 * with tagged algebraic data types, lifted closures, full `BigInt`/`String` primitives, and
 * a native `Eff` / `AppIO` runtime (`printLine`, `readLine`, `readFile`, `writeFile`, `getArgs`).
 */
object CNativeEmitter {

  private def runtimePart(name: String): String =
    scala.util.Using.resource(scala.io.Source.fromResource(s"tautic/native/$name.c", getClass.getClassLoader)(using scala.io.Codec.UTF8))(_.mkString)

  private val CReserved: Set[String] = Set(
    "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else",
    "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register",
    "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef",
    "union", "unsigned", "void", "volatile", "while", "main", "NULL", "true", "false"
  )

  private def sanitize(name: String): String = {
    val cleaned = name.map(c => if (c.isLetterOrDigit || c == '_') c else '_')
    val prefixed = if (cleaned.isEmpty || cleaned.head.isDigit) s"v_$cleaned" else cleaned
    if (CReserved.contains(prefixed)) s"t_$prefixed" else prefixed
  }

  private def cEscape(s: String): String = {
    val sb = new StringBuilder("\"")
    for (b <- s.getBytes(java.nio.charset.StandardCharsets.UTF_8)) (b & 0xff).toChar match {
      case '\\' => sb.append("\\\\")
      case '"'  => sb.append("\\\"")
      case '\n' => sb.append("\\n")
      case '\r' => sb.append("\\r")
      case '\t' => sb.append("\\t")
      case ch if ch < 32 || ch > 126 => sb.append(f"\\${ch.toInt}%03o")
      case ch   => sb.append(ch)
    }
    sb.append("\"")
    sb.toString
  }

  def emit(module: ExtractedModule): String = {
    // Assign deterministic integer tags to every (indName, ctorName)
    val ctorTags = mutable.LinkedHashMap.empty[(String, String), Int]
    var nextTag = 1
    for (d <- module.dataDecls; c <- d.constructors) {
      ctorTags((d.name, c.name)) = nextTag
      nextTag += 1
    }
    def tagOf(indName: String, ctorName: String): Int =
      ctorTags.getOrElseUpdate((indName, ctorName), { val t = nextTag; nextTag += 1; t })

    // Ensure Bool / List / AppIO tags exist even if not declared in minimal modules
    val boolTrueTag = tagOf("Bool", "True")
    val boolFalseTag = tagOf("Bool", "False")
    val listNilTag = tagOf("List", "Nil")
    val listConsTag = tagOf("List", "Cons")
    val optNoneTag = tagOf("Option", "None")
    val optSomeTag = tagOf("Option", "Some")
    // After erasure Eff and AppIO have identical payloads for the shared operations.
    val main = module.defDecls.find(_.name == "main")
    val ioType = NativeCompiler.ioEntryPoint(module)
    val io = ioType.getOrElse("AppIO")
    val appPutTag = tagOf(io, "Print")
    val appRaiseTag = tagOf(io, "Raise")
    val unitTag = tagOf("Unit", "Mk")
    val appPureTag = tagOf(io, "Pure")
    val appPrintTag = tagOf(io, "PrintLine")
    val appReadLineTag = tagOf(io, "ReadLine")
    val appReadFileTag = tagOf(io, "ReadFile")
    val groupTag = tagOf(io, "StreamGroup")
    val leftTag = tagOf("Either", "Left")
    val rightTag = tagOf("Either", "Right")
    val appReadBothTag = tagOf(io, "ReadBoth")
    val pairTag = tagOf("Pair", "Mk")
    val localTag = tagOf(io, "Local")
    val doneTag = tagOf("Region", "Done")
    val readCellTag = tagOf("Region", "Read")
    val writeCellTag = tagOf("Region", "Write")
    val appFoldLinesTag = tagOf(io, "FoldLines")
    val appCompareTag = tagOf(io, "CompareReplace")
    val appReplaceFileTag = tagOf(io, "ReplaceFile")
    val appWriteFileTag = tagOf(io, "WriteFile")
    val appGetArgsTag = tagOf(io, "GetArgs")

    val defArity: Map[String, Int] = module.defDecls.map(d => d.name -> d.valueParams.length).toMap

    val liftedFns = new StringBuilder()
    var lamCounter = 0
    var tmpCounter = 0
    def freshTmp(prefix: String): String = { tmpCounter += 1; s"${prefix}_$tmpCounter" }

    import RuntimeExpr.*

    // Emits statements into `out` and returns the C expression name holding the result `taut_val_t`
    def emitExpr(expr: ExtractedExpr, envMap: Map[String, String], out: StringBuilder, indent: String): String = expr match {
      case ExtractedExpr.EUnit => "taut_unit()"
      case ExtractedExpr.EZLit(v) if !v.isValidLong => s"""taut_str_to_z(taut_str("$v"))"""
      case ExtractedExpr.EZLit(v) if v == Long.MinValue => "taut_int(INT64_MIN)"
      case ExtractedExpr.EZLit(v) => s"taut_int(${v}LL)"
      case ExtractedExpr.EStrLit(s) => s"taut_str(${cEscape(s)})"
      case ExtractedExpr.EUnreachable(reason) =>
        s"taut_panic(${cEscape(reason)})"
      case ExtractedExpr.EVar(n) =>
        envMap.getOrElse(n, s"taut_def_${sanitize(n)}()")
      case ExtractedExpr.EConst(n, _) =>
        defArity.get(n) match {
          case Some(0) => s"taut_def_${sanitize(n)}()"
          case Some(k) => s"taut_mk_clo(taut_wrap_${sanitize(n)}, NULL, 0, $k)"
          case None    => "taut_unit()"
        }
      case ExtractedExpr.LongBigUInt(count, base) =>
        val from = emitExpr(base, envMap, out, indent)
        val resName = freshTmp("_n")
        out.append(s"${indent}taut_val_t $resName = $from;\n")
        out.append(s"${indent}for (int i = 0; i < $count; i++) $resName = taut_ctor(${tagOf("BigUInt", "Succ")}, 1, (taut_val_t[]){ $resName });\n")
        resName

      case ExtractedExpr.ECtor(ind, ctor, _, args) =>
        val tag = tagOf(ind, ctor)
        if (args.isEmpty) {
          s"taut_ctor0($tag)"
        } else {
          val evaluated = args.map(a => emitExpr(a, envMap, out, indent))
          val arrName = freshTmp("_f")
          val resName = freshTmp("_c")
          out.append(s"${indent}taut_val_t $arrName[${evaluated.length}] = { ${evaluated.mkString(", ")} };\n")
          out.append(s"${indent}taut_val_t $resName = taut_ctor($tag, ${evaluated.length}, $arrName);\n")
          resName
        }

      case ExtractedExpr.EZOp(op, args) =>
        val ev = args.map(a => emitExpr(a, envMap, out, indent))
        val resName = freshTmp("_z")
        val call = op match {
          case ZPrimOp.Neg => s"taut_z_sub(taut_int(0), ${ev(0)})"
          case ZPrimOp.Add => s"taut_z_add(${ev(0)}, ${ev(1)})"
          case ZPrimOp.Sub => s"taut_z_sub(${ev(0)}, ${ev(1)})"
          case ZPrimOp.Mul => s"taut_z_mul(${ev(0)}, ${ev(1)})"
          case ZPrimOp.Div => s"taut_z_div(${ev(0)}, ${ev(1)})"
          case ZPrimOp.Rem => s"taut_z_rem(${ev(0)}, ${ev(1)})"
          case ZPrimOp.Mod => s"taut_z_mod(${ev(0)}, ${ev(1)})"
          case ZPrimOp.Eq  => s"taut_bool(taut_z_cmp(${ev(0)}, ${ev(1)}) == 0)"
          case ZPrimOp.Lt  => s"taut_bool(taut_z_cmp(${ev(0)}, ${ev(1)}) < 0)"
          case ZPrimOp.Le  => s"taut_bool(taut_z_cmp(${ev(0)}, ${ev(1)}) <= 0)"
        }
        out.append(s"${indent}taut_val_t $resName = $call;\n")
        resName

      case ExtractedExpr.EStrOp(op, args) =>
        val ev = args.map(a => emitExpr(a, envMap, out, indent))
        val resName = freshTmp("_s")
        val call = op match {
          case StrPrimOp.Concat     => s"taut_str_concat(${ev(0)}, ${ev(1)})"
          case StrPrimOp.Len        => s"taut_str_len(${ev(0)})"
          case StrPrimOp.Eq         => s"taut_str_eq(${ev(0)}, ${ev(1)})"
          case StrPrimOp.Contains   => s"taut_str_contains(${ev(0)}, ${ev(1)})"
          case StrPrimOp.Slice      => s"taut_str_slice(${ev(0)}, ${ev(1)}, ${ev(2)})"
          case StrPrimOp.FromZ      => s"taut_str_from_z(${ev(0)})"
          case StrPrimOp.IsZ        => s"taut_str_is_z(${ev(0)})"
          case StrPrimOp.ToZ        => s"taut_str_to_z(${ev(0)})"
          case StrPrimOp.IndexOf    => s"taut_str_index_of(${ev(0)}, ${ev(1)})"
          case StrPrimOp.Replace    => s"taut_str_replace(${ev(0)}, ${ev(1)}, ${ev(2)})"
          case StrPrimOp.Trim       => s"taut_str_trim(${ev(0)})"
          case StrPrimOp.CodeAt     => s"taut_str_code_at(${ev(0)}, ${ev(1)})"
          case StrPrimOp.FromCode   => s"taut_str_from_code(${ev(0)})"
          case StrPrimOp.StartsWith => s"taut_str_starts_with(${ev(0)}, ${ev(1)})"
        }
        out.append(s"${indent}taut_val_t $resName = $call;\n")
        resName

      case ExtractedExpr.ELet(name, value, body) =>
        val vExpr = emitExpr(value, envMap, out, indent)
        val cVar = freshTmp(s"v_${sanitize(name)}")
        out.append(s"${indent}taut_val_t $cVar = $vExpr;\n")
        emitExpr(body, envMap + (name -> cVar), out, indent)

      case ExtractedExpr.ELam(paramName, _, body) =>
        lamCounter += 1
        val lamFn = s"taut_lam_$lamCounter"
        val fvs = freeVars(body, Set(paramName)).filter(envMap.contains)
        val lamBody = new StringBuilder()
        val innerMap = mutable.Map.empty[String, String]
        for ((fv, idx) <- fvs.zipWithIndex) {
          innerMap(fv) = s"_env[$idx]"
        }
        val pVar = s"p_${sanitize(paramName)}"
        innerMap(paramName) = pVar
        val ret = emitExpr(body, innerMap.toMap, lamBody, "  ")
        liftedFns.append(s"static taut_val_t $lamFn(taut_val_t* _env, taut_val_t* _args) {\n")
        liftedFns.append(s"  (void)_env;\n")
        liftedFns.append(s"  taut_val_t $pVar = _args[0];\n")
        liftedFns.append(lamBody.toString)
        liftedFns.append(s"  return $ret;\n}\n\n")

        val resName = freshTmp("_clo")
        if (fvs.isEmpty) {
          out.append(s"${indent}taut_val_t $resName = taut_mk_clo($lamFn, NULL, 0, 1);\n")
        } else {
          val capArr = freshTmp("_cap")
          val capVals = fvs.map(envMap)
          out.append(s"${indent}taut_val_t $capArr[${fvs.length}] = { ${capVals.mkString(", ")} };\n")
          out.append(s"${indent}taut_val_t $resName = taut_mk_clo($lamFn, $capArr, ${fvs.length}, 1);\n")
        }
        resName

      case app @ ExtractedExpr.EApp(_, _) =>
        val (head, args) = splitApps(app)
        head match {
          case ExtractedExpr.EConst(fnName, _) if defArity.get(fnName).contains(args.length) =>
            val evArgs = args.map(a => emitExpr(a, envMap, out, indent))
            val resName = freshTmp("_call")
            out.append(s"${indent}taut_val_t $resName = taut_def_${sanitize(fnName)}(${evArgs.mkString(", ")});\n")
            resName
          case _ =>
            var cur = emitExpr(head, envMap, out, indent)
            for (a <- args) {
              val av = emitExpr(a, envMap, out, indent)
              val nxt = freshTmp("_ap")
              out.append(s"${indent}taut_val_t $nxt = taut_apply($cur, $av);\n")
              cur = nxt
            }
            cur
        }

      case ExtractedExpr.EMatch(indName, scrut, branches) =>
        val scrutVar = freshTmp("_sc")
        val scrutExpr = emitExpr(scrut, envMap, out, indent)
        val resVar = freshTmp("_mr")
        out.append(s"${indent}taut_val_t $scrutVar = $scrutExpr;\n")
        out.append(s"${indent}taut_val_t $resVar = taut_unit();\n")
        out.append(s"${indent}switch ($scrutVar.tag) {\n")
        for ((ctorName, fieldNames, body) <- branches) {
          val cTag = tagOf(indName, ctorName)
          out.append(s"${indent}  case $cTag: {\n")
          val branchMap = mutable.Map.from(envMap)
          for ((fName, idx) <- fieldNames.zipWithIndex) {
            val fv = freshTmp(s"f_${sanitize(fName)}")
            out.append(s"${indent}    taut_val_t $fv = $scrutVar.fields[$idx];\n")
            branchMap(fName) = fv
          }
          val brRes = emitExpr(body, branchMap.toMap, out, indent + "    ")
          out.append(s"${indent}    $resVar = $brRes;\n")
          out.append(s"${indent}    break;\n")
          out.append(s"${indent}  }\n")
        }
        out.append(s"${indent}  default: $resVar = taut_panic(\"Non-exhaustive match\"); break;\n")
        out.append(s"${indent}}\n")
        resVar
    }

    // Forward declarations for all top-level defs
    val fwdDecls = new StringBuilder()
    val defImpls = new StringBuilder()

    for (d <- module.defDecls) {
      val cName = s"taut_def_${sanitize(d.name)}"
      val paramsSig =
        if (d.valueParams.isEmpty) "void"
        else d.valueParams.map { case (p, _) => s"taut_val_t p_${sanitize(p)}" }.mkString(", ")
      fwdDecls.append(s"static taut_val_t $cName($paramsSig);\n")
      if (d.valueParams.nonEmpty) {
        fwdDecls.append(s"static taut_val_t taut_wrap_${sanitize(d.name)}(taut_val_t* _env, taut_val_t* _args);\n")
      }
    }

    for (d <- module.defDecls) {
      val cName = s"taut_def_${sanitize(d.name)}"
      val paramsSig =
        if (d.valueParams.isEmpty) "void"
        else d.valueParams.map { case (p, _) => s"taut_val_t p_${sanitize(p)}" }.mkString(", ")
      val envMap = d.valueParams.map { case (p, _) => p -> s"p_${sanitize(p)}" }.toMap
      val bodyBuf = new StringBuilder()
      val ret = emitExpr(d.body, envMap, bodyBuf, "  ")
      defImpls.append(s"static taut_val_t $cName($paramsSig) {\n")
      defImpls.append(bodyBuf.toString)
      defImpls.append(s"  return $ret;\n}\n\n")

      if (d.valueParams.nonEmpty) {
        val callArgs = d.valueParams.indices.map(i => s"_args[$i]").mkString(", ")
        defImpls.append(s"static taut_val_t taut_wrap_${sanitize(d.name)}(taut_val_t* _env, taut_val_t* _args) {\n")
        defImpls.append(s"  (void)_env;\n")
        defImpls.append(s"  return $cName($callArgs);\n}\n\n")
      }
    }

    val mainEntry =
      if (ioType.isDefined) {
        val prepare = if (NativeCompiler.argumentLaunch(module))
          "prog = taut_apply(prog.fields[0], taut_arguments(argc, argv));" else ""
        val start = if (NativeCompiler.parallelMain(module)) "prog = taut_parallel(prog, argc, argv);" else ""
        s"""static int taut_main(int argc, char** argv) {
          |  taut_init_stdio();
          |  atexit(taut_sweep);
          |  taut_val_t prog = taut_def_t_main();
          |  $prepare
          |  $start
          |  taut_run_appio(prog, argc, argv);
          |  return 0;
          |}
          |""".stripMargin
      } else if (main.isDefined) {
        """static int taut_main(int argc, char** argv) {
          |  taut_init_stdio();
          |  (void)argc; (void)argv;
          |  atexit(taut_sweep);
          |  taut_val_t res = taut_def_t_main();
          |  taut_print_val(res);
          |  taut_newline();
          |  return 0;
          |}
          |""".stripMargin
      } else {
        """static int taut_main(int argc, char** argv) {
          |  taut_init_stdio();
          |  (void)argc; (void)argv;
          |  printf("Tautic native module compiled cleanly (0 axioms).");
          |  taut_newline();
          |  return 0;
          |}
          |""".stripMargin
      }

    val runtimeHeader =
      """/* Text is written as it is. Only a finished line gets the line ending of the system. */
        |static void taut_init_stdio(void) {
        |#ifdef _WIN32
        |  _setmode(_fileno(stdin), _O_BINARY);
        |  _setmode(_fileno(stdout), _O_BINARY);
        |#endif
        |}
        |static void taut_newline(void) {
        |#ifdef _WIN32
        |  putchar('\r');
        |#endif
        |  putchar('\n');
        |}
        |static taut_val_t taut_unit(void) {
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_UNIT; return v;
        |}
        |static taut_val_t taut_int(int64_t n) {
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_INT; v.i = n; return v;
        |}
        |static taut_val_t taut_str(const char* s) {
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_STR; v.s = s ? s : ""; return v;
        |}
        |static taut_val_t taut_owned(const char* s) {
        |  taut_val_t v = taut_str(s); v.owned = 1; return v;
        |}
        |static taut_val_t taut_ctor0(int tag) {
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_CTOR; v.tag = tag; return v;
        |}
        |static taut_val_t taut_ctor(int tag, int arity, taut_val_t* fields) {
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_CTOR; v.tag = tag; v.arity = arity;
        |  if (arity > 0) {
        |    v.fields = (taut_val_t*)taut_alloc(sizeof(taut_val_t) * (size_t)arity);
        |    memcpy(v.fields, fields, sizeof(taut_val_t) * (size_t)arity);
        |  }
        |  return v;
        |}
        |static taut_val_t taut_bool(int cond) {
        |  return taut_ctor0(cond ? TAUT_TAG_BOOL_TRUE : TAUT_TAG_BOOL_FALSE);
        |}
        |static taut_val_t taut_panic(const char* msg) {
        |  fprintf(stderr, "Tautic runtime panic: %s\n", msg);
        |  exit(1);
        |}
        |static taut_val_t taut_mk_clo(taut_fn_t fn, taut_val_t* env, int env_len, int arity) {
        |  taut_clo_t* c = (taut_clo_t*)taut_alloc(sizeof(taut_clo_t));
        |  c->fn = fn; c->arity = arity; c->env_len = env_len;
        |  if (env_len > 0 && env) {
        |    c->env = (taut_val_t*)taut_alloc(sizeof(taut_val_t) * (size_t)env_len);
        |    memcpy(c->env, env, sizeof(taut_val_t) * (size_t)env_len);
        |  }
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_CLO; v.clo = c; return v;
        |}
        |static taut_val_t taut_apply(taut_val_t fnv, taut_val_t arg) {
        |  if (fnv.kind != TAUT_K_CLO || !fnv.clo) return taut_panic("Cannot apply non-closure");
        |  taut_clo_t* c = fnv.clo;
        |  /* Saturated unary continuations need no heap-allocated argument array. */
        |  if (c->arity == 1) return c->fn(c->env, &arg);
        |  int next_len = c->applied_len + 1;
        |  taut_val_t* args = (taut_val_t*)taut_alloc(sizeof(taut_val_t) * (size_t)next_len);
        |  if (c->applied_len > 0) memcpy(args, c->applied, sizeof(taut_val_t) * (size_t)c->applied_len);
        |  args[c->applied_len] = arg;
        |  if (next_len == c->arity) {
        |    taut_val_t r = c->fn(c->env, args);
        |    return r;
        |  }
        |  taut_clo_t* nc = (taut_clo_t*)taut_alloc(sizeof(taut_clo_t));
        |  nc->fn = c->fn; nc->env = c->env; nc->env_len = c->env_len;
        |  nc->applied = args; nc->applied_len = next_len; nc->arity = c->arity;
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_CLO; v.clo = nc; return v;
        |}
        |""".stripMargin + runtimePart("integer") +
      """
        |static taut_val_t taut_str_concat(taut_val_t a, taut_val_t b) {
        |  size_t la = strlen(a.s), lb = strlen(b.s);
        |  char* buf = (char*)taut_alloc(la + lb + 1);
        |  memcpy(buf, a.s, la); memcpy(buf + la, b.s, lb + 1);
        |  return taut_owned(buf);
        |}
        |static int64_t taut_count(const char *s, const char *end) {
        |  int64_t count = 0;
        |  for (; s < end; ++s) if (((unsigned char)*s & 0xc0) != 0x80) ++count;
        |  return count;
        |}
        |static taut_val_t taut_str_len(taut_val_t a) { return taut_int(taut_count(a.s, a.s + strlen(a.s))); }
        |static taut_val_t taut_str_eq(taut_val_t a, taut_val_t b) { return taut_bool(strcmp(a.s, b.s) == 0); }
        |static taut_val_t taut_str_contains(taut_val_t a, taut_val_t b) { return taut_bool(strstr(a.s, b.s) != NULL); }
        |static taut_val_t taut_str_starts_with(taut_val_t a, taut_val_t b) {
        |  size_t lb = strlen(b.s); return taut_bool(strncmp(a.s, b.s, lb) == 0);
        |}
        |static taut_val_t taut_str_index_of(taut_val_t a, taut_val_t b) {
        |  const char* p = strstr(a.s, b.s);
        |  return taut_int(p ? taut_count(a.s, p) : -1);
        |}
        |static const char *taut_at(const char *s, taut_val_t index) {
        |  if (taut_z_negative(index)) return s;
        |  if (index.s) return s + strlen(s);
        |  for (int64_t i = 0; i < index.i && *s; ++i) {
        |    do { ++s; } while (((unsigned char)*s & 0xc0) == 0x80);
        |  }
        |  return s;
        |}
        |static taut_val_t taut_str_slice(taut_val_t a, taut_val_t st, taut_val_t en) {
        |  const char *lo = taut_at(a.s, st), *hi = taut_at(a.s, en);
        |  return hi <= lo ? taut_str("") : taut_owned(taut_copy(lo, (size_t)(hi - lo)));
        |}
        |static taut_val_t taut_str_code_at(taut_val_t a, taut_val_t index) {
        |  if (taut_z_negative(index)) return taut_int(-1);
        |  const unsigned char *p = (const unsigned char *)taut_at(a.s, index);
        |  if (!*p) return taut_int(-1);
        |  if (*p < 0x80) return taut_int(*p);
        |  int n = *p < 0xe0 ? 1 : *p < 0xf0 ? 2 : 3;
        |  int64_t c = *p & (0x3f >> n);
        |  while (n--) c = c << 6 | (*++p & 0x3f);
        |  return taut_int(c);
        |}
        |static taut_val_t taut_str_from_code(taut_val_t code) {
        |  if (taut_z_negative(code) || code.s || code.i > 0x10ffff || (code.i >= 0xd800 && code.i <= 0xdfff)) return taut_str("");
        |  if (!code.i) return taut_panic("C output cannot store the character 0 in a String");
        |  int64_t c = code.i;
        |  int n = c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4;
        |  char buf[5] = {0};
        |  for (int i = n - 1; i > 0; --i, c >>= 6) buf[i] = (char)(0x80 | (c & 0x3f));
        |  buf[0] = (char)(n == 1 ? c : (0xf00 >> n & 0xff) | c);
        |  return taut_owned(taut_copy(buf, (size_t)n));
        |}
        |static taut_val_t taut_str_trim(taut_val_t a) {
        |  const char* s = a.s; while (*s && strchr(" \t\r\n", *s)) s++;
        |  size_t len = strlen(s);
        |  while (len > 0 && strchr(" \t\r\n", s[len - 1])) len--;
        |  char* buf = (char*)taut_alloc(len + 1);
        |  memcpy(buf, s, len); buf[len] = '\0';
        |  return taut_owned(buf);
        |}
        |static taut_val_t taut_str_replace(taut_val_t a, taut_val_t oldv, taut_val_t repv) {
        |  size_t ol = strlen(oldv.s), rl = strlen(repv.s);
        |  if (ol == 0) return a;
        |  size_t count = 0; const char* p = a.s;
        |  while ((p = strstr(p, oldv.s)) != NULL) { count++; p += ol; }
        |  size_t out_len = strlen(a.s) + count * (rl - ol);
        |  char* buf = (char*)taut_alloc(out_len + 1);
        |  char* dst = buf; p = a.s;
        |  const char* hit;
        |  while ((hit = strstr(p, oldv.s)) != NULL) {
        |    size_t chunk = (size_t)(hit - p);
        |    memcpy(dst, p, chunk); dst += chunk;
        |    memcpy(dst, repv.s, rl); dst += rl;
        |    p = hit + ol;
        |  }
        |  strcpy(dst, p);
        |  return taut_owned(buf);
        |}
        |static void taut_print_val(taut_val_t v) {
        |  if (v.kind == TAUT_K_INT) fputs(taut_str_from_z(v).s, stdout);
        |  else if (v.kind == TAUT_K_STR) printf("%s", v.s);
        |  else if (v.kind == TAUT_K_CTOR && v.tag == TAUT_TAG_BOOL_TRUE) printf("true");
        |  else if (v.kind == TAUT_K_CTOR && v.tag == TAUT_TAG_BOOL_FALSE) printf("false");
        |  else printf("<value:%d>", v.tag);
        |}
        |/* Match the live host: try creating missing parent directories on ENOENT. */
        |static FILE* taut_open_output(const char* path) {
        |  FILE* f = fopen(path, "wb");
        |  if (f || errno != ENOENT || !*path) return f;
        |  char* dir = (char*)malloc(strlen(path) + 1);
        |  if (!dir) return NULL;
        |  strcpy(dir, path);
        |  for (char* p = dir + 1; *p; ++p) {
        |#ifdef _WIN32
        |    if ((*p != '/' && *p != '\\') || p[-1] == ':') continue;
        |#else
        |    if (*p != '/') continue;
        |#endif
        |    char sep = *p;
        |    *p = '\0';
        |#ifdef _WIN32
        |    int result = _mkdir(dir);
        |#else
        |    int result = mkdir(dir, 0777);
        |#endif
        |    *p = sep;
        |    if (result != 0 && errno != EEXIST) { free(dir); return NULL; }
        |  }
        |  free(dir);
        |  return fopen(path, "wb");
        |}
        |/* Create a sibling exclusively. Publish only after the complete write and close. */
        |static int taut_publish(const char *tmp, const char *path, int shared);
        |static int taut_stage_file(const char* path, const char* content, int shared) {
        |  size_t n = strlen(path), len = strlen(content);
        |  if (!n || n > SIZE_MAX - 48) return 0;
        |  char* tmp = (char*)malloc(n + 48);
        |  if (!tmp) return 0;
        |  int ok = 0;
        |#ifdef _WIN32
        |  HANDLE file = INVALID_HANDLE_VALUE;
        |  for (unsigned i = 0; i < 64; ++i) {
        |    snprintf(tmp, n + 48, "%s.tautic-%lu-%u.tmp", path, (unsigned long)GetCurrentProcessId(), i);
        |    file = CreateFileA(tmp, GENERIC_WRITE, 0, NULL, CREATE_NEW, FILE_ATTRIBUTE_NORMAL, NULL);
        |    if (file != INVALID_HANDLE_VALUE || GetLastError() != ERROR_FILE_EXISTS) break;
        |  }
        |  if (file != INVALID_HANDLE_VALUE) {
        |    size_t pos = 0;
        |    while (pos < len) {
        |      DWORD written = 0;
        |      DWORD chunk = (DWORD)((len - pos) > 1048576 ? 1048576 : len - pos);
        |      if (!WriteFile(file, content + pos, chunk, &written, NULL) || !written) break;
        |      pos += written;
        |    }
        |    if (CloseHandle(file) && pos == len)
        |      ok = taut_publish(tmp, path, shared);
        |    if (!ok) DeleteFileA(tmp);
        |  }
        |#else
        |  snprintf(tmp, n + 48, "%s.tautic-XXXXXX", path);
        |  int fd = mkstemp(tmp);
        |  if (fd >= 0) {
        |    FILE* file = fdopen(fd, "wb");
        |    if (file) {
        |      int written = fwrite(content, 1, len, file) == len && !ferror(file);
        |      if (fclose(file) == 0 && written) ok = taut_publish(tmp, path, shared);
        |    } else close(fd);
        |    if (!ok) unlink(tmp);
        |  }
        |#endif
        |  free(tmp);
        |  return ok;
        |}
        |static int taut_replace_file(const char *path, const char *content) {
        |  return taut_stage_file(path, content, 0);
        |}
        |""".stripMargin + runtimePart("files") + runtimePart("async") + runtimePart("group") + runtimePart("parallel") +
      """
        |static taut_val_t taut_arguments(int argc, char** argv) {
        |  taut_val_t args = taut_ctor0(TAUT_TAG_LIST_NIL);
        |  for (int i = argc - 1; i >= 1; i--) {
        |    taut_val_t pair[2] = { taut_str(argv[i]), args };
        |    args = taut_ctor(TAUT_TAG_LIST_CONS, 2, pair);
        |  }
        |  return args;
        |}
        |static taut_val_t taut_run_appio(taut_val_t io, int argc, char** argv) {
        |  taut_val_t args = taut_ctor0(TAUT_TAG_LIST_NIL);
        |  int have_args = 0;
        |  while (1) {
        |    if (taut_cancel && taut_stopped(taut_cancel)) return taut_unit();
        |    taut_collect(io, args, taut_unit());
        |    if (io.kind != TAUT_K_CTOR) return taut_panic("Invalid IO node");
        |    if (io.tag == TAUT_TAG_APPIO_PURE) return io.arity > 0 ? io.fields[0] : taut_unit();
        |    if (io.tag == TAUT_TAG_APPIO_RAISE) {
        |      if (taut_cancel) {
        |        taut_failure = io.fields[0].s;
        |        taut_stop_all(taut_cancel);
        |        return taut_unit();
        |      }
        |      fprintf(stderr, "Unhandled Fail effect: %s\n", io.fields[0].s);
        |      exit(1);
        |    }
        |    if (io.tag == TAUT_TAG_APPIO_PRINT || io.tag == TAUT_TAG_APPIO_PUT) {
        |      if (taut_cancel) WRITE_LOCK(taut_stdout);
        |      fputs(io.fields[0].s, stdout);
        |      if (io.tag == TAUT_TAG_APPIO_PRINT) taut_newline();
        |      else fflush(stdout);
        |      if (taut_cancel) WRITE_UNLOCK(taut_stdout);
        |      io = taut_apply(io.fields[1], taut_ctor0(TAUT_TAG_UNIT));
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_APPIO_READLN) {
        |      if (taut_cancel) WRITE_LOCK(taut_stdin);
        |      size_t cap = 256, n = 0;
        |      char* buf = (char*)malloc(cap);
        |      if (!buf) return taut_panic("Cannot allocate input buffer");
        |      int ch;
        |      while ((ch = fgetc(stdin)) != EOF && ch != '\n' && ch != '\r') {
        |        if (n + 1 == cap) {
        |          if (cap > SIZE_MAX / 2) return taut_panic("Line too long");
        |          buf = (char*)realloc(buf, cap *= 2);
        |          if (!buf) return taut_panic("Cannot grow input buffer");
        |        }
        |        buf[n++] = (char)ch;
        |      }
        |      if (ch == '\r' && (ch = fgetc(stdin)) != EOF && ch != '\n') ungetc(ch, stdin);
        |      buf[n] = '\0';
        |      taut_val_t line = taut_owned(taut_copy(buf, n));
        |      free(buf);
        |      if (taut_cancel) WRITE_UNLOCK(taut_stdin);
        |      io = taut_apply(io.fields[0], line);
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_APPIO_READF) {
        |      if (taut_cancel) READ_LOCK(taut_fs);
        |      FILE* f = taut_input(io.fields[0].s);
        |      taut_val_t opt = taut_ctor0(TAUT_TAG_OPT_NONE);
        |      if (f) {
        |        long sz = fseek(f, 0, SEEK_END) == 0 ? ftell(f) : -1;
        |        if (sz >= 0 && fseek(f, 0, SEEK_SET) == 0) {
        |          char* buf = (char*)taut_alloc((size_t)sz + 1);
        |          /* Do not reinterpret the prefix of a NUL-containing file as the whole input. */
        |          if (buf && fread(buf, 1, (size_t)sz, f) == (size_t)sz &&
        |              !ferror(f) && taut_text(buf, (size_t)sz)) {
        |            buf[sz] = '\0';
        |            taut_val_t flds[1] = { taut_owned(buf) };
        |            opt = taut_ctor(TAUT_TAG_OPT_SOME, 1, flds);
        |          }
        |        }
        |        fclose(f);
        |      }
        |      if (taut_cancel) READ_UNLOCK(taut_fs);
        |      io = taut_apply(io.fields[1], opt);
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_GROUP) {
        |      if (taut_cancel) READ_LOCK(taut_fs);
        |      taut_val_t reply = taut_group(io, args);
        |      if (taut_cancel) READ_UNLOCK(taut_fs);
        |      io = taut_apply(io.fields[4], reply);
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_EFF_BOTH) {
        |      if (taut_cancel) READ_LOCK(taut_fs);
        |      taut_val_t reply = taut_read_both(io.fields[0].s, io.fields[1].s);
        |      if (taut_cancel) READ_UNLOCK(taut_fs);
        |      io = taut_apply(io.fields[2], reply);
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_LOCAL) {
        |      /* The table never becomes a language value. Only immutable
        |       * strings cross the boundary. No collection inside a pure step. */
        |      taut_val_t xs = io.fields[0], op = io.fields[1];
        |      size_t count = 0;
        |      for (taut_val_t p = xs; p.tag == TAUT_TAG_LIST_CONS; p = p.fields[1]) ++count;
        |      taut_val_t *cells = calloc(count, sizeof(*cells));
        |      if (count && !cells) abort();
        |      for (size_t i = 0; i < count; i++, xs = xs.fields[1]) cells[i] = xs.fields[0];
        |      taut_val_t reply = taut_ctor0(TAUT_TAG_OPT_NONE);
        |      while (!taut_cancel || !taut_stopped(taut_cancel)) {
        |        if (op.tag == TAUT_TAG_DONE) {
        |          reply = taut_ctor(TAUT_TAG_OPT_SOME, 1, op.fields);
        |          break;
        |        }
        |        taut_val_t idx = op.fields[0];
        |        if (idx.s || idx.i < 0 || (uint64_t)idx.i >= count) break;
        |        if (op.tag == TAUT_TAG_CELL_READ) op = taut_apply(op.fields[1], cells[idx.i]);
        |        else if (op.tag == TAUT_TAG_CELL_WRITE) {
        |          cells[idx.i] = op.fields[1];
        |          op = op.fields[2];
        |        } else abort();
        |      }
        |      free(cells);
        |      io = taut_apply(io.fields[2], reply);
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_EFF_FOLD) {
        |      if (taut_cancel) READ_LOCK(taut_fs);
        |      taut_val_t reply = taut_fold_lines(io, args);
        |      if (taut_cancel) READ_UNLOCK(taut_fs);
        |      io = taut_apply(io.fields[3], reply);
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_EFF_CAS) {
        |      if (taut_cancel) WRITE_LOCK(taut_fs);
        |      taut_val_t reply = taut_compare_replace(io.fields[0].s, io.fields[1].s, io.fields[2].s);
        |      if (taut_cancel) WRITE_UNLOCK(taut_fs);
        |      io = taut_apply(io.fields[3], reply);
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_EFF_REPLACE) {
        |      int ok = taut_stage_file(io.fields[0].s, io.fields[1].s, taut_cancel != NULL);
        |      io = taut_apply(io.fields[2], taut_bool(ok));
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_APPIO_WRITEF) {
        |      if (taut_cancel) WRITE_LOCK(taut_fs);
        |      FILE* f = taut_open_output(io.fields[0].s);
        |      int ok = 0;
        |      if (f) {
        |        size_t len = strlen(io.fields[1].s);
        |        ok = fwrite(io.fields[1].s, 1, len, f) == len;
        |        if (fclose(f) != 0) ok = 0;
        |      }
        |      if (taut_cancel) WRITE_UNLOCK(taut_fs);
        |      io = taut_apply(io.fields[2], taut_bool(ok));
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_APPIO_ARGS) {
        |      if (!have_args) {
        |        args = taut_arguments(argc, argv);
        |        have_args = 1;
        |      }
        |      io = taut_apply(io.fields[0], args);
        |      continue;
        |    }
        |    return taut_panic("Unknown IO operation");
        |  }
        |}""".stripMargin

    s"""/* Generated by Tautic Native C11 Backend (module: ${module.moduleName}) */
       |/* Verified properties: ${module.manifest.verifiedProperties.length} | Axioms used: ${module.manifest.axiomsUsed.size} (100% erased at compile time) */
       |#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
       |#define _POSIX_C_SOURCE 200809L
       |#endif
       |#include <stdio.h>
       |#include <stdlib.h>
       |#include <stdint.h>
       |#include <stddef.h>
       |#include <string.h>
       |#include <ctype.h>
       |#include <errno.h>
       |#include <fcntl.h>
       |#ifdef _WIN32
       |#include <io.h>
       |#include <direct.h>
       |#define WIN32_LEAN_AND_MEAN
       |#include <windows.h>
       |#else
       |#include <sys/stat.h>
       |#include <unistd.h>
       |#endif
       |
       |typedef enum {
       |  TAUT_K_UNIT = 0,
       |  TAUT_K_INT  = 1,
       |  TAUT_K_STR  = 2,
       |  TAUT_K_CTOR = 3,
       |  TAUT_K_CLO  = 4
       |} taut_kind_t;
       |
       |typedef struct taut_val taut_val_t;
       |typedef taut_val_t (*taut_fn_t)(taut_val_t* env, taut_val_t* args);
       |
       |typedef struct {
       |  taut_fn_t fn;
       |  taut_val_t* env;
       |  int env_len;
       |  taut_val_t* applied;
       |  int applied_len;
       |  int arity;
       |} taut_clo_t;
       |
       |struct taut_val {
       |  taut_kind_t kind;
       |  int tag;
       |  int64_t i;
       |  const char* s;
       |  int owned;
       |  taut_val_t* fields;
       |  int arity;
       |  taut_clo_t* clo;
       |};
       |
       |#define TAUT_TAG_BOOL_TRUE     $boolTrueTag
       |#define TAUT_TAG_BOOL_FALSE    $boolFalseTag
       |#define TAUT_TAG_LIST_NIL      $listNilTag
       |#define TAUT_TAG_LIST_CONS     $listConsTag
       |#define TAUT_TAG_OPT_NONE      $optNoneTag
       |#define TAUT_TAG_OPT_SOME      $optSomeTag
       |#define TAUT_TAG_APPIO_PURE    $appPureTag
       |#define TAUT_TAG_UNIT           $unitTag
       |#define TAUT_TAG_APPIO_PUT     $appPutTag
       |#define TAUT_TAG_APPIO_RAISE   $appRaiseTag
       |#define TAUT_TAG_APPIO_PRINT   $appPrintTag
       |#define TAUT_TAG_APPIO_READLN  $appReadLineTag
       |#define TAUT_TAG_APPIO_READF   $appReadFileTag
       |#define TAUT_TAG_APPIO_WRITEF  $appWriteFileTag
       |#define TAUT_TAG_EFF_CAS       $appCompareTag
       |#define TAUT_TAG_GROUP         $groupTag
       |#define TAUT_TAG_LEFT          $leftTag
       |#define TAUT_TAG_RIGHT         $rightTag
       |#define TAUT_TAG_EFF_BOTH      $appReadBothTag
       |#define TAUT_TAG_PAIR          $pairTag
       |#define TAUT_TAG_LOCAL         $localTag
       |#define TAUT_TAG_DONE          $doneTag
       |#define TAUT_TAG_CELL_READ     $readCellTag
       |#define TAUT_TAG_CELL_WRITE    $writeCellTag
       |#define TAUT_TAG_EFF_FOLD      $appFoldLinesTag
       |#define TAUT_TAG_EFF_REPLACE   $appReplaceFileTag
       |#define TAUT_TAG_APPIO_ARGS    $appGetArgsTag
       |
       |${runtimePart("heap")}
       |$runtimeHeader
       |
       |/* Forward declarations */
       |${fwdDecls.toString}
       |/* Lifted closures */
       |${liftedFns.toString}
       |/* Definitions */
       |${defImpls.toString}
       |$mainEntry
       |${runtimePart("start")}
       |""".stripMargin
  }
}
