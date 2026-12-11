package tautic.backend

import scala.collection.mutable
import tautic.extract.*
import tautic.kernel.{StrPrimOp, ZPrimOp}

/**
 * Self-contained C11 native backend for Tautic (`tautic compile --backend native|c`).
 *
 * Compiles any proof-erased `ExtractedModule` into a single dependency-free C11 file
 * with tagged algebraic data types, lifted closures, full `Z`/`String` primitives, and
 * a native `AppIO` runtime (`printLine`, `readLine`, `readFile`, `writeFile`, `getArgs`).
 */
object CNativeEmitter {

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
    for (c <- s) c match {
      case '\\' => sb.append("\\\\")
      case '"'  => sb.append("\\\"")
      case '\n' => sb.append("\\n")
      case '\r' => sb.append("\\r")
      case '\t' => sb.append("\\t")
      case ch if ch < 32 || ch > 126 => sb.append(f"\\x${ch.toInt}%02x")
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
    val appPureTag = tagOf("AppIO", "Pure")
    val appPrintTag = tagOf("AppIO", "PrintLine")
    val appReadLineTag = tagOf("AppIO", "ReadLine")
    val appReadFileTag = tagOf("AppIO", "ReadFile")
    val appWriteFileTag = tagOf("AppIO", "WriteFile")
    val appGetArgsTag = tagOf("AppIO", "GetArgs")

    val defArity: Map[String, Int] = module.defDecls.map(d => d.name -> d.valueParams.length).toMap

    val liftedFns = new StringBuilder()
    var lamCounter = 0
    var tmpCounter = 0
    def freshTmp(prefix: String): String = { tmpCounter += 1; s"${prefix}_$tmpCounter" }

    def freeVars(e: ExtractedExpr, bound: Set[String]): List[String] = {
      val acc = mutable.LinkedHashSet.empty[String]
      def go(expr: ExtractedExpr, b: Set[String]): Unit = expr match {
        case ExtractedExpr.EVar(n) => if (!b.contains(n)) acc += n
        case ExtractedExpr.EZOp(_, as) => as.foreach(go(_, b))
        case ExtractedExpr.EStrOp(_, as) => as.foreach(go(_, b))
        case ExtractedExpr.ECtor(_, _, _, as) => as.foreach(go(_, b))
        case ExtractedExpr.ELam(p, _, body) => go(body, b + p)
        case ExtractedExpr.EApp(f, a) => go(f, b); go(a, b)
        case ExtractedExpr.ELet(n, v, body) => go(v, b); go(body, b + n)
        case ExtractedExpr.EMatch(_, s, brs) =>
          go(s, b)
          brs.foreach { case (_, fs, body) => go(body, b ++ fs) }
        case _ => ()
      }
      go(e, bound)
      acc.toList
    }

    def splitApps(e: ExtractedExpr): (ExtractedExpr, List[ExtractedExpr]) = {
      val args = mutable.ListBuffer.empty[ExtractedExpr]
      var cur = e
      while (cur.isInstanceOf[ExtractedExpr.EApp]) {
        cur match {
          case ExtractedExpr.EApp(f, a) => args.prepend(a); cur = f
          case _                        => ()
        }
      }
      (cur, args.toList)
    }

    // Emits statements into `out` and returns the C expression name holding the result `taut_val_t`
    def emitExpr(expr: ExtractedExpr, envMap: Map[String, String], out: StringBuilder, indent: String): String = expr match {
      case ExtractedExpr.EUnit => "taut_unit()"
      case ExtractedExpr.EZLit(v) => s"taut_int(${v.toLong}LL)"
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
          case ZPrimOp.Neg => s"taut_int(-(${ev(0)}.i))"
          case ZPrimOp.Add => s"taut_int(${ev(0)}.i + ${ev(1)}.i)"
          case ZPrimOp.Sub => s"taut_int(${ev(0)}.i - ${ev(1)}.i)"
          case ZPrimOp.Mul => s"taut_int(${ev(0)}.i * ${ev(1)}.i)"
          case ZPrimOp.Div => s"taut_z_div(${ev(0)}, ${ev(1)})"
          case ZPrimOp.Rem => s"taut_z_rem(${ev(0)}, ${ev(1)})"
          case ZPrimOp.Mod => s"taut_z_mod(${ev(0)}, ${ev(1)})"
          case ZPrimOp.Eq  => s"taut_bool(${ev(0)}.i == ${ev(1)}.i)"
          case ZPrimOp.Lt  => s"taut_bool(${ev(0)}.i < ${ev(1)}.i)"
          case ZPrimOp.Le  => s"taut_bool(${ev(0)}.i <= ${ev(1)}.i)"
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

    val hasMain = module.defDecls.exists(_.name == "main")
    val mainDeclOpt = module.defDecls.find(_.name == "main")
    val mainIsAppIO = mainDeclOpt.exists { d =>
      d.returnType match {
        case ExtractedType.TInd("AppIO", _) => true
        case _                              => false
      }
    }

    val mainEntry =
      if (hasMain && mainIsAppIO) {
        """int main(int argc, char** argv) {
          |  taut_val_t prog = taut_def_t_main();
          |  taut_run_appio(prog, argc, argv);
          |  return 0;
          |}
          |""".stripMargin
      } else if (hasMain) {
        """int main(int argc, char** argv) {
          |  (void)argc; (void)argv;
          |  taut_val_t res = taut_def_t_main();
          |  taut_print_val(res);
          |  putchar('\n');
          |  return 0;
          |}
          |""".stripMargin
      } else {
        """int main(void) {
          |  printf("Tautic native module compiled cleanly (0 axioms).\n");
          |  return 0;
          |}
          |""".stripMargin
      }

    val runtimeHeader =
      """static taut_val_t taut_unit(void) {
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_UNIT; return v;
        |}
        |static taut_val_t taut_int(int64_t n) {
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_INT; v.i = n; return v;
        |}
        |static taut_val_t taut_str(const char* s) {
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_STR; v.s = s ? s : ""; return v;
        |}
        |static taut_val_t taut_ctor0(int tag) {
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_CTOR; v.tag = tag; return v;
        |}
        |static taut_val_t taut_ctor(int tag, int arity, taut_val_t* fields) {
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_CTOR; v.tag = tag; v.arity = arity;
        |  if (arity > 0) {
        |    v.fields = (taut_val_t*)malloc(sizeof(taut_val_t) * (size_t)arity);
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
        |  taut_clo_t* c = (taut_clo_t*)calloc(1, sizeof(taut_clo_t));
        |  c->fn = fn; c->arity = arity; c->env_len = env_len;
        |  if (env_len > 0 && env) {
        |    c->env = (taut_val_t*)malloc(sizeof(taut_val_t) * (size_t)env_len);
        |    memcpy(c->env, env, sizeof(taut_val_t) * (size_t)env_len);
        |  }
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_CLO; v.clo = c; return v;
        |}
        |static taut_val_t taut_apply(taut_val_t fnv, taut_val_t arg) {
        |  if (fnv.kind != TAUT_K_CLO || !fnv.clo) return taut_panic("Cannot apply non-closure");
        |  taut_clo_t* c = fnv.clo;
        |  int next_len = c->applied_len + 1;
        |  taut_val_t* args = (taut_val_t*)malloc(sizeof(taut_val_t) * (size_t)next_len);
        |  if (c->applied_len > 0) memcpy(args, c->applied, sizeof(taut_val_t) * (size_t)c->applied_len);
        |  args[c->applied_len] = arg;
        |  if (next_len == c->arity) {
        |    taut_val_t r = c->fn(c->env, args);
        |    free(args);
        |    return r;
        |  }
        |  taut_clo_t* nc = (taut_clo_t*)calloc(1, sizeof(taut_clo_t));
        |  nc->fn = c->fn; nc->env = c->env; nc->env_len = c->env_len;
        |  nc->applied = args; nc->applied_len = next_len; nc->arity = c->arity;
        |  taut_val_t v; memset(&v, 0, sizeof(v)); v.kind = TAUT_K_CLO; v.clo = nc; return v;
        |}
        |static taut_val_t taut_z_div(taut_val_t a, taut_val_t b) { return taut_int(b.i == 0 ? 0 : a.i / b.i); }
        |static taut_val_t taut_z_rem(taut_val_t a, taut_val_t b) { return taut_int(b.i == 0 ? 0 : a.i % b.i); }
        |static taut_val_t taut_z_mod(taut_val_t a, taut_val_t b) {
        |  if (b.i == 0) return taut_int(0);
        |  int64_t r = a.i % b.i;
        |  int64_t abs_b = b.i < 0 ? -b.i : b.i;
        |  return taut_int(r < 0 ? r + abs_b : r);
        |}
        |static taut_val_t taut_str_concat(taut_val_t a, taut_val_t b) {
        |  size_t la = strlen(a.s), lb = strlen(b.s);
        |  char* buf = (char*)malloc(la + lb + 1);
        |  memcpy(buf, a.s, la); memcpy(buf + la, b.s, lb + 1);
        |  return taut_str(buf);
        |}
        |static taut_val_t taut_str_len(taut_val_t a) { return taut_int((int64_t)strlen(a.s)); }
        |static taut_val_t taut_str_eq(taut_val_t a, taut_val_t b) { return taut_bool(strcmp(a.s, b.s) == 0); }
        |static taut_val_t taut_str_contains(taut_val_t a, taut_val_t b) { return taut_bool(strstr(a.s, b.s) != NULL); }
        |static taut_val_t taut_str_starts_with(taut_val_t a, taut_val_t b) {
        |  size_t lb = strlen(b.s); return taut_bool(strncmp(a.s, b.s, lb) == 0);
        |}
        |static taut_val_t taut_str_index_of(taut_val_t a, taut_val_t b) {
        |  const char* p = strstr(a.s, b.s);
        |  return taut_int(p ? (int64_t)(p - a.s) : -1);
        |}
        |static taut_val_t taut_str_slice(taut_val_t a, taut_val_t st, taut_val_t en) {
        |  int64_t len = (int64_t)strlen(a.s);
        |  int64_t s = st.i < 0 ? 0 : (st.i > len ? len : st.i);
        |  int64_t e = en.i < s ? s : (en.i > len ? len : en.i);
        |  size_t n = (size_t)(e - s);
        |  char* buf = (char*)malloc(n + 1);
        |  memcpy(buf, a.s + s, n); buf[n] = '\0';
        |  return taut_str(buf);
        |}
        |static taut_val_t taut_str_from_z(taut_val_t n) {
        |  char* buf = (char*)malloc(32);
        |  snprintf(buf, 32, "%lld", (long long)n.i);
        |  return taut_str(buf);
        |}
        |static taut_val_t taut_str_is_z(taut_val_t a) {
        |  const char* p = a.s; while (*p && isspace((unsigned char)*p)) p++;
        |  if (!*p) return taut_bool(0);
        |  char* end = NULL; (void)strtoll(p, &end, 10);
        |  while (end && *end && isspace((unsigned char)*end)) end++;
        |  return taut_bool(end && *end == '\0');
        |}
        |static taut_val_t taut_str_to_z(taut_val_t a) {
        |  return taut_int((int64_t)strtoll(a.s, NULL, 10));
        |}
        |static taut_val_t taut_str_trim(taut_val_t a) {
        |  const char* s = a.s; while (*s && isspace((unsigned char)*s)) s++;
        |  size_t len = strlen(s);
        |  while (len > 0 && isspace((unsigned char)s[len - 1])) len--;
        |  char* buf = (char*)malloc(len + 1);
        |  memcpy(buf, s, len); buf[len] = '\0';
        |  return taut_str(buf);
        |}
        |static taut_val_t taut_str_replace(taut_val_t a, taut_val_t oldv, taut_val_t repv) {
        |  size_t ol = strlen(oldv.s), rl = strlen(repv.s);
        |  if (ol == 0) return a;
        |  size_t count = 0; const char* p = a.s;
        |  while ((p = strstr(p, oldv.s)) != NULL) { count++; p += ol; }
        |  size_t out_len = strlen(a.s) + count * (rl - ol);
        |  char* buf = (char*)malloc(out_len + 1);
        |  char* dst = buf; p = a.s;
        |  const char* hit;
        |  while ((hit = strstr(p, oldv.s)) != NULL) {
        |    size_t chunk = (size_t)(hit - p);
        |    memcpy(dst, p, chunk); dst += chunk;
        |    memcpy(dst, repv.s, rl); dst += rl;
        |    p = hit + ol;
        |  }
        |  strcpy(dst, p);
        |  return taut_str(buf);
        |}
        |static void taut_print_val(taut_val_t v) {
        |  if (v.kind == TAUT_K_INT) printf("%lld", (long long)v.i);
        |  else if (v.kind == TAUT_K_STR) printf("%s", v.s);
        |  else if (v.kind == TAUT_K_CTOR && v.tag == TAUT_TAG_BOOL_TRUE) printf("true");
        |  else if (v.kind == TAUT_K_CTOR && v.tag == TAUT_TAG_BOOL_FALSE) printf("false");
        |  else printf("<value:%d>", v.tag);
        |}
        |static taut_val_t taut_run_appio(taut_val_t io, int argc, char** argv) {
        |  while (1) {
        |    if (io.kind != TAUT_K_CTOR) return io;
        |    if (io.tag == TAUT_TAG_APPIO_PURE) return io.arity > 0 ? io.fields[0] : taut_unit();
        |    if (io.tag == TAUT_TAG_APPIO_PRINT) {
        |      printf("%s\n", io.fields[0].s);
        |      io = taut_apply(io.fields[1], taut_unit());
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_APPIO_READLN) {
        |      char buf[4096];
        |      taut_val_t line = taut_str("");
        |      if (fgets(buf, sizeof(buf), stdin)) {
        |        size_t n = strlen(buf); while (n > 0 && (buf[n-1] == '\n' || buf[n-1] == '\r')) buf[--n] = '\0';
        |        char* cp = (char*)malloc(n + 1); memcpy(cp, buf, n + 1); line = taut_str(cp);
        |      }
        |      io = taut_apply(io.fields[0], line);
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_APPIO_READF) {
        |      FILE* f = fopen(io.fields[0].s, "rb");
        |      taut_val_t opt;
        |      if (!f) {
        |        opt = taut_ctor0(TAUT_TAG_OPT_NONE);
        |      } else {
        |        fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
        |        char* buf = (char*)malloc((size_t)(sz > 0 ? sz : 0) + 1);
        |        size_t rd = sz > 0 ? fread(buf, 1, (size_t)sz, f) : 0; buf[rd] = '\0'; fclose(f);
        |        taut_val_t flds[1] = { taut_str(buf) };
        |        opt = taut_ctor(TAUT_TAG_OPT_SOME, 1, flds);
        |      }
        |      io = taut_apply(io.fields[1], opt);
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_APPIO_WRITEF) {
        |      FILE* f = fopen(io.fields[0].s, "wb");
        |      int ok = 0;
        |      if (f) { fwrite(io.fields[1].s, 1, strlen(io.fields[1].s), f); fclose(f); ok = 1; }
        |      io = taut_apply(io.fields[2], taut_bool(ok));
        |      continue;
        |    }
        |    if (io.tag == TAUT_TAG_APPIO_ARGS) {
        |      taut_val_t acc = taut_ctor0(TAUT_TAG_LIST_NIL);
        |      for (int i = argc - 1; i >= 1; i--) {
        |        taut_val_t pair[2] = { taut_str(argv[i]), acc };
        |        acc = taut_ctor(TAUT_TAG_LIST_CONS, 2, pair);
        |      }
        |      io = taut_apply(io.fields[0], acc);
        |      continue;
        |    }
        |    return io;
        |  }
        |}""".stripMargin

    s"""/* Generated by Tautic Native C11 Backend (module: ${module.moduleName}) */
       |/* Verified properties: ${module.manifest.verifiedProperties.length} | Axioms used: ${module.manifest.axiomsUsed.size} (100% erased at compile time) */
       |#include <stdio.h>
       |#include <stdlib.h>
       |#include <stdint.h>
       |#include <string.h>
       |#include <ctype.h>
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
       |#define TAUT_TAG_APPIO_PRINT   $appPrintTag
       |#define TAUT_TAG_APPIO_READLN  $appReadLineTag
       |#define TAUT_TAG_APPIO_READF   $appReadFileTag
       |#define TAUT_TAG_APPIO_WRITEF  $appWriteFileTag
       |#define TAUT_TAG_APPIO_ARGS    $appGetArgsTag
       |
       |$runtimeHeader
       |
       |/* Forward declarations */
       |${fwdDecls.toString}
       |/* Lifted closures */
       |${liftedFns.toString}
       |/* Definitions */
       |${defImpls.toString}
       |$mainEntry
       |""".stripMargin
  }
}
