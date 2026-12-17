package tautic.kernel

/** Compare the Scala value stack and independently decomposed Scala quotation.
  * Only emits fixed test identifiers. No user source is interpolated.
  */
object LeanStuck {
  import Term.*
  private val nat = Ind("Counter")
  private val z = Ctor("Counter", "Zero")
  private val succ = Ctor("Counter", "Succ")
  private val pair = Ind("Duo")
  private val make = Ctor("Duo", "Make")
  private val env = List(
    IndEntry("Counter", Nil, Nil, Sort.Type(0), List(CtorEntry("Zero", Nil, Nil),
      CtorEntry("Succ", List(Binder("pred", nat)), Nil))),
    IndEntry("Duo", Nil, Nil, Sort.Type(0),
      List(CtorEntry("Make", List(Binder("fst", nat), Binder("snd", nat)), Nil)))
  ).foldLeft(KernelEnv.empty)((e, i) => TypeChecker.checkInductive(e, i).fold(x => sys.error(x.message), identity))

  private def args(xs: List[String]) = xs.foldRight(".nil")((x, tail) => s"(.cons $x $tail)")
  private def node(tag: String, xs: String*): String = s"(.node (.rigid ($tag)) ${args(xs.toList)})"
  private def ind(f: String, xs: List[String]) = s"""(.node (.ind "$f") ${args(xs)})"""
  private def ctor(f: String, c: String, xs: List[String]) = s"""(.node (.ctor "$f" "$c") ${args(xs)})"""
  private def opened(d: Int, k: Int, c: Closure): Value = {
    val vars = List.tabulate(k)(j => Value.VNeutral(NeutralHead.NVar(d + j), Nil))
    NbE.evaluate(env, vars.reverse ::: c.capturedEnv, c.bodyTerm)
  }

  private def value(d: Int, x: Value): String = x match {
    case Value.VInd(f, xs) => ind(f, xs.map(value(d, _)))
    case Value.VCtor(f, c, xs) => ctor(f, c, xs.map(value(d, _)))
    case Value.VLam(_, _, b) => node(".abstraction", value(d+1, opened(d, 1, b)))
    case Value.VPi(_, a, b) => node(".product", value(d, a), value(d+1, opened(d, 1, b)))
    case Value.VNeutral(h, es) => node(".neutral", (head(d, h) :: es.map(frame(d, _)))*)
    case _ => sys.error(s"Unsupported payload $x")
  }

  private def head(d: Int, h: NeutralHead): String = h match {
    case NeutralHead.NVar(l) if l >= 0 && l < d => node(s".variable ${d-l-1}")
    case NeutralHead.NFix(_, k, ty, body) =>
      node(s".fix $k", value(d, ty), value(d+1, opened(d, 1, body)))
    case NeutralHead.NMutualFix(ds, selected) =>
      node(s".mutualFix $selected", ds.map { m =>
        node(s".member ${m.recursiveArgIndex}", value(d, m.fixType),
          value(d+ds.size, opened(d, ds.size, m.bodyClosure)))
      }*)
    case _ => sys.error(s"Unexpected head $h")
  }

  private def frame(d: Int, e: Eliminator): String = e match {
    case Eliminator.EApp(a) => node(".apply", value(d, a))
    case Eliminator.EMatch(f, ps, motive, bs) =>
      val branches = bs.map { b =>
        val n = b.fieldNames.size
        node(s""".branch "${b.constructorName}" $n""",
          value(d+n, opened(d, n, Closure(b.capturedEnv, b.bodyTerm))))
      }
      node(s""".casesOnInd "$f" ${ps.size}""", (ps.map(value(d, _)) ::: value(d, motive) :: branches)*)
  }

  // Syntax path: peel the outermost elimination first, without inspecting values.
  private def stack(t: Term): (String, List[String]) = t match {
    case App(f, x) =>
      val (h, es) = stack(f)
      (h, es :+ node(".apply", term(x)))
    case Match(f, ps, motive, scrut, bs) =>
      val (h, es) = stack(scrut)
      val branches = bs.map(b => node(s""".branch "${b.ctorName}" ${b.arity}""", term(b.body)))
      (h, es :+ node(s""".casesOnInd "$f" ${ps.size}""", (ps.map(term) ::: term(motive) :: branches)*))
    case Var(i) => (node(s".variable $i"), Nil)
    case Fix(_, k, ty, b) => (node(s".fix $k", term(ty), term(b)), Nil)
    case MutualFix(ds, selected) =>
      (node(s".mutualFix $selected", ds.map(m => node(s".member ${m.recArgIdx}", term(m.ty), term(m.body)))*), Nil)
    case _ => sys.error(s"Not a neutral quotation: $t")
  }

  private def term(t: Term): String = t match {
    case Lam(_, _, b) => node(".abstraction", term(b))
    case Pi(_, a, b) => node(".product", term(a), term(b))
    case _ => Term.splitApps(t) match {
      case (Ind(f), xs) => ind(f, xs.map(term))
      case (Ctor(f, c), xs) => ctor(f, c, xs.map(term))
      case _ =>
        val (h, es) = stack(t)
        node(".neutral", (h :: es)*)
    }
  }

  // Serialize the original expression independently from the computed result.
  private def expr(t: Term): String = t match {
    case Ind(f) => s"""(.ind "$f")"""
    case Ctor(f,c) => s"""(.ctor "$f" "$c")"""
    case Var(i) => s"(.var $i)"
    case Pi(_,a,b) => s"(.binder true ${expr(a)} ${expr(b)})"
    case Lam(_,a,b) => s"(.binder false ${expr(a)} ${expr(b)})"
    case App(f,x) => s"(.app ${expr(f)} ${expr(x)})"
    case Let(_,_,x,b) => s"(.letE ${expr(x)} ${expr(b)})"
    case Match(f,ps,m,s,bs) =>
      val branches = bs.map(b => s"""("${b.ctorName}", ${b.arity}, ${expr(b.body)})""").mkString("[", ", ", "]")
      val params = ps.map(expr).mkString("[", ", ", "]")
      s"""(.matchE "$f" ${env.inductives(f).numParams} $params ${expr(m)} ${expr(s)} $branches)"""
    case Fix(_,j,a,b) => s"(.block false 0 [($j, ${expr(a)}, ${expr(b)})])"
    case MutualFix(ds,i) =>
      val defs = ds.map(x => s"(${x.recArgIdx}, ${expr(x.ty)}, ${expr(x.body)})").mkString("[", ", ", "]")
      s"(.block true $i $defs)"
    case _ => sys.error(s"Unsupported execution input $t")
  }

  private def result(v: Value): String = v match {
    case Value.VCtor(f,c,xs) =>
      val children = xs.map(result).mkString("[", ", ", "]")
      s"""(.ctor "$f" "$c" $children)"""
    case _ => sys.error(s"Unexpected residual value $v")
  }

  /** Raw caller inputs, including metadata that no well-typed program should
    * produce. Keep the parameter registry and actual params independent. */
  private def rawCallers(out: StringBuilder): Unit = {
    val zero = NbE.evaluate(env, Nil, z)
    val one = NbE.evaluate(env, Nil, App(succ, z))
    val two = NbE.evaluate(env, Nil, App(succ, App(succ, z)))
    val captures = List(two)
    val context = captures.map(result).mkString("[", ",", "]")
    val budget = 48
    var count = 0
    def record(site: String)(run: NbE.Fuel => Value): Unit = {
      val fuel = new NbE.Fuel(budget)
      val observed = try s"(.ok ${result(run(fuel))})" catch {
        case e: IllegalStateException if e.getMessage.startsWith("Missing match branch") =>
          "(.error .missingBranch)"
        case e: IllegalStateException if e.getMessage.startsWith("Cannot match") =>
          "(.error .notData)"
        case _: IndexOutOfBoundsException => "(.error .badSelector)"
      }
      out.append(s"""def rawSite$count : Caller.Site := $site
theorem raw$count : (rawSite$count.source (Caller.engine $budget)).run $budget =
    some ($observed, ${fuel.remaining}) := by rfl
theorem named$count : Caller.named rawSite$count (Scala.target (Caller.engine $budget))
    (fun body => (do tick; body : Step Value).run $budget = some ($observed, ${fuel.remaining})) := by
  exact (Caller.named_eq _ _ (fun st => st.run $budget = some ($observed, ${fuel.remaining}))).mpr raw$count
""")
      count += 1
    }
    val bs = List(MatchBranch("Other", Nil, z),
      MatchBranch("Make", List("x", "y"), Var(2)), MatchBranch("Make", Nil, z))
    val branches = bs.map(b => BranchClosure(b.ctorName, b.fieldNames, captures, b.body))
    val terms = bs.map { b =>
      val fields = b.fieldNames.map(x => s""""$x"""").mkString("[", ",", "]")
      s"""⟨"${b.ctorName}", $fields, ${expr(b.body)}⟩"""
    }.mkString("[", ",", "]")
    val args = List(zero, one, zero)
    val values = args.map(result).mkString("[", ",", "]")
    val entry = IndEntry("Box", List(Binder("A", nat)), Nil, Sort.Type(0), Nil)
    for ((db, table, params) <- List(
      (env.addInductive(entry), """(fun f => if f == "Box" then some ["A"] else none)""", Nil),
      (env, "(fun _ => none)", List(zero)), (env, "(fun _ => none)", Nil)
    ); (f,c) <- List(("Box","Make"), ("Box","Missing"), ("Duo","Make"))) {
      val ps = params.map(result).mkString("[", ",", "]")
      record(s""".cases $table "Box" $ps ${result(one)} $terms $context "$f" "$c" $values""") { fuel =>
        NbE.applyMatch(db, "Box", params, one, Value.VCtor(f,c,args), branches, fuel)
      }
    }
    val ds = List(MutualFixDef("first", 0, nat, Lam("a", nat, Lam("b", nat, Var(1)))),
      MutualFixDef("second", 1, nat, Lam("a", nat, Lam("b", nat, Var(4)))))
    val defs = ds.map { d =>
      s"""(⟨"${d.name}", ${d.recArgIdx}, ${expr(d.ty)}, ${expr(d.body)}⟩, (.ind "Counter" []))"""
    }.mkString("[", ",", "]")
    for (i <- List(0,1,2)) {
      val head = NeutralHead.NMutualFix(ds.map { d =>
        MutualFixClosure(d.name, d.recArgIdx, NbE.evaluate(env, captures, d.ty), Closure(captures, d.body))
      }, i)
      val v = Value.VNeutral(head, List(Eliminator.EApp(one)))
      record(s".mutual $defs $i $context [.app ${result(one)}] ${result(zero)}") { fuel =>
        NbE.applyValue(env, v, zero, fuel)
      }
    }
    require(count == 12)
    println(s"Exported $count raw caller executions")
  }

  private def executions(out: StringBuilder, programs: List[Term]): Unit = {
    out.append("open Tautic.Control Tautic.Control.Recursive\n")
    for ((t,i) <- programs.zipWithIndex) {
      TypeChecker.infer(env, LocalCtx.empty, t).fold(e => sys.error(e.message), identity)
      val probe = new NbE.Fuel(10000)
      val value = NbE.evaluate(env, Nil, t, probe)
      val used = 10000 - probe.remaining
      out.append(s"def program$i : Expr := ${expr(t)}\n")
      for (extra <- List(0, 1)) {
        val budget = used + extra
        val fuel = new NbE.Fuel(budget)
        val observed = try {
          val actual = NbE.evaluate(env, Nil, t, fuel)
          require(extra == 1 && actual == value && fuel.remaining == 1)
          s"(.ok ${result(actual)})"
        } catch {
          case _: FuelExceededException =>
            require(extra == 0 && fuel.remaining == 0)
            "(.error .exhausted)"
        }
        out.append(s"""theorem eval${i}_$extra : (Caller.engine ($budget+1)).eval [] program$i $budget =
    some ($observed, ${fuel.remaining}) := by
  rw [Caller.recursive_callers, Recursive.reference, ← Scala.all_calls, Scala.target_eq]
  rfl
""")
      }
    }
    rawCallers(out)
    println(s"Exported ${programs.size * 2} executions including exact fuel boundaries")
  }

  def emit(out: StringBuilder): Unit = {
    val ctx = LocalCtx.empty.push("p", pair).push("n", nat)
    val d = ctx.depth
    val locals = NbE.buildEvalEnv(env, ctx)
    def checked(t: Term): Value = {
      TypeChecker.infer(env, ctx, t).fold(e => sys.error(e.message), identity)
      NbE.evaluate(env, locals, t)
    }
    def project(i: Int, name: String) = Match("Duo", Nil, Lam("_", pair, nat), Var(1),
      List(MatchBranch("Make", List(name, "right"), Var(i))))
    val ty = Pi("n", nat, nat)
    def body(self: Int, base: Term) = Lam("n", nat, Match("Counter", Nil, Lam("_", nat, nat), Var(0),
      List(MatchBranch("Zero", Nil, base), MatchBranch("Succ", List("k"), App(Var(self), Var(0))))))
    def fix(name: String, base: Term) = App(Fix(name, 0, ty, body(2, base)), Var(0))
    def mutual(index: Int, base: Term) = App(MutualFix(List(
      MutualFixDef("even", 0, ty, body(2, z)), MutualFixDef("odd", 0, ty, body(3, base))), index), Var(0))
    def nested(i: Int) = Match("Counter", Nil, Lam("_", nat, nat), project(i, "x"),
      List(MatchBranch("Zero", Nil, z), MatchBranch("Succ", List("k"), Var(0))))
    def applied(i: Int) = App(Match("Duo", Nil, Lam("_", pair, ty), Var(1),
      List(MatchBranch("Make", List("left", "right"), Lam("x", nat, Var(i))))), Var(0))
    def choose(index: Int) = apps(Fix("choose", index, Pi("a", nat, ty),
      Lam("a", nat, Lam("b", nat, Var(1)))), List(Var(0), Var(0)))
    val one = App(succ, z)
    val tests = List(
      (project(1, "left"), project(1, "renamed"), true),
      (project(1, "left"), project(0, "left"), false),
      (project(2, "left"), project(2, "renamed"), true),
      (project(2, "left"), project(0, "left"), false),
      (nested(0), nested(0), true),
      (nested(0), nested(1), false),
      (applied(1), applied(1), true),
      (applied(1), applied(2), false),
      (choose(0), choose(1), false),
      (fix("count", z), fix("renamed", z), true),
      (fix("count", z), fix("count", one), false),
      (mutual(0, one), mutual(0, one), true),
      (mutual(0, one), mutual(1, one), false),
      (mutual(0, one), mutual(0, z), false)
    )
    out.append("open Tautic.Dependent.NbE.Stuck\n")
    for (((a,b,expected), i) <- tests.zipWithIndex) {
      val l = checked(a)
      val r = checked(b)
      val result = NbE.areConvertible(env, d, l, r)
      require(result == expected)
      def side(v: Value, id: String): Unit = v match {
        case Value.VNeutral(h, es) =>
          require(es.nonEmpty)
          val (q, fs) = stack(NbE.quote(env, d, v))
          val quoted = fs.foldLeft(s"(.root $q)")((s, e) => s"(.elim $s $e)")
          out.append(s"def h$id : Part := ${head(d,h)}\ndef es$id : List Part := ${es.map(frame(d,_)).mkString("[",",","]")}\n")
          out.append(s"def q$id : Quoted := $quoted\ntheorem read$id : reassemble layout h$id es$id = q$id := by rfl\n")
        case _ => sys.error("Expected a blocked computation")
      }
      side(l, s"L$i")
      side(r, s"R$i")
      out.append(s"""theorem stuck$i : quotedEq 32 64 qL$i qR$i = $result := by
  rw [← readL$i, ← readR$i]
  exact (stuck_agree layout 16 32 64 hL$i hR$i esL$i esR$i (by decide) $result (by decide +kernel)).symm
""")
    }
    def close(t: Term, n: Term) = Let("p", pair, apps(make, List(one, z)), Let("n", nat, n, t))
    val two = App(succ, one)
    executions(out, List(
      App(Lam("x", nat, App(Lam("y", nat, Var(1)), z)), one),
      close(project(1, "first"), z), close(project(0, "first"), z),
      close(project(2, "unused"), two), close(nested(1), one),
      close(fix("walk", one), two), close(choose(1), two),
      close(mutual(0, one), one), close(mutual(0, one), two),
      close(mutual(1, one), two)
    ))
    println(s"Exported ${tests.size} stuck comparisons")
  }
}
