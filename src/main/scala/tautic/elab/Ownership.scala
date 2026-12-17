package tautic.elab

import scala.util.boundary
import scala.util.boundary.break
import tautic.syntax.*
import tautic.syntax.SurfaceExpr.*
import tautic.syntax.BlockStatement.{ExprStmt, LocalVal}
import tautic.util.{Diagnostic, Json, Span}

/** Contracts are checked before registration, then erased to ordinary
  * functions. No ownership marker is trusted by the kernel. */
private[elab] object Ownership {
  val checkedPrefix = "owned:" // ':' is not a surface identifier character
  enum Mode {
    case Owned, Borrowed, Plain
    case Takes(inputs: List[Mode])
    case Observes(inputs: List[Mode])

    def callback: Option[List[Mode]] = this match {
      case Takes(ms) => Some(ms)
      case Observes(ms) => Some(ms)
      case _ => None
    }
  }
  case class Contract(modes: List[Mode]) {
    def restricted: Boolean = transfers || modes.exists(_.callback.nonEmpty)
    def transfers: Boolean = modes.contains(Mode.Owned)
  }
  private def marker(a: SurfaceAnnotation): Boolean = Set("owned", "borrowed", "takes", "observes")(a.name)
  def annotated(decl: TopDecl.DefDecl): Boolean = decl.annotations.exists(marker)
  def error(at: Span, why: String): Diagnostic =
    Diagnostic(Diagnostic.Severity.Error, "E095", why, at)

  def contract(env: ElabEnv, decl: TopDecl.DefDecl): Either[Diagnostic, (TopDecl.DefDecl, Contract)] = boundary {
    def reject(why: String): Nothing = break(Left(error(decl.span, why)))
    val params = decl.valueParams.map(_.name)
    if (params.isEmpty || params.distinct != params || decl.typeParams.exists(t => params.contains(t.name)) || decl.isPartial ||
        decl.isProperty || decl.terminationBy.nonEmpty || decl.requiresClauses.nonEmpty ||
        decl.ensuresClauses.nonEmpty || decl.returnType.isEmpty)
      reject("Ownership contracts need distinct names and an explicit result")
    var modes = Map.empty[String, Mode]
    for (a <- decl.annotations.filter(marker)) {
      val targets = if (a.args.isEmpty) params else a.args.map {
        case VarExpr(n, _) if params.contains(n) => n
        case _ => reject("Expected a parameter name in @" + a.name)
      }
      for (n <- targets) {
        if (modes.contains(n)) reject(s"Duplicate ownership mode for '$n'")
        val mode = a.name match {
          case "owned" => Mode.Owned
          case "borrowed" => Mode.Borrowed
          case kind =>
            decl.valueParams.find(_.name == n).flatMap(_.typeAnnotation) match {
              case Some(ArrowExpr(ps, result, _, _)) if ps.nonEmpty =>
                val inputs = ps.map { p =>
                  p.callbackMode match {
                    case Some("owned") => Mode.Owned
                    case Some("borrowed") => Mode.Borrowed
                    case _ if kind == "takes" => Mode.Owned
                    case _ => Mode.Borrowed
                  }
                }
                if (kind == "takes") {
                  if (!inputs.contains(Mode.Owned)) reject(s"'$n' must take at least one owner")
                  Mode.Takes(inputs)
                } else result match {
                  case VarExpr("BigInt", _) if !inputs.contains(Mode.Owned) => Mode.Observes(inputs)
                  case _ => reject(s"Observer '$n' must borrow all inputs and return BigInt")
                }
              case _ => reject(s"Expected a nonempty callback signature for '$n'")
            }
        }
        modes += n -> mode
      }
    }
    val sig = Contract(params.map(n => modes.getOrElse(n, Mode.Plain)))
    if (!sig.transfers && !sig.modes.contains(Mode.Borrowed))
      reject("A callback contract needs an owner or a loan")
    // The ordinary type checker checks the returned owner or product.
    // Observations deliberately have a scalar codomain.
    if (!sig.transfers && !decl.returnType.exists {
      case VarExpr("BigInt", _) => true
      case _ => false
    }) reject("A borrowed observation must return BigInt")
    if (decl.typeParams.exists(p => p.name == "BigInt" || env.ownership.contains(p.name)))
      reject("Type parameters cannot shadow BigInt or a checked function")
    val inputs = decl.valueParams.filter(p => modes.contains(p.name))
    lower(env, params.toSet, inputs, modes, decl.body).map(body => (decl.copy(body = body), sig))
  }

  def region(env: ElabEnv, locals: Set[String], args: List[SurfaceExpr], at: Span):
      Either[Diagnostic, SurfaceExpr] = args.lastOption match {
    case Some(ArrowExpr(bs, body, false, _)) if bs.nonEmpty && args.size == bs.size + 1 =>
      val values = args.init
      val names = bs.map(_.name)
      if (names.distinct != names) Left(error(at, "Each owner needs a fresh name"))
      else if (values.zipWithIndex.exists { (v, i) => Aliases.references(v, names.take(i).toSet) })
        Left(error(at, "An owner would shadow a later input"))
      else lower(env, locals, bs, names.map(_ -> Mode.Owned).toMap, body).map { checked =>
        BlockExpr(bs.zip(values).map { (b, v) => LocalVal(b.name, b.typeAnnotation, v, b.span) }, checked, at)
      }
    case _ => Left(error(at, "Expected one owner binder per input"))
  }

  private def lower(env: ElabEnv, locals: Set[String], binders: List[ParamBinder],
      modes: Map[String, Mode], body: SurfaceExpr): Either[Diagnostic, SurfaceExpr] = boundary {
    def reject(at: Span, why: String): Nothing = break(Left(error(at, why)))
    val loans = modes.collect { case (n, Mode.Borrowed) => n }.toSet
    val owners = modes.collect { case (n, Mode.Owned) => n }.toSet
    val callbacks: Map[String, Contract] = modes.flatMap { (name, mode) =>
      mode.callback.map(ms => name -> Contract(ms))
    }
    val observers = Set("strLen", "strToBigInt", "strIsBigInt").filterNot(env.kernelEnv.contains)
    val protectedNames = env.ownership.keySet ++ observers
    def checkBindings(t: Any, reserved: Set[String]): Unit = t match {
      case LocalVal(n, _, _, at) if reserved(n) => reject(at, s"Shadowed ownership operation '$n'")
      case Pattern.Var(n, at) if reserved(n) => reject(at, s"Shadowed ownership operation '$n'")
      case p: ParamBinder if reserved(p.name) => reject(p.span, "Shadowed ownership operation")
      case p: Product => p.productIterator.foreach(checkBindings(_, reserved))
      case _ => ()
    }
    checkBindings(binders, protectedNames)
    checkBindings(body, protectedNames ++ callbacks.keySet)
    def forbid(t: Any, names: Set[String]): Unit = t match {
      case VarExpr(n, at) if names(n) || callbacks.contains(n) => reject(at, s"Illegal alias, capture or use after move of '$n'")
      case Pattern.Var(n, at) if names(n) => reject(at, s"Pattern shadows '$n'")
      case p: Product => p.productIterator.foreach(child => forbid(child, names))
      case _ => ()
    }
    def signature(n: String) = callbacks.get(n).orElse(env.ownership.get(n).filter(_ => !locals(n)))
    object Ref {
      def unapply(e: SurfaceExpr): Option[String] = e match {
        case VarExpr(n, _) => Some(n)
        case TypeAppExpr(VarExpr(n, _), _, _) => Some(n)
        case _ => None
      }
    }
    def checkedRef(e: SurfaceExpr, name: String): SurfaceExpr = {
      def rename(v: VarExpr): SurfaceExpr =
        if (callbacks.contains(name) || !signature(name).exists(_.restricted)) v
        else VarExpr(checkedPrefix + name, v.span)
      e match {
        case v: VarExpr => rename(v)
        case TypeAppExpr(v: VarExpr, types, at) =>
          if (callbacks.contains(name) || types.length != env.implicitParamCounts.getOrElse(name, 0))
            reject(at, "Expected exactly the declared type arguments of a checked function")
          forbid(types, modes.keySet)
          TypeAppExpr(rename(v), types, at)
        case _ => reject(e.span, "Expected a named function")
      }
    }
    // A view can occur directly only at a verified observer's loan position.
    val stringInputs = binders.collect {
      case p if p.typeAnnotation.exists { case VarExpr("String", _) => true; case _ => false } => p.name
    }.toSet
    def observe(t: Any, views: Set[String]): Unit = t match {
      case SelectExpr(VarExpr(v, _), "length", _) if views(v) && stringInputs(v) && !locals("String") => ()
      case CallExpr(VarExpr(f, _), List(VarExpr(v, _)), _) if views(v) && observers(f) && !locals(f) => ()
      case CallExpr(Ref(f), args, at) if signature(f).exists(!_.restricted) =>
        val sig = signature(f).get
        if (args.size != sig.modes.size) reject(at, "Observer arity mismatch")
        args.zip(sig.modes).foreach {
          case (VarExpr(v, _), Mode.Borrowed) if views(v) => ()
          case (arg, _) => observe(arg, views)
        }
      case a: ArrowExpr => forbid(a, views)
      case VarExpr(n, at) if views(n) || callbacks.contains(n) => reject(at, s"View '$n' needs a checked observer")
      case p: Product => p.productIterator.foreach(child => observe(child, views))
      case _ => ()
    }
    case class State(live: Set[String], used: Set[String]) {
      def take(v: VarExpr): State = {
        if (!live(v.name)) reject(v.span, s"'${v.name}' is not a live owner")
        copy(live = live - v.name)
      }
      def complete(at: Span): Unit =
        if (live.nonEmpty) reject(at, "Unreleased owners: " + live.toList.sorted.mkString(", "))
    }
    case class Checked(expr: SurfaceExpr, state: State, moves: Boolean)
    def step(e: SurfaceExpr, st: State): Checked = e match {
      case CallExpr(VarExpr("move", _), List(v: VarExpr), _) => Checked(v, st.take(v), true)
      case CallExpr(VarExpr("borrow", _), List(v: VarExpr, ArrowExpr(List(view), result, false, _)), at) =>
        if (!st.live(v.name) || st.used(view.name)) reject(at, "Expected a live owner and a fresh view")
        forbid(view.typeAnnotation, st.used)
        forbid(result, st.used -- loans)
        observe(result, loans + view.name)
        Checked(BlockExpr(List(LocalVal(view.name, view.typeAnnotation, v, at)),
          AscribeExpr(result, VarExpr("BigInt", at), at), at), st, false)
      case CallExpr(fn @ Ref(n), args, at) if signature(n).isDefined =>
        val sig = signature(n).get
        if (args.length != sig.modes.length) reject(at, s"Wrong number of arguments to '$n'")
        var taken = Set.empty[String]
        var borrowed = Set.empty[String]
        val actual = args.zip(sig.modes).map {
          case (CallExpr(VarExpr("move", _), List(v: VarExpr), _), Mode.Owned) =>
            if (!st.live(v.name) || taken(v.name) || borrowed(v.name))
              reject(v.span, s"Conflicting move of '${v.name}'")
            taken += v.name
            v
          case (CallExpr(VarExpr("borrow", _), List(v: VarExpr), _), Mode.Borrowed) =>
            if (!(st.live(v.name) || loans(v.name)) || taken(v.name))
              reject(v.span, s"Conflicting loan of '${v.name}'")
            borrowed += v.name
            v
          case (arg, mode) if mode.callback.nonEmpty =>
            val expected = mode.callback.get
            arg match {
              case Ref(f) if signature(f).exists(_.modes == expected) => checkedRef(arg, f)
              case ArrowExpr(ps, inner, false, span) if ps.length == expected.length =>
                val names = ps.map(_.name)
                if (names.distinct != names || names.exists(st.used))
                  reject(span, "Expected distinct fresh callback parameters")
                forbid(arg, st.used)
                val checked = lower(env, locals ++ names, ps, names.zip(expected).toMap, inner)
                  .fold(d => break(Left(d)), identity)
                ArrowExpr(ps, checked, false, span)
              case _ => reject(arg.span, s"Expected a checked callback for '$n' with inputs ${expected.mkString(", ")}")
            }
          case (arg, Mode.Plain) => forbid(arg, st.used); arg
          case (arg, mode) =>
            val op = if (mode == Mode.Owned) "move" else "borrow"
            val name = arg match {
              case VarExpr(v, _) => v
              case CallExpr(_, List(VarExpr(v, _)), _) => v
              case _ => "owner"
            }
            val example = s"$op($name)"
            val data = Json.obj("kind" -> Json.Str("argumentMode"), "function" -> Json.Str(n),
              "operation" -> Json.Str(op), "example" -> Json.Str(example))
            break(Left(error(arg.span, s"Expected an explicit $op argument for '$n'").copy(
              hint = Some(s"Use $example with a live owner"), aiPayload = Some(data))))
        }
        Checked(CallExpr(checkedRef(fn, n), actual, at), st.copy(live = st.live -- taken), sig.transfers)
      case _ =>
        forbid(e, st.used -- loans)
        observe(e, loans)
        Checked(e, st, false)
    }
    def finish(e: SurfaceExpr, st: State): SurfaceExpr = e match {
      case BlockExpr(stmts, end, at) =>
        var cur = st
        val checked = stmts.flatMap {
          case ExprStmt(CallExpr(VarExpr("discard", _), List(v: VarExpr), _)) =>
            cur = cur.take(v)
            Nil
          case LocalVal(n, ty, rhs, pos) =>
            if (cur.used(n)) reject(pos, "An owner or loan cannot be shadowed")
            forbid(ty, cur.used)
            val checked = step(rhs, cur)
            if (checked.moves) cur = checked.state.copy(live = checked.state.live + n, used = cur.used + n)
            List(LocalVal(n, ty, checked.expr, pos))
          case other => forbid(other, cur.used); List(other)
        }
        BlockExpr(checked, finish(end, cur), at)
      case IfExpr(cond, yes, no, at) =>
        forbid(cond, st.used -- loans)
        observe(cond, loans)
        IfExpr(cond, finish(yes, st), finish(no, st), at)
      case MatchExpr(scrut, motive, cases, at) =>
        forbid(scrut, st.used)
        forbid(motive, st.used)
        MatchExpr(scrut, motive, cases.map { c =>
          forbid(c.pattern, st.used)
          forbid(c.guard, st.used)
          c.copy(body = finish(c.body, st))
        }, at)
      case CallExpr(VarExpr("release", _), values, at) if values.nonEmpty =>
        values.foldLeft(st) {
          case (cur, v: VarExpr) => cur.take(v)
          case (_, arg) => reject(arg.span, "Only a live owner can be released")
        }.complete(at)
        // Each operand has now been consumed exactly once. Products are
        // a single owner at the call site, with the usual Pair layout.
        values.reduceRight { (head, tail) =>
          CallExpr(SelectExpr(VarExpr("Pair", at), "Mk", at), List(head, tail), at)
        }
      case CallExpr(Ref(n), _, at) if signature(n).exists(_.transfers) =>
        val checked = step(e, st)
        checked.state.complete(at)
        checked.expr
      case _ => reject(e.span, "Expected release or an @owned transfer on every path")
    }
    if (owners.isEmpty) { observe(body, loans); Right(body) }
    else Right(finish(body, State(owners, modes.keySet)))
  }
}
