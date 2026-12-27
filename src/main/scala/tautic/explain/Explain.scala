package tautic.explain

import java.nio.file.Path
import scala.util.Try
import tautic.ai.{Counterexample, CounterexampleFinder}
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.*
import tautic.lsp.{Comments, ImportCache}
import tautic.syntax.{SurfaceExpr, SurfaceModules, TacticStmt, TopDecl}
import tautic.syntax.SurfaceExpr.*

/** Shows what the properties of a file say, and which mistakes they would let through.
  *
  * Each function is broken on purpose in small ways. A change that every property of the file
  * still accepts is a gap in the specification. A gap is reported only if the kernel accepted
  * proofs of all properties for the changed function and an input shows that the change matters.
  */
object Explain {
  /** A change that no property notices. `now` and `then` are the results at `example`. */
  final case class Gap(change: String, example: List[(String, String)], now: String, `then`: String)
  /** `tried` counts the changes that make a difference. `unknown` of them were neither refuted nor proved. */
  final case class Function(name: String, comment: Option[String], tried: Int, unknown: Int, gaps: List[Gap])
  final case class Property(name: String, comment: Option[String], sentence: String, example: Option[List[(String, String)]])
  final case class Report(lang: Lang, properties: List[Property], functions: List[Function]) {
    private val ja = lang == Lang.Ja
    private def at(values: List[(String, String)]) = values.map((n, v) => s"$n = $v").mkString(", ")

    /** The few lines that `check` adds. Silent if there is nothing to act on. */
    def short: String = functions.filter(_.gaps.nonEmpty).take(3).map { f =>
      val g = f.gaps.head
      val more = f.gaps.size - 1
      val asked = f.comment.flatMap(Japanese.question).filter(_ => Set("true", "false")(g.now))
      def said(value: String) = asked.fold(s" $value ")(_ => Japanese.yes(value == "true"))
      if (ja) s"注意: ${asked.fold(f.name + " ")(q => s"「$q」")}${g.change}間違いをしていても、今の property では見つけられません。\n" +
        s"  たとえば ${Japanese.listing(g.example)} のとき、今の答えは${said(g.now)}ですが、間違えると${said(g.`then`)}になります。" +
        (if (more > 0) s"\n  見つけられない間違いは、ほかにも $more つあります。" else "")
      else s"Note: every property still holds if ${f.name} ${g.change}.\n" +
        s"  Example: at ${at(g.example)} the answer is ${g.now}. The mistake gives ${g.`then`}, and nothing notices." +
        (if (more > 0) s"\n  $more more mistake(s) would go unnoticed." else "")
    }.mkString("\n")

    def property(name: String): Option[String] = properties.find(_.name == name).map { p =>
      val example = p.example match {
        case Some(e) if e.nonEmpty => if (ja) s"\n\nたとえば ${Japanese.listing(e)} のときの話です。" else s"\n\nApplies to, for example: ${at(e)}"
        case Some(_) => ""
        case None => if (ja) "\n\n⚠ この条件に当てはまる例が見つかりませんでした。何も確かめていない主張かもしれません。" else "\n\n⚠ Found no input that meets the conditions"
      }
      val gaps = short
      val checked = functions.filter(_.tried > 0).map { f =>
        val caught = f.tried - f.unknown - f.gaps.size
        if (ja) s"${f.name} をわざと ${f.tried} 通りに間違えて試しました。見つけられたのは $caught、見つけられなかったのは ${f.gaps.size}、判断できなかったのは ${f.unknown} です。"
        else s"${f.name} broken on purpose in ${f.tried} ways: $caught noticed, ${f.gaps.size} not noticed, ${f.unknown} undecided"
      }.mkString("\n\n")
      s"**${p.sentence}**$example${if (gaps.isEmpty) "" else "\n\n⚠ " + gaps.replace("\n", "\n\n")}" +
        (if (checked.isEmpty) "" else s"\n\n*$checked*")
    }
  }

  private val Budget = 5000L
  private val Tests = 3000

  def of(file: String, text: String, paths: List[Path]): Option[Report] = Try {
    val dirs = SurfaceModules.searchPaths(file, paths)
    for {
      module <- SurfaceModules.resolve(file, text, dirs).toOption
      decls <- module.parseAll().toOption
      base = new ImportCache().load(file, module, decls, ElabEnv(searchPaths = dirs).in(module, dirs))
      env <- Elaborator.elaborateDecls(base, decls).toOption
    } yield new Search(text, decls, base, env).report
  }.toOption.flatten

  /** The failed property in words, at the values of its counterexample. */
  def refuted(file: String, text: String, paths: List[Path], offset: Int, values: List[(String, String)]): Option[String] = Try {
    val dirs = SurfaceModules.searchPaths(file, paths)
    for {
      module <- SurfaceModules.resolve(file, text, dirs).toOption
      decls <- module.parseAll().toOption
      p <- flatten(decls).find(d => d.isProperty && d.span.start.offset <= offset && offset <= d.span.end.offset)
    } yield {
      val shown = values.map((n, v) => n -> plain(v))
      if (Lang.of(text) == Lang.Ja) japanese(text, flatten(decls), p).failure(p, shown)
      else new Reading(text, shown.toMap).failure(p)
    }
  }.toOption.flatten

  /** Words for the variables of `p` and for the functions of the file. */
  private[tautic] def japanese(text: String, defs: List[TopDecl.DefDecl], p: TopDecl.DefDecl): Japanese =
    new Japanese(new Reading(text).code, questions(text, defs), p.valueParams.map(_.name).toSet)

  private[tautic] def proofWords(text: String, decls: List[TopDecl], property: String): ProofWords = {
    val lang = Lang.of(text)
    val defs = flatten(decls)
    new ProofWords(text, lang, defs.find(_.name == property).filter(_ => lang == Lang.Ja).map(japanese(text, defs, _)))
  }

  private def questions(text: String, defs: List[TopDecl.DefDecl]): Map[String, String] = defs.filterNot(_.isProperty).flatMap { d =>
    val answers = d.returnType.exists { case VarExpr("Bool", _) => true; case _ => false }
    Comments.above(text, d.span.start.line - 1).filter(_ => answers).flatMap(Japanese.question).map(d.name -> _)
  }.toMap

  private def plain(value: String) = value.replaceAll("(?<=\\d)z\\b", "")

  private def flatten(decls: List[TopDecl]): List[TopDecl.DefDecl] = decls.flatMap {
    case d: TopDecl.DefDecl => List(d)
    case TopDecl.ModuleDecl(_, inner, _) => flatten(inner)
    case _ => Nil
  }

  private def change(decls: List[TopDecl])(f: TopDecl.DefDecl => Option[TopDecl.DefDecl]): List[TopDecl] = decls.flatMap {
    case d: TopDecl.DefDecl => f(d)
    case TopDecl.ModuleDecl(n, inner, s) => List(TopDecl.ModuleDecl(n, change(inner)(f), s))
    case d => List(d)
  }

  private def constants(t: Any): Set[String] = t match {
    case Term.Const(n) => Set(n)
    case p: Product => p.productIterator.flatMap(constants).toSet
    case xs: Iterable[?] => xs.flatMap(constants).toSet
    case _ => Set.empty
  }

  private final class Search(text: String, decls: List[TopDecl], base: ElabEnv, env: ElabEnv) {
    private val lang = Lang.of(text)
    private val ja = lang == Lang.Ja
    private val words = new Reading(text)
    private val deadline = System.currentTimeMillis + Budget
    private val defs = flatten(decls)
    private val properties = defs.filter(p => p.isProperty && !p.isAnonymous)
    private def entry(d: TopDecl.DefDecl): Option[DefEntry] = env.kernelEnv.defs.get(env.names.global(d.name))
    private def comment(d: TopDecl.DefDecl) = Comments.above(text, d.span.start.line - 1)
    private def values(c: Counterexample) = c.bindings.map((n, v) => n -> plain(v))

    private lazy val uses: Map[String, Set[String]] =
      defs.filterNot(_.isProperty).flatMap(entry).map(e => e.name -> constants(e.body)).toMap
    private def reaches(from: Set[String], seen: Set[String] = Set.empty): Set[String] = {
      val next = from -- seen
      if (next.isEmpty) seen else reaches(next.flatMap(n => uses.getOrElse(n, Set.empty)), seen ++ next)
    }

    def report: Report = Report(lang,
      properties.map(p => Property(p.name, comment(p), if (ja) japanese(text, defs, p).statement(p) else words.statement(p), entry(p).flatMap(e => instance(e.ty)))),
      defs.filterNot(d => d.isProperty || d.isPartial).flatMap(function))

    private def falsify(k: KernelEnv, goal: Term) =
      CounterexampleFinder.falsify(k, LocalCtx.empty, goal, Tests, 400L)

    private def binders(t: Term): (List[(String, Term)], Term) = t match {
      case Term.Pi(n, d, c) => val (bs, r) = binders(c); ((n, d) :: bs, r)
      case r => (Nil, r)
    }

    /** Values that meet every condition: a counterexample to "the conditions never hold". */
    private def instance(ty: Term): Option[List[(String, String)]] = {
      val (bs, _) = binders(ty)
      if (bs.isEmpty) Some(Nil)
      else falsify(env.kernelEnv, bs.foldRight(Term.Ind("False"): Term) { case ((n, d), r) => Term.Pi(n, d, r) }).map(values)
    }

    private def function(d: TopDecl.DefDecl): Option[Function] = entry(d).flatMap { e =>
      val related = properties.filter(p => entry(p).exists(q => reaches(constants(q.ty))(e.name)))
      Option.when(related.nonEmpty) {
        val results = mistakes(d).iterator.takeWhile(_ => System.currentTimeMillis < deadline)
          .flatMap((change, body) => judge(d, e, related, change, body)).toList
        Function(d.name, comment(d), results.size, results.count(_ == Verdict.Unknown), results.collect { case Verdict.Missed(g) => g })
      }
    }

    private enum Verdict { case Caught, Unknown; case Missed(gap: Gap) }

    private def judge(d: TopDecl.DefDecl, e: DefEntry, related: List[TopDecl.DefDecl], change: String, body: SurfaceExpr): Option[Verdict] = {
      val broken = Elaborator.elaborateDecls(base, Explain.change(decls)(x =>
        if (x eq d) Some(d.copy(body = body)) else Option.when(!x.isProperty)(x))).toOption
      for {
        env2 <- broken
        entry2 <- env2.kernelEnv.defs.get(e.name)
        difference <- related.flatMap(entry).iterator.flatMap(p => differs(p.ty, e, entry2)).nextOption()
      } yield {
        if (related.flatMap(entry).exists(p => falsify(env2.kernelEnv, p.ty).nonEmpty)) Verdict.Caught
        else if (stillProved(env2)) Verdict.Missed(Gap(change, difference._1, difference._2, difference._3))
        else Verdict.Unknown
      }
    }

    /** Proves every property again, with its own proof or without one. */
    private def stillProved(start: ElabEnv): Boolean = {
      var now = start
      properties.forall { p =>
        val automatic = p.copy(body = TacticBlockExpr(List(TacticStmt.AutoVerify(Nil, None, p.span)), p.span))
        List(p, automatic).iterator.flatMap(q => Elaborator.elaborateDecls(now, List(q)).toOption).nextOption() match {
          case Some(next) =>
            now = next
            next.kernelEnv.defs.get(next.names.global(p.name)).exists(_.axiomsUsed.isEmpty)
          case None => false
        }
      }
    }

    /** Where a property applies the function, an input that tells the two versions apart.
      * The input meets the conditions of the property that do not depend on the function. */
    private def differs(property: Term, e: DefEntry, broken: DefEntry): Option[(List[(String, String)], String, String)] = {
      val (bs, claim) = binders(property)
      val other = e.name + "$broken"
      val (params, result) = binders(e.ty)
      val both = TypeChecker.checkDef(env.kernelEnv, other, e.ty, broken.body).toOption
      val inScope = bs.length
      val calls = (bs.zipWithIndex.flatMap { case ((_, ty), i) => applications(ty, e.name, params.length).map(Term.shift(_, inScope - i)) } ++
        applications(claim, e.name, params.length)).distinct
      for {
        k <- both
        call <- calls.headOption
        args = Term.splitApps(call)._2
        goal = Term.apps(Term.Ind("Eq"), List(Term.substMany(result, args), call, Term.apps(Term.Const(other), args)))
        // Conditions about the function become True, which keeps the variables in place.
        statement = bs.foldRight(goal) { case ((n, ty), r) =>
          Term.Pi(n, if (constants(ty)(e.name)) Term.Ind("True") else ty, r) }
        found <- falsify(k, statement)
        sides = found.evaluatedGoal.split(" === ")
        if sides.length == 2
      } yield (values(found), plain(sides(0)), plain(sides(1)))
    }

    /** Calls outside any inner binder. */
    private def applications(t: Term, name: String, arity: Int): List[Term] = Term.splitApps(t) match {
      case (Term.Const(`name`), args) if args.length == arity => List(t)
      case (_, args) => args.flatMap(applications(_, name, arity)) ++ (t match {
        case Term.ZOp(_, as) => as.flatMap(applications(_, name, arity))
        case Term.Match(_, _, _, s, _) => applications(s, name, arity)
        case _ => Nil
      })
    }

    /** Common slips. The first ones are the most telling. */
    private def mistakes(d: TopDecl.DefDecl): List[(String, SurfaceExpr)] = {
      val asked = comment(d).flatMap(Japanese.question).nonEmpty
      val by = if (asked) "を調べるときに、" else "で、"
      val always = d.returnType.toList.collect { case VarExpr("Bool", s) => s }.flatMap(s => List(true, false).map(b =>
        (if (ja) (if (asked) s"にいつも${Japanese.yes(b)}と答える" else s"がいつも $b を返す") else s"always returns $b") -> BoolLitExpr(b, s)))
      lazy val japanese = Explain.japanese(text, defs, d)
      def told(e: SurfaceExpr) = japanese.clause(e)
      def replace(old: SurfaceExpr, changed: SurfaceExpr) =
        if (ja) by + ((old, changed) match {
          case (BinaryOpExpr("&&", a, b, _), _) if changed eq a => s"「${told(b)}」の確認を書き忘れる"
          case (BinaryOpExpr("&&", a, b, _), _) if changed eq b => s"「${told(a)}」の確認を書き忘れる"
          case _ => s"「${words.code(old)}」を「${words.code(changed)}」と書く"
        }) else s"has `${words.code(changed)}` in place of `${words.code(old)}`"
      def inside(e: SurfaceExpr): List[(String, SurfaceExpr)] = e match {
        case BinaryOpExpr(op, a, b, s) =>
          val here = op match {
            case "<" | "<=" | ">" | ">=" | "+" | "-" =>
              val swapped = Map("<" -> "<=", "<=" -> "<", ">" -> ">=", ">=" -> ">", "+" -> "-", "-" -> "+")(op)
              List(BinaryOpExpr(swapped, a, b, s))
            case "&&" | "||" => List(a, b, BinaryOpExpr(if (op == "&&") "||" else "&&", a, b, s))
            case _ => Nil
          }
          here.map(n => replace(e, n) -> n) ++
            inside(a).map((c, n) => c -> BinaryOpExpr(op, n, b, s)) ++ inside(b).map((c, n) => c -> BinaryOpExpr(op, a, n, s))
        case IfExpr(c, t, f, s) =>
          inside(c).map((w, n) => w -> IfExpr(n, t, f, s)) ++ inside(t).map((w, n) => w -> IfExpr(c, n, f, s)) ++
            inside(f).map((w, n) => w -> IfExpr(c, t, n, s))
        case BlockExpr(Nil, r, s) => inside(r).map((w, n) => w -> BlockExpr(Nil, n, s))
        case MatchExpr(x, m, cases, s) => cases.indices.toList.flatMap(i =>
          inside(cases(i).body).map((w, n) => w -> MatchExpr(x, m, cases.updated(i, cases(i).copy(body = n)), s)))
        case ZLitExpr(v, s) => List(ZLitExpr(v + 1, s)).map(n => replace(e, n) -> n)
        case _ => Nil
      }
      always ++ inside(d.body)
    }
  }
}
