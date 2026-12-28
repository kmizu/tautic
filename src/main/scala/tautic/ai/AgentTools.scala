package tautic.ai

import java.nio.file.{Files, Path}
import scala.annotation.tailrec
import scala.util.Try
import scala.util.control.NonFatal
import tautic.elab.{ElabEnv, Elaborator, HoleInfo, MetaContext}
import tautic.kernel.{FuelExceededException, LocalCtx, Term, TypeChecker}
import tautic.own.OwnershipReport
import tautic.runtime.Runner
import tautic.syntax.{Parser, TacticStmt, TopDecl}
import tautic.tactic.{ProofGoal, ProofSearch, ProofState, Tactics}
import tautic.tooling.ProjectTooling
import tautic.util.{Diagnostic, Json, Span}

/** Tools for AI agents. Each call is independent and answers in short plain text.
  *
  * A result is an error only when the call itself is wrong. A program that fails to
  * check is an ordinary answer.
  */
final class AgentTools(stdlib: Option[Path]) {
  import AgentTools.*

  private val library = new LibraryIndex

  def call(name: String, arguments: Json): Option[Answer] = {
    val tool: Option[Json => String] = name match {
      case "check" => Some(check)
      case "prove" => Some(prove)
      case "run" => Some(run)
      case "search" => Some(search)
      case "guide" => Some(a => orStop(Guide.page(text(a, "topic").getOrElse("language"))))
      case _ => None
    }
    tool.map { run =>
      try Answer(clip(run(arguments).trim, AnswerLimit), isError = false)
      catch {
        case Stop(message, isError) => Answer(clip(message.trim, AnswerLimit), isError)
        case _: StackOverflowError => Answer("Stopped: the recursion depth limit was exceeded", isError = false)
        case e: FuelExceededException => Answer(s"Stopped: ${e.getMessage}", isError = false)
        case NonFatal(e) => Answer(s"Internal error: $e", isError = true)
      }
    }
  }

  private def check(arguments: Json): String = {
    val input = source(arguments)
    val checked = new tautic.explain.Explain.Checked
    val env = elaborate(input, holes = true, checked.hook)
    val kernel = env.kernelEnv
    val axioms = tautic.syntax.LocalNames.shown(kernel.allAxiomsUsed)
    val partial = kernel.allPartialDefs.toList.sorted
    val holes = env.holes.filter(_.span.file == input.file)
    val out = List.newBuilder[String]
    out += (
      if (holes.nonEmpty) s"INCOMPLETE: ${holes.size} hole(s), no errors"
      else if (axioms.nonEmpty) s"OK, but not fully proved. Depends on: ${axioms.mkString(", ")}"
      else "OK: verified without axioms")
    if (partial.nonEmpty) out += s"Not proved to terminate: ${partial.mkString(", ")}"
    env.warnings.take(ErrorLimit).foreach(w => out += clip(w.formatHuman(Some(input.content)).trim, GoalLimit))
    if (env.warnings.size > ErrorLimit) out += s"${env.warnings.size - ErrorLimit} more warning(s)"
    env.directives.filter(_.span.file == input.file).foreach(d =>
      out += s"${d.span.start.line}: #${d.directive} ${clip(d.output, GoalLimit)}")
    holes.foreach(h => out += describe(h, env))
    if (holes.isEmpty) checked.report(input.content, env).map(_.short).filter(_.nonEmpty).foreach(out += _)
    if (flag(arguments, "native") && holes.isEmpty) out += ownership(input)
    out.result().mkString("\n")
  }

  private def ownership(input: Input): String = {
    val path = input.path.getOrElse(stop("`native` needs `path`: the ownership check reads the file"))
    if (text(input.arguments, "source").isDefined) stop("`native` checks the saved file. Omit `source`")
    OwnershipReport.of(path, input.paths) match {
      case Left(errors) => report(errors, input)
      case Right(r) if r.errors.nonEmpty => report(r.errors, input)
      case Right(r) if r.imported.nonEmpty => s"Ownership errors in imported files: ${r.imported.mkString(", ")}"
      case Right(_) => "OK: ownership"
    }
  }

  private def describe(hole: HoleInfo, env: ElabEnv): String = {
    val label = hole.name.fold("?")("?" + _)
    val goal = ProofGoal(0, label, hole.localCtx, hole.expectedType)
    s"\n$label at line ${hole.span.start.line}\n${show(goal, env)}"
  }

  private def show(goal: ProofGoal, env: ElabEnv): String = {
    val shown = goal.formatHuman(env.kernelEnv).linesIterator.drop(1).filterNot(_.trim.startsWith("---")).mkString("\n")
    val next = tactics(quietly(ProofSearch.suggest(env, goal)).map(_.tactic))
    clip(shown, GoalLimit) + (if (next.isEmpty) "" else s"\n  try: ${next.mkString(" | ")}")
  }

  private def prove(arguments: Json): String = {
    val statement = text(arguments, "statement").getOrElse(stop("Missing `statement`"))
    val attempts = arguments.field("attempts").flatMap(_.asArr).getOrElse(Nil).flatMap(_.asString)
    val input =
      if (text(arguments, "path").orElse(text(arguments, "source")).isDefined) source(arguments)
      else source(Json.obj("source" -> Json.Str(DefaultImports)))
    // Errors elsewhere in a file under construction must not keep the agent from proving one part of it.
    val (env, broken) = Elaborator.collectUsable(ElabEnv(searchPaths = input.paths), input.file)(
      Elaborator.checkSource(input.file, input.content, _)).fold(errors => stop(report(errors, input)), identity)
    val goal = proposition(statement, env, broken)
    val answer = if (attempts.isEmpty) explore(goal, env)
    else {
      val failures = List.newBuilder[String]
      val winner = attempts.zipWithIndex.iterator.map { (script, i) =>
        attempt(script, goal, env).left.map(why => failures += s"[${i + 1}] $why").toOption.map(axioms => (script, i, axioms))
      }.collectFirst { case Some(found) => found }
      winner match {
        case Some((script, i, axioms)) =>
          s"PROVED by attempt ${i + 1}${uses(axioms)}\nby {\n${script.trim.linesIterator.map("  " + _).mkString("\n")}\n}"
        case None => refutation(goal, env).toList.concat("NOT PROVED" :: failures.result()).mkString("\n")
      }
    }
    if (broken.isEmpty) answer
    else s"$answer\n(left out: the declarations with errors at line ${broken.map(_.span.start.line).distinct.mkString(", ")})"
  }

  private def uses(axioms: Set[String]): String = if (axioms.isEmpty) "" else s" (uses ${tautic.syntax.LocalNames.shown(axioms).mkString(", ")})"

  private def proposition(statement: String, env: ElabEnv, broken: List[Diagnostic]): Term = {
    def fail(d: Diagnostic) = stop("The statement is not valid.\n" + d.formatHuman(Some(statement)) +
      (if (broken.isEmpty) "" else s"\nThe file has errors too. ${broken.head.formatHuman(None).trim}"))
    val surface = Parser.parseExprString("<statement>", statement, env.names).fold(fail, identity)
    val metas = new MetaContext()
    val raw = Elaborator.elaborateType(env, metas, LocalCtx.empty, surface).fold(fail, identity)
    val term = metas.zonk(raw, 0)
    TypeChecker.inferSort(env.kernelEnv, LocalCtx.empty, term).fold(e => stop(s"The statement is not valid. ${e.message}"), _ => term)
  }

  /** Runs a script step by step, so a failure can show the goal in front of it. */
  private def attempt(script: String, goal: Term, env: ElabEnv): Either[String, Set[String]] = {
    val start = ProofState.initial(LocalCtx.empty, goal, "goal")
    def failed(d: Diagnostic, state: ProofState, where: String, env: ElabEnv) =
      s"$where: ${clip(d.message, GoalLimit)}${d.hint.fold("")(h => s"\n  hint: $h")}${state.currentGoal.fold("")(g => "\n" + show(g, env))}"
    Parser.parseTacticString("<attempt>", script, env.names).left.map(d =>
      s"syntax error at ${d.span.start}: ${d.message}").flatMap { steps =>
      steps.foldLeft[Either[String, (ElabEnv, ProofState)]](Right((env, start))) { (done, step) =>
        done.flatMap { (before, state) =>
          Tactics.runScript(before, state, List(step)).left.map { d =>
            val written = script.slice(step.span.start.offset, step.span.end.offset).linesIterator.nextOption().getOrElse("")
            failed(d, state, s"failed at `$written`", before)
          }
        }
      }.flatMap { (after, state) =>
        state.currentGoal match {
          case Some(open) => Left(s"${state.openGoals.size} goal(s) left\n${show(open, after)}")
          case None =>
            state.buildProofTerm.flatMap { term =>
              TypeChecker.checkDef(after.kernelEnv, "$attempt", goal, term, transparent = false, isProperty = true)
                .left.map(e => s"rejected by the kernel: ${e.message}")
            }.map(_.defs("$attempt").axiomsUsed.toSet).filterOrElse(!_.exists(_.startsWith("$sorry")), "`sorry` leaves the goal open")
        }
      }
    }
  }

  private def explore(goal: Term, env: ElabEnv): String = {
    val state = ProofState.initial(LocalCtx.empty, goal, "goal")
    refutation(goal, env).getOrElse {
      // The search can end in a term that the kernel does not accept.
      attempt("auto_verify", goal, env) match {
        case Right(axioms) => s"PROVED${uses(axioms)}\n= verify"
        case Left(_) =>
          val current = introduced(state, env).currentGoal.get
          val related = quietly(ProofSearch.searchMatchingProperties(env, current, limit = 7))
            .filterNot((name, _) => FitsAnyGoal(name))
          "NOT PROVED automatically\n" + show(current, env) +
            related.map((n, t) => s"\n  may apply: $n : ${clip(t, 200)}").mkString
      }
    }
  }

  /** Moves every leading variable and premise into the context. */
  @tailrec private def introduced(state: ProofState, env: ElabEnv): ProofState = state.currentGoal.map(_.targetType) match {
    case Some(_: Term.Pi) =>
      Tactics.step(env, state, TacticStmt.Intro(Nil, Span.synthetic)) match {
        case Right((_, next)) => introduced(next, env)
        case Left(_) => state
      }
    case _ => state
  }

  private def refutation(goal: Term, env: ElabEnv): Option[String] =
    quietly(CounterexampleFinder.falsify(env.kernelEnv, LocalCtx.empty, goal).toList).headOption
      .map(found => "FALSE. " + clip(found.formatHuman, GoalLimit))

  private def run(arguments: Json): String = {
    val input = source(arguments)
    val env = elaborate(input, holes = false)
    val args = arguments.field("args").flatMap(_.asArr).getOrElse(Nil).flatMap(_.asString)
    val world = new VirtualHost(args, text(arguments, "stdin").getOrElse(""), OutputLimit)
    val result = Runner.runEnv(env.kernelEnv, world.host, maxSteps = RunSteps, operations = tautic.runtime.CompactNumbers.operations(env))
    val files = world.written.map((p, body) => s"--- would write $p\n${clip(body, OutputLimit)}")
    (List(world.stdout) ++ files ++ result.left.toOption.map("--- failed\n" + _)).filter(_.nonEmpty).mkString("\n") match {
      case "" => "(no output)"
      case shown => shown
    }
  }

  private def search(arguments: Json): String = {
    val query = text(arguments, "query").getOrElse("")
    val limit = arguments.field("limit").flatMap(_.asInt).getOrElse(20).max(1).min(200)
    val near = text(arguments, "path").map(p => Path.of(p).toAbsolutePath.normalize())
    val dirs = near.toList.flatMap(p => if (Files.isDirectory(p)) List(p) else Option(p.getParent).toList)
    val modules = library.modules(dirs ++ searchPaths(near))
    val chosen = text(arguments, "module") match {
      case None => modules
      case Some(name) =>
        val found = modules.filter(_._1 == name)
        if (found.isEmpty) stop(s"No module '$name'. Modules: ${modules.map(_._1).mkString(", ")}")
        found
    }
    if (query.trim.isEmpty && chosen.size > 1)
      return "Modules: " + chosen.map((name, es) => s"$name (${es.size})").mkString(", ")
    val inside = LibraryIndex.matching(chosen.flatMap(_._2), query)
    val found = if (inside.nonEmpty) inside else LibraryIndex.matching(modules.flatMap(_._2), query)
    if (found.isEmpty) return s"Nothing matches every word of '$query'. Try fewer words, a type name, or no query to list the modules"
    // Results stay in order of relevance. Modules appear in the order of their best match.
    val shown = found.take(limit)
    val text0 = shown.map(_.module).distinct.map { m =>
      (if (m == LibraryIndex.BuiltIn) "built in, no import\n" else s"import $m.*\n") + shown.filter(_.module == m).map(e =>
        "  " + (if (e.signature.length > 400) e.signature.take(400) + " ..." else e.signature)).mkString("\n")
    }.mkString("\n")
    val elsewhere = if (inside.isEmpty) s"Not in ${chosen.map(_._1).mkString(", ")}, but:\n" else ""
    elsewhere + text0 + (if (found.size > limit) s"\n(${found.size - limit} more. Add a word or `module`)" else "")
  }

  private def source(arguments: Json): Input = {
    val path = text(arguments, "path").map(p => Path.of(p))
    val content = text(arguments, "source").orElse(path.map { p =>
      if (Files.isRegularFile(p)) Files.readString(p)
      else stop(s"File not found: ${p.toAbsolutePath.normalize()}. Use an absolute path")
    }).getOrElse(stop("Give `path` or `source`"))
    Input(arguments, path, path.fold("Draft.taut")(_.toString), content, searchPaths(path.map(_.toAbsolutePath.normalize())))
  }

  /** A file in a project sees the sources and extra paths of its `tautic.toml`. */
  private def searchPaths(file: Option[Path]): List[Path] = {
    val root = file.flatMap(p => Iterator.iterate(p)(_.getParent).takeWhile(_ != null)
      .find(d => Files.isRegularFile(d.resolve("tautic.toml"))))
    root match {
      case None => ProjectTooling.resolveSearchPaths(explicitStdlib = stdlib)
      case Some(dir) =>
        val config = ProjectTooling.loadConfig(dir)
        ProjectTooling.resolveSearchPaths(dir, stdlib, (config.srcDir :: config.extraSearchPaths).map(dir.resolve))
    }
  }

  private def elaborate(input: Input, holes: Boolean, onImports: Option[(ElabEnv, List[TopDecl]) => Unit] = None): ElabEnv = {
    val initial = ElabEnv(searchPaths = input.paths, holeCollectionMode = holes, onImports = onImports)
    Elaborator.collectErrors(initial, input.file)(Elaborator.checkSource(input.file, input.content, _))
      .fold(errors => stop(report(errors, input)), identity)
  }

  private def report(errors: List[Diagnostic], input: Input): String = {
    val shown = errors.distinct.take(ErrorLimit).map { d =>
      val source =
        if (d.span.file == input.file) Some(input.content)
        else Try(Files.readString(Path.of(d.span.file))).toOption
      val next = tactics(d.aiPayload.flatMap(_.field("suggestions")).flatMap(_.asArr).getOrElse(Nil)
        .flatMap(_.field("tactic")).flatMap(_.asString))
      clip(d.formatHuman(source).trim, GoalLimit) + (if (next.isEmpty) "" else s"\n  try: ${next.mkString(" | ")}")
    }
    val more = if (errors.distinct.size > ErrorLimit) s"\n${errors.distinct.size - ErrorLimit} more error(s)" else ""
    s"${errors.distinct.size} error(s)\n${shown.mkString("\n")}$more"
  }
}

object AgentTools {
  final case class Answer(text: String, isError: Boolean)

  private final case class Input(arguments: Json, path: Option[Path], file: String, content: String, paths: List[Path])
  private final case class Stop(message: String, isError: Boolean) extends RuntimeException(message, null, false, false)

  // Long answers cost the agent more than they tell it.
  private val AnswerLimit = 24000
  private val OutputLimit = 8000
  private val GoalLimit = 1500
  private val ErrorLimit = 10
  private val RunSteps = 200_000_000

  private val DefaultImports = "import Prelude.*\nimport BigUInt.*\nimport List.*\nimport WellFounded.*"

  private def stop(message: String): Nothing = throw Stop(message, isError = false)
  private def orStop(page: Either[String, String]): String = page.fold(m => throw Stop(m, isError = true), identity)

  private def clip(text: String, limit: Int): String =
    if (text.length <= limit) text else text.take(limit) + s"\n... (${text.length - limit} more characters)"

  // Any goal follows from these, so they say nothing about the goal at hand.
  private val FitsAnyGoal = Set("absurd", "absurdProp", "modusPonens", "clone", "eqTrans", "eqSym",
    "andBoolEqTrueLeft", "andBoolEqTrueRight")
  private def tactics(found: List[String]): List[String] =
    found.distinct.filterNot(t => FitsAnyGoal.exists(n => t == s"apply($n)")).take(4)

  private def text(arguments: Json, key: String): Option[String] = arguments.field(key).flatMap(_.asString)
  private def flag(arguments: Json, key: String): Boolean = arguments.field(key).flatMap(_.asBool).getOrElse(false)

  /** Hints are optional, so a failed search for them must not hide the answer. */
  private def quietly[A](hints: => List[A]): List[A] =
    try hints catch { case _: StackOverflowError | NonFatal(_) => Nil }

  private def string(description: String) = Json.obj("type" -> Json.Str("string"), "description" -> Json.Str(description))
  private def strings(description: String) = Json.obj("type" -> Json.Str("array"),
    "items" -> Json.obj("type" -> Json.Str("string")), "description" -> Json.Str(description))

  private def spec(name: String, title: String, description: String, required: List[String], properties: (String, Json)*): Json =
    Json.obj("name" -> Json.Str(name), "title" -> Json.Str(title), "description" -> Json.Str(description),
      "inputSchema" -> Json.obj("type" -> Json.Str("object"), "properties" -> Json.Obj(properties.toList),
        "required" -> Json.Arr(required.map(Json.Str(_))), "additionalProperties" -> Json.Bool(false)),
      "annotations" -> Json.obj("readOnlyHint" -> Json.Bool(true), "openWorldHint" -> Json.Bool(false)))

  private val path = "path" -> string("Absolute path of a .taut file")
  private val draft = "source" -> string("Text to use in place of the file's content, or on its own")

  /** Kept short: clients put these definitions in front of every conversation. */
  val specs: List[Json] = List(
    spec("check", "Check a file",
      "Type-check a Tautic file and verify its proofs. Returns every independent error, #eval results, and the goal " +
        "with suggested tactics for each `?hole`. Give `path` or `source`.", Nil,
      path, draft,
      "native" -> Json.obj("type" -> Json.Str("boolean"), "description" -> Json.Str("Also check ownership for native code"))),
    spec("prove", "Try proofs",
      "Try proofs of a statement and return the first that the kernel accepts, or where each one fails. Without " +
        "`attempts`, search for a proof or a counterexample. The file gives the definitions and imports.",
      List("statement"),
      "statement" -> string("Proposition, such as: forall (a: BigUInt, b: BigUInt) => a + b === b + a"),
      "attempts" -> strings("Tactic scripts, such as: intros(a, b); arith"),
      path, draft),
    spec("run", "Run a program",
      "Check a program and run its `main`. File writes are shown and not performed. Give `path` or `source`.", Nil,
      path, draft, "args" -> strings("Command line arguments"), "stdin" -> string("Standard input")),
    spec("search", "Search the library",
      "Find functions, types and proved properties by name or by words of their signature. Returns signatures and the " +
        "import to use. Without `query`, list the modules, or the content of `module`.", Nil,
      "query" -> string("Words that must all occur, such as: filter length"),
      "module" -> string("Only this module, such as: List"),
      "path" -> string("A file or directory whose modules to include"),
      "limit" -> Json.obj("type" -> Json.Str("integer"), "description" -> Json.Str("Default 20"))),
    spec("guide", "Read the language guide",
      "Short guide to Tautic for AI agents. Topics: " + Guide.topics.map((n, d) => s"$n ($d)").mkString("; ") + ".", Nil,
      "topic" -> Json.obj("type" -> Json.Str("string"), "enum" -> Json.Arr(Guide.topics.map(t => Json.Str(t._1))),
        "description" -> Json.Str("Default: language"))))
}
