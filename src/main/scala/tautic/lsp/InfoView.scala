package tautic.lsp

import scala.util.Try
import tautic.elab.ElabEnv
import tautic.kernel.Pretty
import tautic.tactic.{ProofGoal, ProofSearch, ProofTrace}
import tautic.tactic.ProofTrace.{Snapshot, Step}
import tautic.util.{Diagnostic, Json, Pos, Span}

/** Indexed once per document revision. Formatting and proof search happen only on demand. */
private[tautic] final class InfoView(trace: ProofTrace, env: Option[ElabEnv], error: Option[Diagnostic]) {
  private val blocks = trace.entries.sortBy(b => b.span.end.offset - b.span.start.offset)
  // Use the environment from before a hole was admitted. In particular the
  // property being edited cannot appear among its own suggested lemmas.
  private val termHoles = trace.holes.toMap
  private val recorded = termHoles ++ blocks.flatMap(_.steps.collect {
    case step if step.after.toOption.exists(_.env.holes.lastOption.exists(_.span == step.span)) =>
      step.span -> step.before
  })
  private val holes = recorded ++ env.toList.flatMap(e => e.holes.filter(h =>
    h.span.file == trace.file && !recorded.contains(h.span)).zipWithIndex.map {
      case (h, i) =>
        val goal = ProofGoal(i, "?" + h.name.getOrElse("_"), h.localCtx, h.expectedType)
        h.span -> Snapshot(e, List(goal), true)
    })

  private def point(p: Pos) = (p.line - 1, p.col - 1)
  private def position(p: Pos) =
    Json.obj("line" -> Json.Num(p.line - 1), "character" -> Json.Num(p.col - 1))
  private def contains(s: Span, at: (Int, Int)): Boolean = {
    import scala.math.Ordering.Implicits.*
    point(s.start) <= at && at < point(s.end)
  }
  private def diagnostic(d: Diagnostic) = d.code + "  " + d.message + d.hint.fold("")("\n" + _)

  private final case class View(state: Snapshot, phase: String, step: Option[Step], problem: Option[Diagnostic]) {
    lazy val suggestions = state.goals.headOption.toList.flatMap { goal =>
      Try(ProofSearch.suggest(state.env, goal).take(5)).getOrElse(Nil)
    }
    def json: Json = Json.obj(
      "phase" -> Json.Str(phase),
      "provisional" -> Json.Bool(state.provisional),
      "goals" -> Json.Arr(state.goals.map(_.toJson(state.env.kernelEnv))),
      "remaining" -> step.flatMap(_.after.toOption).map(s => Json.Num(s.goals.size)).getOrElse(Json.Null),
      "suggestions" -> Json.Arr(suggestions.map(_.toJson)),
      "diagnostic" -> problem.map(d => Json.Str(diagnostic(d))).getOrElse(Json.Null)
    )
    def markdown: String = {
      val goals = state.goals.map(_.formatHuman(state.env.kernelEnv).trim)
      val status = if (state.goals.isEmpty) "No goals" else s"${state.goals.size} open"
      val after = step.flatMap(_.after.toOption).fold("")(s => s" → ${s.goals.size} remaining")
      val provisional = if (state.provisional) " · provisional (hole or sorry)" else ""
      val body = (goals ++ problem.map(diagnostic)).map(s => "\n\n" + fence(s)).mkString
      val tips = if (suggestions.isEmpty) "" else "\n\n**Suggested tactics**\n\n" +
        suggestions.map(s => s"- `${s.tactic}` — ${s.rationale}").mkString("\n")
      s"**Tautic InfoView** · $phase · $status$after$provisional$body$tips"
    }
  }

  private def fence(s: String): String = "```tautic\n" + s.replace("```", "`` `") + "\n```"

  private def lookup(line: Int, col: Int): Option[View] = {
    import scala.math.Ordering.Implicits.*
    val at = (line, col)
    val block = blocks.find(b => contains(b.span, at))
    val hole = holes.find(h => contains(h._1, at))
    hole.map(h => View(h._2, "Hole", None, None)).orElse(block.map { b =>
      val current = b.steps.find(t => contains(t.span, at))
      val previous = b.steps.reverseIterator.find(t => point(t.span.end) <= at)
      val failed = current.orElse(previous).filter(_.after.isLeft)
      val state = current.map(_.before).orElse(previous.map(t => t.after.getOrElse(t.before))).getOrElse(b.initial)
      val problem = failed.flatMap(_.after.left.toOption).orElse(error.filter(d =>
        d.span.file == trace.file && (d.span == b.span || contains(d.span, at))))
      val phase = if (failed.isDefined) "Failed tactic"
        else if (current.isDefined) "Before tactic" else if (previous.isDefined) "After tactic" else "Initial goal"
      View(state, phase, current, problem)
    })
  }

  // Cursor movement inside one tactic should not repeatedly run suggestion search.
  private var cached: Option[View] = None
  private def view(line: Int, col: Int): Option[View] = {
    val next = lookup(line, col)
    if (cached != next) cached = next
    cached
  }

  def info(line: Int, col: Int): Option[Json] = view(line, col).map(_.json).orElse {
    error.map(d => Json.obj("phase" -> Json.Str("Diagnostic"), "diagnostic" -> Json.Str(diagnostic(d))))
  }

  def hover(line: Int, col: Int): Option[Json] = view(line, col).map { v =>
    Json.obj("contents" -> Json.obj("kind" -> Json.Str("markdown"), "value" -> Json.Str(v.markdown)))
  }

  private def cursor(range: Json, key: String): (Int, Int) = {
    val pos = range.field(key).getOrElse(Json.Null)
    (pos.field("line").flatMap(_.asInt).getOrElse(0), pos.field("character").flatMap(_.asInt).getOrElse(0))
  }

  def suggestionsAt(span: Span): List[String] =
    view(span.start.line - 1, span.start.col - 1).toList.flatMap(_.suggestions.map(_.tactic))

  // This object is replaced on every edit, including changes to dependencies.
  private val checked = scala.collection.mutable.Map.empty[(Span, String), Boolean]

  def actions(uri: String, range: Json, version: Option[Json],
              validates: (Span, String) => Boolean): Json = {
    import scala.math.Ordering.Implicits.*
    val start = cursor(range, "start")
    val end = cursor(range, "end")
    def fix(title: String, span: Span, replacement: String, preferred: Boolean = false): Json = {
      val editRange = Json.obj("start" -> position(span.start), "end" -> position(span.end))
      val edit = Json.obj("range" -> editRange, "newText" -> Json.Str(replacement))
      val changes = version match {
        case Some(v) => Json.obj("documentChanges" -> Json.arr(Json.obj(
          "textDocument" -> Json.obj("uri" -> Json.Str(uri), "version" -> v), "edits" -> Json.arr(edit))))
        case None => Json.obj("changes" -> Json.obj(uri -> Json.arr(edit)))
      }
      Json.obj("title" -> Json.Str(title), "kind" -> Json.Str("quickfix"),
        "isPreferred" -> Json.Bool(preferred), "edit" -> changes)
    }
    val migration = error.toList.collect {
      case d if d.code == "P090" && d.span.file == trace.file &&
          point(d.span.start) <= end && start <= point(d.span.end) =>
        fix("Replace 'module' with 'object'", d.span, "object")
    }
    val selected = holes.keysIterator.filter { s =>
      point(s.start) <= end && start <= point(s.end)
    }.toList.sortBy(_.start.offset)
    val items = selected.flatMap { span =>
      val tacticHole = !termHoles.contains(span) && blocks.exists(_.steps.exists(_.span == span))
      val replacements = suggestionsAt(span).distinct.map(t => if (tacticHole) t else "by { " + t + " }")
      // Never launch a file-wide search for a multi-hole selection.
      val best = Option.when(selected.size == 1 && env.isDefined) {
        replacements.find(r => checked.getOrElseUpdate(span -> r, validates(span, r)))
      }.flatten
      best.toList.map(r => fix("Fill hole with " + r, span, r, preferred = true)) ++
        replacements.filterNot(best.contains).map { replacement =>
          fix("Try " + replacement, span, replacement)
      }
    }
    Json.Arr(migration ++ items)
  }

  def hints(range: Json): Json = {
    import scala.math.Ordering.Implicits.*
    val start = cursor(range, "start")
    val end = if (range.field("end").isDefined) cursor(range, "end") else (Int.MaxValue, 0)
    val steps = blocks.flatMap(_.steps).filterNot(t => holes.contains(t.span)).map { t =>
      val state = t.after.getOrElse(t.before)
      val label = if (t.after.isLeft) "failed" else if (state.goals.isEmpty)
        (if (state.provisional) "provisional" else "no goals") else s"${state.goals.size} open"
      (t.span, label, state)
    }
    val items = steps ++ holes.toList.map((span, state) => (span, "hole", state))
    Json.Arr(items.filter { case (s, _, _) => start <= point(s.end) && point(s.end) <= end }
      .sortBy(_._1.end.offset).distinctBy(_._1.end.offset).map { case (span, label, state) =>
        val target = state.goals.headOption.fold("")(g => " ⊢ " + Pretty.show(g.targetType, g.localCtx.names))
        val short = if (target.length > 64) target.take(61) + "…" else target
        val detail = state.goals.headOption.map { g =>
          val ctx = g.localCtx.entries.reverse
          var names = List.empty[String]
          val lines = ctx.map { h =>
            val line = h.name + " : " + Pretty.show(h.ty, names)
            names = h.name :: names
            line
          }
          fence((lines :+ target.trim).mkString("\n"))
        }.getOrElse(label)
        Json.obj("tooltip" -> Json.obj("kind" -> Json.Str("markdown"), "value" -> Json.Str(detail)),
          "position" -> position(span.end), "label" -> Json.Str(label + short),
          "kind" -> Json.Num(1), "paddingLeft" -> Json.Bool(true))
      }.toList)
  }
}
