package tautic.lsp

import scala.util.Try
import tautic.elab.ElabEnv
import tautic.kernel.Pretty
import tautic.syntax.LocalNames
import tautic.tactic.{ProofGoal, ProofSearch, ProofState, ProofTrace}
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
        h.span -> Snapshot(e, ProofState(goal, List(goal), i + 1, Nil, usedSorry = true))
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
    def json(tree: Vector[Node], selected: Int): Json = Json.obj(
      "derivation" -> Json.Arr(tree.map(_.json).toList),
      "selected" -> Json.Num(selected),
      "phase" -> Json.Str(phase),
      "provisional" -> Json.Bool(state.provisional),
      "goals" -> Json.Arr(state.goals.map(_.toJson(state.env.kernelEnv))),
      "remaining" -> step.flatMap(_.after.toOption).map(s => Json.Num(s.goals.size)).getOrElse(Json.Null),
      "moves" -> Json.Arr(step.toList.flatMap(_.moves).map(_.toJson)),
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

  // Goal ids have block-local scope (notably in have proofs). Build an ordered
  // forest of obligations from actual snapshots, never from source indentation.
  private final class Node(val goal: ProofGoal, val parent: Int, val introduced: List[String]) {
    var applied: Option[Step] = None
    lazy val json: Json = {
      val status = applied match {
        case None => "open"
        case Some(s) if s.after.isLeft => "failed"
        case Some(s) if s.rule == "?" || s.rule == "sorry" ||
          s.after.exists(a => a.provisional && !s.before.provisional || a.env.holes.size > s.before.env.holes.size) => "provisional"
        case _ => "applied"
      }
      val symbol = applied.map(_.rule).getOrElse("") match {
        case "split" => tautic.kernel.Term.splitApps(goal.targetType)._1 match {
          case tautic.kernel.Term.Ind("And") | tautic.kernel.Term.Const("and") => "∧I"
          case _ => ""
        }
        case "left" => "∨I₁"
        case "right" => "∨I₂"
        case "exists" => "∃I"
        case "exfalso" => "⊥E"
        case "refl" => "=I"
        case "intro" | "intro " => ""
        case r if r.startsWith("intro ") => goal.targetType match {
          case tautic.kernel.Term.Pi(_, _, body) => if (tautic.kernel.Term.freeVarOccurs(body, 0)) "∀I" else "→I"
          case _ => ""
        }
        case _ => ""
      }
      Json.obj("parent" -> Json.Num(parent), "label" -> Json.Str(goal.label),
        "symbol" -> Json.Str(symbol), "introduced" -> Json.Arr(introduced.map(Json.Str.apply)),
        "target" -> Json.Str(LocalNames.readable(Pretty.show(goal.targetType, goal.localCtx.names))),
        "rule" -> Json.Str(applied.fold("")(_.rule)), "status" -> Json.Str(status),
        "span" -> applied.map(_.span.toJson).getOrElse(Json.Null))
    }
  }

  private def derivation(root: ProofTrace.Block): Vector[Node] = {
    val nodes = scala.collection.mutable.ArrayBuffer.empty[Node]
    def visit(b: ProofTrace.Block, parent: Int): Unit = {
      val open = scala.collection.mutable.Map.empty[Int, Int]
      def add(g: ProofGoal, p: Int): Unit = {
        open(g.goalId) = nodes.size
        val old = if (p < 0) g.localCtx.entries.size else nodes(p).goal.localCtx.entries.size
        val context = g.localCtx.entries
        val added = context.take(context.size - old).zipWithIndex.reverse.collect {
          case (entry, i) if !entry.name.startsWith("_") =>
            entry.name + " : " + LocalNames.readable(Pretty.show(entry.ty, g.localCtx.names.drop(i + 1)))
        }
        nodes += new Node(g, p, added)
      }
      b.initial.goals.headOption.foreach(add(_, parent))
      for (s <- b.steps; goal <- s.before.goals.headOption; idx <- open.remove(goal.goalId)) {
        nodes(idx).applied = Some(s)
        s.branches.foreach(visit(_, idx))
        val siblings = s.before.goals.drop(1).map(_.goalId).toSet
        for (after <- s.after.toOption) {
          val fresh = after.goals.filterNot(g => siblings(g.goalId))
          if (s.rule == "allGoals") {
            val byId = fresh.map(g => g.goalId -> g).toMap
            for ((id, ids) <- s.outputs; other <- (if (id == goal.goalId) Some(idx) else open.remove(id))) {
              nodes(other).applied = Some(s)
              ids.flatMap(byId.get).foreach(add(_, other))
            }
          } else fresh.foreach(add(_, idx))
        }
      }
    }
    visit(root, -1)
    nodes.toVector
  }

  private val trees = scala.collection.mutable.Map.empty[ProofTrace.Block, Vector[Node]]
  private def treeAt(line: Int, col: Int): Vector[Node] =
    blocks.reverseIterator.find(b => b.parent.isEmpty && contains(b.span, (line, col)))
      .map(b => trees.getOrElseUpdate(b, derivation(b))).getOrElse(Vector.empty)

  /** The proof inside `within` as nested lines, taken from the goals that each step left behind. */
  def outline(within: Span, words: tautic.explain.ProofWords): Option[String] =
    blocks.reverseIterator.find(b => b.parent.isEmpty && within.start.offset <= b.span.start.offset &&
      b.span.end.offset <= within.end.offset && b.steps.nonEmpty).map { block =>
      val nodes = trees.getOrElseUpdate(block, derivation(block))
      def lines(i: Int, depth: Int, prefix: String): List[String] = {
        val children = nodes.indices.filter(nodes(_).parent == i).toList
        val said = nodes(i).applied.fold(words.open)(s => words.step(s.stmt))
        val indent = "  " * depth
        def line(text: String) = List(indent + "- " + List(prefix, text).filter(_.nonEmpty).mkString(": "))
        (said, children) match {
          case (None, List(only)) => lines(only, depth, prefix)
          case (Some(text), List(only)) => line(text) ++ lines(only, depth, "")
          case (None, Nil) => line(words.computed)
          case (text, many) =>
            val head = if (text.isEmpty && prefix.isEmpty) Nil else line(text.getOrElse(""))
            head ++ many.zipWithIndex.flatMap((c, n) =>
              lines(c, if (head.isEmpty) depth else depth + 1, words.branch(nodes(i).applied.map(_.stmt), n)))
        }
      }
      if (nodes.isEmpty) "" else lines(0, 0, "").mkString("\n")
    }.filter(_.nonEmpty)

  private def inference(v: View, line: Int, col: Int): String = {
    val nodes = treeAt(line, col)
    val i = nodes.indexWhere(n => n.applied.exists(s => v.step.exists(_ eq s)))
    if (i < 0) "" else {
      def formula(n: Node) = LocalNames.readable(Pretty.show(n.goal.targetType, n.goal.localCtx.names))
      val premises = nodes.iterator.filter(_.parent == i).map(formula).mkString("    ")
      val conclusion = formula(nodes(i))
      val bar = "─" * math.max(5, math.min(70, math.max(premises.length, conclusion.length)))
      "\n\n" + fence(s"$premises\n$bar  ${v.step.get.rule}\n$conclusion")
    }
  }


  def info(line: Int, col: Int): Option[Json] = view(line, col).map { v =>
    val tree = treeAt(line, col)
    val selected = tree.lastIndexWhere(_.applied.exists(s => contains(s.span, (line, col)) &&
      v.step.forall(_ eq s)))
    v.json(tree, selected)
  }.orElse {
    error.map(d => Json.obj("phase" -> Json.Str("Diagnostic"), "diagnostic" -> Json.Str(diagnostic(d))))
  }

  def hover(line: Int, col: Int): Option[Json] = view(line, col).map { v =>
    Json.obj("contents" -> Json.obj("kind" -> Json.Str("markdown"), "value" -> Json.Str(v.markdown + inference(v, line, col))))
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
        val target = state.goals.headOption.fold("")(g => " ⊢ " + LocalNames.readable(Pretty.show(g.targetType, g.localCtx.names)))
        val short = if (target.length > 64) target.take(61) + "…" else target
        val detail = state.goals.headOption.map { g =>
          val ctx = g.localCtx.entries.reverse
          var names = List.empty[String]
          val lines = ctx.map { h =>
            val line = h.name + " : " + LocalNames.readable(Pretty.show(h.ty, names))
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
