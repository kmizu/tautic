package tautic.elab

import scala.util.boundary
import scala.util.boundary.break
import tautic.kernel.*
import tautic.syntax.SurfaceExpr
import tautic.syntax.SurfaceExpr.*
import tautic.util.{Diagnostic, Json, Span}

/** The kernel sees ordinary Job and Group terms. Derive claims from the
  * checked result type, including when the job comes from another module. */
private[elab] object TaskElaboration {
  private case class Task(name: String, at: Span, term: Term, uses: Term)

  def infer(env: ElabEnv, meta: MetaContext, ctx: LocalCtx, form: String,
      args: List[SurfaceExpr], span: Span): Either[Diagnostic, (Term, Term, ElabEnv)] = boundary {
    val dynamic = form == "tasks:checked" || form == "tasks:add"
    if (dynamic && !env.kernelEnv.defs.contains("runChecked"))
      break(Left(Diagnostic(Diagnostic.Severity.Error, "E096", "Use import CheckedTasks.* for runtime checks", span)))
    if (!env.kernelEnv.inductives.contains("Job") || !env.kernelEnv.defs.contains("runGroup"))
      break(Left(Diagnostic(Diagnostic.Severity.Error, "E096", "Task syntax requires import Resources.*", span)))

    var current = env
    def checked(e: SurfaceExpr, expected: Term): Term = {
      val (value, next) = Elaborator.checkExpr(current, meta, ctx, e, expected)
        .fold(d => break(Left(d)), identity)
      current = next
      meta.zonk(value, ctx.depth)
    }
    def normal(t: Term) = NbE.normalize(current.kernelEnv, ctx, meta.zonk(t, ctx.depth))
    def show(t: Term) = Pretty.show(t, ctx.names)
    if (form == "tasks:job")
      break(Elaborator.inferExpr(env, meta, ctx, args.head))

    def inferTask(pair: List[SurfaceExpr]): Task = pair match {
      case List(StrLitExpr(name, at), expr) =>
        val (value, ty, next) = Elaborator.inferExpr(current, meta, ctx, expr)
          .fold(d => break(Left(d)), identity)
        current = next
        normal(ty) match {
          case Term.App(Term.Ind("Job"), uses) => Task(name, at, meta.zonk(value, ctx.depth), uses)
          case other => break(Left(Diagnostic(Diagnostic.Severity.Error, "E098",
            s"Task '$name' must produce a Job, found ${show(other)}", expr.span,
            hint = Some("Use do { ... yield text } or a function returning Job."))))
        }
      case _ => break(Left(Diagnostic(Diagnostic.Severity.Error, "E098", "Invalid named task", span)))
    }

    def kernelCheck(term: Term) =
      TypeChecker.infer(current.kernelEnv, ctx, term)
        .left.map(e => Diagnostic(Diagnostic.Severity.Error, e.code, e.message, span))
        .map(ty => (term, ty, current))

    if (form == "tasks:add") {
      val task = inferTask(args.take(2))
      val tail = checked(args(2), Term.Ind("Plan"))
      break(kernelCheck(Term.apps(Term.Ctor("Plan", "Add"),
        List(Term.StrLit(task.name), task.uses, task.term, tail))))
    }

    val root = checked(args.head, Term.StrType)
    val width = checked(args(1), Term.ZType)
    normal(width) match {
      case Term.ZLit(n) if n < 1 || n > 64 =>
        break(Left(Diagnostic(Diagnostic.Severity.Error, "E097", "Parallel limit must be between 1 and 64", args(1).span)))
      case _ => ()
    }
    val strings = Term.App(Term.Ind("List"), Term.StrType)
    val reply = Term.apps(Term.Ind("Either"), List(Term.StrType, strings))
    val eff = Term.apps(Term.Ind("Eff"), List(Term.Const("ResourceRow"), Term.Ind("Unit")))
    val finish = checked(args(2), Term.Pi("_", reply, eff))
    if (form == "tasks:checked") {
      val plan = checked(args(3), Term.Ind("Plan"))
      break(kernelCheck(Term.apps(Term.Const("runChecked"), List(root, width, plan, finish))))
    }
    val tasks = args.drop(3).grouped(2).map(inferTask).toList

    val clear = Term.Ctor("AccessCheck", "Clear")
    val proof = Term.apps(Term.Ctor("Eq", "Refl"), List(Term.Ind("AccessCheck"), clear))
    def compare(a: Term, b: Term): Term = normal(Term.apps(Term.Const("checkClaims"), List(a,b)))
    val empty = Term.App(Term.Ctor("List", "Nil"), Term.Ind("Claim"))
    var uses: Term = empty
    var group: Term = Term.Ctor("Group", "Empty")
    var later = List.empty[Task]
    for (task <- tasks.reverseIterator) {
      val check = compare(task.uses, uses)
      if (check != clear) {
        val (head, fields) = Term.splitApps(check)
        val invalid = head == Term.Ctor("AccessCheck", "Invalid")
        val collision = head == Term.Ctor("AccessCheck", "Conflict")
        val peer = if (collision) later.find(t => compare(task.uses, t.uses) == check) else None
        val other = peer.map(t => s" and '${t.name}'").getOrElse("")
        val message = if (invalid) s"Invalid resource in task '${task.name}'"
          else if (collision) s"Resource conflict between tasks '${task.name}'$other"
          else s"Cannot prove that task '${task.name}' has disjoint resources"
        val hint = if (invalid) "Use a lowercase file name without directories or reserved device names."
          else if (collision) "Use distinct destinations or sequence both operations in one task."
          else "Supply statically known resource keys, or construct Group.Add with an explicit proof."
        val data = Json.obj(
          "kind" -> Json.Str(if (invalid) "invalidKey" else if (collision) "resourceConflict" else "unresolvedClaims"),
          "task" -> Json.Str(task.name),
          "otherTask" -> peer.map(t => Json.Str(t.name)).getOrElse(Json.Null),
          "otherSpan" -> peer.map(_.at.toJson).getOrElse(Json.Null),
          "claims" -> Json.Arr(fields.map(t => Json.Str(show(t)))))
        break(Left(Diagnostic(Diagnostic.Severity.Error, "E099", message, task.at,
          hint = Some(hint), found = Some(show(check)), aiPayload = Some(data))))
      }
      group = Term.apps(Term.Ctor("Group", "Add"), List(task.uses, uses, task.term, group, proof))
      uses = normal(Term.apps(Term.Const("append"), List(Term.Ind("Claim"), task.uses, uses)))
      later = task :: later
    }
    val term = Term.apps(Term.Const("runGroup"), List(root, width, uses, group, finish))
    kernelCheck(term)
  }
}
