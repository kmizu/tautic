package tautic.syntax

import tautic.syntax.SurfaceExpr.*
import tautic.util.Span

/** Compile a sequential job backwards. Its suffix determines the type of
  * each continuation, so the programmer never has to repeat a claim list. */
private[syntax] object TaskSyntax {
  case class Child(label: StrLitExpr, job: SurfaceExpr, each: Option[(ParamBinder, SurfaceExpr)])

  // All spellings share a single elaboration path. An expanded list occupies
  // its original position, so fixed and mapped jobs share a single preflight.
  def parallelGroup(start: Span, end: Span, directory: SurfaceExpr, width: SurfaceExpr,
      finish: SurfaceExpr, dynamic: Boolean, children: List[Child]): SurfaceExpr = {
    val prefix = List(directory, width, finish)
    val span = start.merge(end)
    if (!dynamic)
      CallExpr(VarExpr("tasks:parallel", start), prefix ++ children.flatMap(c => List(c.label, c.job)), span)
    else {
      val empty: SurfaceExpr = SelectExpr(VarExpr("Plan", end), "Empty", end)
      val plan = children.foldRight(empty) { (child, rest) =>
        val Child(label, job, each) = child
        val at = label.span
        def add(tail: SurfaceExpr) = CallExpr(VarExpr("tasks:add", at), List(label, job, tail), at.merge(job.span))
        each match {
          case None => add(rest)
          case Some((key, keys)) =>
            val tail = ParamBinder("$tail", Some(VarExpr("Plan", at)), at)
            val build = ArrowExpr(List(key), ArrowExpr(List(tail), add(VarExpr("$tail", at)),
              false, at), false, at)
            CallExpr(VarExpr("expandTasks", at), List(keys, build, rest), at.merge(job.span))
        }
      }
      CallExpr(VarExpr("tasks:checked", start), prefix :+ plan, span)
    }
  }

  sealed trait Step
  case class Early(condition: SurfaceExpr, value: SurfaceExpr, at: Span) extends Step
  case class Let(name: String, value: SurfaceExpr, at: Span) extends Step
  case class Operation(binding: Option[String], name: String, args: List[SurfaceExpr], at: Span) extends Step

  val operations = Map("load" -> (1,true), "save" -> (2,false), "receive" -> (0,true),
    "send" -> (1,false), "arguments" -> (0,true), "lines" -> (3,true))

  def dependsOn(tree: Any, names: Set[String]): Boolean = tree match {
    case VarExpr(n, _) => names(n)
    case p: Product => p.productIterator.exists(dependsOn(_, names))
    case _ => false
  }

  def lower(steps: List[Step], failing: Boolean, result: SurfaceExpr, span: Span): SurfaceExpr = {
    def member(t: String, n: String, at: Span) = SelectExpr(VarExpr(t, at), n, at)
    var body: SurfaceExpr = CallExpr(member("Job", if (failing) "Stop" else "Done", result.span),
      List(result), result.span)
    var claims = List.empty[SurfaceExpr]
    steps.reverseIterator.foreach {
      case Early(cond, value, at) =>
        // Both branches must have the same Job index. Skip every remaining
        // claim on the success path without running any of its operations.
        val done = CallExpr(VarExpr("yieldJob", at), List(ListLitExpr(claims, at), value), at.merge(value.span))
        body = IfExpr(cond, done, body, at.merge(body.span))
      case Let(n, value, at) =>
        body = BlockExpr(List(BlockStatement.LocalVal(n, None, value, at)), body, at.merge(body.span))
      case Operation(binding, op, args, at) =>
        val tail = ListLitExpr(claims, at)
        val string = VarExpr("String", at)
        val ty = op match {
          case "arguments" => TypeAppExpr(VarExpr("List", at), List(string), at)
          case "save" => VarExpr("Unit", at)
          case _ => string
        }
        val binder = ParamBinder(binding.getOrElse("$taskUnit"), Some(ty), at)
        val next = if (op == "send") body else ArrowExpr(List(binder), body, false, at.merge(body.span))
        val fn = op match {
          case "load" => VarExpr("taskLoad", at)
          case "save" => VarExpr("taskSave", at)
          case "lines" => VarExpr("taskLines", at)
          case "receive" => member("Job", "Receive", at)
          case "send" => member("Job", "Send", at)
          case "arguments" => member("Job", "Arguments", at)
        }
        body = CallExpr(fn, args ++ List(tail, next), at.merge(body.span))
        op match {
          case "arguments" => ()
          case "receive" | "send" =>
            claims = member("Claim", if (op == "send") "Output" else "Input", at) :: claims
          case _ =>
            val mode = if (op == "save") "Own" else "Read"
            claims = CallExpr(member("Claim", mode, at), List(args.head), at) :: claims
        }
    }
    CallExpr(VarExpr("tasks:job", span), List(body), span)
  }
}
