package tautic.tactic

import java.io.BufferedOutputStream
import java.nio.file.{Files, Path}
import java.util.concurrent.FutureTask
import scala.util.Random
import tautic.elab.{ElabEnv, Elaborator, Records}
import tautic.kernel.*
import tautic.util.Span

/**
 * Writes goals, and which of them the decision procedures prove, for `tautic-elab --goals`.
 *
 * Usage: `TacticExport OUT COUNT FILE...`. The goals are those inside the definitions of each file, wrong copies of them, and
 * COUNT random ones for a file that imports `Ring` and `WellFounded`. The trace of a file is `OUT/NAME.goals`.
 */
object TacticExport {
  private val number = Term.Ind("BigUInt")
  private val bool = Term.Ind("Bool")
  private val False = Term.Ind("False")
  private def call(name: String, args: Term*): Term = Term.apps(Term.Const(name), args.toList)
  private def equal(ty: Term, a: Term, b: Term): Term = Term.apps(Term.Ind("Eq"), List(ty, a, b))
  private def truth(b: Boolean): Term = Term.Ctor("Bool", if (b) "True" else "False")
  private def succ(t: Term): Term = Term.App(Term.Ctor("BigUInt", "Succ"), t)

  /** The procedures, in the order of their numbers in a trace. An answer counts if the kernel accepts it. */
  private def procedures(env: ElabEnv): List[(LocalCtx, Term) => Option[Term]] = {
    val span = Span.synthetic
    def tactic(run: ProofState => Either[Any, (ElabEnv, ProofState)])(ctx: LocalCtx, goal: Term) =
      run(ProofState.initial(ctx, goal)).toOption.map(_._2.partialProof)
    List(tactic(ArithTactic.solve(env, _, span)), tactic(OmegaTactic.solve(env, _, span)),
      (ctx, goal) => if (BigUIntToInteger.isAvailable(env.kernelEnv)) BigUIntToInteger.solveGoal(env.kernelEnv, ctx, goal) else None,
      tactic(CongruenceClosure.solve(env, _, span)))
  }

  /** The propositions that a term proves inside, with their contexts. */
  private def goals(env: KernelEnv, d: DefEntry): Vector[(LocalCtx, Term)] = {
    val found = Vector.newBuilder[(LocalCtx, Term)]
    def isProposition(ctx: LocalCtx, t: Term) = TypeChecker.inferSort(env, ctx, t).contains(Sort.Prop)
    def statement(ctx: LocalCtx, t: Term): Unit = t match {
      case Term.Pi(n, ty, result) => statement(ctx.push(n, ty), result)
      case _ => if (isProposition(ctx, t)) found += ((ctx, t))
    }
    def inside(ctx: LocalCtx, t: Term): Unit = t match {
      case Term.Lam(n, ty, body) => inside(ctx.push(n, ty), body)
      case Term.App(_, _) =>
        if (d.isProperty) TypeChecker.infer(env, ctx, t).filterOrElse(isProposition(ctx, _), ()).foreach(ty => found += ((ctx, ty)))
        Term.splitApps(t)._2.foreach(inside(ctx, _))
      case Term.Match(ind, ps, _, value, branches) =>
        inside(ctx, value)
        for (entry <- env.inductives.get(ind); b <- branches; c <- entry.ctor(b.ctorName))
          inside(ctx.pushBinders(entry.instantiateFields(c, ps).zip(b.fieldNames).map((f, n) => f.copy(name = n))), b.body)
      case _ => ()
    }
    if (d.isProperty) statement(LocalCtx.empty, d.ty)
    inside(LocalCtx.empty, d.body)
    found.result()
  }

  /** Statements like `t` that are often wrong. */
  private def changed(random: Random, t: Term): Term = Term.splitApps(t) match {
    case (Term.Ind("Eq"), List(ty, a, b)) if random.nextInt(4) > 0 => ty match {
      case Term.Ind("BigUInt") => equal(ty, a, succ(b))
      case Term.ZType => equal(ty, a, Term.ZOp(ZPrimOp.Add, List(b, Term.ZLit(1))))
      case Term.Ind("Bool") if b == truth(true) => equal(ty, a, truth(false))
      case _ => equal(ty, b, a)
    }
    case (Term.Ind("Le"), List(a, b)) => Term.apps(Term.Ind("Le"), if (random.nextBoolean()) List(succ(a), b) else List(b, a))
    case _ => Term.Pi("_", t, False)
  }

  /** Random statements about three variables of a type, and about what `hypotheses` say about them. */
  private final class Statements(random: Random, env: ElabEnv) {
    private def pick[A](xs: A*): A = xs(random.nextInt(xs.length))
    private def either[A](a: => A, b: => A): A = if (random.nextBoolean()) a else b

    /** `variable` gives an innermost one of three. All other parts are closed or under `outer` variables. */
    private trait Kind {
      val outer: LocalCtx
      val own: Term
      def term(at: Int, depth: Int): Term
      def claim(at: Int): Term
    }

    private def variable(at: Int): Term = Term.Var(at + random.nextInt(3))

    private object Numbers extends Kind {
      val outer = LocalCtx.empty
      val own = number
      def term(at: Int, depth: Int): Term =
        if (depth == 0) if (random.nextInt(3) == 0) ArithTactic.bigUIntLit(random.nextInt(4)) else variable(at)
        else random.nextInt(9) match {
          case 0 => succ(term(at, depth - 1))
          case 1 => call("mul", term(at, depth - 1), term(at, 0))
          case 2 => call("sub", term(at, depth - 1), term(at, 0))
          case 3 | 4 => term(at, 0)
          case _ => call("add", term(at, depth - 1), term(at, depth - 1))
        }
      def claim(at: Int): Term = {
        val (a, b) = (term(at, random.nextInt(3)), term(at, random.nextInt(3)))
        random.nextInt(10) match {
          case 0 | 1 => Term.apps(Term.Ind("Le"), List(a, b))
          case 2 | 3 => call("Lt", a, b)
          case 4 | 5 => equal(own, a, b)
          case 6 | 7 =>
            val (test, answer) = (call(pick("ble", "blt", "beq"), a, b), truth(random.nextInt(3) > 0))
            if (random.nextInt(4) == 0) equal(bool, answer, test) else equal(bool, test, answer)
          case 8 => Term.apps(Term.Ind("And"), List(claim(at), claim(at)))
          case _ => call("Not", claim(at))
        }
      }
    }

    private object Integers extends Kind {
      val outer = LocalCtx.empty
      val own = Term.ZType
      private def operation(op: ZPrimOp, args: Term*) = Term.ZOp(op, args.toList)
      def term(at: Int, depth: Int): Term =
        if (depth == 0) if (random.nextInt(3) == 0) Term.ZLit(random.nextInt(9) - 4) else variable(at)
        else random.nextInt(7) match {
          case 0 => operation(ZPrimOp.Neg, term(at, depth - 1))
          case 1 => operation(ZPrimOp.Mul, term(at, depth - 1), term(at, 0))
          case 2 | 3 => operation(ZPrimOp.Sub, term(at, depth - 1), term(at, depth - 1))
          case _ => operation(ZPrimOp.Add, term(at, depth - 1), term(at, depth - 1))
        }
      def claim(at: Int): Term = {
        val (a, b) = (term(at, random.nextInt(3)), term(at, random.nextInt(3)))
        random.nextInt(8) match {
          case 0 | 1 => equal(own, a, b)
          case 2 => Term.apps(Term.Ind("And"), List(claim(at), claim(at)))
          case 3 => call("Not", equal(own, a, b))
          case _ => equal(bool, operation(pick(ZPrimOp.Le, ZPrimOp.Lt, ZPrimOp.Eq), a, b), truth(random.nextInt(3) > 0))
        }
      }
    }

    /** Lists over an unknown type, with functions `f` and `g`. */
    private object Lists extends Kind {
      private def list(t: Term) = Term.App(Term.Ind("List"), t)
      private def function(args: Int, k: Int) = (0 until args).foldRight(list(Term.Var(k + args)))((i, t) => Term.Pi("_", list(Term.Var(k + i)), t))
      val outer = LocalCtx.empty.push("A", Term.USort(Sort.Type(0))).push("f", function(1, 0)).push("g", function(2, 1))
        .push("p", Term.Var(2)).push("q", Term.Var(3))
      val own = list(Term.Var(4))
      private def element(at: Int) = Term.Var(at + 3 + random.nextInt(2))
      def term(at: Int, depth: Int): Term =
        if (depth == 0) if (random.nextInt(5) == 0) Term.App(Term.Ctor("List", "Nil"), Term.Var(at + 7)) else variable(at)
        else random.nextInt(3) match {
          case 0 => Term.App(Term.Var(at + 6), term(at, depth - 1))
          case 1 => Term.apps(Term.Var(at + 5), List(term(at, depth - 1), term(at, depth - 1)))
          case _ => Term.apps(Term.Ctor("List", "Cons"), List(Term.Var(at + 7), element(at), term(at, depth - 1)))
        }
      def claim(at: Int): Term = random.nextInt(8) match {
        case 0 => call("Not", claim(at))
        case 1 => equal(Term.Var(at + 7), element(at), element(at))
        case _ => equal(list(Term.Var(at + 7)), term(at, random.nextInt(3)), term(at, random.nextInt(3)))
      }
    }

    /** Values of an unknown ring. */
    private object Rings extends Kind {
      private def ring(t: Term) = Term.App(Term.Ind("CommRing"), t)
      val outer = LocalCtx.empty.push("A", Term.USort(Sort.Type(0))).push("r", ring(Term.Var(0)))
      val own = Term.Var(1)
      private def member(at: Int, name: String) = Records.project(env, Term.Var(at + 3), "CommRing", List(Term.Var(at + 4)), name).get._1
      def term(at: Int, depth: Int): Term =
        if (depth == 0) if (random.nextInt(4) == 0) member(at, pick("zero", "one")) else variable(at)
        else if (random.nextInt(4) == 0) Term.App(member(at, "negate"), term(at, depth - 1))
        else Term.apps(member(at, pick("plus", "times")), List(term(at, depth - 1), term(at, depth - 1)))

      /** Another way to write `t`. */
      private def turned(t: Term): Term = t match {
        case Term.App(Term.App(f, a), b) => if (random.nextBoolean()) Term.apps(f, List(turned(b), turned(a))) else Term.apps(f, List(turned(a), turned(b)))
        case _ => t
      }
      def claim(at: Int): Term = {
        val a = term(at, 1 + random.nextInt(3))
        equal(Term.Var(at + 4), a, if (random.nextInt(3) == 0) term(at, 2) else turned(a))
      }
    }

    def next(): (LocalCtx, Term) = {
      val kind = pick(Numbers, Numbers, Numbers, Integers, Integers, Lists, Lists, Rings)
      val start = List("x", "y", "z").zipWithIndex.foldLeft(kind.outer) { case (c, (n, i)) => c.push(n, Term.shift(kind.own, i)) }
      val hypotheses = if (kind eq Rings) 0 else random.nextInt(5)
      val ctx = (0 until hypotheses).foldLeft(start)((c, i) => c.push(s"h$i", kind.claim(i)))
      (ctx, kind.claim(hypotheses))
    }
  }

  private def deep[A](f: => A): A = {
    val task = new FutureTask[A](() => f)
    new Thread(null, task, "export", 1L << 30).start()
    task.get()
  }

  def main(args: Array[String]): Unit = {
    Files.createDirectories(Path.of(args(0)))
    val init = ElabEnv(searchPaths = List(Path.of("."), Path.of("stdlib")))
    // Each file stands for itself, so that files can be done at the same time.
    val seen = java.util.concurrent.ConcurrentHashMap.newKeySet[String]()
    val files = args.toList.drop(2).map { file =>
      val task = new FutureTask[Unit](() => deep(write(Path.of(args(0)), args(1).toInt, Path.of(file), init, seen)))
      (file, task)
    }
    val pool = java.util.concurrent.Executors.newFixedThreadPool(Runtime.getRuntime.availableProcessors)
    files.foreach((_, task) => pool.execute(task))
    pool.shutdown()
    files.foreach((_, task) => task.get())
  }

  private def write(out: Path, count: Int, file: Path, init: ElabEnv, seen: java.util.Set[String]): Unit = {
    val env = Elaborator.checkFile(file, init).fold(d => sys.error(d.formatHuman()), identity)
    val name = file.getFileName.toString.stripSuffix(".taut")
    val source = Files.readString(file)
    val trace = new KernelTrace(new BufferedOutputStream(Files.newOutputStream(out.resolve(s"$name.goals")), 1 << 16), names = true)
    val random = new Random(name.hashCode)
    val own = env.kernelEnv.declOrder.distinct.flatMap(env.kernelEnv.defs.get).filter(d => source.contains(d.name.takeWhile(_ != '$')) && seen.add(d.name))
    val inside = own.flatMap { d =>
      val all = goals(env.kernelEnv, d).distinct
      val chosen = all.take(1) ++ random.shuffle(all.drop(1)).take(3)
      chosen ++ chosen.take(2).map((ctx, t) => (ctx, changed(random, t)))
    }
    val made = if (env.traits("CommRing") && env.kernelEnv.contains("Lt")) { val s = new Statements(random, env); List.fill(count)(s.next()) } else Nil
    var proved = 0
    def isStatement(ctx: LocalCtx, t: Term) = TypeChecker.inferSort(env.kernelEnv, ctx, t).contains(Sort.Prop)
    require(made.forall(isStatement), "a random goal has no meaning")
    for ((ctx, goal) <- inside.filter(isStatement) ++ made; (procedure, i) <- procedures(env).zipWithIndex)
      if (trace.goal(i, ctx, goal, procedure(ctx, goal).exists(p => TypeChecker.check(env.kernelEnv, ctx, p, goal).isRight))) proved += 1
    trace.close()
    println(f"$name: ${trace.questions} questions, $proved proved, ${trace.nanos / 1e9}%.2f s")
  }
}
