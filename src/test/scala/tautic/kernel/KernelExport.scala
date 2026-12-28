package tautic.kernel

import java.io.BufferedOutputStream
import java.nio.file.{Files, Path}
import java.util.concurrent.{FutureTask, Semaphore}
import scala.util.Random
import tautic.elab.{ElabEnv, Elaborator}

/**
 * Checks every declaration of some `.taut` files again, in order, and writes the questions and answers with [[KernelTrace]].
 *
 * Usage: `KernelExport OUT MUTANTS FILE...`. For each definition, MUTANTS copies with one change are checked too.
 */
object KernelExport {
  /** The parts of a term, and how to build it again from other parts. */
  private def parts(t: Term): (List[Term], List[Term] => Term) = t match {
    case Term.Pi(n, d, c)       => (List(d, c), k => Term.Pi(n, k(0), k(1)))
    case Term.Lam(n, d, b)      => (List(d, b), k => Term.Lam(n, k(0), k(1)))
    case Term.App(f, a)         => (List(f, a), k => Term.App(k(0), k(1)))
    case Term.Let(n, ty, v, b)  => (List(ty, v, b), k => Term.Let(n, k(0), k(1), k(2)))
    case Term.Match(i, ps, m, s, bs) =>
      val p = ps.length
      (ps ++ List(m, s) ++ bs.map(_.body), k =>
        Term.Match(i, k.take(p), k(p), k(p + 1), bs.zip(k.drop(p + 2)).map((b, body) => b.copy(body = body))))
    case Term.Fix(n, r, ty, b)  => (List(ty, b), k => Term.Fix(n, r, k(0), k(1)))
    case Term.MutualFix(ds, s)  => (ds.flatMap(d => List(d.ty, d.body)), k =>
      Term.MutualFix(ds.zip(k.grouped(2)).map((d, two) => d.copy(ty = two(0), body = two(1))), s))
    case Term.ZOp(op, args)     => (args, Term.ZOp(op, _))
    case Term.StrOp(op, args)   => (args, Term.StrOp(op, _))
    case Term.ZFarkas(g, a, b)  => (g :: (a ++ b).map(_.hypProof), k => {
      val ws = (a ++ b).zip(k.tail).map((w, p) => w.copy(hypProof = p))
      Term.ZFarkas(k.head, ws.take(a.length), ws.drop(a.length))
    })
    case _                      => (Nil, _ => t)
  }

  private def subterms(t: Term): Vector[Term] = {
    val all = Vector.newBuilder[Term]
    def go(x: Term): Unit = { all += x; parts(x)._1.foreach(go) }
    go(t)
    all.result()
  }

  /** `t` with the subterm number `at`, in the order of [[subterms]], changed by `f`. */
  private def edit(t: Term, at: Int, f: Term => Term): Term = {
    var left = at
    def go(x: Term): Term =
      if (left < 0) x
      else if (left == 0) { left = -1; f(x) }
      else { left -= 1; val (kids, build) = parts(x); build(kids.map(go)) }
    go(t)
  }

  private def change(random: Random, pool: Vector[Term])(t: Term): Term = {
    def other = pool(random.nextInt(pool.length))
    def off(n: Int) = if (random.nextBoolean()) n + 1 else math.max(0, n - 1)
    if (random.nextInt(4) == 0) other
    else t match {
      case Term.Var(i)                      => Term.Var(if (random.nextBoolean()) off(i) else random.nextInt(i + 3))
      case Term.USort(Sort.Prop)            => Term.USort(Sort.Type(0))
      case Term.USort(Sort.Type(i))         => Term.USort(if (random.nextBoolean()) Sort.Prop else Sort.Type(i + 1))
      case Term.App(Term.App(f, a), b) if random.nextBoolean() => Term.App(Term.App(f, b), a)
      case Term.App(f, a)                   => if (random.nextInt(3) == 0) f else if (random.nextBoolean()) a else Term.App(f, other)
      case Term.Pi(n, d, c)                 => if (random.nextBoolean()) Term.Lam(n, d, c) else c
      case Term.Lam(n, d, b)                => if (random.nextBoolean()) Term.Lam(n, other, b) else b
      case Term.Let(n, ty, v, b)            => Term.Let(n, ty, other, b)
      case Term.Match(i, ps, m, s, bs) if bs.nonEmpty => random.nextInt(4) match {
        case 0 => Term.Match(i, ps, m, s, bs.tail)
        case 1 => Term.Match(i, ps, m, s, bs.reverse)
        case 2 => Term.Match(i, ps, m, s, bs.zip(bs.reverse).map((b, c) => b.copy(body = c.body)))
        case _ => Term.Match(i, ps, m, other, bs)
      }
      case Term.Fix(n, r, ty, b)            => Term.Fix(n, off(r), ty, b)
      case Term.MutualFix(ds, s)            => if (random.nextBoolean()) Term.MutualFix(ds, off(s)) else Term.MutualFix(ds.reverse, s)
      case Term.ZLit(n)                     => Term.ZLit(n + (if (random.nextBoolean()) 1 else -1))
      case Term.StrLit(s)                   => Term.StrLit(s + "x")
      case Term.ZOp(op, List(a, b))         => if (random.nextBoolean()) Term.ZOp(op, List(b, a)) else Term.ZOp(ZPrimOp.fromOrdinal(1 + random.nextInt(9)), List(a, b))
      case Term.ZFarkas(g, a, b) if a.nonEmpty => random.nextInt(4) match {
        case 0 => Term.ZFarkas(g, a.tail, b)
        case 1 => Term.ZFarkas(g, a.head.copy(weight = a.head.weight + 1) :: a.tail, b)
        case 2 => Term.ZFarkas(g, a.head.copy(weight = -a.head.weight) :: a.tail, b)
        case _ => Term.ZFarkas(g, b, a)
      }
      case _                                => other
    }
  }

  /** The definitions that were asked before, perhaps for another file. */
  private val asked = scala.collection.mutable.Set.empty[(String, Long, Long)]

  /** The declarations of `from`, checked again on top of `start` where it does not have them. */
  private def replay(trace: KernelTrace, start: KernelEnv, from: KernelEnv, mutants: Int): KernelEnv = {
    var env = start
    def accept(e: Either[KernelError, KernelEnv]): Boolean = { e.foreach(env = _); e.isRight }
    def refused(name: String, e: Any) = println(s"  the Scala kernel refuses $name again: ${e.toString.take(300)}")
    val order = from.declOrder.distinct
    for (name <- order if !env.contains(name))
      from.inductives.get(name).foreach { d =>
        val block = if (d.block.isEmpty) List(d) else d.block.map(from.inductives)
        val raw = block.map(b => b.copy(isSubsingleton = false, block = Nil, containers = Set.empty, constructors = b.constructors.map(_.copy(fieldIsProp = Nil))))
        val result = trace.checkInductives(env, raw)
        if (!accept(result)) refused(name, result)
      }
      from.axioms.get(name).foreach(a => accept(trace.checkAxiom(env, name, a.ty)))
      from.defs.get(name).foreach { d =>
        // A partial definition may call later ones of its group.
        def group(all: List[String]): List[String] = {
          val more = all.flatMap(n => Term.referencedConsts(from.defs(n).body)).filter(n => !env.contains(n) && !all.contains(n) && from.defs.get(n).exists(_.isPartial))
          if (more.isEmpty) all else group(all ++ more.distinct)
        }
        val fresh = asked.add((name, trace.term(d.ty), trace.term(d.body)))
        val together = if (d.isPartial) group(List(name)) else List(name)
        if (!fresh) env = env.addDef(d)
        else if (together.length > 1) {
          val result = trace.checkMutualPartialDefs(env, order.filter(together.contains).map(n => (n, from.defs(n).ty, from.defs(n).body)))
          if (!accept(result)) refused(name, result)
        } else {
          def ask(in: KernelEnv) = trace.checkDef(in, name, d.ty, d.body, d.transparent, d.isProperty, d.isPartial, d.groundOnly)
          val result = ask(env)
          // The proof of an `ensures` was checked while the body of its function was visible.
          if (!accept(result)) {
            val visible = env.copy(defs = env.defs ++ Term.referencedConsts(d.ty).flatMap(env.defs.get).filter(f => !f.isPartial && !f.isProperty)
              .map(f => f.name -> f.copy(transparent = true, groundOnly = false)))
            ask(visible) match {
              case Right(done) => env = env.addDef(done.defs(name))
              case Left(e)     => refused(name, e)
            }
          }
          val random = new Random(name.hashCode)
          val body = subterms(d.body)
          val pool = body ++ subterms(d.ty)
          for (_ <- 0 until mutants) {
            val inType = random.nextInt(8) == 0
            val changed = change(random, pool)
            val ty = if (inType) edit(d.ty, random.nextInt(pool.length - body.length), changed) else d.ty
            val mutant = if (inType) d.body else edit(d.body, random.nextInt(body.length), changed)
            try trace.checkDef(env, "$mutant", ty, mutant, d.transparent, d.isProperty, d.isPartial, d.groundOnly)
            catch { case _: (RuntimeException | StackOverflowError) => () }
          }
        }
      }
    env
  }

  /** Computes `f` on a thread with a stack for deep terms. */
  private def deep[A](f: => A): FutureTask[A] = {
    val task = new FutureTask[A](() => f)
    new Thread(null, task, "export", 1L << 30).start()
    task
  }

  def main(args: Array[String]): Unit = deep(run(args)).get()

  private def same(a: KernelEnv, b: KernelEnv, name: String): Boolean =
    a.defs.get(name).zip(b.defs.get(name)).map((x, y) => Term.alphaEq(x.ty, y.ty) && Term.alphaEq(x.body, y.body))
      .getOrElse(a.inductives.get(name) == b.inductives.get(name) && a.axioms.get(name) == b.axioms.get(name))

  private def run(args: Array[String]): Unit = {
    val trace = new KernelTrace(new BufferedOutputStream(Files.newOutputStream(Path.of(args(0))), 1 << 16))
    val init = ElabEnv(searchPaths = List(Path.of("."), Path.of("stdlib")))
    val turns = new Semaphore(Runtime.getRuntime.availableProcessors)
    val checked = args.toList.drop(2).map { file =>
      file -> deep {
        turns.acquire()
        try Elaborator.checkFile(Path.of(file), init).fold(d => sys.error(d.formatHuman()), _.kernelEnv)
        finally turns.release()
      }
    }.map((file, env) => file -> env.get())
    var env = KernelEnv.empty
    for ((file, from) <- checked) {
      // Files may use one name for different things. Such a file starts from nothing.
      val clash = from.declOrder.find(n => env.contains(n) && !same(env, from, n))
      clash.foreach(n => println(s"  $file starts a new environment, because it has another $n"))
      env = replay(trace, if (clash.isEmpty) env else KernelEnv.empty, from, args(1).toInt)
    }
    trace.close()
    println(f"${trace.questions} questions, answered by the Scala kernel in ${trace.nanos / 1e9}%.2f s")
  }
}
