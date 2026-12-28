package tautic.verify

import java.nio.file.{Files, Path}
import java.util.concurrent.{ConcurrentHashMap, FutureTask, Semaphore}
import tautic.ai.CounterexampleFinder
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.*
import tautic.runtime.{CompactNumbers, MachineDiscovery}
import tautic.util.Json

/**
 * Asks for counterexamples of the properties in some `.taut` files, explores their machines and computes their values.
 * `tautic-search` in `rust/elab` asks the same and compares the answers.
 *
 * Usage: `SearchExport OUT FILE...`. Each line of OUT is a JSON array of the file, the question and the answer.
 */
object SearchExport {
  /** Enough that the strict evaluation here ends wherever the lazy one of the Rust compiler does. */
  private val maxSteps = 1_000_000

  private val asked = ConcurrentHashMap.newKeySet[(String, Term)]()

  /** `ty` with the opposite conclusion, and without the first condition that nothing mentions. */
  private def changed(ty: Term): List[(String, Term)] = {
    def negated(t: Term): Term = t match {
      case Term.Pi(n, d, c) => Term.Pi(n, d, negated(c))
      case _                => Term.Pi("_", t, Term.Ind("False"))
    }
    def without(t: Term): Option[Term] = t match {
      case Term.Pi(_, d, c) if !Term.freeVarOccurs(c, 0) && !d.isInstanceOf[Term.Ind] => Some(Term.shift(c, -1))
      case Term.Pi(n, d, c) => without(c).map(Term.Pi(n, d, _))
      case _                => None
    }
    List("claim" -> ty, "opposite" -> negated(ty)) ++ without(ty).map("weaker" -> _)
  }

  private def answers(env: ElabEnv): List[(String, String)] = {
    val kernel = env.kernelEnv
    val order = kernel.declOrder.distinct.filter(n => kernel.defs.get(n).exists(d => asked.add((n, d.ty))))
    val refuted = for {
      name <- order if kernel.defs(name).isProperty
      (what, goal) <- changed(kernel.defs(name).ty)
    } yield s"$what $name" -> CounterexampleFinder.falsify(kernel, LocalCtx.empty, goal, timeoutMs = 20_000L, maxSteps = maxSteps)
      .fold("none")(e => e.formatHuman + "\n" + e.toJson.compact)
    val values = for {
      name <- order
      d = kernel.defs(name) if !d.isProperty && !d.ty.isInstanceOf[Term.Pi] && !d.ty.isInstanceOf[Term.USort]
    } yield s"value $name" -> CompactNumbers.evaluate(env, Term.Const(name), maxSteps).fold(identity, Pretty.show(_))
    val directives = env.directives.zipWithIndex.map((d, i) => s"directive $i ${d.directive}" -> d.output)
    refuted ++ values ++ directives ++ MachineDiscovery.discoverMachines(env).flatMap(m => machine(env, m.name))
  }

  private def machine(env: ElabEnv, name: String): List[(String, String)] = {
    val order = env.kernelEnv.declOrder.distinct
    def predicates(arity: Int): List[String] = order.filter { n =>
      def fits(t: Term, left: Int): Boolean = t match {
        case Term.Pi(_, Term.Ind(`name`), c) => left > 0 && fits(c, left - 1)
        case Term.Ind("Bool") | Term.USort(Sort.Prop) => left == 0
        case _ => false
      }
      env.kernelEnv.defs.get(n).exists(d => !d.isProperty && fits(d.ty, arity))
    }
    val one = predicates(1).map(n => n -> Term.Const(n))
    val two = predicates(2).map(n => n -> Term.Const(n))
    val models = ("safety", ModelCheckMode.Safety) ::
      one.flatMap((n, p) => List((s"reach $n", ModelCheckMode.Reach(p)), (s"always $n", ModelCheckMode.Always(p))))
    val graphs = ("safety", GraphCheckMode.Safety) ::
      one.flatMap((n, p) => List((s"reach $n", GraphCheckMode.Reach(p)), (s"always $n", GraphCheckMode.Always(p)))) ++
      two.map((n, p) => (s"step $n", GraphCheckMode.Step(p)))
    val explored = for {
      (what, mode) <- models
      (depth, states, tuples) <- List((5, 200, 8), (2, 3, 2), (0, 1, 1))
    } yield s"model $name $what $depth $states $tuples" ->
      ModelChecker.checkMachine(env, Some(name), mode, depth, states, tuples).fold(identity, { r =>
        val again = (r.witnessSteps ++ r.violationSteps).map(ModelChecker.replayTrace(env, Some(name), _).fold(identity, _.formatHuman))
        (List(r.formatHuman, r.toJson.compact) ++ again).mkString("\n")
      })
    explored ++ (for {
      (what, mode) <- graphs
      (depth, states) <- List((Some(5), 200), (Some(1), 3), (Some(0), 1), (None, 60))
    } yield s"graph $name $what ${depth.fold("all")(_.toString)} $states" ->
      GraphChecker.checkMachine(env, Some(name), mode, depth.getOrElse(5), states, exhaustive = depth.isEmpty)
        .fold(identity, r => r.formatHuman + "\n" + r.toJson.compact))
  }

  /** Computes `f` on a thread with a stack for deep terms. */
  private def deep[A](f: => A): FutureTask[A] = {
    val task = new FutureTask[A](() => f)
    new Thread(null, task, "export", 1L << 30).start()
    task
  }

  def main(args: Array[String]): Unit = {
    val init = ElabEnv(searchPaths = List(Path.of("."), Path.of("stdlib")), skipModelCheckDirectives = true)
    val turns = new Semaphore(Runtime.getRuntime.availableProcessors)
    val found = args.toList.tail.map { file =>
      file -> deep {
        turns.acquire()
        try answers(Elaborator.checkFile(Path.of(file), init).fold(d => sys.error(d.formatHuman()), identity))
        finally turns.release()
      }
    }
    val lines = for ((file, all) <- found; (question, answer) <- all.get())
      yield Json.arr(Json.Str(file), Json.Str(question), Json.Str(answer)).compact
    val out = Path.of(args.head)
    Files.createDirectories(out.toAbsolutePath.getParent)
    Files.writeString(out, lines.mkString("", "\n", "\n"))
    println(s"${lines.length} answers of the Scala compiler")
  }
}
