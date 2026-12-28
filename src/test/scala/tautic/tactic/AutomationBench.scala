package tautic.tactic

import java.nio.file.{Files, Path}
import java.util.concurrent.{Executors, ConcurrentLinkedQueue}
import scala.jdk.CollectionConverters.*
import tautic.elab.{ElabEnv, Elaborator}
import tautic.syntax.*

/**
 * Drops the written proof of each property and lets `verify` prove it again, with the declarations in front of it.
 * Usage: AutomationBench [--seconds n] [--jobs n] [--only text] <file or directory>...
 * Prints one line per property: result, milliseconds, milliseconds of the written proof, place and first line of the error.
 */
object AutomationBench {
  final case class Row(place: String, result: String, millis: Long, written: Long, error: String)

  private def files(p: Path): List[Path] =
    if (Files.isDirectory(p)) Files.walk(p).iterator.asScala.filter(_.toString.endsWith(".taut")).toList.sorted else List(p)

  /** Runs on a thread with the stack of the compiler. A result that is late is given up. */
  private def within[A](millis: Long)(work: => A): Option[A] = {
    @volatile var result: Option[A] = None
    val t = new Thread(null, () => result = Some(work), "attempt", 512L << 20)
    t.setDaemon(true)
    t.start()
    t.join(millis)
    val inTime = result
    if (inTime.isEmpty) { t.interrupt(); t.join(20000) }
    inTime
  }

  private def timed[A](work: => A): (A, Long) = {
    val start = System.nanoTime
    val a = work
    (a, (System.nanoTime - start) / 1000000)
  }

  def measure(file: Path, only: Option[String], limit: Long): List[Row] = {
    val rows = List.newBuilder[Row]
    def go(env: ElabEnv, decls: List[TopDecl]): ElabEnv = decls.foldLeft(env) {
      case (e, TopDecl.ModuleDecl(name, inner, _)) =>
        go(e.copy(loadedModules = e.loadedModules + e.names.members.get(name).fold(Packages.key(e.names.pkg, name))(_.key)), inner)
      case (e, d) =>
        // A property that has no proof of its own counts as true for the ones after it.
        val source = d match {
          case p @ TopDecl.DefDecl(_, _, _, _, _, SurfaceExpr.VarExpr("verify", at), true, _, _, _, _, _, _, _) =>
            p.copy(body = SurfaceExpr.TacticBlockExpr(List(TacticStmt.Sorry(at)), at))
          case _ => d
        }
        val (next, written) = timed(Elaborator.elaborateDecls(e, List(source)))
        d match {
          case p: TopDecl.DefDecl if p.isProperty && only.forall(p.name.contains) =>
            val auto = p.copy(body = SurfaceExpr.TacticBlockExpr(List(TacticStmt.AutoVerify(Nil, None, p.span)), p.span))
            val (r, ms) = timed(within(limit)(try Elaborator.elaborateDecls(e, List(auto)) catch { case x: Throwable => Left(tautic.util.Diagnostic(tautic.util.Diagnostic.Severity.Error, "CRASH", x.toString, p.span)) }))
            val (result, error) = r match {
              case None => ("slow", "")
              case Some(Right(_)) => ("ok", "")
              case Some(Left(d)) => (d.code, d.message.linesIterator.drop(1).mkString(" ").take(220))
            }
            rows += Row(s"$file:${p.name}", result, ms, written, error)
          case _ => ()
        }
        next.map(n => if (source eq d) n else n.copy(kernelEnv = n.kernelEnv.copy(defs = n.kernelEnv.defs.map((k, v) =>
          k -> (if (e.kernelEnv.defs.contains(k)) v else v.copy(axiomsUsed = Set.empty)))))).fold(err => { System.err.println(s"$file: ${err.code} ${err.message.take(300)}"); e }, identity)
    }
    val source = Files.readString(file)
    val env = ElabEnv(searchPaths = List(file.toAbsolutePath.getParent, Path.of("stdlib")))
    val paths = SurfaceModules.searchPaths(file.toString, env.searchPaths)
    for (surface <- SurfaceModules.resolve(file.toString, source, paths, env.operators); decls <- surface.parseAll())
      within(3600000)(go(env.in(surface, paths), decls))
    rows.result()
  }

  def main(args: Array[String]): Unit = {
    var (seconds, jobs, only) = (10, 1, Option.empty[String])
    def options(rest: List[String]): List[String] = rest match {
      case "--seconds" :: n :: more => seconds = n.toInt; options(more)
      case "--jobs" :: n :: more => jobs = n.toInt; options(more)
      case "--only" :: s :: more => only = Some(s); options(more)
      case more => more
    }
    val all = options(args.toList).flatMap(a => files(Path.of(a)))
    val pool = Executors.newFixedThreadPool(jobs)
    val rows = new ConcurrentLinkedQueue[Row]
    val work = all.map(f => pool.submit((() => for (r <- measure(f, only, seconds * 1000L)) {
      rows.add(r)
      println(s"${r.result}\t${r.millis}\t${r.written}\t${r.place}\t${r.error}")
    }): Runnable))
    work.foreach(_.get)
    val done = rows.asScala.toList
    println(s"# proved ${done.count(_.result == "ok")} of ${done.size}, ${done.map(_.millis).sum} ms, written proofs ${done.map(_.written).sum} ms")
    sys.exit(0)
  }
}
