package tautic.lsp

import java.util.concurrent.atomic.AtomicReference
import tautic.elab.ElabEnv
import tautic.explain.Explain
import tautic.syntax.TopDecl

/** Works out what the properties of a document miss on a thread of its own, so that no request waits
  * for it. Only the newest text counts: a later edit ends the search for an earlier one. */
private[lsp] final class Reports(pause: Long = 300L) {
  private final case class Job(uri: String, text: String, decls: List[TopDecl], base: ElabEnv, env: ElabEnv)
  private val next = new AtomicReference[Option[Job]](None)
  @volatile private var done = Map.empty[String, (String, Option[Explain.Report])]
  private val signal = new Object

  /** The environments do not change, so the thread can read them while the server goes on. */
  def request(uri: String, text: String, decls: List[TopDecl], base: ElabEnv, env: ElabEnv): Unit =
    if (!done.get(uri).exists(_._1 == text)) {
      next.set(Some(Job(uri, text, decls, base, env)))
      worker
      signal.synchronized(signal.notifyAll())
    }

  def remove(uri: String): Unit = signal.synchronized {
    done -= uri
    if (next.get.exists(_.uri == uri)) next.set(None)
  }

  /** None while the search goes on. */
  def of(uri: String, text: String): Option[Option[Explain.Report]] = done.get(uri).filter(_._1 == text).map(_._2)

  private lazy val worker: Thread = {
    // Checking recurses with the depth of the data, as on the main thread.
    val t = new Thread(null, () => while (true) turn(), "tautic-reports", 1L << 30)
    t.setDaemon(true)
    t.setPriority(Thread.MIN_PRIORITY)
    t.start()
    t
  }

  private def turn(): Unit = {
    signal.synchronized(while (next.get.isEmpty) signal.wait())
    Thread.sleep(pause)
    val job = next.get
    def current = next.get eq job
    for (j <- job) {
      val report =
        try Explain.of(j.text, j.decls, j.base, j.env, stopped = () => !current)
        catch { case _: StackOverflowError => None }
      signal.synchronized(if (current) {
        done += j.uri -> (j.text -> report)
        next.set(None)
      })
    }
  }
}
