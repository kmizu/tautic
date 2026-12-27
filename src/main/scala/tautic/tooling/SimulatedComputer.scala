package tautic.tooling

import java.nio.charset.StandardCharsets.UTF_8
import scala.collection.mutable
import tautic.runtime.HostOps.Reply
import tautic.runtime.RuntimeHost

/** A computer in memory for `tautic test`, with the rules of `stdlib/Simulation.taut`. */
private[tooling] final class SimulatedComputer(args: List[String], stdin: List[String], env: Map[String, String],
    now: BigInt, initial: Map[String, String], denied: Set[String], clients: List[SimulatedComputer.Client],
    peers: List[SimulatedComputer.Peer], programs: List[SimulatedComputer.Program] = Nil) {
  import SimulatedComputer.*

  private val input = stdin.iterator
  private val output, errors = new StringBuilder
  private var clock = now
  private var code = 0
  private var waits = false
  private var current = initial
  private var next = 1
  private val listeners = mutable.LinkedHashMap.empty[Int, Int]
  private val talks = mutable.LinkedHashMap.empty[Int, Talk]
  // The answers to `Dialed`.
  private val dials = mutable.LinkedHashMap.empty[Int, Reply]
  private val commands = mutable.ListBuffer.empty[List[String]]
  private val arriving = clients.to(mutable.ListBuffer)
  val databases = new SimulatedDatabases(path => current.get(path), denied)

  def stdout: String = output.result()
  def stderr: String = errors.result()
  def exitCode: Int = code
  def files: Map[String, String] = current
  /** The other programs that ran, each with its arguments. */
  def ran: List[List[String]] = commands.toList
  /** Whether the program waited for something that never happens. */
  def endedWaiting: Boolean = waits
  def notServed: List[Client] = arriving.toList

  private def write(path: String, text: String): Boolean = !denied(path) && {
    current = current.updated(path, text)
    true
  }

  /** How many random bytes the program has. They count up, so that two tokens are different. */
  private var random = 0
  /** How often the program has looked for clients in vain while one is on its way. */
  private var looks = 0

  private def opened(talk: Talk, second: String): Reply = {
    talks(next) = talk
    next += 1
    Reply.of((next - 1).toString, second)
  }

  private def waited(timeout: BigInt, reply: Reply): Reply =
    if (timeout > 0 && timeout < (BigInt(1) << 50)) {
      clock += timeout
      reply
    } else {
      waits = true
      throw new IllegalStateException("The program waits for something that never happens in this test")
    }

  private def clientFor(port: Int): Option[Client] = arriving.find(_.port.forall(_ == port))

  private def names(path: String): Reply = {
    val prefix = if (path == ".") "" else if (path.endsWith("/")) path else path + "/"
    val found = current.keySet.collect { case p if p.startsWith(prefix) => p.drop(prefix.length).takeWhile(_ != '/') }.toArray
    if (path.isEmpty || (found.isEmpty && path != ".")) Reply.failed("failed")
    else Reply.of(found.sortWith((a, b) => java.util.Arrays.compareUnsigned(a.getBytes(UTF_8), b.getBytes(UTF_8)) < 0)*)
  }

  private def portAllowed(host: String, port: BigInt) = host.nonEmpty && port >= 0 && port <= 65535

  private def talking(socket: String)(use: Talk => Reply): Reply =
    socket.toIntOption.flatMap(talks.get).fold(absent(socket))(use)

  private def absent(socket: String) = Reply.failed(if (socket.toIntOption.exists(dials.contains)) "failed" else "closed")

  private def request(op: String, args: List[Any]): Reply = (op, args) match {
    case ("PrintError", List(text: String)) =>
      errors.append(text).append('\n')
      Reply.of()
    case ("SetExitCode", List(n: String)) =>
      val wanted = BigInt(n)
      if (wanted >= 0 && wanted <= 255) {
        code = wanted.toInt
        Reply.of()
      } else Reply.failed("failed")
    case ("GetEnv", List(name: String)) => env.get(name).fold(Reply.failed("failed"))(Reply.of(_))
    case ("Now", _) => Reply.of(clock.toString)
    case ("AppendFile", List(p: String, text: String)) => Reply.when(p.nonEmpty && write(p, current.getOrElse(p, "") + text))
    case ("DeleteFile", List(p: String)) =>
      val ok = current.contains(p) && !denied(p)
      if (ok) current -= p
      Reply.when(ok)
    case ("ListFiles", List(p: String)) => names(p)
    case ("ReadBytes", List(p: String)) => current.get(p).fold(Reply.failed("failed"))(s => Reply.of(s.getBytes(UTF_8)))
    case ("ReadLines", List(p: String, start: String, count: String)) => current.get(p).fold(Reply.failed("failed")) { s =>
      if (BigInt(start) < 0 || BigInt(count) < 1) Reply.failed("invalid")
      else {
        val bytes = s.getBytes(UTF_8)
        val from = BigInt(start).min(bytes.length).toInt
        tautic.runtime.HostOps.lines(new java.io.ByteArrayInputStream(bytes, from, bytes.length - from), BigInt(start).toLong, BigInt(count).toLong)
      }
    }
    case ("WriteBytes", List(p: String, bytes: Array[Byte])) =>
      decoded(bytes).fold(Reply.failed("unavailable"))(text => Reply.when(p.nonEmpty && write(p, text)))
    case ("AppendBytes", List(p: String, bytes: Array[Byte])) =>
      decoded(bytes).fold(Reply.failed("unavailable"))(text => Reply.when(p.nonEmpty && write(p, current.getOrElse(p, "") + text)))
    case ("MoveFile", List(from: String, to: String)) =>
      val text = current.get(from).filter(_ => to.nonEmpty && !denied(from) && !denied(to))
      text.foreach { t =>
        current -= from
        write(to, t)
      }
      Reply.when(text.nonEmpty)
    case ("SyncFile", List(p: String)) => Reply.when(current.contains(p))
    case ("RandomBytes", List(n: String)) =>
      val count = BigInt(n)
      if (count < 0 || count > 65536) Reply.failed("invalid")
      else {
        random += count.toInt
        Reply.of(Array.tabulate(count.toInt)(i => (random - count.toInt + i).toByte))
      }
    case ("Run", List(program: String, args: Array[String], _: Array[Byte], env: Array[String], _, _)) =>
      if (program.isEmpty || env.exists(_.indexOf('=') < 1)) Reply.failed("invalid")
      else programs.find(p => p.name == program && p.args.forall(_ == args.toList)).fold(Reply.failed("not found")) { p =>
        commands += program :: args.toList
        Reply.values(Array[AnyRef](java.math.BigInteger.valueOf(p.exitCode), p.stdout.getBytes(UTF_8), p.stderr.getBytes(UTF_8)))
      }
    case ("CallC", List(signature: String, args: Array[AnyRef @unchecked])) => databases.call(signature, args)
    case ("Connect", List(host: String, port: String, _)) =>
      if (BigInt(port) == 0 || !portAllowed(host, BigInt(port))) Reply.failed("invalid")
      else peers.find(p => p.host == host && p.port == BigInt(port)).fold(Reply.failed("refused")) { peer =>
        opened(Talk(peer.sends, peer.received), host)
      }
    // The connection exists or has failed at once, but only `Dialed` tells.
    case ("Dial", List(host: String, port: String, _, _, _)) =>
      if (BigInt(port) == 0 || !portAllowed(host, BigInt(port))) Reply.failed("invalid")
      else {
        peers.find(p => p.host == host && p.port == BigInt(port)) match {
          case None => dials(next) = Reply.failed("refused")
          case Some(peer) =>
            dials(next) = Reply.of(host)
            talks(next) = Talk(peer.sends, peer.received)
        }
        next += 1
        Reply.of((next - 1).toString)
      }
    case ("Dialed", List(socket: String)) =>
      val id = socket.toIntOption.getOrElse(0)
      dials.get(id) match {
        case Some(answer) =>
          if (answer.failure != null) dials -= id
          answer
        case None => Reply.failed(if (talks.contains(id) || listeners.contains(id)) "failed" else "closed")
      }
    case ("Listen", List(host: String, port: String)) =>
      val chosen = if (BigInt(port) == 0) BigInt(49151 + next) else BigInt(port)
      if (!portAllowed(host, BigInt(port))) Reply.failed("invalid")
      else if (listeners.valuesIterator.exists(_ == chosen)) Reply.failed("in use")
      else {
        listeners(next) = chosen.toInt
        next += 1
        Reply.of((next - 1).toString, chosen.toString)
      }
    case ("Accept", List(socket: String, timeout: String)) =>
      socket.toIntOption.flatMap(listeners.get).fold(absent(socket)) { port =>
        clientFor(port) match {
          case None => waited(BigInt(timeout), Reply.failed("timeout"))
          case Some(client) =>
            arriving -= client
            opened(Talk(client.sends, client.received), "127.0.0.1")
        }
      }
    case ("Receive", List(socket: String, limit: String, _)) =>
      if (BigInt(limit) < 1) Reply.failed("invalid")
      else talking(socket) { talk =>
        val part = talk.sends.slice(talk.taken, talk.taken + BigInt(limit).min(65536).toInt)
        talk.taken += part.length
        Reply.of(part)
      }
    case ("Send", List(socket: String, bytes: Array[Byte], _)) => talking(socket) { talk =>
      talk.received.writeBytes(bytes)
      Reply.of()
    }
    case ("SendSome", List(socket: String, bytes: Array[Byte])) => talking(socket) { talk =>
      talk.received.writeBytes(bytes)
      Reply.of(bytes.length.toString)
    }
    // A client sends the same bytes with and without TLS.
    case ("ServeTls", List(socket: String, _, _)) =>
      if (socket.toIntOption.exists(listeners.contains)) Reply.of() else talking(socket)(_ => Reply.failed("failed"))
    case ("Ready", List(reading: String, writing: String, timeout: String)) =>
      def split(ids: String) = ids.split(",").toList.filter(_.nonEmpty)
      def listener(id: String) = id.toIntOption.flatMap(listeners.get)
      // Connections come first, so that one client is served before the next one arrives.
      val ready = (split(reading) ++ split(writing)).filter(listener(_).isEmpty)
      val some = if (ready.nonEmpty) ready else split(reading).filter(listener(_).exists(clientFor(_).nonEmpty))
      // A program that waits for only a millisecond has other work. The next client comes when the clients before
      // it have answers, or after a thousand of these looks, for a program that needs two clients at a time.
      val early = ready.isEmpty && timeout == "1" && looks < 1000 && talks.valuesIterator.exists(_.received.size == 0)
      if (some.isEmpty) waited(BigInt(timeout), Reply.of())
      else if (early) {
        looks += 1
        waited(1, Reply.of())
      } else {
        if (ready.isEmpty) looks = 0
        Reply.of(some*)
      }
    case ("Close", List(socket: String)) =>
      val id = socket.toIntOption.getOrElse(0)
      val dialed = dials.remove(id).nonEmpty
      if (talks.remove(id).isEmpty && listeners.remove(id).isEmpty && !dialed) Reply.failed("closed") else Reply.of()
    case _ => Reply.failed("unavailable")
  }

  private def folded(text: String, seed: String, step: (String, String) => Option[String]): Option[String] = {
    var state = Option(seed)
    var rest = text
    while (state.nonEmpty && rest.nonEmpty) {
      val end = rest.indexOf('\n')
      state = step(state.get, if (end < 0) rest else rest.take(end).stripSuffix("\r"))
      rest = if (end < 0) "" else rest.drop(end + 1)
    }
    state
  }

  private def streamed(paths: List[String], width: Int, seed: String, step: (String, String) => Option[String]): Either[String, String] =
    if (width < 1 || width > 64) Left("width")
    else paths.foldLeft[Either[String, String]](Right(seed)) { (state, path) =>
      for {
        acc <- state
        text <- current.get(path).toRight("read:" + path)
        result <- folded(text, acc, step).toRight("stop:" + path)
      } yield result
    }

  val host: RuntimeHost = RuntimeHost(args, () => input.nextOption().getOrElse(""),
    s => output.append(s), s => output.append(s).append('\n'), p => current.get(p), write,
    replaceFile = write,
    foldLines = (p, seed, step) => current.get(p).flatMap(folded(_, seed, step)),
    readBoth = (a, b) => current.get(a).zip(current.get(b)),
    compareReplace = (p, expected, text) => current.get(p).flatMap { old =>
      if (old != expected) Some(false) else if (write(p, text)) Some(true) else None
    },
    streamGroup = streamed,
    readInput = () => input.nextOption(),
    request = request)
}

private[tooling] object SimulatedComputer {
  /** Connects to `port`, or to any port if there is none. */
  final class Client(val port: Option[Int], val sends: Array[Byte]) {
    val received = new java.io.ByteArrayOutputStream
  }
  /** Sends the same bytes to every connection. */
  final class Peer(val host: String, val port: Int, val sends: Array[Byte]) {
    val received = new java.io.ByteArrayOutputStream
  }
  /** Another program. Without `args`, it answers whatever its arguments are. */
  final case class Program(name: String, args: Option[List[String]], stdout: String, stderr: String, exitCode: Int)
  private final class Talk(val sends: Array[Byte], val received: java.io.ByteArrayOutputStream) {
    var taken = 0
  }

  private def decoded(bytes: Array[Byte]): Option[String] =
    try Some(UTF_8.newDecoder().decode(java.nio.ByteBuffer.wrap(bytes)).toString)
    catch { case _: java.nio.charset.CharacterCodingException => None }
}
