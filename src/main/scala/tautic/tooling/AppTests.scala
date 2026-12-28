package tautic.tooling

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import scala.util.control.NonFatal
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.{KernelEnv, NbE}
import tautic.runtime.{CompactNumbers, FastDefinitions, Runner}
import tautic.util.Json

/** Each scenario gets a fresh world. Only the checked definitions are shared. */
object AppTests {
  case class Result(name: String, errors: List[String]) {
    def json: Json = Json.obj("name" -> Json.Str(name), "ok" -> Json.Bool(errors.isEmpty),
      "errors" -> Json.Arr(errors.map(Json.Str.apply)))
  }

  /** An HTTP request to the program and what the program must answer. */
  private case class Exchange(label: String, client: () => SimulatedComputer.Client, check: Array[Byte] => List[String])
  private case class Rows(database: String, query: String, rows: List[List[Json]])
  private case class Peer(host: String, port: Int, sends: String, receives: Option[String])

  private case class Scenario(name: String, args: List[String], stdin: List[String], env: Map[String, String], now: BigInt,
    initial: Map[String, String], denied: Set[String], clients: List[Exchange], peers: List[Peer],
    programs: List[SimulatedComputer.Program], commands: Option[List[List[String]]], databases: Map[String, String], rows: List[Rows],
    stdout: String, stderr: Option[String], exitCode: Option[Int], expected: Option[Map[String, String]]) {

    def run(kernel: KernelEnv, natives: NbE.Natives, operations: Set[String]): Result = {
      val connecting = clients.map(_.client())
      val others = peers.map(p => new SimulatedComputer.Peer(p.host, p.port, p.sends.getBytes(UTF_8)))
      val computer = new SimulatedComputer(args, stdin, env, now, initial, denied, connecting, others, programs)
      try {
        val unprepared = databases.toList.flatMap((path, sql) => computer.databases.prepare(path, sql).left.toOption.map(e => s"database ${Json.Str(path).compact}: $e"))
        if (unprepared.nonEmpty) Result(name, unprepared) else run(kernel, natives, operations, computer, connecting, others)
      } finally computer.databases.delete()
    }

    private def run(kernel: KernelEnv, natives: NbE.Natives, operations: Set[String], computer: SimulatedComputer, connecting: List[SimulatedComputer.Client],
        others: List[SimulatedComputer.Peer]): Result = {
      val errors = List.newBuilder[String]
      def compare(what: String, wanted: String, got: String): Unit =
        if (wanted != got) errors += s"$what expected ${Json.Str(wanted).compact}, got ${Json.Str(got).compact}"

      val raised = Runner.runEnv(kernel, computer.host, simulated = true, natives = natives, operations = operations) match {
        case Left(err) if err.startsWith(Runner.unhandledFail) => Some(err)
        // A server never ends. It has done its work when every client was served.
        case Left(_) if computer.endedWaiting && clients.nonEmpty && computer.notServed.isEmpty => None
        case Left(err) => return Result(name, List(err))
        case Right(_) => None
      }
      if (raised.nonEmpty && !exitCode.contains(1)) errors ++= raised
      compare("stdout", stdout, computer.stdout)
      stderr.foreach(compare("stderr", _, computer.stderr + raised.fold("")(_ + "\n")))
      exitCode.foreach(code => compare("exitCode", code.toString, (if (raised.nonEmpty) 1 else computer.exitCode).toString))
      clients.zip(connecting).foreach { (exchange, client) =>
        if (computer.notServed.contains(client)) errors += s"${exchange.label}: the program ended before it connected"
        else errors ++= exchange.check(client.received.toByteArray).map(e => s"${exchange.label}: $e")
      }
      peers.zip(others).foreach((peer, other) => peer.receives.foreach(compare(s"data for ${peer.host}:${peer.port}", _, other.received.toString(UTF_8))))
      commands.foreach { wanted =>
        def show(all: List[List[String]]) = Json.Arr(all.map(c => Json.Arr(c.map(Json.Str.apply)))).compact
        if (wanted != computer.ran) errors += s"commands expected ${show(wanted)}, got ${show(computer.ran)}"
      }
      expected.foreach { wanted =>
        val files = computer.files
        (wanted.keySet ++ files.keySet).toList.sorted.foreach { key =>
          def show(m: Map[String, String]) = m.get(key).map(s => Json.Str(s).compact).getOrElse("<absent>")
          if (wanted.get(key) != files.get(key))
            errors += s"file ${Json.Str(key).compact} expected ${show(wanted)}, got ${show(files)}"
        }
      }
      computer.databases.closeAll()
      rows.foreach { wanted =>
        def show(all: List[List[Json]]) = Json.Arr(all.map(Json.Arr.apply)).compact
        val at = s"rows of ${Json.Str(wanted.query).compact} in ${Json.Str(wanted.database).compact}"
        computer.databases.query(wanted.database, wanted.query) match {
          case Left(error) => errors += s"$at: $error"
          case Right(got) => if (got != wanted.rows) errors += s"$at expected ${show(wanted.rows)}, got ${show(got)}"
        }
      }
      Result(name, errors.result())
    }
  }

  /** An HTTP response. The names of the headers are in lower case. */
  private case class Answer(status: Int, headers: List[(String, String)], text: String)
  private def httpAnswer(bytes: Array[Byte]): Option[Answer] = {
    val all = new String(bytes, UTF_8)
    val end = all.indexOf("\r\n\r\n")
    if (end < 0) None
    else {
      val lines = all.take(end).split("\r\n").toList
      val headers = lines.tail.map(_.span(_ != ':')).map((n, v) => n.toLowerCase(java.util.Locale.ROOT) -> v.drop(1).trim)
      lines.head.split(' ').lift(1).flatMap(_.toIntOption).map(Answer(_, headers, all.drop(end + 4)))
    }
  }

  private def decode(data: Json): List[Scenario] = {
    def invalid(msg: String): Nothing = throw new IllegalArgumentException(msg)
    def fields(j: Json, where: String): Map[String, Json] = j match {
      case Json.Obj(xs) if xs.toMap.size == xs.size => xs.toMap
      case Json.Obj(_) => invalid(s"$where has duplicate keys")
      case _ => invalid(s"$where must be an object")
    }
    val items = data match {
      case Json.Arr(xs) if xs.nonEmpty => xs
      case _ => invalid("Expected a non-empty array of test cases")
    }
    val keys = Set("name", "args", "stdin", "env", "now", "files", "denyWrites", "requests", "clients", "peers", "programs", "expectCommands",
      "databases", "expectRows", "stdout", "stderr", "exitCode", "expectFiles")
    val cases = items.zipWithIndex.map { (item, index) =>
      val at = s"Case ${index + 1}"
      val obj = fields(item, at)
      (obj.keySet -- keys).foreach(k => invalid(s"$at unknown field '$k'"))
      def str(key: String, j: Json): String = j match {
        case Json.Str(s) => s
        case _ => invalid(s"$at requires a string for '$key'")
      }
      def texts(key: String, j: Json): List[String] = j match {
        case Json.Arr(xs) => xs.map(str(key, _))
        case _ => invalid(s"$at '$key' must be a string array")
      }
      def strings(key: String) = texts(key, obj.getOrElse(key, Json.Arr(Nil)))
      def files(key: String) = obj.get(key).map(j =>
        fields(j, s"$at $key").map((p, v) => p -> str(key, v)))
      val name = str("name", obj.getOrElse("name", Json.Null))
      if (name.trim.isEmpty) invalid(s"$at needs a name")

      def integer(where: String, j: Json, low: Long, high: Long): Long = j match {
        case Json.Num(n) if n >= low && n <= high && n == n.toLong => n.toLong
        case _ => invalid(s"$where must be an integer from $low to $high")
      }
      def records(key: String, allowed: Set[String])(read: (String, Map[String, Json]) => Unit): Unit = obj.get(key).foreach {
        case Json.Arr(xs) => xs.zipWithIndex.foreach { (item, i) =>
          val where = s"$at $key ${i + 1}"
          val some = fields(item, where)
          (some.keySet -- allowed).foreach(k => invalid(s"$where unknown field '$k'"))
          read(where, some)
        }
        case _ => invalid(s"$at '$key' must be an array of objects")
      }
      def port(where: String, some: Map[String, Json]) = some.get("port").map(integer(s"$where port", _, 1, 65535).toInt)
      def needed(where: String, some: Map[String, Json], key: String) = str(key, some.getOrElse(key, invalid(s"$where needs '$key'")))

      val clients = List.newBuilder[Exchange]
      records("clients", Set("port", "sends", "receives")) { (where, some) =>
        val sends = needed(where, some, "sends").getBytes(UTF_8)
        val receives = some.get("receives").map(str("receives", _))
        clients += Exchange(where.drop(at.length + 1), () => new SimulatedComputer.Client(port(where, some), sends), bytes => {
          val got = new String(bytes, UTF_8)
          receives.filter(_ != got).map(wanted => s"expected ${Json.Str(wanted).compact}, got ${Json.Str(got).compact}").toList
        })
      }
      records("requests", Set("port", "method", "path", "headers", "body", "status", "expectHeaders", "response", "contains")) { (where, some) =>
        val method = some.get("method").fold(if (some.contains("body")) "POST" else "GET")(str("method", _))
        val path = needed(where, some, "path")
        if (!method.matches("[A-Z]+") || !path.matches("[!-~]+")) invalid(s"$where needs a method in capital letters and a path without spaces")
        val body = some.get("body").fold("")(str("body", _)).getBytes(UTF_8)
        val headers = some.get("headers").toList.flatMap(fields(_, s"$where headers")).map((n, v) => n -> str(n, v))
        headers.foreach((n, v) =>
          if (!n.matches("[!#$%&'*+.^_`|~0-9A-Za-z-]+") || v.exists(_ < ' ')) invalid(s"$where has the invalid header ${Json.Str(n).compact}"))
        val usual = List("Host" -> "localhost", "Content-Length" -> body.length.toString)
          .filterNot((n, _) => headers.exists(_._1.equalsIgnoreCase(n)))
        val head = (s"$method $path HTTP/1.1" :: (usual ++ headers).map((n, v) => s"$n: $v")).mkString("", "\r\n", "\r\n\r\n").getBytes(UTF_8)
        val status = some.get("status").fold(200)(integer(s"$where status", _, 100, 599).toInt)
        val response = some.get("response").map(str("response", _))
        val parts = some.get("contains").toList.flatMap(texts("contains", _))
        val wantedHeaders = some.get("expectHeaders").toList.flatMap(fields(_, s"$where expectHeaders")).map {
          case (n, Json.Null) => n -> None
          case (n, v) => n -> Some(str(n, v))
        }
        clients += Exchange(s"$method $path", () => new SimulatedComputer.Client(port(where, some), head ++ body), bytes => httpAnswer(bytes) match {
          case None => List("no HTTP response")
          case Some(Answer(code, _, text)) if code != status => List(s"status expected $status, got $code: ${Json.Str(text).compact}")
          case Some(Answer(_, got, text)) =>
            wantedHeaders.flatMap { (n, wanted) =>
              val values = got.collect { case (other, v) if other.equalsIgnoreCase(n) => v }
              def show(vs: Iterable[String]) = if (vs.isEmpty) "<absent>" else vs.map(Json.Str(_).compact).mkString(" and ")
              Option.when(wanted.fold(values.nonEmpty)(!values.contains(_)))(s"header $n expected ${show(wanted)}, got ${show(values)}")
            } ++
              response.filter(_ != text).map(wanted => s"response expected ${Json.Str(wanted).compact}, got ${Json.Str(text).compact}") ++
              parts.filterNot(text.contains).map(part => s"response without ${Json.Str(part).compact}: ${Json.Str(text).compact}")
        })
      }
      val peers = List.newBuilder[Peer]
      records("peers", Set("host", "port", "sends", "receives")) { (where, some) =>
        peers += Peer(needed(where, some, "host"), port(where, some).getOrElse(invalid(s"$where needs 'port'")),
          needed(where, some, "sends"), some.get("receives").map(str("receives", _)))
      }
      val programs = List.newBuilder[SimulatedComputer.Program]
      records("programs", Set("program", "args", "stdout", "stderr", "exitCode")) { (where, some) =>
        programs += SimulatedComputer.Program(needed(where, some, "program"), some.get("args").map(texts("args", _)),
          some.get("stdout").fold("")(str("stdout", _)), some.get("stderr").fold("")(str("stderr", _)),
          some.get("exitCode").fold(0)(integer(s"$where exitCode", _, 0, 255).toInt))
      }
      val commands = obj.get("expectCommands").map {
        case Json.Arr(xs) => xs.map(texts("expectCommands", _))
        case _ => invalid(s"$at 'expectCommands' must be an array of string arrays")
      }
      val rows = List.newBuilder[Rows]
      records("expectRows", Set("database", "query", "rows")) { (where, some) =>
        val wanted = some.get("rows") match {
          case Some(Json.Arr(xs)) => xs.map {
            case Json.Arr(values) if values.forall { case Json.Null | _: Json.Num | _: Json.Str => true; case _ => false } => values
            case _ => invalid(s"$where 'rows' must be an array of arrays with texts, numbers and null")
          }
          case _ => invalid(s"$where needs 'rows', an array of arrays")
        }
        rows += Rows(needed(where, some, "database"), needed(where, some, "query"), wanted)
      }
      Scenario(name, strings("args"), strings("stdin"), files("env").getOrElse(Map.empty),
        obj.get("now").fold(0L)(integer(s"$at now", _, 0, 1L << 52)), files("files").getOrElse(Map.empty),
        strings("denyWrites").toSet, clients.result(), peers.result(), programs.result(), commands,
        files("databases").getOrElse(Map.empty), rows.result(), str("stdout", obj.getOrElse("stdout", Json.Null)),
        obj.get("stderr").map(str("stderr", _)), obj.get("exitCode").map(integer(s"$at exitCode", _, 0, 255).toInt), files("expectFiles"))
    }
    if (cases.map(_.name).distinct.size != cases.size) invalid("Duplicate test names")
    cases
  }

  def run(file: Path, paths: List[Path], strict: Boolean, total: Boolean, classical: Boolean = false): Either[String, List[Result]] = {
    val suite = file.resolveSibling(file.getFileName.toString.stripSuffix(".taut") + ".test.json")
    try {
      if (!Files.isRegularFile(suite)) Left(s"Missing test cases: $suite")
      else Json.parse(Files.readString(suite)).left.map(e => s"$suite: $e").flatMap { data =>
        val tests = decode(data)
        ProofStore.reuse(ElabEnv(searchPaths = paths), strict)(Elaborator.checkFile(file, _)) match {
          case Left(d) => Left(d.formatHuman(Some(Files.readString(file))))
          case Right(env) =>
            val kernel = env.kernelEnv
            val rejected = tautic.elab.AxiomPolicy.rejected(kernel, strict, classical)
            if (rejected.nonEmpty) Left("Strict test rejected axioms: " + rejected.mkString(", "))
            else if (total && kernel.allPartialDefs.nonEmpty) Left("Total test rejected partial definitions: " + kernel.allPartialDefs.mkString(", "))
            else Right(tests.map(_.run(kernel, FastDefinitions.evaluator(env), CompactNumbers.operations(env))))
        }
      }
    } catch {
      case NonFatal(e) => Left(s"$suite: ${e.getMessage}")
    }
  }
}
