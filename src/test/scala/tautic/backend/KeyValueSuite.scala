package tautic.backend

import java.io.{BufferedInputStream, ByteArrayOutputStream}
import java.net.Socket
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, StandardOpenOption}
import java.util.concurrent.TimeUnit
import scala.concurrent.duration.*
import munit.FunSuite

/** Runs examples/key-value-server with real connections and a log in a file. */
class KeyValueSuite extends FunSuite {
  override val munitTimeout: Duration = 5.minutes

  private val paths = List(Path.of("."), Path.of("stdlib"))
  private val program = Path.of("examples/key-value-server/src/Main.taut")

  /** A client that speaks the protocol of Redis. A reply becomes a short text. */
  private final class Client(port: Int) extends AutoCloseable {
    private val socket = new Socket("127.0.0.1", port)
    socket.setSoTimeout(60000)
    private val in = new BufferedInputStream(socket.getInputStream)

    def send(bytes: Array[Byte]): Unit = { socket.getOutputStream.write(bytes); socket.getOutputStream.flush() }
    def ask(command: String): String = { send(request(command.split(' ')*)); reply() }

    private def line(): String = {
      val out = new ByteArrayOutputStream
      var b = in.read()
      while (b != '\r') { assert(b >= 0, "the server closed the connection"); out.write(b); b = in.read() }
      assertEquals(in.read(), '\n'.toInt)
      out.toString(UTF_8)
    }
    def reply(): String = {
      val first = line()
      val rest = first.drop(1)
      first.head match {
        case '$' if rest == "-1" => "nil"
        case '$' =>
          val data = in.readNBytes(rest.toInt)
          line()
          new String(data, UTF_8)
        case '*' => List.fill(rest.toInt)(reply()).mkString("[", ",", "]")
        case '-' => "error " + rest.takeWhile(_ != ' ')
        case _ => rest
      }
    }
    def ended(): Boolean = in.read() < 0
    def close(): Unit = socket.close()
  }

  private def request(parts: String*): Array[Byte] = {
    val all = parts.map(p => "$" + p.getBytes(UTF_8).length + "\r\n" + p + "\r\n")
    (s"*${parts.size}\r\n" + all.mkString).getBytes(UTF_8)
  }

  private def check(backend: CompileBackend, largeSize: Int, command: Path => List[String]): Unit = {
    val dir = Files.createTempDirectory("tautic-values")
    try {
      val built = NativeCompiler.compile(program, program.getParent +: paths, dir.resolve("app"), backend).fold(e => fail(e), _.outputPath)
      val log = dir.resolve("values.log")

      /** Starts the program at a free port and kills it at the end. */
      def serving(body: Int => Unit): Unit = {
        val p = new ProcessBuilder((command(built) ++ List(log.toString, "0"))*).redirectError(ProcessBuilder.Redirect.INHERIT).start()
        try {
          val first = p.inputReader(UTF_8).readLine()
          assert(first != null, "the server did not start")
          body(first.split(' ').last.toInt)
        } finally {
          p.destroyForcibly()
          p.waitFor(60, TimeUnit.SECONDS)
        }
      }
      def asking(port: Int)(pairs: (String, String)*): Unit = {
        val client = new Client(port)
        try for ((command, expected) <- pairs) assertEquals(client.ask(command), expected, command) finally client.close()
      }

      serving { port =>
        asking(port)(
          "PING" -> "PONG", "SET name 値" -> "OK", "GET name" -> "値", "GET none" -> "nil", "SET name x NX" -> "nil", "SET none x XX" -> "nil",
          "INCR n" -> "1", "INCRBY n 41" -> "42", "DECR n" -> "41", "INCR name" -> "error ERR", "SET n 07" -> "OK", "INCR n" -> "error ERR",
          "APPEND text ab" -> "2", "APPEND text cd" -> "4", "GET text" -> "abcd", "EXISTS text name none text" -> "3",
          "HSET h a 1 b 2" -> "2", "HSET h b 3 c 4" -> "1", "HGET h b" -> "3", "HGETALL h" -> "[a,1,b,3,c,4]", "HSET h a" -> "error ERR",
          "RPUSH l 1 2 3" -> "3", "LPUSH l 0 z" -> "5", "LRANGE l 0 -1" -> "[z,0,1,2,3]", "LRANGE l -2 9" -> "[2,3]", "RPOP l" -> "3", "LPOP l" -> "z",
          "LLEN l" -> "3", "GET l" -> "error WRONGTYPE", "LPUSH name 1" -> "error WRONGTYPE", "MSET p 1 q 2" -> "OK", "MGET p none q l" -> "[1,nil,2,nil]",
          "DEL p q none" -> "2", "SET soon x PX 30" -> "OK", "SET later x EX 9000" -> "OK", "TTL name" -> "-1", "TTL none" -> "-2",
          "what now" -> "error ERR")
        val asked = new Client(port)
        try assert((8900 to 9000).contains(asked.ask("TTL later").toInt)) finally asked.close()
        Thread.sleep(50)
        asking(port)("GET soon" -> "nil", "RPUSH soon y" -> "1", "TTL soon" -> "-1")

        // Many commands in one packet, and one command in many. A large value needs several reads and writes.
        val (one, two) = (new Client(port), new Client(port))
        try {
          val large = "0123456789" * (largeSize / 10)
          val slow = request("SET", "large", large)
          one.send(slow.take(20))
          two.send(Array.fill(1000)(request("INCR", "count")).flatten)
          for (i <- 1 to 1000) assertEquals(two.reply(), i.toString)
          one.send(slow.drop(20))
          assertEquals(one.reply(), "OK")
          assertEquals(two.ask("GET large"), large)
          two.send("*1\r\n+3\r\n".getBytes(UTF_8))
          assertEquals(two.reply(), "error ERR")
          assert(two.ended())
          assertEquals(one.ask("DBSIZE"), "9")
        } finally { one.close(); two.close() }
      }

      // The program was killed. What it had confirmed is still there, and half a command at the end does no harm.
      Files.write(log, request("SET", "half", "value").dropRight(9), StandardOpenOption.APPEND)
      val size = Files.size(log)
      serving { port =>
        assert(Files.size(log) < size, "the log did not get shorter")
        asking(port)("GET name" -> "値", "GET text" -> "abcd", "HGETALL h" -> "[a,1,b,3,c,4]", "LRANGE l 0 -1" -> "[0,1,2]", "LRANGE soon 0 -1" -> "[y]",
          "GET count" -> "1000", "GET half" -> "nil", "DBSIZE" -> "9", "FLUSHALL" -> "OK", "DBSIZE" -> "0")
      }
    } finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p)) finally files.close()
    }
  }

  test("the key-value server answers like Redis and keeps its data when it is killed") {
    assume(LlvmCompiler.clang.isRight, "requires clang")
    check(CompileBackend.Llvm, 3000000, app => List(app.toString))
  }

  test("the key-value server in a JAR") {
    // A JAR keeps bytes in a list, so that large values are slow there.
    check(CompileBackend.Jvm, 30000, app => List("java", "-Xss64m", "-jar", app.toString))
  }
}
