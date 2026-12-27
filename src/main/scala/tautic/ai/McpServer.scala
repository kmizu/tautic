package tautic.ai

import java.io.{BufferedReader, FileOutputStream, FileDescriptor, InputStreamReader, PrintStream}
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.Path
import tautic.util.Json

/** Model Context Protocol over stdio, one JSON-RPC message per line.
  *
  * Serves the stateless revision 2026-07-28 and the earlier revisions that open with
  * `initialize`. No tool depends on an earlier call, so both share the same handlers.
  */
final class McpServer(tools: AgentTools, version: String) {
  import McpServer.*

  private val info = Json.obj("name" -> Json.Str("tautic"), "title" -> Json.Str("Tautic"), "version" -> Json.Str(version))
  private val capabilities = Json.obj("tools" -> Json.obj())

  /** The reply to one line of input, or `None` for a notification. */
  def handleLine(line: String): Option[Json] = parse(line) match {
    case Left(error) => Some(failure(None, ParseError, s"Parse error: $error"))
    case Right(request: Json.Obj) => handle(request)
    case Right(_) => Some(failure(None, InvalidRequest, "Expected one JSON-RPC message per line"))
  }

  private def parse(line: String): Either[String, Json] =
    try Json.parse(line) catch { case e: NumberFormatException => Left(e.getMessage) }

  private def handle(request: Json): Option[Json] = {
    val id = request.field("id").filter { case _: (Json.Str | Json.Num) => true; case _ => false }
    (request.field("method").flatMap(_.asString), id) match {
      case (Some(method), Some(_)) =>
        val params = request.field("params").getOrElse(Json.obj())
        Some(reply(method, params) match {
          case Right(result) => Json.obj("jsonrpc" -> Json.Str("2.0"), "id" -> id.get, "result" -> result)
          case Left(e) => failure(id, e.code, e.message, e.data)
        })
      // Notifications need no reply, and this server sends no requests that could be answered.
      case (Some(_), None) if request.field("id").isEmpty => None
      case (None, _) if request.field("result").orElse(request.field("error")).isDefined => None
      case _ => Some(failure(id, InvalidRequest, "Invalid request"))
    }
  }

  private def reply(method: String, params: Json): Either[Failure, Json] = {
    val meta = params.field("_meta")
    meta.flatMap(_.field(VersionKey)).flatMap(_.asString) match {
      case Some(Modern) =>
        if (!meta.flatMap(_.field(CapabilitiesKey)).exists(_.isInstanceOf[Json.Obj]))
          Left(Failure(InvalidParams, s"Missing _meta field $CapabilitiesKey"))
        else modern(method, params).map(extend(_, "resultType" -> Json.Str("complete"),
          "_meta" -> Json.obj("io.modelcontextprotocol/serverInfo" -> info)))
      case Some(other) => Left(Failure(UnsupportedVersion, "Unsupported protocol version", Some(Json.obj(
        "supported" -> Json.arr(Json.Str(Modern)), "requested" -> Json.Str(other)))))
      case None => legacy(method, params)
    }
  }

  private def modern(method: String, params: Json): Either[Failure, Json] = {
    // The answer changes only with the installed version.
    def cached(result: Json) = extend(result, "ttlMs" -> Json.Num(3600000), "cacheScope" -> Json.Str("public"))
    method match {
      case "server/discover" => Right(cached(Json.obj("supportedVersions" -> Json.arr(Json.Str(Modern)),
        "capabilities" -> capabilities, "instructions" -> Json.Str(Instructions))))
      case "tools/list" => Right(cached(toolList))
      case "tools/call" => call(params)
      case other => unknown(other)
    }
  }

  private def legacy(method: String, params: Json): Either[Failure, Json] = method match {
    case "initialize" =>
      val wanted = params.field("protocolVersion").flatMap(_.asString).filter(Legacy.contains)
      Right(Json.obj("protocolVersion" -> Json.Str(wanted.getOrElse(Legacy.head)), "capabilities" -> capabilities,
        "serverInfo" -> info, "instructions" -> Json.Str(Instructions)))
    case "ping" => Right(Json.obj())
    case "tools/list" => Right(toolList)
    case "tools/call" => call(params)
    case "server/discover" => Left(Failure(InvalidParams, s"Missing _meta field $VersionKey"))
    case other => unknown(other)
  }

  private def toolList: Json = Json.obj("tools" -> Json.Arr(AgentTools.specs))

  private def call(params: Json): Either[Failure, Json] = {
    val name = params.field("name").flatMap(_.asString).getOrElse("")
    val arguments = params.field("arguments").getOrElse(Json.obj())
    tools.call(name, arguments).toRight(Failure(InvalidParams, s"Unknown tool: $name")).map { answer =>
      Json.obj("content" -> Json.arr(Json.obj("type" -> Json.Str("text"), "text" -> Json.Str(answer.text))),
        "isError" -> Json.Bool(answer.isError))
    }
  }

  private def unknown(method: String) = Left(Failure(MethodNotFound, s"Method not found: $method"))
}

object McpServer {
  private val Modern = "2026-07-28"
  private val Legacy = List("2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05")
  private val VersionKey = "io.modelcontextprotocol/protocolVersion"
  private val CapabilitiesKey = "io.modelcontextprotocol/clientCapabilities"

  private val ParseError = -32700
  private val InvalidRequest = -32600
  private val MethodNotFound = -32601
  private val InvalidParams = -32602
  private val UnsupportedVersion = -32022

  private final case class Failure(code: Int, message: String, data: Option[Json] = None)

  val Instructions: String =
    "Tautic is a verified programming language and theorem prover (.taut files). It is new, so do not guess its " +
      "syntax or library: read `guide` once before writing code and use `search` for library names. After each edit " +
      "call `check`. It reports every independent error and the goal at each `?hole`. Use `prove` to try several " +
      "proofs of one statement at once, and `run` to execute a program without side effects."

  private def extend(result: Json, fields: (String, Json)*): Json = result match {
    case Json.Obj(existing) => Json.Obj(existing ++ fields)
    case other => other
  }

  private def failure(id: Option[Json], code: Int, message: String, data: Option[Json] = None): Json =
    Json.Obj(List("jsonrpc" -> Json.Str("2.0")) ++ id.map("id" -> _) :+ ("error" -> Json.Obj(
      List("code" -> Json.Num(code), "message" -> Json.Str(message)) ++ data.map("data" -> _))))

  def runStdio(stdlib: Option[Path], version: String): Unit = {
    val input = new BufferedReader(new InputStreamReader(System.in, UTF_8))
    val output = new PrintStream(new FileOutputStream(FileDescriptor.out), true, UTF_8)
    // Only protocol messages may reach standard output.
    System.setOut(System.err)
    val server = new McpServer(new AgentTools(stdlib), version)
    Iterator.continually(input.readLine()).takeWhile(_ != null).filter(_.trim.nonEmpty)
      .flatMap(server.handleLine).foreach { reply =>
        output.print(tautic.syntax.LocalNames.written(reply.compact) + "\n")
        output.flush()
      }
  }
}
