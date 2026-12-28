package tautic.runtime

import com.sun.net.httpserver.{HttpExchange, HttpServer}
import java.net.InetSocketAddress
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path}
import java.util.concurrent.Executors
import tautic.elab.{ElabEnv, Elaborator}
import tautic.kernel.{KernelEnv, NbE, Term, Value}

final class RunningWebApp(
  private val server: HttpServer,
  val port: Int,
  val appName: String
) {
  def url: String = s"http://localhost:$port"
  def stop(): Unit = server.stop(0)
}

/**
 * Live zero-dependency HTTP server that executes any verified `WebApp[S]`
 * (defined in `stdlib/Web.taut`) directly via Tautic's NbE runtime.
 */
object WebServer {

  def start(
    filePath: Path,
    searchPaths: List[Path],
    port: Int = 8080,
    strict: Boolean = false
  ): Either[String, RunningWebApp] = {
    val sourceOpt = if (Files.exists(filePath)) Some(Files.readString(filePath)) else None
    Elaborator.checkFile(filePath, ElabEnv(searchPaths = searchPaths)) match {
      case Left(diag) =>
        Left(diag.formatHuman(sourceOpt))
      case Right(env) =>
        if (strict && env.kernelEnv.allAxiomsUsed.nonEmpty) {
          Left(s"Strict serve-web rejected: '${filePath}' uses axiom(s): ${tautic.syntax.LocalNames.shown(env.kernelEnv.allAxiomsUsed).mkString(", ")}")
        } else {
          val kEnv = env.kernelEnv
          val entryNameOpt = List("app", "webApp", "main").find(kEnv.defs.contains)
          entryNameOpt match {
            case None =>
              Left("No `def app: WebApp[S]` (or `webApp` / `main`) found in file.")
            case Some(entryName) =>
              startFromEnv(kEnv, entryName, port)
          }
        }
    }
  }

  def startFromEnv(
    kernelEnv: KernelEnv,
    entryName: String,
    port: Int
  ): Either[String, RunningWebApp] = {
    val initFuel = new NbE.Fuel(5_000_000)
    val appVal = NbE.evaluate(kernelEnv, Nil, Term.Const(entryName), initFuel)
    appVal match {
      case Value.VCtor("WebApp", _, args) if args.length >= 2 =>
        val initState = args(args.length - 2)
        val handleFn = args.last
        val stateLock = new Object
        var currentState: Value = initState

        val server = HttpServer.create(new InetSocketAddress("127.0.0.1", port), 0)
        val actualPort = server.getAddress.getPort

        server.createContext(
          "/",
          (exchange: HttpExchange) => {
            try {
              val methodVal = encodeMethod(exchange.getRequestMethod)
              val rawPath = Option(exchange.getRequestURI.getPath).getOrElse("/")
              val rawQuery = Option(exchange.getRequestURI.getRawQuery).filter(_.nonEmpty)
              val path = rawQuery.map(q => s"$rawPath?$q").getOrElse(rawPath)
              val reqBody = new String(exchange.getRequestBody.readAllBytes(), StandardCharsets.UTF_8)
              val reqVal = Value.VCtor(
                "HttpRequest",
                "Mk",
                List(methodVal, Value.VStrLit(path), Value.VStrLit(reqBody))
              )

              val respVal = stateLock.synchronized {
                val fuel = new NbE.Fuel(5_000_000)
                val appliedState = NbE.applyValue(kernelEnv, handleFn, currentState, fuel)
                val stepOut = NbE.applyValue(kernelEnv, appliedState, reqVal, fuel)
                stepOut match {
                  case Value.VCtor("StepOut", _, outArgs) if outArgs.length >= 2 =>
                    currentState = outArgs(outArgs.length - 2)
                    outArgs.last
                  case other =>
                    throw new IllegalStateException(s"WebApp.handle did not return StepOut: $other")
                }
              }

              val (status, contentType, body) = decodeResponse(respVal)
              val bodyBytes = body.getBytes(StandardCharsets.UTF_8)
              if (contentType.startsWith("redirect:")) {
                exchange.getResponseHeaders.set("Location", contentType.stripPrefix("redirect:"))
                exchange.getResponseHeaders.set("Content-Type", "text/plain; charset=utf-8")
              } else {
                exchange.getResponseHeaders.set("Content-Type", contentType)
              }
              exchange.getResponseHeaders.set("Cache-Control", "no-store")
              exchange.sendResponseHeaders(status, bodyBytes.length.toLong)
              val out = exchange.getResponseBody
              try out.write(bodyBytes)
              finally out.close()
            } catch {
              case e: Throwable =>
                val errBytes = s"Tautic WebServer error: ${e.getMessage}".getBytes(StandardCharsets.UTF_8)
                exchange.getResponseHeaders.set("Content-Type", "text/plain; charset=utf-8")
                exchange.sendResponseHeaders(500, errBytes.length.toLong)
                val out = exchange.getResponseBody
                try out.write(errBytes)
                finally out.close()
            }
          }
        )

        server.setExecutor(Executors.newCachedThreadPool())
        server.start()
        Right(new RunningWebApp(server, actualPort, entryName))

      case other =>
        Left(s"Definition '$entryName' must evaluate to a `WebApp[S]`, found: $other")
    }
  }

  private def encodeMethod(m: String): Value = m.toUpperCase match {
    case "POST"   => Value.VCtor("HttpMethod", "Post", Nil)
    case "PUT"    => Value.VCtor("HttpMethod", "Put", Nil)
    case "DELETE" => Value.VCtor("HttpMethod", "Delete", Nil)
    case _        => Value.VCtor("HttpMethod", "Get", Nil)
  }

  private def decodeResponse(v: Value): (Int, String, String) = v match {
    case Value.VCtor("HttpResponse", _, args) if args.length >= 3 =>
      val status = args(args.length - 3) match {
        case Value.VZLit(n) => n.toInt
        case _              => 200
      }
      val ct = args(args.length - 2) match {
        case Value.VStrLit(s) => s
        case _                => "text/plain; charset=utf-8"
      }
      val body = args.last match {
        case Value.VStrLit(s) => s
        case other            => other.toString
      }
      (status, ct, body)
    case other =>
      (500, "text/plain; charset=utf-8", s"Invalid HttpResponse value: $other")
  }
}
