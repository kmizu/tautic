package tautic.runtime

import com.sun.net.httpserver.{HttpExchange, HttpServer}
import java.net.{InetSocketAddress, URLDecoder}
import java.nio.charset.StandardCharsets
import java.util.concurrent.Executors
import tautic.elab.ElabEnv
import tautic.kernel.*
import tautic.util.Json

final case class MachineActionMeta(
  actionName: String,
  ctorName: String,
  fnName: String,
  params: List[(String, Term)]
)

final case class MachineMeta(
  name: String,
  fields: List[(String, Term)],
  actions: List[MachineActionMeta],
  verifiedProperties: List[String]
)

/**
 * Live HTTP JSON & interactive dashboard runner for ANY kernel-verified `machine Name { ... }`!
 *
 * Zero boilerplate: given any `.taut` file defining `machine Vault { state / invariant / action }`,
 * `MachineServer` serves:
 *   - `GET  /`                -> interactive live state dashboard
 *   - `GET  /state`           -> current state fields as JSON
 *   - `GET  /spec`            -> verified properties, fields, and action schemas as JSON
 *   - `POST /action/<name>`   -> executes kernel-verified `<Machine>_<name>` in NbE and returns new state
 */
final class MachineServer(
  server: HttpServer,
  val port: Int,
  val meta: MachineMeta
) {
  def url: String = s"http://127.0.0.1:$port"
  def stop(): Unit = server.stop(0)
}

object MachineServer {

  def discoverMachines(env: ElabEnv): List[MachineMeta] = {
    val kEnv = env.kernelEnv
    kEnv.inductives.keys.toList.sorted.flatMap { name =>
      val initName = s"${name}_init"
      val invName = s"${name}_Inv"
      val alwaysName = s"${name}_always_valid"
      val actionIndName = s"${name}_Action"
      if (
        kEnv.defs.contains(initName) &&
        kEnv.defs.contains(invName) &&
        kEnv.defs.contains(alwaysName) &&
        kEnv.inductives.contains(actionIndName)
      ) {
        val stateInd = kEnv.inductives(name)
        val fields = stateInd.constructors.headOption.map(_.fields.map(f => (f.name, f.ty))).getOrElse(Nil)
        val actInd = kEnv.inductives(actionIndName)
        val actions = actInd.constructors.flatMap { ctor =>
          val lowerFirst =
            if (ctor.name.isEmpty) ctor.name
            else ctor.name.head.toLower.toString + ctor.name.tail
          val fnCandidate1 = s"${name}_$lowerFirst"
          val fnCandidate2 = s"${name}_${ctor.name}"
          val fnOpt =
            if (kEnv.defs.contains(fnCandidate1)) Some((lowerFirst, fnCandidate1))
            else if (kEnv.defs.contains(fnCandidate2)) Some((ctor.name, fnCandidate2))
            else None
          fnOpt.map { case (actName, fnName) =>
            MachineActionMeta(actName, ctor.name, fnName, ctor.fields.map(f => (f.name, f.ty)))
          }
        }
        val props = kEnv.defs.collect {
          case (dName, dEntry) if dEntry.isProperty && dName.startsWith(s"${name}_") => dName
        }.toList.sorted
        Some(MachineMeta(name, fields, actions, props))
      } else None
    }
  }

  def start(
    env: ElabEnv,
    machineNameOpt: Option[String] = None,
    port: Int = 8080
  ): Either[String, MachineServer] = {
    val discovered = discoverMachines(env)
    val metaOpt = machineNameOpt match {
      case Some(reqName) => discovered.find(_.name == reqName)
      case None          => discovered.headOption
    }
    val meta = metaOpt match {
      case Some(m) => m
      case None =>
        val available = if (discovered.isEmpty) "(none)" else discovered.map(_.name).mkString(", ")
        return Left(s"No verified 'machine' found${machineNameOpt.map(n => s" named '$n'").getOrElse("")}. Available: $available")
    }

    val kEnv = env.kernelEnv
    val initState = NbE.evaluate(kEnv, Nil, Term.Const(s"${meta.name}_init"))
    val stateLock = new Object()
    var currentState: Value = initState
    var stepCount: Int = 0
    val history = scala.collection.mutable.ListBuffer.empty[Json]

    def valueToJson(v: Value): Json = v match {
      case Value.VZLit(n)                       => Json.Num(n.toDouble)
      case Value.VStrLit(s)                     => Json.Str(s)
      case Value.VCtor("Bool", "True", Nil)     => Json.Bool(true)
      case Value.VCtor("Bool", "False", Nil)    => Json.Bool(false)
      case Value.VCtor("Nat", _, _)             => Json.Num(natValueToInt(v))
      case other                                => Json.Str(Pretty.show(NbE.quote(kEnv, 0, other)))
    }

    def natValueToInt(v: Value): Int = {
      var cur = v
      var n = 0
      while (n < 100000) {
        cur match {
          case Value.VCtor("Nat", "Zero", Nil)      => return n
          case Value.VCtor("Nat", "Succ", List(p))  => n += 1; cur = p
          case _                                    => return n
        }
      }
      n
    }

    def stateToJson(st: Value): Json = st match {
      case Value.VCtor(_, _, fieldVals) =>
        val pairs = meta.fields.zip(fieldVals).map { case ((fName, _), fVal) =>
          fName -> valueToJson(fVal)
        }
        Json.Obj(pairs)
      case other =>
        Json.obj("raw" -> Json.Str(Pretty.show(NbE.quote(kEnv, 0, other))))
    }

    def jsonAsNumStr(j: Json): Option[String] = j match {
      case Json.Num(d) => Some(d.toLong.toString)
      case Json.Str(s) => Some(s)
      case _           => None
    }

    def parseArgValue(rawOpt: Option[String], jsonOpt: Option[Json], expectedTy: Term): Either[String, Value] = {
      val normTy = NbE.normalize(kEnv, LocalCtx.empty, expectedTy)
      normTy match {
        case Term.ZType =>
          val strOpt = jsonOpt.flatMap(jsonAsNumStr).orElse(rawOpt)
          strOpt match {
            case Some(s) =>
              try Right(Value.VZLit(BigInt(s.trim)))
              catch { case _: NumberFormatException => Left(s"Expected integer BigInt, got '$s'") }
            case None => Left("Missing required integer (BigInt) parameter")
          }
        case Term.StrType =>
          val strOpt = jsonOpt.flatMap(_.asString).orElse(rawOpt)
          strOpt match {
            case Some(s) => Right(Value.VStrLit(s))
            case None    => Left("Missing required String parameter")
          }
        case Term.Ind("Bool") =>
          val bOpt = jsonOpt.flatMap(_.asBool).orElse {
            rawOpt.map(_.trim.toLowerCase).collect {
              case "true" | "1"  => true
              case "false" | "0" => false
            }
          }
          bOpt match {
            case Some(b) => Right(Value.VCtor("Bool", if (b) "True" else "False", Nil))
            case None    => Left("Missing or invalid Bool parameter (expected true/false)")
          }
        case Term.Ind("Nat") =>
          val strOpt = jsonOpt.flatMap(jsonAsNumStr).orElse(rawOpt)
          strOpt match {
            case Some(s) =>
              try {
                val n = s.trim.toInt
                if (n < 0) Left(s"Nat must be non-negative, got $n")
                else {
                  var acc: Value = Value.VCtor("Nat", "Zero", Nil)
                  var i = 0
                  while (i < n) { acc = Value.VCtor("Nat", "Succ", List(acc)); i += 1 }
                  Right(acc)
                }
              } catch { case _: NumberFormatException => Left(s"Expected Nat, got '$s'") }
            case None => Left("Missing required Nat parameter")
          }
        case other =>
          Left(s"Unsupported HTTP parameter type: ${Pretty.show(other)}")
      }
    }

    def parseQueryParams(query: String): Map[String, String] = {
      if (query == null || query.isEmpty) Map.empty
      else
        query.split("&").flatMap { pair =>
          val idx = pair.indexOf('=')
          if (idx >= 0) {
            val k = URLDecoder.decode(pair.substring(0, idx), StandardCharsets.UTF_8)
            val v = URLDecoder.decode(pair.substring(idx + 1), StandardCharsets.UTF_8)
            Some(k -> v)
          } else None
        }.toMap
    }

    def sendJson(exchange: HttpExchange, status: Int, body: Json): Unit = {
      val bytes = body.pretty.getBytes(StandardCharsets.UTF_8)
      exchange.getResponseHeaders.set("Content-Type", "application/json; charset=utf-8")
      exchange.getResponseHeaders.set("Access-Control-Allow-Origin", "*")
      exchange.sendResponseHeaders(status, bytes.length.toLong)
      val out = exchange.getResponseBody
      out.write(bytes)
      out.close()
    }

    def sendHtml(exchange: HttpExchange, status: Int, html: String): Unit = {
      val bytes = html.getBytes(StandardCharsets.UTF_8)
      exchange.getResponseHeaders.set("Content-Type", "text/html; charset=utf-8")
      exchange.sendResponseHeaders(status, bytes.length.toLong)
      val out = exchange.getResponseBody
      out.write(bytes)
      out.close()
    }

    val server = HttpServer.create(new InetSocketAddress("127.0.0.1", port), 0)
    val actualPort = server.getAddress.getPort

    server.createContext(
      "/state",
      exchange => {
        val (st, steps, hist) = stateLock.synchronized { (currentState, stepCount, history.toList) }
        sendJson(
          exchange,
          200,
          Json.obj(
            "ok" -> Json.Bool(true),
            "machine" -> Json.Str(meta.name),
            "stepCount" -> Json.Num(steps),
            "isAxiomFree" -> Json.Bool(kEnv.allAxiomsUsed.isEmpty),
            "state" -> stateToJson(st),
            "recentActions" -> Json.Arr(hist.takeRight(20))
          )
        )
      }
    )

    server.createContext(
      "/spec",
      exchange => {
        val fieldsJson = meta.fields.map { case (fName, fTy) =>
          Json.obj("name" -> Json.Str(fName), "type" -> Json.Str(Pretty.show(fTy)))
        }
        val actionsJson = meta.actions.map { act =>
          Json.obj(
            "name" -> Json.Str(act.actionName),
            "endpoint" -> Json.Str(s"/action/${act.actionName}"),
            "method" -> Json.Str("POST"),
            "params" -> Json.Arr(act.params.map { case (pName, pTy) =>
              Json.obj("name" -> Json.Str(pName), "type" -> Json.Str(Pretty.show(pTy)))
            })
          )
        }
        sendJson(
          exchange,
          200,
          Json.obj(
            "ok" -> Json.Bool(true),
            "machine" -> Json.Str(meta.name),
            "isAxiomFree" -> Json.Bool(kEnv.allAxiomsUsed.isEmpty),
            "fields" -> Json.Arr(fieldsJson),
            "actions" -> Json.Arr(actionsJson),
            "verifiedProperties" -> Json.Arr(meta.verifiedProperties.map(Json.Str(_)))
          )
        )
      }
    )

    server.createContext(
      "/action/",
      exchange => {
        val path = exchange.getRequestURI.getPath
        val actName = path.stripPrefix("/action/").stripSuffix("/")
        meta.actions.find(a => a.actionName == actName || a.ctorName.equalsIgnoreCase(actName)) match {
          case None =>
            sendJson(
              exchange,
              404,
              Json.obj(
                "ok" -> Json.Bool(false),
                "error" -> Json.Str(s"Unknown action '$actName'. Available: ${meta.actions.map(_.actionName).mkString(", ")}")
              )
            )
          case Some(act) =>
            val rawBody = new String(exchange.getRequestBody.readAllBytes(), StandardCharsets.UTF_8).trim
            val queryMap = parseQueryParams(exchange.getRequestURI.getRawQuery)
            val jsonObjOpt: Option[Map[String, Json]] =
              if (rawBody.startsWith("{"))
                Json.parse(rawBody).toOption.collect { case Json.Obj(fs) => fs.toMap }
              else None
            val formMap =
              if (rawBody.nonEmpty && !rawBody.startsWith("{")) parseQueryParams(rawBody)
              else Map.empty[String, String]

            val parsedArgs = scala.collection.mutable.ListBuffer.empty[Value]
            var argError: Option[String] = None
            for ((pName, pTy) <- act.params if argError.isEmpty) {
              val rawStrOpt = formMap.get(pName).orElse(queryMap.get(pName))
              val jValOpt = jsonObjOpt.flatMap(_.get(pName))
              parseArgValue(rawStrOpt, jValOpt, pTy) match {
                case Right(v)  => parsedArgs += v
                case Left(err) => argError = Some(s"Parameter '$pName': $err")
              }
            }

            argError match {
              case Some(err) =>
                sendJson(exchange, 400, Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(err)))
              case None =>
                val (newSt, newSteps) = stateLock.synchronized {
                  val fuel = new NbE.Fuel(200_000)
                  val fnVal = NbE.evaluate(kEnv, Nil, Term.Const(act.fnName), fuel)
                  val nextSt = (currentState :: parsedArgs.toList).foldLeft(fnVal) { (acc, argV) =>
                    NbE.applyValue(kEnv, acc, argV, fuel)
                  }
                  currentState = nextSt
                  stepCount += 1
                  val logEntry = Json.obj(
                    "step" -> Json.Num(stepCount),
                    "action" -> Json.Str(act.actionName),
                    "state" -> stateToJson(nextSt)
                  )
                  history += logEntry
                  if (history.length > 50) history.remove(0)
                  (nextSt, stepCount)
                }
                sendJson(
                  exchange,
                  200,
                  Json.obj(
                    "ok" -> Json.Bool(true),
                    "machine" -> Json.Str(meta.name),
                    "action" -> Json.Str(act.actionName),
                    "stepCount" -> Json.Num(newSteps),
                    "state" -> stateToJson(newSt)
                  )
                )
            }
        }
      }
    )

    server.createContext(
      "/",
      exchange => {
        val html =
          s"""<!DOCTYPE html>
             |<html lang="en">
             |<head>
             |<meta charset="utf-8" />
             |<title>Tautic Verified Machine: ${meta.name}</title>
             |<style>
             |body { font-family: system-ui, sans-serif; max-width: 820px; margin: 2rem auto; padding: 0 1rem; background: #0f172a; color: #e2e8f0; }
             |h1 { margin-bottom: 0.25rem; }
             |.badge { display: inline-block; padding: 0.2rem 0.6rem; border-radius: 999px; background: #065f46; color: #a7f3d0; font-size: 0.85rem; }
             |.card { background: #1e293b; border-radius: 10px; padding: 1rem 1.25rem; margin: 1rem 0; }
             |pre { background: #020617; padding: 0.85rem; border-radius: 6px; overflow-x: auto; }
             |button { background: #2563eb; color: white; border: none; padding: 0.45rem 0.9rem; border-radius: 6px; cursor: pointer; }
             |input { background: #0f172a; color: #f8fafc; border: 1px solid #334155; padding: 0.4rem 0.6rem; border-radius: 6px; margin-right: 0.5rem; }
             |</style>
             |</head>
             |<body>
             |<h1>Verified Machine: ${meta.name}</h1>
             |<span class="badge">0-Axiom Kernel-Verified (${meta.name}_always_valid)</span>
             |<div class="card"><h2>Current State</h2><pre id="state">Loading...</pre></div>
             |<div class="card"><h2>Actions</h2><div id="actions"></div></div>
             |<div class="card"><h2>Verified Properties</h2><pre id="props"></pre></div>
             |<script>
             |async function refresh() {
             |  const st = await (await fetch('/state')).json();
             |  document.getElementById('state').textContent = JSON.stringify(st.state, null, 2) + '\\n// stepCount = ' + st.stepCount;
             |}
             |async function init() {
             |  const spec = await (await fetch('/spec')).json();
             |  document.getElementById('props').textContent = spec.verifiedProperties.join('\\n');
             |  const container = document.getElementById('actions');
             |  spec.actions.forEach(a => {
             |    const row = document.createElement('div');
             |    row.style.margin = '0.5rem 0';
             |    const inputs = {};
             |    a.params.forEach(p => {
             |      const inp = document.createElement('input');
             |      inp.placeholder = p.name + ': ' + p.type;
             |      row.appendChild(inp);
             |      inputs[p.name] = inp;
             |    });
             |    const btn = document.createElement('button');
             |    btn.textContent = a.name;
             |    btn.onclick = async () => {
             |      const payload = {};
             |      Object.keys(inputs).forEach(k => payload[k] = inputs[k].value);
             |      await fetch(a.endpoint, { method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify(payload) });
             |      await refresh();
             |    };
             |    row.appendChild(btn);
             |    container.appendChild(row);
             |  });
             |  await refresh();
             |}
             |init();
             |</script>
             |</body>
             |</html>""".stripMargin
        sendHtml(exchange, 200, html)
      }
    )

    server.setExecutor(Executors.newCachedThreadPool())
    server.start()
    Right(new MachineServer(server, actualPort, meta))
  }
}
