package tautic.ui

import com.sun.net.httpserver.{HttpExchange, HttpServer}
import java.net.InetSocketAddress
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path, Paths}
import java.util.UUID
import java.util.concurrent.{ConcurrentHashMap, Executors}
import tautic.ai.ProofSession
import tautic.elab.{ElabEnv, Elaborator}
import tautic.extract.{Erasure, HaskellEmitter, JsEmitter, OCamlEmitter, Scala3Emitter, TsEmitter}
import tautic.kernel.Pretty
import tautic.tactic.{ProofGoal, ProofSearch}
import tautic.util.Json

/**
 * Zero-dependency embedded HTTP server powering **Tautic Studio** —
 * an interactive Web IDE, Live Proof Tree Stepper, Code Extractor, and Docs Hub
 * for both humans and AI-assisted workflows.
 */
final class StudioServer private (
  private val httpServer: HttpServer,
  val port: Int
) {
  def url: String = s"http://localhost:$port"

  def stop(): Unit = {
    httpServer.stop(0)
  }
}

object StudioServer {

  private final case class CuratedItem(
    id: String,
    title: String,
    category: String,
    description: String,
    path: Path
  )

  def start(
    port: Int = 8080,
    searchPaths: List[Path] = List(Paths.get("."), Paths.get("stdlib"))
  ): StudioServer = {
    val server = HttpServer.create(new InetSocketAddress("127.0.0.1", port), 0)
    val actualPort = server.getAddress.getPort
    val sessions = new ConcurrentHashMap[String, ProofSession]()
    // Curated examples can import sibling modules even when edited in memory.
    val studioPaths = (searchPaths :+ Paths.get("examples")).distinct

    def getOrCreateSession(sessionIdOpt: Option[String]): (String, ProofSession) = {
      sessionIdOpt match {
        case Some(existingId) =>
          val existing = sessions.get(existingId)
          if (existing != null) (existingId, existing)
          else {
            val fresh = new ProofSession(studioPaths)
            sessions.put(existingId, fresh)
            (existingId, fresh)
          }
        case None =>
          val freshId = UUID.randomUUID().toString
          val fresh = new ProofSession(studioPaths)
          sessions.put(freshId, fresh)
          (freshId, fresh)
      }
    }

    // Static UI assets
    server.createContext(
      "/",
      exchange => {
        val reqPath = exchange.getRequestURI.getPath
        val resourcePath = reqPath match {
          case "/" | "/index.html" => "/studio/index.html"
          case "/styles.css"       => "/studio/styles.css"
          case "/app.js"           => "/studio/app.js"
          case "/favicon.svg"      => "/studio/favicon.svg"
          case _                   => ""
        }
        if (resourcePath.isEmpty) {
          sendText(exchange, 404, "text/plain; charset=utf-8", "Not found")
        } else {
          val stream = getClass.getResourceAsStream(resourcePath)
          if (stream == null) {
            sendText(exchange, 404, "text/plain; charset=utf-8", s"Missing studio asset: $resourcePath")
          } else {
            val asset = try stream.readAllBytes() finally stream.close()
            val bytes =
              if (resourcePath == "/studio/index.html")
                new String(asset, StandardCharsets.UTF_8)
                  .replace("{{version}}", tautic.Main.Version)
                  .getBytes(StandardCharsets.UTF_8)
              else asset
            val contentType =
              if (resourcePath.endsWith(".html")) "text/html; charset=utf-8"
              else if (resourcePath.endsWith(".css")) "text/css; charset=utf-8"
              else if (resourcePath.endsWith(".svg")) "image/svg+xml; charset=utf-8"
              else "application/javascript; charset=utf-8"
            sendBytes(exchange, 200, contentType, bytes)
          }
        }
      }
    )

    // GET /api/examples — curated examples & stdlib files
    server.createContext(
      "/api/examples",
      exchange => {
        if (exchange.getRequestMethod != "GET") {
          sendJson(exchange, 405, Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str("Use GET")))
        } else {
          val items = discoverCuratedFiles()
          val jsonItems = items.map { item =>
            val code = if (Files.exists(item.path)) Files.readString(item.path) else ""
            Json.obj(
              "id" -> Json.Str(item.id),
              "title" -> Json.Str(item.title),
              "category" -> Json.Str(item.category),
              "description" -> Json.Str(item.description),
              "path" -> Json.Str(item.path.toString.replace('\\', '/')),
              "code" -> Json.Str(code)
            )
          }
          sendJson(exchange, 200, Json.obj("ok" -> Json.Bool(true), "examples" -> Json.Arr(jsonItems)))
        }
      }
    )

    // Only retain the last buffer. Never share the trace with a proof session.
    val infoLock = new Object
    var lastProof: Option[(String, String, tautic.lsp.InfoView)] = None
    server.createContext("/api/infoview", exchange => {
      readJsonBody(exchange) match {
        case Left(err) => sendJson(exchange, 400, Json.obj("error" -> Json.Str(err)))
        case Right(body) =>
          val file = body.field("file").flatMap(_.asString).getOrElse("Playground.taut")
          val source = body.field("source").flatMap(_.asString).getOrElse("")
          val line = body.field("line").flatMap(_.asInt).getOrElse(0)
          val col = body.field("character").flatMap(_.asInt).getOrElse(0)
          val result = infoLock.synchronized {
            val view = lastProof.collect { case (f, s, v) if f == file && s == source => v }.getOrElse {
              val trace = new tautic.tactic.ProofTrace(file)
              val env = ElabEnv(searchPaths = studioPaths, holeCollectionMode = true, proofTrace = Some(trace))
              val checked = Elaborator.checkSource(file, source, env)
              val next = new tautic.lsp.InfoView(trace, checked.toOption, checked.left.toOption)
              lastProof = Some((file, source, next))
              next
            }
            view.info(line, col).getOrElse(Json.Null)
          }
          sendJson(exchange, 200, result)
      }
    })

    // POST /api/check — check source code + collect holes + diagnostics + symbols
    server.createContext(
      "/api/check",
      exchange => {
        readJsonBody(exchange) match {
          case Left(err) => sendJson(exchange, 400, Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(err)))
          case Right(body) =>
            val fileName = body.field("file").flatMap(_.asString).getOrElse("Playground.taut")
            val source = body.field("source").flatMap(_.asString).getOrElse("")
            val inspectHolesMode = body.field("collectHoles").flatMap(_.asBool).getOrElse(true)
            val started = System.nanoTime()

            val initEnv = ElabEnv(searchPaths = studioPaths, holeCollectionMode = inspectHolesMode)
            val res = Elaborator.checkSource(fileName, source, initEnv)
            val elapsedMs = (System.nanoTime() - started) / 1_000_000L

            res match {
              case Left(diag) =>
                sendJson(
                  exchange,
                  200,
                  Json.obj(
                    "ok" -> Json.Bool(false),
                    "elapsedMs" -> Json.Num(elapsedMs.toDouble),
                    "diagnostics" -> Json.Arr(List(diag.toJson)),
                    "formattedError" -> Json.Str(diag.formatHuman(Some(source))),
                    "kindHint" -> Json.Str(friendlyErrorExplanation(diag.code))
                  )
                )

              case Right(env) =>
                val kEnv = env.kernelEnv
                val axioms = kEnv.allAxiomsUsed
                val hasHoles = env.holes.nonEmpty
                val holesJson = env.holes.zipWithIndex.map { case (h, idx) =>
                  val goal = ProofGoal(idx, h.name.getOrElse(s"hole_$idx"), h.localCtx, h.expectedType)
                  val sugs = ProofSearch.suggest(env, goal)
                  val relevant = ProofSearch.searchMatchingProperties(env, goal, limit = 5).map { case (n, t) =>
                    Json.obj("name" -> Json.Str(n), "type" -> Json.Str(t))
                  }
                  Json.obj(
                    "hole" -> h.toJson(kEnv),
                    "goalShape" -> Json.Str(goal.goalShape(kEnv)),
                    "formattedGoal" -> Json.Str(goal.formatHuman(kEnv)),
                    "suggestions" -> Json.Arr(sugs.map(_.toJson)),
                    "relevantProperties" -> Json.Arr(relevant)
                  )
                }

                val inds = kEnv.inductives.values.toList.sortBy(_.name).map { ind =>
                  Json.obj(
                    "name" -> Json.Str(ind.name),
                    "kind" -> Json.Str("enum"),
                    "sort" -> Json.Str(ind.sort.toString),
                    "type" -> Json.Str(Pretty.show(ind.fullType))
                  )
                }
                val defs = kEnv.defs.values.toList.sortBy(_.name).map { d =>
                  Json.obj(
                    "name" -> Json.Str(d.name),
                    "kind" -> Json.Str(if (d.isProperty) "property" else "def"),
                    "type" -> Json.Str(Pretty.show(d.ty)),
                    "isSimp" -> Json.Bool(env.simpRules.contains(d.name)),
                    "isAxiomFree" -> Json.Bool(d.axiomsUsed.isEmpty)
                  )
                }

                sendJson(
                  exchange,
                  200,
                  Json.obj(
                    "ok" -> Json.Bool(!hasHoles),
                    "hasHoles" -> Json.Bool(hasHoles),
                    "elapsedMs" -> Json.Num(elapsedMs.toDouble),
                    "stats" -> Json.obj(
                      "inductives" -> Json.Num(kEnv.inductives.size),
                      "functions" -> Json.Num(kEnv.defs.values.count(!_.isProperty)),
                      "properties" -> Json.Num(kEnv.defs.values.count(_.isProperty))
                    ),
                    "axiomsUsed" -> Json.Arr(axioms.toList.sorted.map(Json.Str(_))),
                    "isAxiomFree" -> Json.Bool(axioms.isEmpty && !hasHoles),
                    "directives" -> Json.Arr(env.directives.map(_.toJson)),
                    "holes" -> Json.Arr(holesJson),
                    "symbols" -> Json.Arr(inds ++ defs)
                  )
                )
            }
        }
      }
    )

    // POST /api/extract — extract verified code to scala3 | ts | js
    server.createContext(
      "/api/extract",
      exchange => {
        readJsonBody(exchange) match {
          case Left(err) => sendJson(exchange, 400, Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(err)))
          case Right(body) =>
            val source = body.field("source").flatMap(_.asString).getOrElse("")
            val target = body.field("target").flatMap(_.asString).getOrElse("scala3").toLowerCase
            val moduleName = body.field("moduleName").flatMap(_.asString).getOrElse("ExtractedTautic")
            val strict = body.field("strict").flatMap(_.asBool).getOrElse(false)

            Elaborator.checkSource("Extract.taut", source, ElabEnv(searchPaths = studioPaths)) match {
              case Left(diag) =>
                sendJson(
                  exchange,
                  200,
                  Json.obj(
                    "ok" -> Json.Bool(false),
                    "error" -> Json.Str(diag.formatHuman(Some(source)))
                  )
                )
              case Right(env) =>
                Erasure.extract(env, Erasure.ExtractionOptions(moduleName, requireAxiomFree = strict)) match {
                  case Left(err) =>
                    sendJson(exchange, 200, Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(err)))
                  case Right(module) =>
                    val code = target match {
                      case "ts" | "typescript" => TsEmitter.emit(module)
                      case "js" | "javascript" => JsEmitter.emit(module)
                      case "hs" | "haskell"    => HaskellEmitter.emit(module)
                      case "ml" | "ocaml"      => OCamlEmitter.emit(module)
                      case _                   => Scala3Emitter.emit(module)
                    }
                    sendJson(
                      exchange,
                      200,
                      Json.obj(
                        "ok" -> Json.Bool(true),
                        "target" -> Json.Str(target),
                        "code" -> Json.Str(code),
                        "manifest" -> module.manifest.toJson
                      )
                    )
                }
            }
        }
      }
    )

    // POST /api/proof — interactive branching proof session proxy (reuses ProofSession!)
    server.createContext(
      "/api/proof",
      exchange => {
        readJsonBody(exchange) match {
          case Left(err) => sendJson(exchange, 400, Json.obj("ok" -> Json.Bool(false), "error" -> Json.Str(err)))
          case Right(body) =>
            val sessionIdOpt = body.field("sessionId").flatMap(_.asString)
            val (sessionId, session) = getOrCreateSession(sessionIdOpt)
            val method = body.field("method").flatMap(_.asString).getOrElse("")
            val params = body.field("params").getOrElse(Json.obj())

            val response = session.synchronized {
              // Ensure Prelude + BigUInt + List are loaded for brand-new interactive verifier sessions on startProof
              if (method == "startProof" && session.environment.kernelEnv.inductives.isEmpty) {
                session.handleRequest(
                  Json.obj(
                    "id" -> Json.Num(0),
                    "method" -> Json.Str("loadSource"),
                    "params" -> Json.obj("source" -> Json.Str("import Prelude.*\nimport BigUInt.*\nimport List.*"))
                  )
                )
              }
              session.handleRequest(
                Json.obj("id" -> Json.Num(1), "method" -> Json.Str(method), "params" -> params)
              )
            }
            sendJson(exchange, 200, Json.obj("sessionId" -> Json.Str(sessionId), "rpc" -> response))
        }
      }
    )

    // GET /api/docs?lang=en|ja — serve markdown docs from docs/ or docs/ja/
    server.createContext(
      "/api/docs",
      exchange => {
        val query = Option(exchange.getRequestURI.getQuery).getOrElse("")
        val isJapanese = query.split("&").exists(param => param == "lang=ja")
        val docFiles =
          if (isJapanese) {
            List(
              ("tutorial", "00 Tautic 入門ツアー（最初の 15 分）", "docs/ja/TUTORIAL.md"),
              ("getting-started", "01 はじめに", "docs/ja/GETTING_STARTED.md"),
              ("proofs-for-programmers", "02 証明・タクティクと通常コードの関係", "docs/ja/PROOFS_FOR_PROGRAMMERS.md"),
              ("language", "03 言語ガイド", "docs/ja/LANGUAGE.md"),
              ("tactics", "04 タクティク・クックブック", "docs/ja/TACTICS_COOKBOOK.md"),
              ("contracts", "05 契約・篩型・検証済み標準ライブラリ", "docs/ja/CONTRACTS.md"),
              ("extraction", "06 検証済みコード抽出", "docs/ja/EXTRACTION.md"),
              ("io-verification", "07 IO・副作用プログラムの形式検証", "docs/ja/IO_VERIFICATION.md"),
              ("troubleshooting", "08 カーネル・型エラー解決ガイド", "docs/ja/TROUBLESHOOTING.md"),
              ("coc-cic", "09 CoC / CIC 入門：プログラム検証器の正体", "docs/ja/COC_CIC.md"),
              ("kernel", "10 信頼カーネルのアーキテクチャ", "docs/ja/KERNEL.md"),
              ("ai-guide", "11 AI エージェント連携ガイド", "docs/ja/AI_AGENT_GUIDE.md"),
              ("ai-protocol", "12 JSON-RPC プロトコル仕様", "docs/ja/AI_PROTOCOL.md"),
              ("ai-native", "13 AI ネイティブ検証言語設計", "docs/ja/AI_NATIVE.md"),
              ("native-mc", "14 直接コンパイル・モデル検査・固定幅整数", "docs/ja/NATIVE_AND_MODEL_CHECKING.md")
            )
          } else {
            List(
              ("tutorial", "00 Beginner's Tour (First 15 Minutes)", "docs/TUTORIAL.md"),
              ("getting-started", "01 Getting Started", "docs/GETTING_STARTED.md"),
              ("proofs-for-programmers", "02 Proofs, Tactics & Ordinary Code", "docs/PROOFS_FOR_PROGRAMMERS.md"),
              ("language", "03 Language Guide", "docs/LANGUAGE.md"),
              ("tactics", "04 Tactic Cookbook", "docs/TACTICS_COOKBOOK.md"),
              ("contracts", "05 Contracts, Refinements & Stdlib", "docs/CONTRACTS.md"),
              ("extraction", "06 Verified Code Extraction", "docs/EXTRACTION.md"),
              ("io-verification", "07 Verifying Effectful & IO Programs", "docs/IO_VERIFICATION.md"),
              ("troubleshooting", "08 Kernel & Type Error Guide", "docs/TROUBLESHOOTING.md"),
              ("coc-cic", "09 CoC & CIC: Inside the Program Verifier", "docs/COC_CIC.md"),
              ("kernel", "10 Trusted Kernel Architecture", "docs/KERNEL.md"),
              ("ai-guide", "11 AI Agent Guide", "docs/AI_AGENT_GUIDE.md"),
              ("ai-protocol", "12 JSON-RPC Protocol Reference", "docs/AI_PROTOCOL.md"),
              ("ai-native", "13 AI-Native Verification Language", "docs/AI_NATIVE.md"),
              ("native-mc", "14 Native Compilation, Model Checking & SInt16/32/64", "docs/NATIVE_AND_MODEL_CHECKING.md")
            )
          }
        val loaded = docFiles.flatMap { case (id, title, relPath) =>
          val p = Paths.get(relPath)
          if (Files.exists(p)) {
            Some(
              Json.obj(
                "id" -> Json.Str(id),
                "title" -> Json.Str(title),
                "path" -> Json.Str(relPath),
                "markdown" -> Json.Str(Files.readString(p))
              )
            )
          } else None
        }
        sendJson(
          exchange,
          200,
          Json.obj(
            "ok" -> Json.Bool(true),
            "lang" -> Json.Str(if (isJapanese) "ja" else "en"),
            "docs" -> Json.Arr(loaded)
          )
        )
      }
    )

    server.setExecutor(Executors.newCachedThreadPool())
    server.start()
    new StudioServer(server, actualPort)
  }

  private def discoverCuratedFiles(): List[CuratedItem] = {
    val candidates = List(
      CuratedItem("beginner-tour", "Beginner's Tour: First 15 Minutes (Functions, Contracts & machine)", "Examples", "Friendly runnable tour covering BigInt, String, |>, case class, = verify, #refute, @ground, and machine PiggyBank (0 axioms).", Paths.get("examples/BeginnerTour.taut")),
      CuratedItem("batteries-included", "Batteries-Included App: SInt16/32/64, #model_check, Math/Set/Csv/Cli", "Examples", "Standalone-compilable app with SInt16/32/64, built-in BFS #model_check, Math, Set, Csv, and Cli (0 axioms).", Paths.get("examples/BatteriesIncludedApp.taut")),
      CuratedItem("showcase", "Showcase: calc, arith, Queue & Sort", "Examples", "Tour of list literals, calc blocks, one-word arith, and verified Queue.", Paths.get("examples/Showcase.taut")),
      CuratedItem("ai-native-showcase", "AI-Native Showcase: @ground, machine & verify { ... }", "Examples", "Showcases @ground + ensures propagation, bidirectional constructors, first-class verified machine, and verify { induct(...) } (0 axioms).", Paths.get("examples/AiNativeShowcase.taut")),
      CuratedItem("practical-proving", "Practical Proving: omega, cc, tauto & <;>", "Examples", "Linear arithmetic (omega), congruence closure (cc), intuitionistic tauto, and combinators.", Paths.get("examples/PracticalProving.taut")),
      CuratedItem("verified-contracts", "Verified Contracts: requires/ensures, assert, Refinements, Int & Map", "Examples", "Design-by-Contract with automatic precondition/postcondition verification, inline assert, { x: T | P(x) }, Int, and Map.", Paths.get("examples/VerifiedContracts.taut")),
      CuratedItem("verified-machine-int", "Verified Machine Integers: Int32, Int64, UInt32 & UInt64", "Examples", "Overflow-free Int32/Int64/UInt32/UInt64 arithmetic, checked/saturating/wrapping ops, and safe widening/narrowing (0 axioms).", Paths.get("examples/VerifiedMachineInt.taut")),
      CuratedItem("hello-app", "HelloApp: Runnable CLI App (String + Int32 + AppIO)", "Examples", "Real runnable CLI application using String, overflow-free Int32, do-notation AppIO, and verified stdout properties.", Paths.get("examples/HelloApp.taut")),
      CuratedItem("verified-quota", "Verified Quota: transitions and effect contracts", "Examples", "Check each reservation step, prove the file write contract and simulate the complete CLI.", Paths.get("examples/VerifiedQuota.taut")),
      CuratedItem("verified-effects", "Verified Effects: T + (Console, FileSys, Fail)! & MemFS", "Examples", "Additive algebraic effects with least-privilege capability checks, liftEff, handleFail, MemFS formal proofs, and live tautic run.", Paths.get("examples/VerifiedEffects.taut")),
      CuratedItem("verified-web-app", "Verified Web App: HTTP Server + LTL Temporal Logic", "Examples", "Live HTTP Task Board (HTML + JSON API) with universal Always/No5xx safety proofs, 401 auth safety, and LTL Until/Eventually.", Paths.get("examples/VerifiedWebApp.taut")),
      CuratedItem("verified-ecommerce-app", "Verified E-Commerce App: Inventory, Payment & Refund Ledger", "Examples", "Live HTTP E-Commerce app proving zero overselling, exact money conservation, no unpaid shipping, and no double-refund (0 axioms).", Paths.get("examples/VerifiedEcommerceApp.taut")),
      CuratedItem("verified-escrow-app", "Verified Double-Entry Bank & Escrow App", "Examples", "Live HTTP banking & escrow ledger proving exact double-entry conservation, daily transfer limits, and no double-release (0 axioms).", Paths.get("examples/VerifiedEscrowApp.taut")),
      CuratedItem("verified-booking-app", "Verified Seat Booking & Refund-Fee App", "Examples", "CLI and HTTP reservations with proved replay safety, seat and funds conservation, and at most one charge and refund per booking.", Paths.get("examples/VerifiedBookingApp.taut")),
      CuratedItem("verified-payroll", "Verified Batch Payroll & Ledger", "Examples", "Payroll ledger using s\"...\" interpolation, .copy(...), foldInvariantSimple, and auto_cases (0 axioms).", Paths.get("examples/VerifiedPayroll.taut")),
      CuratedItem("verified-task-tracker", "Verified Task Tracker + JSON REST App", "Examples", "Full-stack HTTP Task Tracker with JSON API, query params, URL-decoded forms, match guards, XSS escaping, and LTL Always proof (0 axioms).", Paths.get("examples/VerifiedTaskTrackerApp.taut")),
      CuratedItem("tactic-free-proofs", "Tactic-Free Short Proofs (Zero by { ... })", "Examples", "Short proofs written as plain functions: refl, prove, sym/trans/cong, expression calc, and flow-sensitive if.", Paths.get("examples/TacticFreeProofs.taut")),
      CuratedItem("tactic-gallery", "Tactic Gallery: one proof per tactic", "Examples", "Seventeen small proofs covering intros, obtain, exists, discriminate, calc, arith, omega, cc, tauto, and induction on your own functions.", Paths.get("examples/TacticGallery.taut")),
      CuratedItem("verified-io", "Verified IO: do-notation, HoareIO & Sorting Pipeline", "Examples", "Zero-axiom Free Monad IO, balance conservation, Hoare cap invariant, and verified IO sorting pipeline.", Paths.get("examples/VerifiedIO.taut")),
      CuratedItem("advanced-recursion", "Mutual, Well-Founded (div/gcd/quickSort) & partial def", "Examples", "Mutual structural recursion, fuel-free termination_by, and sound isolated partial def.", Paths.get("examples/AdvancedRecursion.taut")),
      CuratedItem("hello", "Hello Proof (Gentle Intro)", "Examples", "Your first inductive proofs, automation, and #eval.", Paths.get("examples/HelloProof.taut")),
      CuratedItem("verified-sort", "Verified Insertion Sort", "Examples", "Running insertion sort with full sortedness & permutation proofs.", Paths.get("examples/VerifiedSort.taut")),
      CuratedItem("safe-vec", "Safe Length-Indexed Vectors", "Examples", "Total vecHead without Option or null — unreachable Nil discharged.", Paths.get("examples/SafeVec.taut")),
      CuratedItem("stdlib-io", "stdlib/IO.taut", "Stdlib", "0-axiom Free Monad IO & Eff trees, runIO trace semantics, monad laws, and HoareIO.", Paths.get("stdlib/IO.taut")),
      CuratedItem("stdlib-wellfounded", "stdlib/WellFounded.taut", "Stdlib", "0-axiom Acc, bigUIntWf, strong induction, divBigUInt, modBigUInt, gcd, and quickSort.", Paths.get("stdlib/WellFounded.taut")),
      CuratedItem("stdlib-sorting", "stdlib/Sorting.taut", "Stdlib", "Full insertion sort correctness (Sorted + count permutation + length).", Paths.get("stdlib/Sorting.taut")),
      CuratedItem("stdlib-queue", "stdlib/Queue.taut", "Stdlib", "Verified amortized two-stack functional Queue.", Paths.get("stdlib/Queue.taut")),
      CuratedItem("stdlib-tree", "stdlib/Tree.taut", "Stdlib", "Verified binary trees with dual induction hypotheses.", Paths.get("stdlib/Tree.taut")),
      CuratedItem("stdlib-nat", "stdlib/BigUInt.taut", "Stdlib", "Natural numbers, arithmetic semiring laws, and ordering.", Paths.get("stdlib/BigUInt.taut")),
      CuratedItem("stdlib-machine-int", "stdlib/MachineInt.taut", "Stdlib", "0-axiom Int32, Int64, UInt32, UInt64 over primitive BigInt with overflow-free, checked, saturating, and wrapping arithmetic.", Paths.get("stdlib/MachineInt.taut")),
      CuratedItem("stdlib-list", "stdlib/List.taut", "Stdlib", "Polymorphic lists, reverseReverse, mapFusion, and length laws.", Paths.get("stdlib/List.taut")),
      CuratedItem("stdlib-verify", "stdlib/Verify.taut", "Stdlib", "0-axiom foldLeft, ForallList, foldInvariant, and collection preservation properties.", Paths.get("stdlib/Verify.taut")),
      CuratedItem("stdlib-result", "stdlib/Result.taut", "Stdlib", "0-axiom Result[E, A] error handling with verified functor & monad laws.", Paths.get("stdlib/Result.taut")),
      CuratedItem("stdlib-strmap", "stdlib/StrMap.taut", "Stdlib", "0-axiom String-keyed map with McCarthy select-update specifications.", Paths.get("stdlib/StrMap.taut")),
      CuratedItem("stdlib-json", "stdlib/Json.taut", "Stdlib", "0-axiom total JSON AST, RFC 8259 encoder, field accessors, and structural parser.", Paths.get("stdlib/Json.taut")),
      CuratedItem("stdlib-string", "stdlib/String.taut", "Stdlib", "0-axiom String primitives (strIndexOf, strReplace, strTrim, strStartsWith, strSplit, htmlEscape, jsonEscape).", Paths.get("stdlib/String.taut")),
      CuratedItem("stdlib-web", "stdlib/Web.taut", "Stdlib", "0-axiom HTTP types, URL/query/form parsing, XSS-safe HTML builders, and WebApp[S].", Paths.get("stdlib/Web.taut")),
      CuratedItem("stdlib-option", "stdlib/Option.taut", "Stdlib", "Verified Option functor and monad laws.", Paths.get("stdlib/Option.taut")),
      CuratedItem("stdlib-vec", "stdlib/Vec.taut", "Stdlib", "Length-indexed dependent vectors.", Paths.get("stdlib/Vec.taut")),
      CuratedItem("stdlib-prelude", "stdlib/Prelude.taut", "Stdlib", "Core logic (Prop, Eq, And, Or, Exists, Subset, Pair, Bool).", Paths.get("stdlib/Prelude.taut"))
    )
    candidates.filter(c => Files.exists(c.path))
  }

  private def friendlyErrorExplanation(code: String): String = code match {
    case "K005" => "Universe safety: a Type0 data type cannot store Type0 types inside itself. Try declaring the enum as `: Type1`."
    case "K006" => "Positivity safety: an inductive type cannot appear to the left of `=>` in its own constructor (this prevents Curry's paradox)."
    case "K020" => "Termination safety: recursive functions must pass a strictly smaller pattern-matched subterm on each recursive call (e.g. `pred` from `case BigUInt.Succ(pred)`)."
    case "K025" => "Proof erasure safety: `Prop` types with multiple constructors (`Or`, `Exists`) cannot produce computational `Type` values. Use `Subset` or `Either` for computational witnesses."
    case "K026" | "E071" => "Exhaustiveness safety: every constructor of the matched enum must be handled (or add a `case _ => ...` fallback)."
    case "K030" => "Partial soundness: `partial def` cannot return a `Prop` type and properties cannot be marked `partial`."
    case "K031" => "Total/partial isolation: total definitions and properties cannot call `partial def` functions. Use `termination_by { ... }` for kernel-verified well-founded recursion."
    case "E042" | "K011" => "Type mismatch: check the expected vs found types above. For equalities, try `simp`, `arith`, or `rewrite(...)`."
    case "T010" => "Reflexivity (`refl`) only closes goals that are already equal by computation. Try `simp`, `arith`, or `rewrite(...)` first."
    case "T015" => "Rewrite pattern not found in the goal: check whether `simp` needs to unfold a definition first, or try `rewriteRev(...)` for the opposite direction."
    case "E020" => "Some proof goals remain open — inspect the remaining goal(s) or place `?todo` to see tailored tactic suggestions."
    case "E090" => "Falsified specification: the bounded counterexample finder discovered concrete inputs that violate this property, ensures contract, or machine invariant. Inspect the counterexample bindings and fix the specification or code."
    case "E091" => "#refute did not find a counterexample: the proposition may be valid, or its preconditions may be unsatisfiable (vacuous)."
    case "E092" => "#model_check failed. Inspect the reported counterexample, search scope, or input error."
    case "E093" => "#model_check could not complete its search. Inspect the report for an exhausted limit or a predicate or transition the checker could not evaluate."
    case _ => "Tip: You can replace an unfinished proof step with `?help` to inspect the exact hypotheses, goal type, and suggested tactics."
  }

  private def readJsonBody(exchange: HttpExchange): Either[String, Json] = {
    val raw = new String(exchange.getRequestBody.readAllBytes(), StandardCharsets.UTF_8)
    if (raw.trim.isEmpty) Right(Json.obj())
    else Json.parse(raw)
  }

  private def sendJson(exchange: HttpExchange, status: Int, json: Json): Unit =
    sendText(exchange, status, "application/json; charset=utf-8", tautic.syntax.LocalNames.written(json.compact))

  private def sendText(exchange: HttpExchange, status: Int, contentType: String, text: String): Unit =
    sendBytes(exchange, status, contentType, text.getBytes(StandardCharsets.UTF_8))

  private def sendBytes(exchange: HttpExchange, status: Int, contentType: String, bytes: Array[Byte]): Unit = {
    exchange.getResponseHeaders.set("Content-Type", contentType)
    exchange.getResponseHeaders.set("Cache-Control", "no-store")
    exchange.sendResponseHeaders(status, bytes.length.toLong)
    val out = exchange.getResponseBody
    try out.write(bytes)
    finally out.close()
  }
}
