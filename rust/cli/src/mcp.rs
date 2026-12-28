//! `tautic mcp`: the Model Context Protocol over standard input and output, one JSON-RPC message per line.
//!
//! Serves the stateless revision 2026-07-28 and the earlier revisions that open with `initialize`. No tool depends on an
//! earlier call, so both share the same handlers.

use crate::agent;
use std::io::{BufRead, Write};
use std::path::Path;
use tautic_elab::json::Json;
use tautic_elab::obj;
use tautic_syntax::names::OWN;

const MODERN: &str = "2026-07-28";
/// The newest first.
const LEGACY: [&str; 4] = ["2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"];
const VERSION_KEY: &str = "io.modelcontextprotocol/protocolVersion";
const CAPABILITIES_KEY: &str = "io.modelcontextprotocol/clientCapabilities";

const PARSE_ERROR: i32 = -32700;
const INVALID_REQUEST: i32 = -32600;
const METHOD_NOT_FOUND: i32 = -32601;
const INVALID_PARAMS: i32 = -32602;
const UNSUPPORTED_VERSION: i32 = -32022;

const INSTRUCTIONS: &str = "Tautic is a verified programming language and theorem prover (.taut files). It is new, so do not guess \
its syntax or library: read `guide` once before writing code and use `search` for library names. After each edit call `check`. It \
reports every independent error and the goal at each `?hole`. Use `prove` to try several proofs of one statement at once, and `run` \
to execute a program without side effects.";

struct Failure {
    code: i32,
    message: String,
    data: Option<Json>,
}

type Reply = Result<Json, Failure>;

fn failure(code: i32, message: impl Into<String>) -> Failure {
    Failure { code, message: message.into(), data: None }
}

fn unknown(method: &str) -> Reply {
    Err(failure(METHOD_NOT_FOUND, format!("Method not found: {method}")))
}

fn info() -> Json {
    obj! { "name": "tautic", "title": "Tautic", "version": crate::VERSION }
}

fn capabilities() -> Json {
    obj! { "tools": obj! {} }
}

fn tools() -> Json {
    obj! { "tools": agent::specs() }
}

/// Answers until the client closes the input.
pub fn run(stdlib: Option<&Path>) {
    for line in std::io::stdin().lock().lines() {
        let Ok(line) = line else { return };
        if line.trim().is_empty() {
            continue;
        }
        let Some(reply) = handle_line(stdlib, &line) else { continue };
        let mut out = std::io::stdout().lock();
        if writeln!(out, "{}", reply.compact().replace(OWN, "")).and_then(|()| out.flush()).is_err() {
            return;
        }
    }
}

/// The reply to one line of input, or nothing for a notification.
fn handle_line(stdlib: Option<&Path>, line: &str) -> Option<Json> {
    let request = match Json::parse(line) {
        Ok(request @ Json::Obj(_)) => request,
        Ok(_) => return Some(respond(None, Err(failure(INVALID_REQUEST, "Expected one JSON-RPC message per line")))),
        Err(e) => return Some(respond(None, Err(failure(PARSE_ERROR, format!("Parse error: {e}"))))),
    };
    let id = request.get("id").filter(|id| matches!(id, Json::Str(_) | Json::Num(_)));
    match (request.get("method").and_then(Json::str), id) {
        (Some(method), Some(_)) => {
            let nothing = obj! {};
            Some(respond(id, reply(stdlib, method, request.get("params").unwrap_or(&nothing))))
        }
        // Notifications need no reply, and this server sends no requests that could be answered.
        (Some(_), None) if request.get("id").is_none() => None,
        (None, _) if request.get("result").or(request.get("error")).is_some() => None,
        _ => Some(respond(id, Err(failure(INVALID_REQUEST, "Invalid request")))),
    }
}

fn respond(id: Option<&Json>, reply: Reply) -> Json {
    let out = obj! { "jsonrpc": "2.0" };
    let out = id.map_or(out.clone(), |id| out.with("id", id.clone()));
    match reply {
        Ok(result) => out.with("result", result),
        Err(f) => {
            let error = obj! { "code": f.code, "message": f.message };
            out.with("error", f.data.map_or(error.clone(), |data| error.with("data", data)))
        }
    }
}

fn reply(stdlib: Option<&Path>, method: &str, params: &Json) -> Reply {
    let meta = params.get("_meta");
    match meta.and_then(|m| m.get(VERSION_KEY)).and_then(Json::str) {
        Some(MODERN) => {
            if !matches!(meta.and_then(|m| m.get(CAPABILITIES_KEY)), Some(Json::Obj(_))) {
                return Err(failure(INVALID_PARAMS, format!("Missing _meta field {CAPABILITIES_KEY}")));
            }
            let meta = obj! { "io.modelcontextprotocol/serverInfo": info() };
            modern(stdlib, method, params).map(|r| r.with("resultType", "complete").with("_meta", meta))
        }
        Some(other) => {
            let data = obj! { "supported": [MODERN].into_iter().collect::<Json>(), "requested": other };
            Err(Failure { data: Some(data), ..failure(UNSUPPORTED_VERSION, "Unsupported protocol version") })
        }
        None => legacy(stdlib, method, params),
    }
}

fn modern(stdlib: Option<&Path>, method: &str, params: &Json) -> Reply {
    // The answer changes only with the installed version.
    let cached = |result: Json| Ok(result.with("ttlMs", 3600000).with("cacheScope", "public"));
    match method {
        "server/discover" => cached(obj! {
            "supportedVersions": [MODERN].into_iter().collect::<Json>(),
            "capabilities": capabilities(),
            "instructions": INSTRUCTIONS,
        }),
        "tools/list" => cached(tools()),
        "tools/call" => call(stdlib, params),
        other => unknown(other),
    }
}

fn legacy(stdlib: Option<&Path>, method: &str, params: &Json) -> Reply {
    match method {
        "initialize" => {
            let wanted = params.get("protocolVersion").and_then(Json::str).filter(|v| LEGACY.contains(v));
            Ok(obj! {
                "protocolVersion": wanted.unwrap_or(LEGACY[0]),
                "capabilities": capabilities(),
                "serverInfo": info(),
                "instructions": INSTRUCTIONS,
            })
        }
        "ping" => Ok(obj! {}),
        "tools/list" => Ok(tools()),
        "tools/call" => call(stdlib, params),
        "server/discover" => Err(failure(INVALID_PARAMS, format!("Missing _meta field {VERSION_KEY}"))),
        other => unknown(other),
    }
}

fn call(stdlib: Option<&Path>, params: &Json) -> Reply {
    let name = params.get("name").and_then(Json::str).unwrap_or("");
    let nothing = obj! {};
    let (text, is_error) = agent::call(stdlib, name, params.get("arguments").unwrap_or(&nothing))
        .ok_or_else(|| failure(INVALID_PARAMS, format!("Unknown tool: {name}")))?;
    Ok(obj! { "content": Json::Arr(vec![obj! { "type": "text", "text": text }]), "isError": is_error })
}
