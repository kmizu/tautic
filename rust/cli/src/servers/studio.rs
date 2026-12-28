//! `tautic studio`: an editor with proofs and documents in the browser.

use super::catalog::{ENGLISH, EXAMPLES, JAPANESE, advice};
use super::{Asked, PLAIN, Question, Reply, listen};
use crate::VERSION;
use crate::check::{Input, shown, with_program};
use crate::lsp::ProofView;
use crate::session::{Session, holes, sort_of};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::time::Instant;
use tautic_elab::context::EMPTY;
use tautic_elab::json::Json;
use tautic_elab::{Elab, Name, obj};
use tiny_http::Server;

macro_rules! asset {
    ($name:literal) => {
        include_str!(concat!("../../../../src/main/resources/studio/", $name))
    };
}

/// What an interactive proof can use from the start.
const LIBRARY: &str = "import Prelude.*\nimport BigUInt.*\nimport List.*";

struct Studio {
    paths: Vec<PathBuf>,
    sessions: HashMap<String, Session>,
    /// How many sessions got their name here.
    named: u64,
    /// The proofs of the last text.
    view: Option<ProofView>,
}

/// Only on the stack of `tautic_kernel::on_stack`.
pub fn serve(server: Server, paths: &[PathBuf]) {
    let mut paths = paths.to_vec();
    // The examples can import each other also when they are edited.
    let examples = PathBuf::from("examples");
    if !paths.contains(&examples) {
        paths.push(examples);
    }
    let mut studio = Studio { paths, sessions: HashMap::new(), named: 0, view: None };
    listen(server, |q, asked| studio.answer(&q, asked));
}

fn page(kind: &str, text: impl Into<Vec<u8>>) -> Reply {
    Reply::new(200, &format!("{kind}; charset=utf-8"), text)
}

fn read(path: &str) -> Option<String> {
    std::fs::read_to_string(path).ok()
}

fn examples() -> Json {
    let one = |[id, title, category, description, path]: [&str; 5]| {
        let code = read(path)?;
        Some(obj! { "id": id, "title": title, "category": category, "description": description, "path": path, "code": code })
    };
    obj! { "ok": true, "examples": EXAMPLES.into_iter().filter_map(one).collect::<Json>() }
}

fn documents(query: &str) -> Json {
    let japanese = query.split('&').any(|p| p == "lang=ja");
    let one = |[id, title, path]: [&str; 3]| Some(obj! { "id": id, "title": title, "path": path, "markdown": read(path)? });
    let docs = if japanese { JAPANESE } else { ENGLISH };
    obj! {
        "ok": true,
        "lang": if japanese { "ja" } else { "en" },
        "docs": docs.into_iter().filter_map(one).collect::<Json>(),
    }
}

/// Checks a program, with everything that it declares and its holes.
fn check(paths: &[PathBuf], body: &Json) -> Json {
    let text = |key: &str, default| body.get(key).and_then(Json::str).unwrap_or(default);
    let (file, source) = (text("file", "Playground.taut"), text("source", ""));
    let collect_holes = body.get("collectHoles").and_then(Json::bool).unwrap_or(true);
    let start = Instant::now();
    let ms = || start.elapsed().as_millis() as u64;
    with_program(Input { text: Some(source), collect_holes, ..Input::new(Path::new(file), paths) }, |e, result| {
        if let Err(errors) = result {
            let d = &errors[0];
            return obj! {
                "ok": false,
                "elapsedMs": ms(),
                "diagnostics": Json::Arr(vec![d.json()]),
                "formattedError": d.human(Some(source)),
                "kindHint": advice(&d.code),
            };
        }
        let elapsed = ms();
        let axioms = shown(e, e.env.order.iter().copied().filter(|n| e.is_axiom(*n)));
        let holes = holes(e, true);
        let mut names = e.env.order.clone();
        names.sort_by(|a, b| e.text(*a).cmp(e.text(*b)));
        names.dedup();
        let types: Vec<Json> = names.iter().filter_map(|n| type_json(e, *n)).collect();
        let (mut functions, mut properties, mut symbols) = (0, 0, types.clone());
        for &n in &names {
            let Some(d) = e.def(n) else { continue };
            *(if d.property { &mut properties } else { &mut functions }) += 1;
            symbols.push(obj! {
                "name": e.text(n),
                "kind": if d.property { "property" } else { "def" },
                "type": e.show(d.ty, EMPTY),
                "isSimp": e.env.simp.contains(&n),
                "isAxiomFree": e.k.env.axioms(n).is_empty(),
            });
        }
        obj! {
            "ok": holes.is_empty(),
            "hasHoles": !holes.is_empty(),
            "elapsedMs": elapsed,
            "stats": obj! { "inductives": types.len(), "functions": functions, "properties": properties },
            "isAxiomFree": axioms.is_empty() && holes.is_empty(),
            "axiomsUsed": axioms,
            "directives": e.env.reports.iter().map(|r| crate::check::directive(e, r)).collect::<Json>(),
            "holes": Json::Arr(holes),
            "symbols": Json::Arr(symbols),
        }
    })
}

fn type_json(e: &mut Elab, n: Name) -> Option<Json> {
    e.inductive(n)?;
    let ty = e.readable_type(n, None);
    Some(obj! { "name": e.text(n), "kind": "enum", "sort": sort_of(e, ty), "type": e.show(ty, EMPTY) })
}

impl Studio {
    fn answer(&mut self, q: &Question, asked: Asked) {
        let body = if q.body.trim().is_empty() { Ok(Json::Obj(vec![])) } else { Json::parse(&q.body) };
        let reply = match (&*q.path, body) {
            ("/" | "/index.html", _) => page("text/html", asset!("index.html").replace("{{version}}", VERSION)),
            ("/styles.css", _) => page("text/css", asset!("styles.css")),
            ("/app.js", _) => page("application/javascript", asset!("app.js")),
            ("/favicon.svg", _) => page("image/svg+xml", asset!("favicon.svg")),
            ("/api/examples", _) if q.method != "GET" => Reply::json(405, &obj! { "ok": false, "error": "Use GET" }),
            ("/api/examples", _) => Reply::json(200, &examples()),
            ("/api/docs", _) => Reply::json(200, &documents(&q.query)),
            ("/api/infoview", Err(why)) => Reply::json(400, &obj! { "error": why }),
            ("/api/check" | "/api/proof", Err(why)) => Reply::json(400, &obj! { "ok": false, "error": why }),
            ("/api/check", Ok(body)) => {
                let paths = self.paths.clone();
                std::thread::spawn(move || asked.answer(no_store(Reply::json(200, &check(&paths, &body)))));
                return;
            }
            ("/api/infoview", Ok(body)) => Reply::json(200, &self.info(&body)),
            ("/api/proof", Ok(body)) => Reply::json(200, &self.proof(&body)),
            _ => Reply::new(404, PLAIN, "Not found"),
        };
        asked.answer(no_store(reply));
    }

    /// The goals at a place of the text.
    fn info(&mut self, body: &Json) -> Json {
        let text = |key: &str, default| body.get(key).and_then(Json::str).unwrap_or(default);
        let (file, source) = (text("file", "Playground.taut"), text("source", ""));
        let place = |key: &str| body.get(key).and_then(Json::int).and_then(|n| n.try_into().ok()).unwrap_or(0);
        let view = self.view.take().filter(|v| v.is_of(file, source));
        let view = self.view.insert(view.unwrap_or_else(|| ProofView::new(file, source, &self.paths)));
        view.at(place("line"), place("character")).unwrap_or(Json::Null)
    }

    /// Passes a request on to the session that the browser names.
    fn proof(&mut self, body: &Json) -> Json {
        let id = body.get("sessionId").and_then(Json::str).map_or_else(|| self.fresh_name(), str::to_owned);
        let session = self.sessions.entry(id.clone()).or_insert_with(|| Session::new(&self.paths));
        let method = body.get("method").and_then(Json::str).unwrap_or("");
        let mut ask = |method: &str, params: Json| session.answer(&obj! { "id": 1, "method": method, "params": params });
        if method == "startProof" && ask("envSummary", Json::Null).get("result").and_then(|r| r.get("inductives")).and_then(Json::arr) == Some(&[]) {
            ask("loadSource", obj! { "source": LIBRARY });
        }
        let rpc = ask(method, body.get("params").cloned().unwrap_or(Json::Obj(vec![])));
        obj! { "sessionId": id, "rpc": rpc }
    }

    fn fresh_name(&mut self) -> String {
        self.named += 1;
        // Another start of the server has other names, so that an old page does not find a wrong session.
        format!("{}-{}", std::process::id(), self.named)
    }
}

fn no_store(reply: Reply) -> Reply {
    reply.with("Cache-Control", "no-store")
}
