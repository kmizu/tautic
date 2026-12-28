//! `tautic lsp`: the Language Server Protocol over standard input and output.
//!
//! Every open document has its own checker, which keeps the checked imports. All answers come from the last text that the
//! editor has sent.

mod bench;
mod completion;
mod definitions;
mod document;
mod findings;
mod modules;
mod ownership;
mod probe;
mod signature;
mod templates;
mod view;
mod workspace;

pub use tautic_view::info::{goal_json, moves_json};
pub use templates::guide_json;
pub use view::ProofView;

use crate::diagnostic::Diagnostic;
use crate::explain::comment_above;
use crate::packages::Store;
use crate::{check::Input, format, surface};
use bench::World;
use completion::tactic_items;
use definitions::{Definition, Outline};
use document::{Doc, everything, markdown, to_editor};
use findings::Findings;
use modules::{Headers, Modules};
use ownership::Settings;
use places::{Loc, cursor, name_of, offset, path_of, position, uri_of};
use tautic_view::{info, places};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{BufRead, Read, Write};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::path::{Path, PathBuf};
use tautic_elab::json::Json;
use tautic_elab::obj;
use tautic_syntax::Span;
use tautic_syntax::modules::normal;
use tautic_syntax::names::{OWN, readable};
use workspace::{Buffer, Workspace, paths_for};

/// What the editor can do.
#[derive(Default)]
struct Client {
    related: bool,
    versioned: bool,
    document_changes: bool,
    snippets: bool,
    refresh_hints: bool,
}

pub struct Server {
    paths: Vec<PathBuf>,
    settings: Settings,
    client: Client,
    docs: BTreeMap<String, Doc>,
    versions: HashMap<String, Json>,
    workspace: Workspace,
    headers: Headers,
    findings: Findings,
}

/// The messages to send, and whether the server ends.
type Answer = (Vec<Json>, bool);

fn result(id: &Json, value: Json) -> Json {
    obj! { "jsonrpc": "2.0", "id": id.clone(), "result": value }
}

fn notice(method: &str, params: Json) -> Json {
    obj! { "jsonrpc": "2.0", "method": method, "params": params }
}

fn location(uri: &str, at: &Loc) -> Json {
    obj! { "uri": uri, "range": at.range() }
}

fn symbol(o: &Outline) -> Json {
    let all = obj! { "name": &o.name, "kind": o.kind, "range": o.span.range(), "selectionRange": o.selection.range() };
    if o.children.is_empty() { all } else { all.with("children", o.children.iter().map(symbol).collect::<Json>()) }
}

fn uri_in(params: &Json) -> &str {
    params.get("textDocument").and_then(|d| d.get("uri")).and_then(Json::str).unwrap_or("")
}

/// The name in a hint like "Write 'x.clone' ...".
fn to_clone(hint: &str) -> Option<&str> {
    let mut parts = hint.split("Write '").skip(1);
    parts.find_map(|p| p.split_once(".clone'").map(|(name, _)| name).filter(|n| !n.is_empty() && !n.contains(['\'', '.'])))
}

/// The line on which `text` declares `name`, from 0.
fn declared(text: &str, name: &str) -> Option<usize> {
    const WORDS: [&str; 6] = ["def", "property", "enum", "class", "val", "axiom"];
    text.lines().position(|line| {
        let words: Vec<&str> = line.split(|c: char| !(c == '_' || c.is_alphanumeric())).filter(|w| !w.is_empty()).collect();
        words.windows(2).any(|w| WORDS.contains(&w[0]) && w[1] == name)
    })
}

impl Server {
    pub fn new(paths: &[PathBuf]) -> Server {
        Server {
            paths: paths.to_vec(),
            settings: Settings::default(),
            client: Client::default(),
            docs: BTreeMap::new(),
            versions: HashMap::new(),
            workspace: Workspace::default(),
            headers: Headers::default(),
            findings: Findings::default(),
        }
    }

    /// Answers until the editor ends the session or closes the input.
    pub fn run(paths: &[PathBuf]) {
        let mut server = Server::new(paths);
        let mut input = std::io::stdin().lock();
        while let Some(body) = read_message(&mut input) {
            let Ok(message) = Json::parse(&body) else { continue };
            let (answers, ends) = server.handle(&message);
            let mut out = std::io::stdout().lock();
            for a in answers {
                let body = a.compact().replace(OWN, "");
                if write!(out, "Content-Length: {}\r\n\r\n{body}", body.len()).and_then(|()| out.flush()).is_err() {
                    return;
                }
            }
            if ends {
                break;
            }
        }
    }

    /// A mistake of the server must not end the session of the editor.
    pub fn handle(&mut self, message: &Json) -> Answer {
        let id = message.get("id");
        let Some(method) = message.get("method").and_then(Json::str) else { return (vec![], false) };
        let nothing = obj! {};
        let params = message.get("params").unwrap_or(&nothing);
        let answer = catch_unwind(AssertUnwindSafe(|| self.answer(method, params)));
        let Some(id) = id else {
            return match answer {
                Ok(Reply::Send(all)) => (all, false),
                _ => (vec![], method == "exit"),
            };
        };
        let reply = match answer {
            Ok(Reply::Result(value)) => result(id, value),
            Ok(Reply::Refuse(reason)) => {
                obj! { "jsonrpc": "2.0", "id": id.clone(), "error": obj! { "code": -32803, "message": reason } }
            }
            _ => result(id, Json::Null),
        };
        (vec![reply], method == "exit")
    }

    fn answer(&mut self, method: &str, params: &Json) -> Reply {
        let uri = uri_in(params);
        let at = cursor(params.get("position"));
        let range = params.get("range");
        Reply::Result(match method {
            "initialize" => self.initialize(params),
            "textDocument/didOpen" => {
                let doc = params.get("textDocument");
                let text = doc.and_then(|d| d.get("text")).and_then(Json::str).unwrap_or("");
                self.versions.insert(uri.into(), doc.and_then(|d| d.get("version")).cloned().unwrap_or(Json::Null));
                return Reply::Send(self.refresh(uri, text));
            }
            "textDocument/didChange" => return Reply::Send(self.changed(uri, params)),
            "textDocument/didSave" => {
                let known = self.docs.get(uri).map(|d| d.text.clone());
                let text = params.get("text").and_then(Json::str).map(str::to_owned).or(known);
                return Reply::Send(text.map_or(vec![], |t| self.refresh(uri, &t)));
            }
            "textDocument/didClose" => {
                self.docs.remove(uri);
                self.versions.remove(uri);
                self.findings.remove(uri);
                let mut all = vec![notice("textDocument/publishDiagnostics", obj! { "uri": uri, "diagnostics": Json::Arr(vec![]) })];
                all.extend(self.recheck(path_of(uri).map(|p| normal(&p)).into_iter().collect(), None));
                return Reply::Send(all);
            }
            "workspace/didChangeConfiguration" => {
                let settings = self.settings.with(params.get("settings").and_then(|s| s.get("tautic")));
                if settings == self.settings {
                    return Reply::Send(vec![]);
                }
                self.settings = settings;
                let docs: Vec<(String, String)> = self.docs.values().map(|d| (d.uri.clone(), d.text.clone())).collect();
                let mut all: Vec<Json> = docs.iter().map(|(uri, text)| self.analyze(uri, text)).collect();
                all.extend(self.hint_refresh());
                return Reply::Send(all);
            }
            "workspace/didChangeWatchedFiles" => {
                let changes = params.get("changes").and_then(Json::arr).unwrap_or(&[]);
                let paths = changes.iter().filter_map(|c| path_of(c.get("uri")?.str()?)).map(|p| normal(&p));
                let open = self.open_sources();
                return Reply::Send(self.recheck(paths.filter(|p| !open.contains_key(p)).collect(), None));
            }
            "textDocument/inlayHint" => {
                let hints = self.with_doc(uri, |s, d, _| {
                    let info = d.info.as_ref();
                    let mut all = info.map_or(vec![], |i| i.hints(d.bench.elab(), &d.definitions.source, range));
                    if s.settings.hints {
                        all.extend(d.passing_hints(range));
                    }
                    all
                });
                hints.unwrap_or_default().into()
            }
            "textDocument/codeAction" => {
                let only = params.get("context").and_then(|c| c.get("only")).and_then(Json::arr);
                if only.is_some_and(|kinds| !kinds.contains(&"quickfix".into())) {
                    return Reply::Result(Json::Arr(vec![]));
                }
                self.fixes(uri, range).into()
            }
            "textDocument/formatting" => self.formatted(uri),
            "textDocument/hover" => self.with_doc(uri, |s, d, w| d.hover(at.0, at.1, w, &s.findings)).flatten().map(|t| markdown(&t)).into(),
            "tautic/infoview" => self.with_doc(uri, |s, d, w| d.goals(at.0, at.1, w, &s.findings)).flatten().into(),
            "textDocument/definition"
            | "textDocument/references"
            | "textDocument/documentHighlight"
            | "textDocument/prepareRename"
            | "textDocument/rename" => match self.navigate(method, params) {
                Ok(value) => value,
                Err(reason) => return Reply::Refuse(reason),
            },
            "workspace/symbol" => {
                let query = params.get("query").and_then(Json::str).unwrap_or("");
                let mut workspace = std::mem::take(&mut self.workspace);
                let found = workspace.symbols(&self.buffers(), query, &self.world(&self.paths));
                self.workspace = workspace;
                let one = |s: &workspace::Symbol| {
                    obj! { "name": &s.name, "kind": s.kind, "containerName": &s.container, "location": location(&s.uri, &s.at) }
                };
                found.iter().map(one).collect()
            }
            "textDocument/documentSymbol" => self.docs.get(uri).into_iter().flat_map(|d| &d.definitions.outline).map(symbol).collect(),
            "tautic/surface" => {
                let file = name_of(uri);
                let paths = paths_for(Path::new(&file), &self.paths);
                let text = self.docs.get(uri).map(|d| &*d.text);
                surface::of(Input { text, ..Input::new(Path::new(&file), &paths) }).map_or_else(|d| d.json(), |s| s.json())
            }
            "textDocument/signatureHelp" => self.signature(uri, at),
            "textDocument/completion" => {
                let snippets = self.client.snippets;
                let mut headers = std::mem::take(&mut self.headers);
                let found = self.with_doc(uri, |_, d, w| match offset(&d.text, at.0, at.1) {
                    Some(at) => d.completions(at, w, &mut headers, snippets),
                    None => (d.all_names(snippets), false),
                });
                self.headers = headers;
                let (items, partial) = found.unwrap_or_else(|| (everything(uri, tactic_items(snippets, 8)), false));
                obj! { "isIncomplete": partial, "items": items }
            }
            "completionItem/resolve" => match params.get("data").and_then(|d| self.documentation(d)) {
                Some(text) => params.clone().with("documentation", obj! { "kind": "markdown", "value": text }),
                None => params.clone(),
            },
            _ => Json::Null,
        })
    }

    fn initialize(&mut self, params: &Json) -> Json {
        self.workspace.initialize(params);
        self.settings = self.settings.with(params.get("initializationOptions"));
        let can = |path: &[&str]| {
            let found = path.iter().try_fold(params.get("capabilities")?, |j, key| j.get(key));
            found.and_then(Json::bool)
        };
        let can = |path: &[&str]| can(path) == Some(true);
        self.client = Client {
            related: can(&["textDocument", "publishDiagnostics", "relatedInformation"]),
            versioned: can(&["textDocument", "publishDiagnostics", "versionSupport"]),
            document_changes: can(&["workspace", "workspaceEdit", "documentChanges"]),
            snippets: can(&["textDocument", "completion", "completionItem", "snippetSupport"]),
            refresh_hints: can(&["workspace", "inlayHint", "refreshSupport"]),
        };
        let list = |items: &[&str]| items.iter().copied().collect::<Json>();
        obj! {
            "serverInfo": obj! { "name": "tautic-lsp", "version": crate::VERSION },
            "capabilities": obj! {
                "textDocumentSync": 1,
                "experimental": obj! { "tauticInfoView": true },
                "codeActionProvider": obj! { "codeActionKinds": list(&["quickfix"]) },
                "inlayHintProvider": true,
                "hoverProvider": true,
                "signatureHelpProvider": obj! { "triggerCharacters": list(&["(", ","]) },
                "renameProvider": obj! { "prepareProvider": true },
                "referencesProvider": true,
                "documentHighlightProvider": true,
                "documentFormattingProvider": true,
                "definitionProvider": true,
                "workspaceSymbolProvider": true,
                "documentSymbolProvider": true,
                "completionProvider": obj! { "resolveProvider": true, "triggerCharacters": list(&[".", "?"]) },
            },
        }
    }

    // Texts and their diagnostics.

    fn open_sources(&self) -> HashMap<PathBuf, String> {
        self.docs.values().filter_map(|d| Some((normal(&path_of(&d.uri)?), d.text.clone()))).collect()
    }

    fn world<'a>(&self, paths: &'a [PathBuf]) -> World<'a> {
        World { paths, overrides: self.open_sources(), packages: Default::default() }
    }

    fn world_of<'a>(&self, uri: &str, paths: &'a mut Vec<PathBuf>) -> World<'a> {
        if let Some(p) = path_of(uri) {
            *paths = paths_for(&p, &self.paths);
        }
        let packages = Store::default().of(Path::new(&name_of(uri)));
        World { packages, ..self.world(paths) }
    }

    /// Runs `f` with an open document. After a panic its checkers start again.
    fn with_doc<T>(&mut self, uri: &str, f: impl FnOnce(&mut Server, &mut Doc, &World) -> T) -> Option<T> {
        let mut paths = self.paths.clone();
        let world = self.world_of(uri, &mut paths);
        let mut doc = self.docs.remove(uri)?;
        let answer = catch_unwind(AssertUnwindSafe(|| f(self, &mut doc, &world)));
        if answer.is_err() {
            (doc.bench, doc.probe) = Default::default();
            (doc.info, doc.checked) = (None, false);
        }
        self.docs.insert(uri.into(), doc);
        match answer {
            Ok(value) => Some(value),
            Err(panic) => resume_unwind(panic),
        }
    }

    fn changed(&mut self, uri: &str, params: &Json) -> Vec<Json> {
        let version = params.get("textDocument").and_then(|d| d.get("version")).cloned().unwrap_or(Json::Null);
        let last = params.get("contentChanges").and_then(Json::arr).and_then(<[Json]>::last);
        let text = last.filter(|c| c.get("range").is_none()).and_then(|c| c.get("text")).and_then(Json::str);
        let known = self.versions.get(uri).and_then(Json::int);
        let stale = known.zip(version.int()).is_some_and(|(known, new)| new <= known);
        match text {
            Some(text) if !stale => {
                self.versions.insert(uri.into(), version);
                self.refresh(uri, text)
            }
            _ => vec![],
        }
    }

    fn refresh(&mut self, uri: &str, text: &str) -> Vec<Json> {
        let changed = self.docs.get(uri).is_none_or(|d| d.text != text);
        let mut all = vec![self.analyze(uri, text)];
        if changed {
            let others = self.recheck(path_of(uri).map(|p| normal(&p)).into_iter().collect(), Some(uri));
            if !others.is_empty() {
                all.extend(others);
                all.extend(self.hint_refresh());
            }
        }
        all
    }

    fn hint_refresh(&self) -> Option<Json> {
        let ask = || obj! { "jsonrpc": "2.0", "id": "tautic-hints", "method": "workspace/inlayHint/refresh" };
        self.client.refresh_hints.then(ask)
    }

    /// An error of the check of ownership, with the severity that the editor has set.
    fn passing_error(&self, d: &Diagnostic) -> Option<Json> {
        let d = Diagnostic { severity: self.settings.severity?, ..d.clone() };
        Some(to_editor(&d, places::range_at(&d.at), &d.message))
    }

    /// Checks the documents again that depend on these files. A file that was missing counts as well.
    fn recheck(&mut self, changed: HashSet<PathBuf>, except: Option<&str>) -> Vec<Json> {
        self.workspace.forget(&changed);
        let depends = |d: &&Doc| Some(&*d.uri) != except && d.looked.keys().any(|p| changed.contains(p));
        let affected: Vec<(String, String)> = self.docs.values().filter(depends).map(|d| (d.uri.clone(), d.text.clone())).collect();
        affected.into_iter().map(|(uri, text)| self.analyze(&uri, &text)).collect()
    }

    fn analyze(&mut self, uri: &str, text: &str) -> Json {
        self.docs.entry(uri.into()).or_insert_with(|| Doc::new(uri, name_of(uri), String::new())).text = text.into();
        let found = catch_unwind(AssertUnwindSafe(|| self.with_doc(uri, |server, doc, world| server.diagnose(doc, text, world))));
        let mut params = obj! { "uri": uri, "diagnostics": found.ok().flatten().unwrap_or_default() };
        if let Some(v) = self.versions.get(uri).filter(|v| self.client.versioned && v.int().is_some()) {
            params = params.with("version", v.clone());
        }
        notice("textDocument/publishDiagnostics", params)
    }

    fn diagnose(&mut self, doc: &mut Doc, text: &str, world: &World) -> Vec<Json> {
        let mut all = vec![];
        for p in doc.check(text.into(), world) {
            let (mut shown, elsewhere) = doc.visible(&p);
            if let Some((path, d)) = elsewhere.filter(|_| self.client.related) {
                let open = self.docs.keys().find(|u| path_of(u).is_some_and(|p| normal(&p) == path));
                let at = obj! { "uri": open.cloned().unwrap_or_else(|| uri_of(&path)), "range": places::range_at(&d.at) };
                shown = shown.with("relatedInformation", Json::Arr(vec![obj! { "location": at, "message": &d.message }]));
            }
            all.push(shown);
        }
        if doc.checked {
            self.findings.request(&doc.uri, &doc.file, text, world);
        }
        if self.settings.severity.is_some()
            && let Some(own) = doc.ownership()
        {
            all.extend(own.errors.iter().filter_map(|d| self.passing_error(d)));
        }
        for (at, message) in doc.holes() {
            all.push(obj! { "range": at.range(), "severity": 3, "code": "HOLE", "source": "tautic", "message": message });
        }
        all
    }

    // Changes that the editor can make.

    fn edit(&self, uri: &str, edits: Json) -> Json {
        match self.versions.get(uri).filter(|_| self.client.document_changes) {
            Some(v) => {
                let doc = obj! { "uri": uri, "version": v.clone() };
                obj! { "documentChanges": Json::Arr(vec![obj! { "textDocument": doc, "edits": edits }]) }
            }
            None => obj! { "changes": Json::Obj(vec![(uri.into(), edits)]) },
        }
    }

    fn fixes(&mut self, uri: &str, range: Option<&Json>) -> Vec<Json> {
        self.with_doc(uri, |server, doc, world| {
            let fix = |doc: &Doc, title: String, at: Span, text: &str, preferred: bool| {
                // Without a width, so that a place between two characters stays one.
                let place = |at: u32| {
                    let (line, col) = doc.definitions.source.place(at);
                    position(line - 1, col - 1)
                };
                let range = obj! { "start": place(at.start), "end": place(at.end) };
                let edits = Json::Arr(vec![obj! { "range": range, "newText": text }]);
                obj! { "title": title, "kind": "quickfix", "isPreferred": preferred, "edit": server.edit(uri, edits) }
            };
            let mut all = vec![];
            let Some(info) = &mut doc.info else { return all };
            let source = &doc.definitions.source;
            let old = info.old_module(source, range);
            let fills = info.fills(doc.bench.elab(), source, range);
            all.extend(old.map(|at| fix(doc, "Replace 'module' with 'object'".into(), at, "object", false)));
            // Trying out needs a check each, so this is not done for many holes at once.
            let single = fills.len() == 1 && doc.checked;
            for f in fills {
                let best = if single { f.texts.iter().position(|t| doc.accepts(f.at, t, world)) } else { None };
                all.extend(best.map(|i| fix(doc, format!("Fill hole with {}", f.texts[i]), f.at, &f.texts[i], true)));
                let others = f.texts.iter().enumerate().filter(|(i, _)| Some(*i) != best);
                all.extend(others.map(|(_, t)| fix(doc, format!("Try {t}"), f.at, t, false)));
            }
            if server.settings.severity.is_some()
                && let Some(own) = doc.ownership()
            {
                for d in &own.errors {
                    let (start, end) = ((d.at.start.line, d.at.start.col), (d.at.end.line, d.at.end.col));
                    let Some(name) = d.hint.as_deref().and_then(to_clone).filter(|_| places::overlaps(range, start, end)) else { continue };
                    let Some(from) = offset(&doc.text, start.0 - 1, start.1 - 1) else { continue };
                    let Some(at) = doc.clone_place(name, from as u32, own.errors.len(), world) else { continue };
                    let title = format!("Pass a copy: {name}.clone (line {})", doc.definitions.source.place(at).0);
                    let action = fix(doc, title, Span { start: at, end: at }, ".clone", true);
                    all.push(action.with("diagnostics", server.passing_error(d).into_iter().collect::<Json>()));
                }
            }
            let names = &doc.definitions.outdated;
            if names.iter().any(|(at, _)| places::overlaps(range, at.start, at.end)) {
                let edits: Json = names.iter().map(|(at, now)| obj! { "range": at.range(), "newText": now }).collect();
                let warnings = doc.definitions.outdated_warnings.iter();
                all.push(obj! {
                    "title": "Use the present names of the library in this file",
                    "kind": "quickfix",
                    "isPreferred": true,
                    "diagnostics": warnings.map(|d| to_editor(d, places::range_at(&d.at), &d.message)).collect::<Json>(),
                    "edit": server.edit(uri, edits),
                });
            }
            all
        })
        .unwrap_or_default()
    }

    /// A file with a wrong token stays as it is. Its diagnostics say why.
    fn formatted(&self, uri: &str) -> Json {
        let edit = self.docs.get(uri).and_then(|doc| {
            let text = format::format(&doc.text).ok().filter(|t| *t != doc.text)?;
            let last = doc.text.rsplit('\n').next().unwrap_or("").encode_utf16().count() as u32;
            let end = position(doc.text.matches('\n').count() as u32, last);
            Some(obj! { "range": obj! { "start": position(0, 0), "end": end }, "newText": text })
        });
        edit.into_iter().collect()
    }

    // Names in all files.

    fn buffers(&self) -> Vec<Buffer<'_>> {
        self.docs.values().map(|d| Buffer { uri: &d.uri, text: &d.text, definitions: &d.definitions }).collect()
    }

    /// Where a definition is now. An open file can have changed since another document has read it.
    fn current(&self, uri: &str, d: &Definition) -> Option<(String, Loc)> {
        if name_of(uri) == *d.at.file {
            return Some((uri.into(), d.at.clone()));
        }
        match self.docs.values().find(|other| other.file == *d.at.file) {
            Some(other) => Some((other.uri.clone(), other.definitions.unique(&d.name)?.clone())),
            None => Some((document::path_uri(&d.at.file), d.at.clone())),
        }
    }

    fn navigate(&self, method: &str, params: &Json) -> Result<Json, String> {
        let highlight = method == "textDocument/documentHighlight";
        let rename = method == "textDocument/rename";
        let prepare = method == "textDocument/prepareRename";
        let uri = uri_in(params);
        let (line, col) = cursor(params.get("position"));
        let found = self.docs.get(uri).filter(|_| params.get("position").is_some()).and_then(|doc| {
            let d = doc.definitions.lookup(line, col)?;
            let target = self.current(uri, &d)?;
            Some((doc, d.name, target))
        });
        let Some((doc, name, (owner_uri, target))) = found else {
            return match method {
                "textDocument/rename" => Err("No unambiguous definition here.".into()),
                "textDocument/documentHighlight" | "textDocument/references" => Ok(Json::Arr(vec![])),
                _ => Ok(Json::Null),
            };
        };
        if method == "textDocument/definition" {
            return Ok(location(&owner_uri, &target));
        }
        let world = self.world(&self.paths);
        let open = self.buffers();
        let read = if open.iter().any(|b| b.uri == owner_uri) { None } else { self.workspace.read(&owner_uri, &world) };
        let owner = open.iter().copied().find(|b| b.uri == owner_uri).or(read.as_ref().map(|c| c.buffer()));
        if prepare || rename {
            let at = doc.definitions.identifier_at(line, col);
            let can = self.workspace.editable(&owner_uri) && owner.is_some_and(|o| o.definitions.can_rename(&name, &target));
            match at.filter(|_| can) {
                Some(at) if prepare => return Ok(doc.definitions.loc(at).range()),
                Some(_) => (),
                None if prepare => return Ok(Json::Null),
                None => {
                    let what = "Choose a function, property, type, constructor, value or local binding of the workspace.";
                    return Err(what.into());
                }
            }
        }
        // Local names have no uses in other files.
        let global = owner.is_some_and(|o| o.definitions.unique(&name) == Some(&target));
        let new_name = params.get("newName").and_then(Json::str).filter(|_| rename);
        let everywhere = global && !highlight;
        let definition = Definition { name: name.clone(), at: target.clone() };
        let closed = if everywhere { self.workspace.closed(&definition, new_name, &world)? } else { vec![] };
        let mut buffers: Vec<Buffer> = open.into_iter().filter(|b| everywhere || b.uri == uri).collect();
        buffers.extend(closed.iter().map(|c| c.buffer()));
        let mut all: Vec<(String, Loc)> = vec![];
        let include = params.get("context").and_then(|c| c.get("includeDeclaration")).and_then(Json::bool) == Some(true);
        if rename || (highlight && owner_uri == uri) || (include && !highlight) {
            all.push((owner_uri.clone(), target.clone()));
        }
        for b in &buffers {
            for (at, meaning) in b.definitions.candidates(&name) {
                if at != target && self.current(b.uri, &meaning).is_some_and(|(u, l)| u == owner_uri && l == target) {
                    all.push((b.uri.into(), at));
                }
            }
        }
        if !rename {
            let one = |(uri, at): &(String, Loc)| if highlight { obj! { "range": at.range() } } else { location(uri, at) };
            return Ok(all.iter().map(one).collect());
        }
        let places = |b: &Buffer| all.iter().filter(|a| a.0 == b.uri).map(|a| &a.1).collect::<Vec<&Loc>>();
        let edited: Vec<Buffer> = buffers.iter().copied().filter(|b| !places(b).is_empty()).collect();
        if all.iter().any(|a| !edited.iter().any(|b| b.uri == a.0)) {
            return Err("Cannot edit the whole reference set.".into());
        }
        let new_name = new_name.unwrap_or("");
        let edits: Vec<_> = edited.iter().map(|b| (*b, places(b).iter().map(|l| l.span).collect())).collect();
        self.workspace.check_rename(&name, new_name, &edits, &buffers, &target, &world)?;
        let changes = edited.iter().map(|b| {
            let edits: Json = places(b).iter().map(|l| obj! { "range": l.range(), "newText": new_name }).collect();
            (b.uri.to_owned(), edits)
        });
        if !self.client.document_changes {
            return Ok(obj! { "changes": Json::Obj(changes.collect()) });
        }
        let changes = changes.map(|(uri, edits)| {
            let version = self.versions.get(&uri).cloned();
            obj! { "textDocument": obj! { "uri": uri, "version": version }, "edits": edits }
        });
        Ok(obj! { "documentChanges": changes.collect::<Json>() })
    }

    fn signature(&mut self, uri: &str, at: (u32, u32)) -> Json {
        let found = self.with_doc(uri, |_, doc, world| {
            if doc.definitions.parsed {
                return signature::help(&doc.text, at, Some(&doc.definitions), |_| None);
            }
            let text = doc.text.clone();
            signature::help(&text, at, None, |prefix| doc.recover(prefix, world))
        });
        found.flatten().into()
    }

    /// The comment above the declaration that a completion item names.
    fn documentation(&mut self, data: &Json) -> Option<String> {
        let (uri, name) = (data.get("uri")?.str()?, data.get("name")?.str()?);
        let mut paths = self.paths.clone();
        let world = self.world_of(uri, &mut paths);
        let doc = self.docs.get(uri)?;
        let Some(module) = data.get("module").and_then(Json::str) else { return doc.comment_of(name, &world) };
        let modules = Modules::new(world.paths, &world.packages, &world.overrides, &mut self.headers);
        let text = modules.text(module)?;
        comment_above(&text, declared(&text, &readable(name))?)
    }
}

/// How a method is answered.
enum Reply {
    Result(Json),
    /// A notification gives messages of its own.
    Send(Vec<Json>),
    Refuse(String),
}

fn read_message(input: &mut impl BufRead) -> Option<String> {
    let mut length = 0;
    loop {
        let mut line = String::new();
        if input.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let line = line.trim();
        if line.is_empty() {
            break;
        }
        if let Some((key, value)) = line.split_once(':')
            && key.eq_ignore_ascii_case("content-length")
        {
            length = value.trim().parse().unwrap_or(0);
        }
    }
    if length == 0 {
        return None;
    }
    // What the header promises is not reserved before it arrives.
    let mut body = vec![];
    input.take(length).read_to_end(&mut body).ok()?;
    (body.len() as u64 == length).then(|| String::from_utf8_lossy(&body).into_owned())
}
