//! `tautic serve`: proofs step by step for programs. Each step makes a new state and keeps the earlier ones, so that a search
//! can go on from any of them. A request and its answer are one line of JSON each.

mod specs;

use crate::check::{self, Input, shown};
use crate::diagnostic::Diagnostic;
use crate::lsp::{goal_json, guide_json, moves_json};
use crate::models::{machine_name, predicate};
use crate::packages::Store;
use crate::{surface, synth};
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use tautic_elab::context::EMPTY;
use tautic_elab::goals::State;
use tautic_elab::json::Json;
use tautic_elab::suggest::Suggestion;
use tautic_elab::{Elab, Fail, Name, Term, graph, model, obj};
use tautic_syntax::names::OWN;

/// Why a request has no answer.
pub struct Refusal {
    code: String,
    message: String,
    ai: Option<Json>,
}

type Answer = Result<Json, Refusal>;

fn refuse<T>(code: &str, message: impl Into<String>) -> Result<T, Refusal> {
    Err(Refusal { code: code.into(), message: message.into(), ai: None })
}

impl From<Fail> for Refusal {
    fn from(d: Fail) -> Refusal {
        Refusal { code: d.problem.code.into(), message: d.problem.message, ai: None }
    }
}

impl From<tautic_kernel::Error> for Refusal {
    fn from(e: tautic_kernel::Error) -> Refusal {
        Fail::from(e).into()
    }
}

/// A state of a proof.
struct Node {
    parent: Option<usize>,
    name: String,
    goal: Term,
    /// What led here from the parent.
    tactic: Option<String>,
    state: State,
}

/// It must stay inside the call of `tautic_kernel::on_stack` in which it is made.
pub struct Session {
    e: Elab,
    paths: Vec<PathBuf>,
    /// The state with the number 1 is the first one.
    nodes: Vec<Node>,
}

/// The parameters of a request.
struct Params<'a>(&'a Json);

impl Params<'_> {
    fn text(&self, key: &str) -> Option<&str> {
        self.0.get(key).and_then(Json::str)
    }
    fn text_or<'b>(&'b self, key: &str, default: &'b str) -> &'b str {
        self.text(key).unwrap_or(default)
    }
    fn texts(&self, key: &str) -> Vec<&str> {
        self.0.get(key).and_then(Json::arr).unwrap_or(&[]).iter().filter_map(Json::str).collect()
    }
    fn count(&self, key: &str, default: i32) -> usize {
        self.0.get(key).and_then(Json::int).unwrap_or(default).max(0) as usize
    }
    fn state(&self) -> Option<i32> {
        self.0.get("stateId").and_then(Json::int)
    }

    /// The name of something in a machine.
    fn name(&self, key: &str) -> Result<Option<&str>, String> {
        match self.0.get(key) {
            None | Some(Json::Null) => Ok(None),
            Some(Json::Str(s)) if !s.is_empty() => Ok(Some(s)),
            _ => Err(format!("'{key}' expects a nonempty string")),
        }
    }
}

fn suggestions(e: &mut Elab, s: &State) -> Json {
    let known = e.env.order.len();
    let found = s.open.first().map_or(vec![], |g| e.suggest(g.ctx, g.target, known, false));
    found.iter().map(Suggestion::json).collect()
}

fn open_goals(e: &mut Elab, s: &State) -> Json {
    s.open.iter().map(|g| goal_json(e, g)).collect()
}

/// The axioms and the property with a finished proof, for the answer.
fn proved(e: &Elab, name: Name, proof: Term) -> Json {
    let axioms = shown(e, e.k.env.axioms(name).iter().copied());
    obj! {
        "kernelVerified": true,
        "proofTerm": e.show(proof, EMPTY),
        "isAxiomFree": axioms.is_empty(),
        "axiomsUsed": axioms,
    }
}

fn merged(a: Json, b: Json) -> Json {
    let Json::Obj(fields) = b else { return a };
    fields.into_iter().fold(a, |a, (key, value)| a.with(&key, value))
}

/// The holes of a file with their goals and tactics to try, as editors and tools show them.
pub fn holes(e: &mut Elab, with_text: bool) -> Vec<Json> {
    let all = e.env.holes.clone();
    let goals = check::goals(e);
    let one = |(h, g): (&tautic_elab::env::Hole, check::Goal)| {
        let relevant = e.fitting(h.ctx, h.ty, h.known, 5);
        let relevant = relevant.into_iter().map(|(name, ty)| obj! { "name": name, "type": ty });
        let out = g.json.with("relevantProperties", relevant.collect::<Json>());
        if !with_text {
            return out;
        }
        // The text without the tactics, which have a field of their own.
        let text = g.human.split("  suggestions: ").next().unwrap_or("").to_owned();
        out.with("formattedGoal", text)
    };
    all.iter().zip(goals).map(one).collect()
}

impl Session {
    pub fn new(paths: &[PathBuf]) -> Session {
        let mut e = Elab::on_stack();
        e.files.paths = paths.to_vec();
        e.files.packages = Store::default().of(Path::new("."));
        Session { e, paths: paths.to_vec(), nodes: vec![] }
    }

    pub fn answer(&mut self, request: &Json) -> Json {
        let id = request.get("id").cloned().unwrap_or(Json::Null);
        let params = request.get("params").cloned().unwrap_or(Json::Obj(vec![]));
        let method = request.get("method").and_then(Json::str).unwrap_or("");
        match self.call(method, Params(&params)) {
            Ok(result) => obj! { "id": id, "ok": true, "result": result },
            Err(why) => {
                let error = obj! { "code": why.code, "message": why.message };
                obj! { "id": id, "ok": false, "error": match why.ai { Some(ai) => error.with("ai", ai), None => error } }
            }
        }
    }

    fn call(&mut self, method: &str, p: Params) -> Answer {
        match method {
            "surface" => {
                let file = Path::new(p.text_or("file", "Buffer.taut"));
                let found = surface::of(Input { text: p.text("source"), ..Input::new(file, &self.paths) });
                found.map(|s| s.json()).or_else(|d| refuse(&d.code, d.human(None)))
            }
            "syntaxGuide" => Ok(guide_json()),
            "checkSource" => self.check_source(p),
            "loadSource" => self.load_source(p),
            "loadFile" => self.load_file(p),
            "startProof" => self.start_proof(p),
            "step" => self.step(p.state().unwrap_or(-1), p.text_or("tactic", "")),
            "batchStep" => self.batch(p),
            "proveGoal" => self.prove(p),
            "autoSolve" => {
                let depth = p.0.get("maxDepth").and_then(Json::int).unwrap_or(6);
                self.step(p.state().unwrap_or(-1), &format!("auto({depth})"))
            }
            "getProofTrace" => self.trace(p),
            "inspectHoles" => self.inspect(p),
            "listSymbols" => Ok(self.symbols()),
            "suggest" => {
                let id = p.state().unwrap_or(-1);
                let state = self.node(id)?.state.clone();
                Ok(obj! { "stateId": id, "suggestions": suggestions(&mut self.e, &state) })
            }
            "searchRules" => Ok(self.rules(p)),
            "falsify" => self.falsify(p),
            "autoVerify" => self.verify(p),
            "diagnose" => {
                let id = p.state().unwrap_or(-1);
                let known = self.e.env.order.len();
                match self.node(id)?.state.open.first().copied() {
                    None => Ok(obj! { "status": "SOLVED", "stateId": id }),
                    Some(goal) => Ok(self.e.diagnose(goal, known, false)?),
                }
            }
            "eval" => {
                let text = p.text_or("expr", "");
                if text.trim().is_empty() {
                    return refuse("RPC010", "Missing 'expr' parameter");
                }
                let (value, ty) = self.e.value_of(text)?.or_else(|why| refuse("E033", why))?;
                Ok(obj! { "value": self.e.show(value, EMPTY), "type": self.e.show(ty, EMPTY) })
            }
            "findSpecs" => self.specs(p),
            "synthHoles" => {
                let text = p.text_or("source", "");
                if text.trim().is_empty() {
                    return refuse("RPC011", "Missing 'source' parameter");
                }
                let strict = p.0.get("strict").and_then(Json::bool).unwrap_or(true);
                let found = synth::fill(Input::new(Path::new("<rpc-synth>"), &self.paths).strict(strict), text, strict);
                let report = found.or_else(|d| refuse(&d.code, d.message))?;
                Ok(report.json().with("patchedSource", report.patched))
            }
            "modelCheck" if p.0.get("exhaustive").is_some() || p.text("mode") == Some("step") => {
                self.graph(p).or_else(|why| refuse("MC001", why))
            }
            "modelCheck" => self.model(p).or_else(|why| refuse("MC001", why)),
            "modelReplay" => self.replay(p).or_else(|why| refuse("MC002", why)),
            "envSummary" => Ok(self.summary()),
            "ping" => Ok(obj! { "status": "ready", "engine": "tautic" }),
            other => refuse("RPC001", format!("Unknown method '{other}'")),
        }
    }

    // ---- Programs ----

    fn axioms(&self) -> Vec<String> {
        shown(&self.e, self.e.env.order.iter().copied().filter(|n| self.e.is_axiom(*n)))
    }

    /// Checks a program without keeping it.
    fn check_source(&mut self, p: Params) -> Answer {
        let Some(text) = p.text("source") else { return refuse("RPC002", "Missing 'source' parameter") };
        let (mark, scope) = (self.e.mark(), self.e.now.scope.clone());
        if let Err(d) = self.e.check_more(Path::new(p.text_or("file", "<preview>")), text) {
            let errors = Json::Arr(vec![Diagnostic::of(&self.e, &d).json()]);
            return Ok(obj! { "valid": false, "diagnostics": errors });
        }
        let e = &self.e;
        let partial = e.env.order.iter().filter(|n| e.def(**n).is_some_and(|d| d.partial)).map(|n| e.text(*n).to_owned());
        let mut partial: Vec<String> = partial.collect();
        partial.sort();
        let out = obj! { "valid": true, "diagnostics": Json::Arr(vec![]), "axioms": self.axioms(), "partial": partial };
        self.e.undo(mark);
        self.e.now.scope = scope;
        Ok(out)
    }

    fn load(&mut self, path: &Path, text: &str, told: Option<&str>) -> Result<(), Refusal> {
        let d = match self.e.check_more(path, text) {
            Ok(()) => return Ok(()),
            Err(d) => Diagnostic::of(&self.e, &d),
        };
        Err(Refusal { message: d.human(told), code: d.code, ai: d.ai })
    }

    fn load_source(&mut self, p: Params) -> Answer {
        let text = p.text_or("source", "");
        let known = self.e.env.reports.len();
        self.load(Path::new(p.text_or("file", "<session>")), text, Some(text))?;
        let e = &self.e;
        let names = e.env.order.iter().filter(|n| !e.env.copies.has(**n)).map(|n| e.text(*n)).collect::<Json>();
        let axioms = self.axioms();
        Ok(obj! {
            "declarations": names,
            "directives": e.env.reports[known..].iter().map(|r| check::directive(e, r)).collect::<Json>(),
            "holes": Json::Arr(vec![]),
            "isAxiomFree": axioms.is_empty(),
            "axiomsUsed": axioms,
        })
    }

    fn load_file(&mut self, p: Params) -> Answer {
        let Some(path) = p.text("path").filter(|p| !p.is_empty()) else { return refuse("RPC002", "Missing 'path' parameter") };
        let text = check::source(Path::new(path)).or_else(|d| refuse(&d.code, d.human(None)))?;
        self.load(Path::new(path), &text, None)?;
        Ok(self.summary())
    }

    fn inspect(&mut self, p: Params) -> Answer {
        let text = p.text_or("source", "");
        let (mark, scope) = (self.e.mark(), self.e.now.scope.clone());
        self.e.now.holes_are_sorry = true;
        let result = self.load(Path::new(p.text_or("file", "<inspect>")), text, Some(text));
        let found = result.map(|()| holes(&mut self.e, false));
        self.e.undo(mark);
        self.e.now.holes_are_sorry = false;
        self.e.now.scope = scope;
        let found = found.map_err(|why| Refusal { ai: None, ..why })?;
        Ok(obj! { "holeCount": found.len(), "holes": Json::Arr(found) })
    }

    /// The names of all declarations for which `f` holds, in order.
    fn sorted(&self, f: impl Fn(&Elab, Name) -> bool) -> Vec<Name> {
        let e = &self.e;
        let mut names: Vec<Name> = e.env.order.iter().copied().filter(|n| f(e, *n)).collect();
        names.sort_by(|a, b| e.text(*a).cmp(e.text(*b)));
        names.dedup();
        names
    }

    fn kinds(&self) -> [Vec<Name>; 3] {
        let property = |e: &Elab, n| e.def(n).map(|d| d.property);
        [
            self.sorted(|e, n| e.inductive(n).is_some()),
            self.sorted(|e, n| property(e, n) == Some(false)),
            self.sorted(|e, n| property(e, n) == Some(true)),
        ]
    }

    fn summary(&self) -> Json {
        let [types, functions, properties] = self.kinds();
        let texts = |names: Vec<Name>| names.into_iter().map(|n| self.e.text(n)).collect::<Json>();
        let axioms = self.axioms();
        obj! {
            "inductives": texts(types),
            "definitions": texts(functions),
            "properties": texts(properties),
            "isAxiomFree": axioms.is_empty(),
            "axiomsUsed": axioms,
        }
    }

    fn symbols(&mut self) -> Json {
        let [types, functions, properties] = self.kinds();
        let e = &mut self.e;
        let mut simp: Vec<&str> = e.env.simp.iter().map(|n| e.text(*n)).collect();
        simp.sort_unstable();
        simp.dedup();
        let simp: Json = simp.into_iter().collect();
        let types: Json = types.into_iter().map(|n| type_json(e, n)).collect();
        let typed = |e: &Elab, n: Name| obj! { "name": e.text(n), "type": e.show(e.def(n).unwrap().ty, EMPTY) };
        let marked = |n: Name| {
            let axiom_free = e.k.env.axioms(n).is_empty();
            typed(e, n).with("isSimp", e.env.simp.contains(&n)).with("isAxiomFree", axiom_free)
        };
        obj! {
            "inductives": types,
            "functions": functions.into_iter().map(|n| typed(e, n)).collect::<Json>(),
            "properties": properties.into_iter().map(marked).collect::<Json>(),
            "simpRules": simp,
        }
    }

    // ---- Proofs ----

    fn node(&self, id: i32) -> Result<&Node, Refusal> {
        let at = usize::try_from(id).ok().and_then(|id| id.checked_sub(1));
        at.and_then(|at| self.nodes.get(at)).ok_or(()).or_else(|()| refuse("RPC004", format!("Unknown proof stateId: {id}")))
    }

    fn add(&mut self, node: Node) -> usize {
        self.nodes.push(node);
        self.nodes.len()
    }

    fn after(&mut self, id: i32, tactic: String, state: State) -> usize {
        let from = &self.nodes[id as usize - 1];
        let (name, goal) = (from.name.clone(), from.goal);
        self.add(Node { parent: Some(id as usize), name, goal, tactic: Some(tactic), state })
    }

    fn proposition(&mut self, p: &Params) -> Result<(String, Term), Refusal> {
        let name = p.text("name").map_or_else(|| format!("goal_{}", self.nodes.len() + 1), str::to_owned);
        let text = p.text_or("statement", "");
        if text.is_empty() {
            return refuse("RPC003", "Missing 'statement' parameter");
        }
        Ok((name, self.e.proposition(text)?))
    }

    fn start_proof(&mut self, p: Params) -> Answer {
        let (name, goal) = self.proposition(&p)?;
        let state = self.e.start(EMPTY, goal, &name);
        let id = self.add(Node { parent: None, name: name.clone(), goal, tactic: None, state: state.clone() });
        Ok(obj! {
            "stateId": id,
            "propertyName": name,
            "isSolved": false,
            "openGoals": open_goals(&mut self.e, &state),
            "suggestions": suggestions(&mut self.e, &state),
        })
    }

    fn step(&mut self, id: i32, tactic: &str) -> Answer {
        let node = self.node(id)?;
        let (before, name, goal) = (node.state.clone(), node.name.clone(), node.goal);
        if before.is_solved() {
            return refuse("RPC005", format!("Proof state {id} is already solved"));
        }
        let mark = self.e.mark();
        let state = self.e.run_script(before.clone(), tactic)?;
        let new = self.after(id, tactic.into(), state.clone());
        let out = obj! { "stateId": new, "parentStateId": id, "isSolved": state.is_solved() };
        let moves = moves_json(&self.e, &before, &state);
        let Some(proof) = self.e.proof(&state) else {
            return Ok(merged(out, obj! {
                "kernelVerified": false,
                "moves": moves,
                "openGoals": open_goals(&mut self.e, &state),
                "suggestions": suggestions(&mut self.e, &state),
            }));
        };
        let name = self.declare(&name, goal, proof, mark, "synthesized proof")?;
        Ok(merged(out, proved(&self.e, name, proof)).with("moves", moves).with("openGoals", Json::Arr(vec![])))
    }

    fn declare(&mut self, name: &str, goal: Term, proof: Term, mark: tautic_elab::Mark, what: &str) -> Result<Name, Refusal> {
        self.e.declare_proof(name, goal, proof).or_else(|why| {
            self.e.undo(mark);
            refuse(why.code, format!("Kernel rejected {what}: {}", why.message))
        })
    }

    fn batch(&mut self, p: Params) -> Answer {
        let id = p.state().unwrap_or(-1);
        self.node(id)?;
        let mut outcomes = vec![];
        for tactic in p.texts("tactics") {
            outcomes.push(match self.step(id, tactic) {
                Ok(result) => obj! { "tactic": tactic, "ok": true, "result": result },
                Err(why) => obj! { "tactic": tactic, "ok": false, "error": obj! { "code": why.code, "message": why.message } },
            });
        }
        Ok(obj! { "parentStateId": id, "outcomes": Json::Arr(outcomes) })
    }

    /// Tries all steps of a proof at once. The answer tells where it stops.
    fn prove(&mut self, p: Params) -> Answer {
        let (name, goal) = self.proposition(&p)?;
        let mark = self.e.mark();
        let mut state = self.e.start(EMPTY, goal, &name);
        let mut failed = None;
        for (i, tactic) in p.texts("tactics").into_iter().enumerate() {
            match self.e.run_script(state.clone(), tactic) {
                Ok(next) => state = next,
                Err(d) => {
                    failed = Some((obj! { "verified": false, "failedAtStep": i, "failedTactic": tactic }, d.problem.message));
                    break;
                }
            }
        }
        if failed.is_none()
            && let Some(proof) = self.e.proof(&state)
        {
            let declared = self.declare(&name, goal, proof, mark, "proof")?;
            return Ok(merged(obj! { "verified": true, "propertyName": name }, proved(&self.e, declared, proof)));
        }
        let (out, why) = failed.unwrap_or_else(|| {
            (obj! { "verified": false }, format!("Proof incomplete: {} remaining goal(s)", state.open.len()))
        });
        let (goals, tries) = (open_goals(&mut self.e, &state), suggestions(&mut self.e, &state));
        self.e.undo(mark);
        Ok(out.with("error", why).with("remainingGoals", goals).with("suggestions", tries))
    }

    fn trace(&self, p: Params) -> Answer {
        let id = p.state().unwrap_or(-1);
        let leaf = self.node(id)?;
        let (mut steps, mut at, mut first) = (vec![], Some(leaf), leaf);
        while let Some(node) = at {
            steps.extend(node.tactic.as_deref());
            first = node;
            at = node.parent.map(|p| &self.nodes[p - 1]);
        }
        steps.reverse();
        let lines: String = steps.iter().map(|s| format!("  {s}\n")).collect();
        Ok(obj! {
            "stateId": id,
            "propertyName": &leaf.name,
            "isSolved": leaf.state.is_solved(),
            "steps": steps.iter().copied().collect::<Json>(),
            "script": format!("by {{\n{lines}}}"),
            "moves": moves_json(&self.e, &first.state, &leaf.state),
        })
    }

    fn verify(&mut self, p: Params) -> Answer {
        let id = p.state().unwrap_or(-1);
        let node = self.node(id)?;
        let (before, goal) = (node.state.clone(), node.goal);
        if before.is_solved() {
            return Ok(obj! { "stateId": id, "isSolved": true });
        }
        let lemmas = p.texts("using");
        let tactic = if lemmas.is_empty() { "auto_verify".into() } else { format!("auto_verify({})", lemmas.join(", ")) };
        let state = self.e.run_script(before, &tactic).map_err(|d| {
            let d = Diagnostic::of(&self.e, &d);
            Refusal { message: d.human(None), code: d.code, ai: None }
        })?;
        let Some(proof) = self.e.proof(&state) else {
            let new = self.after(id, tactic, state.clone());
            return Ok(obj! { "stateId": new, "isSolved": false, "openGoals": open_goals(&mut self.e, &state) });
        };
        self.e.check(EMPTY, proof, goal)?;
        let mut axioms = vec![];
        self.e.constants(proof, |n| {
            axioms.extend(self.e.k.env.axioms(n));
            if self.e.is_axiom(n) {
                axioms.push(n);
            }
        });
        let axioms = shown(&self.e, axioms);
        let new = self.after(id, tactic.clone(), state);
        Ok(obj! { "stateId": new, "isSolved": true, "tactic": tactic, "axiomsUsed": axioms })
    }

    // ---- Questions ----

    fn rules(&mut self, p: Params) -> Json {
        let limit = p.count("limit", 15);
        let found = if let Some(id) = p.state() {
            let known = self.e.env.order.len();
            let goal = self.node(id).ok().and_then(|n| n.state.open.first().copied());
            goal.map_or(vec![], |g| self.e.fitting(g.ctx, g.target, known, limit))
        } else {
            let query = p.text_or("query", "").to_lowercase();
            let e = &self.e;
            let own = e.env.order.iter().filter(|n| !e.env.copies.has(**n));
            let typed = own.filter_map(|n| Some((e.text(*n).to_owned(), e.show(e.def(*n)?.ty, EMPTY))));
            typed.filter(|(n, ty)| n.to_lowercase().contains(&query) || ty.to_lowercase().contains(&query)).take(limit).collect()
        };
        obj! { "matches": found.into_iter().map(|(name, ty)| obj! { "name": name, "type": ty }).collect::<Json>() }
    }

    fn falsify(&mut self, p: Params) -> Answer {
        let (ctx, target) = if let Some(id) = p.state() {
            match self.node(id)?.state.open.first() {
                None => return Ok(obj! { "refuted": false, "isSolved": true }),
                Some(g) => (g.ctx, g.target),
            }
        } else {
            match p.text("statement").filter(|s| !s.is_empty()) {
                None => return refuse("RPC003", "falsify requires either 'stateId' or 'statement'"),
                Some(text) => (EMPTY, self.e.proposition(text)?),
            }
        };
        let example = self.e.refuted(ctx, target)?;
        Ok(obj! { "refuted": example.is_some(), "counterexample": example.map(|e| e.json()) })
    }

    fn specs(&mut self, p: Params) -> Answer {
        let limit = p.count("limit", 8);
        let found = if let Some(id) = p.state() {
            let goal = self.node(id)?.state.open.first().copied();
            goal.map_or(vec![], |g| specs::for_goal(&mut self.e, g.ctx, g.target, limit))
        } else {
            specs::search(&self.e, p.text_or("query", ""), limit)
        };
        Ok(obj! { "specs": found.iter().map(specs::Spec::json).collect::<Json>() })
    }

    // ---- Machines ----

    fn model(&mut self, p: Params) -> Result<Json, String> {
        let machine = p.name("machine")?;
        let (mode, name) = (p.name("mode")?.unwrap_or("safety"), p.name("predicate")?);
        let e = &mut self.e;
        let mode = match (mode, name) {
            ("safety", None) => model::Mode::Safety,
            ("reach", Some(p)) => model::Mode::Reach(predicate(e, p)),
            ("always", Some(p)) => model::Mode::Always(predicate(e, p)),
            ("safety", _) => return Err("Safety mode checks the machine invariant".into()),
            ("reach" | "always", _) => return Err(format!("{mode} requires a predicate name")),
            _ => return Err("Expected model check mode safety, reach, or always".into()),
        };
        let limit = |key: &str, default: usize, least: i32| match p.0.get(key) {
            None => Ok(default),
            Some(n) => match whole(n).filter(|n| *n >= least) {
                Some(n) => Ok(n as usize),
                None => Err(format!("'{key}' expects an integer of at least {least}")),
            },
        };
        let limits =
            model::Limits { depth: limit("maxDepth", 5, 0)?, states: limit("maxStates", 200, 1)?, tuples: limit("maxArgumentTuples", 8, 1)? };
        let machine = machine_name(e, machine);
        Ok(e.check_machine(machine, mode, limits)?.json())
    }

    fn graph(&mut self, p: Params) -> Result<Json, String> {
        let text = |key: &str| match p.0.get(key) {
            None => Ok(None),
            Some(Json::Str(s)) if !s.is_empty() => Ok(Some(&**s)),
            _ => Err(format!("Expected a nonempty string for {key}.")),
        };
        let (machine, mode, name) = (text("machine")?, text("mode")?, text("predicate")?);
        let e = &mut self.e;
        let mode = match (mode.unwrap_or("safety"), name) {
            ("safety", None) => graph::Mode::Safety,
            ("always", Some(p)) => graph::Mode::Always(predicate(e, p)),
            ("reach", Some(p)) => graph::Mode::Reach(predicate(e, p)),
            ("step", Some(p)) => graph::Mode::Step(predicate(e, p)),
            _ => return Err("Use safety without a predicate, or always/reach/step with a predicate name.".into()),
        };
        let exhaustive = match p.0.get("exhaustive") {
            None => false,
            Some(Json::Bool(true)) if p.0.get("maxDepth").is_some() => return Err("Choose either maxDepth or exhaustive.".into()),
            Some(Json::Bool(b)) => *b,
            _ => return Err("Expected a boolean for exhaustive.".into()),
        };
        let limit = |key: &str, default: i32| match p.0.get(key) {
            None => Ok(default),
            Some(n) => whole(n).ok_or_else(|| format!("Expected an integer for {key}.")),
        };
        let (depth, states) = (limit("maxDepth", 5)?, limit("maxStates", 200)?);
        if depth < 0 || states < 1 {
            return Err("Expected depth >= 0 and maxStates > 0.".into());
        }
        let machine = machine_name(e, machine);
        Ok(e.check_graph(machine, mode, (!exhaustive).then_some(depth as usize), states as usize)?.json())
    }

    fn replay(&mut self, p: Params) -> Result<Json, String> {
        let machine = p.name("machine")?;
        let steps = model::Step::read_trace(p.0.get("steps").ok_or("Missing 'steps' parameter")?)?;
        let machine = machine_name(&mut self.e, machine);
        Ok(self.e.replay_steps(machine, &steps)?.json())
    }
}

/// An integer without a fraction.
fn whole(j: &Json) -> Option<i32> {
    j.int().filter(|n| *j == Json::Num((*n).into()))
}

/// A type with its constructors.
fn type_json(e: &mut Elab, n: Name) -> Json {
    let ty = e.readable_type(n, None);
    let ctors: Vec<Name> = e.inductive(n).map_or(vec![], |d| d.ctors.iter().map(|c| c.name).collect());
    let one = |c| {
        let ty = e.readable_type(n, Some(c));
        obj! { "name": e.text(c), "type": e.show(ty, EMPTY) }
    };
    let ctors: Json = ctors.into_iter().map(one).collect();
    obj! { "name": e.text(n), "sort": sort_of(e, ty), "type": e.show(ty, EMPTY), "constructors": ctors }
}

/// The sort at the end of the type of a type.
pub fn sort_of(e: &Elab, mut ty: Term) -> String {
    while let tautic_elab::terms::View::Pi(_, result) = e.view(ty) {
        ty = result;
    }
    e.show(ty, EMPTY)
}

pub fn run(paths: &[PathBuf]) {
    let mut session = Session::new(paths);
    let mut out = std::io::stdout();
    for line in std::io::stdin().lock().split(b'\n').map_while(Result::ok) {
        let line = String::from_utf8_lossy(&line);
        if line.trim().is_empty() {
            continue;
        }
        let answer = match Json::parse(line.trim()) {
            Err(why) => obj! { "ok": false, "error": obj! { "code": "JSON001", "message": why } },
            Ok(request) => session.answer(&request),
        };
        if writeln!(out, "{}", answer.compact().replace(OWN, "")).and_then(|()| out.flush()).is_err() {
            return;
        }
    }
}
