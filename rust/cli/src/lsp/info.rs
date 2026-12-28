//! The goals of a proof at a position, its steps as a tree, and notes behind each step. All text is made on demand.

use super::places::{overlaps, position};
use crate::diagnostic::Diagnostic;
use crate::explain::{Words, proof};
use std::collections::HashMap;
use tautic_elab::context::Ctx;
use tautic_elab::goals::{Goal, State};
use tautic_elab::json::Json;
use tautic_elab::suggest::Suggestion;
use tautic_elab::terms::View as Shape;
use tautic_elab::trace::{Block, Snapshot, Step, Trace};
use tautic_elab::{Elab, Name, Term, obj, sym};
use tautic_syntax::Span;
use tautic_syntax::names::readable;
use tautic_syntax::source::Source;

/// An error with its place in the document, if it has one there.
#[derive(Clone)]
pub struct Problem {
    pub diagnostic: Diagnostic,
    pub span: Option<Span>,
}

impl Problem {
    fn text(&self) -> String {
        let d = &self.diagnostic;
        format!("{}  {}{}", d.code, d.message, d.hint.as_ref().map_or(String::new(), |h| format!("\n{h}")))
    }
}

/// A hole with the proof in front of it.
struct Hole {
    at: Span,
    before: Snapshot,
    provisional: bool,
    /// Whether it stands for a term and not for a tactic.
    term: bool,
}

pub struct Info {
    trace: Trace,
    /// The blocks, the smallest first.
    order: Vec<usize>,
    holes: Vec<Hole>,
    error: Option<Problem>,
    suggestions: HashMap<Name, Vec<Suggestion>>,
    trees: HashMap<usize, Vec<Node>>,
}

/// The number of a block and of a step in it.
type StepId = (usize, usize);

/// What the editor shows at a position.
struct View {
    state: Snapshot,
    provisional: bool,
    phase: &'static str,
    step: Option<StepId>,
    problem: Option<String>,
}

/// A goal in the tree of a proof.
pub struct Node {
    goal: Goal,
    pub parent: Option<usize>,
    introduced: Vec<String>,
    pub applied: Option<StepId>,
}

/// Replacements for a hole, the best first.
pub struct Fill {
    pub at: Span,
    pub texts: Vec<String>,
}

fn contains(s: Span, at: u32) -> bool {
    s.start <= at && at < s.end
}

pub fn fence(text: &str) -> String {
    format!("```tautic\n{}\n```", text.replace("```", "`` `"))
}

fn units(text: &str) -> usize {
    text.encode_utf16().count()
}

fn shown(e: &Elab, t: Term, ctx: Ctx) -> String {
    readable(&e.show(t, ctx)).into_owned()
}

/// The variables of a context with their types, the outermost first.
fn hypotheses(e: &Elab, ctx: Ctx) -> Vec<(String, String)> {
    let mut found = vec![];
    let mut at = ctx;
    while let Some((entry, outer)) = e.contexts.last(at) {
        found.push((e.text(entry.name).to_owned(), shown(e, entry.ty, outer)));
        at = outer;
    }
    found.reverse();
    found
}

pub fn goal_json(e: &mut Elab, g: &Goal) -> Json {
    let normal = e.normalize(g.ctx, g.target).unwrap_or(g.target);
    let internal = |n: &str| n.starts_with("_ih_") || n.starts_with("_ind_");
    let known = hypotheses(e, g.ctx).into_iter().filter(|h| !internal(&h.0));
    obj! {
        "goalId": e.goals.number(g.hole),
        "label": e.text(e.goals.label(g.hole)),
        "goalShape": e.goal_shape(normal),
        "hypotheses": known.map(|(name, ty)| obj! { "name": name, "type": ty }).collect::<Json>(),
        "target": shown(e, g.target, g.ctx),
        "normalizedTarget": shown(e, normal, g.ctx),
    }
}

/// The moves of a proof from one state to a later one.
pub fn moves_json(e: &Elab, before: &State, after: &State) -> Json {
    let one = |(goal, term)| {
        let opened: Json = e.holes_in(term).into_iter().map(|h| e.goals.number(h)).collect();
        obj! { "goal": e.goals.number(goal), "term": e.show(term, e.goals.ctx(goal)), "opened": opened }
    };
    after.moves_since(before).into_iter().map(one).collect()
}

impl Info {
    /// For a document that was checked, or whose check has stopped with `error`.
    pub fn new(e: &mut Elab, trace: Trace, checked: bool, error: Option<Problem>) -> Info {
        let mut order: Vec<usize> = (0..trace.blocks.len()).collect();
        order.sort_by_key(|b| trace.blocks[*b].at.end - trace.blocks[*b].at.start);
        let mut holes: Vec<Hole> = vec![];
        let hole = |at, before: &Snapshot, term| Hole { at, before: before.clone(), provisional: false, term };
        for (h, before) in &trace.holes {
            holes.push(hole(h.at.span, before, true));
        }
        for s in order.iter().flat_map(|b| &trace.blocks[*b].steps) {
            if s.after.as_ref().is_ok_and(|a| a.last_hole == Some(s.at)) && !holes.iter().any(|h| h.at == s.at) {
                holes.push(hole(s.at, &s.before, false));
            }
        }
        if checked {
            for h in e.env.holes.clone() {
                if h.at.file == e.file && !holes.iter().any(|k| k.at == h.at.span) {
                    let label = format!("?{}", h.name.map_or("_", |n| e.text(n)));
                    let state = e.start(h.ctx, h.ty, &label);
                    let before = Snapshot { state, holes: 0, last_hole: None, known: h.known };
                    holes.push(Hole { at: h.at.span, before, provisional: true, term: false });
                }
            }
        }
        Info { trace, order, holes, error, suggestions: HashMap::new(), trees: HashMap::new() }
    }

    pub fn step(&self, id: StepId) -> &Step {
        &self.trace.blocks[id.0].steps[id.1]
    }

    /// Whether a proof in the block `b` rests on a hole or `sorry`.
    fn is_provisional(&self, e: &Elab, b: usize, s: &Snapshot) -> bool {
        let mut found = false;
        for (_, term) in s.state.moves_since(&self.trace.blocks[b].start.state) {
            e.constants(term, |n| found |= n == sym::SORRY || n == sym::SORRY_PROP);
        }
        found
    }

    fn view(&self, e: &Elab, at: u32) -> Option<View> {
        if let Some(h) = self.holes.iter().find(|h| contains(h.at, at)) {
            return Some(View { state: h.before.clone(), provisional: h.provisional, phase: "Hole", step: None, problem: None });
        }
        let b = *self.order.iter().find(|b| contains(self.trace.blocks[**b].at, at))?;
        let block = &self.trace.blocks[b];
        let current = block.steps.iter().position(|s| contains(s.at, at));
        let previous = block.steps.iter().rposition(|s| s.at.end <= at);
        let near = current.or(previous).map(|i| &block.steps[i]);
        let failed = near.and_then(|s| s.after.as_ref().err());
        let state = match (current, near) {
            (_, None) => &block.start,
            (Some(_), Some(s)) => &s.before,
            (None, Some(s)) => s.after.as_ref().unwrap_or(&s.before),
        };
        let here = |p: &&Problem| p.span.is_some_and(|s| s == block.at || contains(s, at));
        let problem = match failed {
            Some(d) => Some(Problem { diagnostic: Diagnostic::of(e, d), span: None }.text()),
            None => self.error.as_ref().filter(here).map(Problem::text),
        };
        let phase = match (failed, current, previous) {
            (Some(_), ..) => "Failed tactic",
            (_, Some(_), _) => "Before tactic",
            (_, _, Some(_)) => "After tactic",
            _ => "Initial goal",
        };
        let problem = problem.map(|p| readable(&p).into_owned());
        let provisional = self.is_provisional(e, b, state);
        Some(View { state: state.clone(), provisional, phase, step: current.map(|i| (b, i)), problem })
    }

    fn suggestions(&mut self, e: &mut Elab, state: &Snapshot) -> &[Suggestion] {
        let Some(g) = state.state.open.first() else { return &[] };
        self.suggestions.entry(g.hole).or_insert_with(|| {
            let mut all = e.suggest(g.ctx, g.target, state.known, false);
            all.truncate(5);
            all
        })
    }

    pub fn suggestions_at(&mut self, e: &mut Elab, at: u32) -> Vec<String> {
        let Some(view) = self.view(e, at) else { return vec![] };
        self.suggestions(e, &view.state).iter().map(|s| s.tactic.clone()).collect()
    }

    // The proof as a tree of goals. It is made from what the steps left behind, and not from how the source is indented.

    fn tree(&mut self, e: &Elab, root: usize) -> &[Node] {
        let trace = &self.trace;
        self.trees.entry(root).or_insert_with(|| {
            let mut nodes = vec![];
            grow(e, trace, root, None, &mut nodes);
            nodes
        })
    }

    fn root_at(&self, at: u32) -> Option<usize> {
        self.root(|b| contains(b.at, at))
    }

    fn root(&self, wanted: impl Fn(&Block) -> bool) -> Option<usize> {
        let mut all = self.order.iter().rev().copied();
        all.find(|b| self.trace.blocks[*b].parent.is_none() && wanted(&self.trace.blocks[*b]))
    }

    /// The course of the proof inside of a declaration, as a list.
    pub fn outline(&mut self, e: &Elab, within: Span, words: &Words) -> Option<String> {
        let root = self.root(|b| within.start <= b.at.start && b.at.end <= within.end && !b.steps.is_empty())?;
        self.tree(e, root);
        let nodes = &self.trees[&root];
        let mut lines = vec![];
        if !nodes.is_empty() {
            self.tell(nodes, 0, 0, "", words, &mut lines);
        }
        (!lines.is_empty()).then(|| lines.join("\n"))
    }

    /// The lines for a goal. `prefix` tells which case it is.
    fn tell(&self, nodes: &[Node], at: usize, depth: usize, prefix: &str, words: &Words, lines: &mut Vec<String>) {
        let children: Vec<usize> = (0..nodes.len()).filter(|i| nodes[*i].parent == Some(at)).collect();
        let tactic = nodes[at].applied.map(|id| self.step(id).tactic);
        let said = tactic.map_or(Some(proof::open(words)), |t| proof::step(words, t));
        let mut line = |text: &str| {
            let parts: Vec<&str> = [prefix, text].into_iter().filter(|s| !s.is_empty()).collect();
            lines.push(format!("{}- {}", "  ".repeat(depth), parts.join(": ")));
        };
        match (said, &children[..]) {
            (None, [only]) => self.tell(nodes, *only, depth, prefix, words, lines),
            (None, []) => line(&proof::computed(words)),
            (Some(text), [only]) => {
                line(&text);
                self.tell(nodes, *only, depth, "", words, lines);
            }
            (said, many) => {
                let has_head = said.is_some() || !prefix.is_empty();
                if has_head {
                    line(said.as_deref().unwrap_or(""));
                }
                for (i, child) in many.iter().enumerate() {
                    self.tell(nodes, *child, depth + has_head as usize, &proof::branch(words, tactic, i), words, lines);
                }
            }
        }
    }

    fn node_json(&self, e: &Elab, n: &Node, source: &Source) -> Json {
        let step = n.applied.map(|id| self.step(id));
        let status = match step.map(|s| (s, &s.after)) {
            None => "open",
            Some((_, Err(_))) => "failed",
            Some((s, Ok(after))) => {
                let b = n.applied.unwrap().0;
                let new = || self.is_provisional(e, b, after) && !self.is_provisional(e, b, &s.before);
                if matches!(&*s.rule, "?" | "sorry") || after.holes > s.before.holes || new() { "provisional" } else { "applied" }
            }
        };
        let rule = step.map_or("", |s| &s.rule);
        let symbol = match rule {
            "split" if is_and(e, n.goal.target) => "∧I",
            "left" => "∨I₁",
            "right" => "∨I₂",
            "exists" => "∃I",
            "exfalso" => "⊥E",
            "refl" => "=I",
            _ if rule.starts_with("intro ") && rule != "intro " => match e.view(n.goal.target) {
                Shape::Pi(_, body) if e.mentions_var(body, 0) => "∀I",
                Shape::Pi(..) => "→I",
                _ => "",
            },
            _ => "",
        };
        let span = step.map(|s| crate::diagnostic::At::of(source, s.at).json());
        obj! {
            "parent": n.parent.map_or(-1, |p| p as i64),
            "label": e.text(e.goals.label(n.goal.hole)),
            "symbol": symbol,
            "introduced": n.introduced.iter().collect::<Json>(),
            "target": shown(e, n.goal.target, n.goal.ctx),
            "rule": rule,
            "status": status,
            "span": span,
        }
    }

    // What the server answers with.

    pub fn at(&mut self, e: &mut Elab, source: &Source, at: u32) -> Option<Json> {
        let Some(view) = self.view(e, at) else {
            let p = self.error.as_ref()?;
            return Some(obj! { "phase": "Diagnostic", "diagnostic": p.text() });
        };
        let suggestions: Json = self.suggestions(e, &view.state).iter().map(Suggestion::json).collect();
        let (mut nodes, mut selected) = (vec![], -1);
        if let Some(root) = self.root_at(at) {
            self.tree(e, root);
            let tree = &self.trees[&root];
            nodes = tree.iter().map(|n| self.node_json(e, n, source)).collect();
            let chosen = |n: &Node| n.applied.is_some_and(|id| contains(self.step(id).at, at) && view.step.is_none_or(|v| v == id));
            selected = tree.iter().rposition(chosen).map_or(-1, |i| i as i64);
        }
        let after = view.step.map(|id| self.step(id)).and_then(|s| Some((s, s.after.as_ref().ok()?)));
        let moves = after.map_or(Json::Arr(vec![]), |(s, after)| moves_json(e, &s.before.state, &after.state));
        Some(obj! {
            "derivation": Json::Arr(nodes),
            "selected": selected,
            "phase": view.phase,
            "provisional": view.provisional,
            "goals": view.state.state.open.iter().map(|g| goal_json(e, g)).collect::<Json>(),
            "remaining": after.map(|(_, a)| a.state.open.len()),
            "moves": moves,
            "suggestions": suggestions,
            "diagnostic": view.problem,
        })
    }

    /// The goals and hints as Markdown.
    pub fn hover(&mut self, e: &mut Elab, at: u32) -> Option<String> {
        let view = self.view(e, at)?;
        let open = &view.state.state.open;
        let status = if open.is_empty() { "No goals".into() } else { format!("{} open", open.len()) };
        let after = view.step.and_then(|id| self.step(id).after.as_ref().ok());
        let after = after.map_or(String::new(), |s| format!(" → {} remaining", s.state.open.len()));
        let provisional = if view.provisional { " · provisional (hole or sorry)" } else { "" };
        let mut out = format!("**Tautic InfoView** · {} · {status}{after}{provisional}", view.phase);
        for g in open {
            out += &format!("\n\n{}", fence(e.show_goal(*g).unwrap_or_default().trim()));
        }
        if let Some(p) = &view.problem {
            out += &format!("\n\n{}", fence(p));
        }
        let suggestions = self.suggestions(e, &view.state);
        if !suggestions.is_empty() {
            let lines: Vec<String> = suggestions.iter().map(|s| format!("- `{}` — {}", s.tactic, s.reason)).collect();
            out += &format!("\n\n**Suggested tactics**\n\n{}", lines.join("\n"));
        }
        Some(out + &self.inference(e, view.step, at))
    }

    /// A step as a rule of inference, with what is left to prove above the bar.
    fn inference(&mut self, e: &Elab, step: Option<StepId>, at: u32) -> String {
        let (Some(step), Some(root)) = (step, self.root_at(at)) else { return String::new() };
        let nodes = self.tree(e, root);
        let Some(i) = nodes.iter().position(|n| n.applied == Some(step)) else { return String::new() };
        let formula = |n: &Node| shown(e, n.goal.target, n.goal.ctx);
        let premises: Vec<String> = nodes.iter().filter(|n| n.parent == Some(i)).map(formula).collect();
        let (premises, conclusion) = (premises.join("    "), formula(&nodes[i]));
        let bar = "─".repeat(units(&premises).max(units(&conclusion)).clamp(5, 70));
        format!("\n\n{}", fence(&format!("{premises}\n{bar}  {}\n{conclusion}", self.step(step).rule)))
    }

    /// What could replace the holes that the range touches.
    pub fn fills(&mut self, e: &mut Elab, source: &Source, range: Option<&Json>) -> Vec<Fill> {
        let touched = |s: Span| overlaps(range, source.place(s.start), source.place(s.end));
        let mut selected: Vec<(Span, bool)> = self.holes.iter().filter(|h| touched(h.at)).map(|h| (h.at, h.term)).collect();
        selected.sort_by_key(|h| h.0.start);
        let steps = |at| self.trace.blocks.iter().flat_map(|b| &b.steps).any(|s| s.at == at);
        let selected: Vec<(Span, bool)> = selected.into_iter().map(|(at, term)| (at, !term && steps(at))).collect();
        let mut all = vec![];
        for (at, tactic) in selected {
            let texts = self.suggestions_at(e, at.start).into_iter();
            all.push(Fill { at, texts: texts.map(|t| if tactic { t } else { format!("by {{ {t} }}") }).collect() });
        }
        all
    }

    /// The error that the old word `module` gives, for its fix.
    pub fn old_module(&self, source: &Source, range: Option<&Json>) -> Option<Span> {
        let p = self.error.as_ref().filter(|p| p.diagnostic.code == "P090")?;
        p.span.filter(|s| overlaps(range, source.place(s.start), source.place(s.end)))
    }

    /// Behind each step what is left to prove.
    pub fn hints(&self, e: &Elab, source: &Source, range: Option<&Json>) -> Vec<Json> {
        let mut items: Vec<(Span, String, &Snapshot)> = vec![];
        for (b, s) in self.order.iter().flat_map(|b| self.trace.blocks[*b].steps.iter().map(move |s| (*b, s))) {
            if self.holes.iter().any(|h| h.at == s.at) {
                continue;
            }
            let state = s.after.as_ref().unwrap_or(&s.before);
            let label = match state.state.open.len() {
                _ if s.after.is_err() => "failed".into(),
                0 if self.is_provisional(e, b, state) => "provisional".into(),
                0 => "no goals".into(),
                n => format!("{n} open"),
            };
            items.push((s.at, label, state));
        }
        items.extend(self.holes.iter().map(|h| (h.at, "hole".into(), &h.before)));
        items.retain(|(at, ..)| {
            let end = source.place(at.end);
            overlaps(range, end, end)
        });
        items.sort_by_key(|i| i.0.end);
        items.dedup_by_key(|i| i.0.end);
        let one = |(at, label, state): (Span, String, &Snapshot)| {
            let goal = state.state.open.first();
            let target = goal.map_or(String::new(), |g| format!(" ⊢ {}", shown(e, g.target, g.ctx)));
            let detail = goal.map_or(label.clone(), |g| {
                let mut lines: Vec<String> = hypotheses(e, g.ctx).into_iter().map(|(n, ty)| format!("{n} : {ty}")).collect();
                lines.push(target.trim().into());
                fence(&lines.join("\n"))
            });
            let short = if units(&target) > 64 { cut(&target, 61) + "…" } else { target };
            let (line, col) = source.place(at.end);
            obj! {
                "tooltip": obj! { "kind": "markdown", "value": detail },
                "position": position(line - 1, col - 1),
                "label": label + &short,
                "kind": 1,
                "paddingLeft": true,
            }
        };
        items.into_iter().map(one).collect()
    }
}

/// At most `limit` units of UTF-16.
fn cut(text: &str, limit: usize) -> String {
    let mut left = limit;
    let fits = |c: &char| {
        let n = c.len_utf16();
        let fits = n <= left;
        left = if fits { left - n } else { 0 };
        fits
    };
    text.chars().take_while(fits).collect()
}

fn grow(e: &Elab, trace: &Trace, block: usize, parent: Option<usize>, nodes: &mut Vec<Node>) {
    let mut open: HashMap<Name, usize> = HashMap::new();
    let add = |g: &Goal, parent: Option<usize>, nodes: &mut Vec<Node>, open: &mut HashMap<Name, usize>| {
        open.insert(g.hole, nodes.len());
        let old = parent.map_or(e.depth(g.ctx), |p: usize| e.depth(nodes[p].goal.ctx)) as usize;
        let new = hypotheses(e, g.ctx).into_iter().skip(old).filter(|h| !h.0.starts_with('_'));
        let introduced = new.map(|(name, ty)| format!("{name} : {ty}")).collect();
        nodes.push(Node { goal: *g, parent, introduced, applied: None });
    };
    let b = &trace.blocks[block];
    if let Some(g) = b.start.state.open.first() {
        add(g, parent, nodes, &mut open);
    }
    for (i, s) in b.steps.iter().enumerate() {
        let before = &s.before.state.open;
        let Some((goal, at)) = before.first().and_then(|g| Some((g, open.remove(&g.hole)?))) else { continue };
        nodes[at].applied = Some((block, i));
        for inner in &s.blocks {
            grow(e, trace, *inner, Some(at), nodes);
        }
        let Ok(after) = &s.after else { continue };
        let is_new = |g: &&Goal| !before[1..].iter().any(|o| o.hole == g.hole);
        let fresh: Vec<&Goal> = after.state.open.iter().filter(is_new).collect();
        if s.rule != "allGoals" {
            fresh.into_iter().for_each(|g| add(g, Some(at), nodes, &mut open));
            continue;
        }
        for (hole, left) in &s.left {
            let Some(other) = (if *hole == goal.hole { Some(at) } else { open.remove(hole) }) else { continue };
            nodes[other].applied = Some((block, i));
            for g in left.iter().filter_map(|h| fresh.iter().find(|g| g.hole == *h)) {
                add(g, Some(other), nodes, &mut open);
            }
        }
    }
}

/// A conjunction, also as the library function that `and` stands for.
fn is_and(e: &Elab, t: Term) -> bool {
    matches!(e.view(e.split(t).0), Shape::Ind(sym::AND) | Shape::Const(sym::AND_WORD))
}
