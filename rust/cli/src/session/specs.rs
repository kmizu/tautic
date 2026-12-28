//! Proved properties that may help with a goal or that fit some words, the best first.

use std::collections::HashSet;
use tautic_elab::context::{Ctx, EMPTY};
use tautic_elab::json::Json;
use tautic_elab::terms::View;
use tautic_elab::{Elab, Name, Term, obj};
use tautic_syntax::names::is_local;

pub struct Spec {
    name: String,
    signature: String,
    score: f64,
    is_equation: bool,
}

impl Spec {
    pub fn json(&self) -> Json {
        obj! {
            "name": &self.name,
            "signature": &self.signature,
            "score": (self.score * 100.0).round() / 100.0,
            "isEqRule": self.is_equation,
        }
    }
}

/// Names that say too little about a statement.
const COMMON: [&str; 11] = ["Eq", "Bool", "And", "Or", "Not", "Iff", "True", "False", "Unit", "Exists", "Subset"];

/// The functions and types in a term.
fn symbols(e: &Elab, t: Term) -> HashSet<Name> {
    let (mut found, mut seen, mut waiting) = (HashSet::new(), HashSet::new(), vec![t]);
    while let Some(t) = waiting.pop() {
        if !seen.insert(t) {
            continue;
        }
        if let Some(n) = e.function_name(t) {
            found.insert(n);
            continue;
        }
        match e.view(t) {
            View::Ind(n) | View::Ctor(n, _) => _ = found.insert(n),
            View::Match(m) => _ = found.insert(m.ind),
            _ => {}
        }
        waiting.extend(e.parts(t).into_iter().map(|p| p.0));
    }
    found.retain(|n| !COMMON.contains(&e.text(*n)));
    found
}

/// How many premises and variables a statement has, and what it says about them.
fn conclusion(e: &Elab, mut t: Term) -> (usize, Term) {
    let mut count = 0;
    while let View::Pi(_, result) = e.view(t) {
        count += 1;
        t = result;
    }
    (count, t)
}

fn is_equation(e: &Elab, t: Term) -> bool {
    let (head, args) = e.split(t);
    args.len() == 3 && matches!(e.view(head), View::Ind(n) if e.text(n) == "Eq")
}

/// The properties without axioms, with their statements.
fn properties(e: &Elab) -> Vec<(Name, Term)> {
    let own = e.env.order.iter().copied().filter(|n| !e.env.copies.has(*n) && !is_local(e.text(*n)));
    own.filter_map(|n| Some((n, e.def(n).filter(|d| d.property && e.k.env.axioms(n).is_empty())?.ty))).collect()
}

fn best(mut all: Vec<Spec>, limit: usize) -> Vec<Spec> {
    all.sort_by(|a, b| b.score.total_cmp(&a.score).then_with(|| a.name.cmp(&b.name)));
    all.truncate(limit);
    all
}

/// Those that speak about the same functions and types as a goal.
pub fn for_goal(e: &mut Elab, ctx: Ctx, target: Term, limit: usize) -> Vec<Spec> {
    let target = e.normalize(ctx, target).unwrap_or(target);
    let wanted = symbols(e, target);
    let mut found = vec![];
    for (n, ty) in properties(e) {
        let (count, body) = conclusion(e, ty);
        let own = symbols(e, body);
        let shared = own.intersection(&wanted).count() as f64;
        if shared == 0.0 {
            continue;
        }
        let is_equation = is_equation(e, body);
        let bonus = if is_equation { 0.25 } else { 0.0 } + if e.env.simp.contains(&n) { 0.15 } else { 0.0 };
        let fit = 0.55 * (shared / own.len() as f64) + 0.45 * (shared / wanted.len() as f64);
        let score = fit + bonus - (count as f64 * 0.03).min(0.25);
        if score > 0.2 {
            found.push(Spec { name: e.text(n).into(), signature: e.compact(ty, EMPTY, 160), score, is_equation });
        }
    }
    best(found, limit)
}

/// Those with these words in the name or the statement.
pub fn search(e: &Elab, query: &str, limit: usize) -> Vec<Spec> {
    let query = query.to_lowercase();
    let words = query.split(|c: char| c.is_whitespace() || ",._()[]".contains(c)).filter(|w| !w.is_empty());
    let words: HashSet<&str> = words.collect();
    let mut found = vec![];
    for (n, ty) in properties(e) {
        let signature = e.compact(ty, EMPTY, 180);
        let (name, text) = (e.text(n).to_lowercase(), signature.to_lowercase());
        let one = |w: &&str| {
            let named = if name == **w { 3.0 } else if name.contains(*w) { 1.5 } else { 0.0 };
            named + if text.contains(*w) { 0.8 } else { 0.0 }
        };
        let score = words.iter().map(one).sum();
        if score > 0.0 {
            let is_equation = is_equation(e, conclusion(e, ty).1);
            found.push(Spec { name: e.text(n).into(), signature, score, is_equation });
        }
    }
    best(found, limit)
}
