//! Tactics that may help with a goal, for people and tools.

use crate::env::Res;
use crate::json::Json;
use crate::terms::View;
use crate::{Ctx, Elab, Name, Span, Term, obj, sym};
use tautic_syntax::names::{is_private, readable};
use tautic_syntax::tree::Tactic;

#[derive(Clone, PartialEq, Debug)]
pub struct Suggestion {
    pub tactic: String,
    /// In percent.
    pub confidence: u32,
    pub reason: String,
}

impl Suggestion {
    pub fn json(&self) -> Json {
        obj! { "tactic": &self.tactic, "confidence": self.confidence as f64 / 100.0, "rationale": &self.reason }
    }
}

const NOWHERE: Span = Span { start: 0, end: 0 };

/// Tactics that close a goal at once or not at all.
const CLOSERS: [(Tactic, &str, u32, &str); 5] = [
    (Tactic::Trivial, "trivial", 99, "Closes the goal immediately via refl, True, assumption, or contradiction"),
    (Tactic::Omega { written: false }, "omega", 97, "Closes linear BigUInt arithmetic / inequality goal automatically (0 axioms)"),
    (Tactic::CongruenceClosure, "cc", 96, "Closes equality / contradiction goal via congruence closure (0 axioms)"),
    (Tactic::Tauto, "tauto", 95, "Closes intuitionistic propositional tautology automatically (0 axioms)"),
    (Tactic::Decide, "decide", 94, "Closes the goal via computational reflection"),
];

impl Elab {
    /// Whether `f` works. What it changes is taken back, and a limit counts as failure.
    fn works<T>(&mut self, f: impl FnOnce(&mut Elab) -> Res<T>) -> bool {
        let mark = self.mark();
        let trace = self.trace.take();
        let works = matches!(self.tried(f), Ok(Some(_)));
        self.trace = trace;
        self.undo(mark);
        works
    }

    /// Tactics for a goal, the best first. `known` declarations came before it, and only these can help. `searched` says that
    /// `verify` has failed on the goal, so nothing closes it at once.
    pub fn suggest(&mut self, ctx: Ctx, target: Term, known: usize, searched: bool) -> Vec<Suggestion> {
        let mut found: Vec<Suggestion> = vec![];
        let mut add = |tactic: &str, confidence, reason: &str| {
            if !found.iter().any(|s| s.tactic == tactic) {
                found.push(Suggestion { tactic: tactic.into(), confidence, reason: reason.into() });
            }
        };
        let state = self.start(ctx, target, "");
        let mut closes = |e: &mut Elab, tactic| !searched && e.works(|e| e.step(state.clone(), state.open[0], tactic, NOWHERE));
        for (tactic, name, confidence, reason) in CLOSERS {
            if closes(self, tactic) {
                add(name, confidence, reason);
            }
        }
        let normal = self.normalize(ctx, target).unwrap_or(target);
        if let View::Pi(..) = self.view(normal) {
            let name = match self.text(self.binder(normal)) {
                "_" | "" => "h",
                name => name,
            };
            add(&format!("intro({name})"), 92, "Introduce universally quantified variable or implication hypothesis");
        }
        match self.head_ind(normal) {
            Some(sym::EQ) => {
                if closes(self, Tactic::Arith) {
                    add("arith", 96, "Closes BigUInt algebraic equality automatically via semiring normalization");
                }
                add("simp", 85, "Normalize and rewrite using @simp rules");
                add("simp(*)", 83, "Normalize and rewrite using local equality hypotheses and @simp rules");
                if self.works(|e| e.congr(state.clone(), NOWHERE)) {
                    add("congr", 82, "Reduce equality of applications to equality of arguments");
                }
                add("symmetry", 45, "Swap left-hand and right-hand sides of equality");
            }
            Some(sym::AND | sym::IFF) => add("split", 90, "Split conjunction into two subgoals"),
            Some(sym::OR) => {
                add("left", 65, "Prove the left branch of disjunction");
                add("right", 65, "Prove the right branch of disjunction");
            }
            _ => (),
        }
        for i in 0..self.depth(ctx) {
            let ty = self.type_of_var(ctx, i).unwrap();
            let ty = self.normalize(ctx, ty).unwrap_or(ty);
            let name = self.text(self.contexts.get(ctx, i).unwrap().name);
            match self.head_ind(ty) {
                Some(sym::EQ) => add(&format!("rewrite({name})"), 80, &format!("Rewrite goal using equality hypothesis '{name}'")),
                Some(sym::BIG_UINT | sym::LIST) => {
                    add(&format!("induction({name})"), 78, &format!("Perform structural induction on '{name}'"));
                }
                Some(sym::BOOL | sym::AND | sym::OR | sym::FALSE) => {
                    add(&format!("cases({name})"), 84, &format!("Case split on hypothesis '{name}'"));
                }
                _ => (),
            }
        }
        for (name, ty) in self.fitting(ctx, target, known, 5) {
            add(&format!("apply({name})"), 75, &format!("Matches goal with spec: {name} : {ty}"));
        }
        if !searched {
            add("auto", 60, "Run bounded automated proof search");
        }
        found.sort_by_key(|s| std::cmp::Reverse(s.confidence));
        found
    }

    /// Declarations with their types whose result fits the goal, the latest first, so those of the file itself come before
    /// the library.
    pub fn fitting(&mut self, ctx: Ctx, target: Term, known: usize, limit: usize) -> Vec<(String, String)> {
        let state = self.start(ctx, target, "");
        let normal = self.normalize(ctx, target).unwrap_or(target);
        let mut found = vec![];
        let all: Vec<Name> = self.env.order[..known.min(self.env.order.len())].to_vec();
        for name in all.into_iter().rev() {
            if found.len() == limit {
                break;
            }
            let Some(ty) = self.def(name).map(|d| d.ty) else { continue };
            if is_private(self.text(name)) || self.env.copies.has(name) || !self.might_prove(self.telescope(ty).1, normal) {
                continue;
            }
            let term = self.constant(name);
            let applies = self.works(|e| {
                let s = &mut e.store();
                e.apply(state.clone(), s, term, ty, NOWHERE)
            });
            if applies {
                found.push((readable(self.text(name)).into_owned(), self.show(ty, crate::context::EMPTY)));
            }
        }
        found
    }

    /// A quick look at the types alone. A statement about any proposition, as in `absurd`, says nothing about this one.
    fn might_prove(&self, result: Term, target: Term) -> bool {
        let (head, args) = self.split(result);
        let (other, of) = self.split(target);
        match (self.view(head), self.view(other)) {
            (View::Var(_) | View::Sort(_), _) => false,
            (View::Ind(sym::EQ), View::Ind(sym::EQ)) if args.len() == 3 && of.len() == 3 => {
                let [a, b] = [args[0], of[0]].map(|t| self.view(self.split(t).0));
                let fixed = |v: &View| matches!(v, View::Ind(_) | View::IntType | View::StrType);
                !(fixed(&a) && fixed(&b)) || matches!((a, b), (View::Ind(a), View::Ind(b)) if a == b)
                    || matches!((a, b), (View::IntType, View::IntType) | (View::StrType, View::StrType))
            }
            (View::Ind(a), View::Ind(b)) => a == b,
            _ => true,
        }
    }
}
