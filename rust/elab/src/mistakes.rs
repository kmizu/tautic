//! Mistakes that the properties of a file would let through.
//!
//! Each function is changed on purpose in small ways. A change that every property still accepts is a gap in what they
//! say. It only counts if the kernel accepts proofs of all properties for the changed function, and if an input shows that
//! the change matters.

use crate::context::EMPTY;
use crate::terms::View;
use crate::{Elab, Fast, Name, Span, Term, check::Log, sym};
use num_bigint::BigInt;
use tautic_syntax::tree::{Decl, DeclId, Def, Expr, ExprId, Op, Range, Spanned, Tactic, Tree};

/// How many inputs are tried first. Most changes fall there, and then no proof has to be tried.
const FEW: usize = 200;
const MANY: usize = 3000;

/// Variables with their values.
pub type Values = Vec<(String, String)>;

/// A changed function.
#[derive(Clone, Copy)]
pub struct Mistake {
    pub change: Change,
    body: ExprId,
}

#[derive(Clone, Copy)]
pub enum Change {
    Always(bool),
    Replaced { old: ExprId, new: ExprId },
}

/// A change that no property notices, with the two results for an input.
pub struct Gap {
    pub change: Change,
    pub example: Values,
    pub now: String,
    pub then: String,
}

/// What became of the changes to a function. Those that make no difference are left out.
pub struct Tried {
    pub function: Def,
    pub count: usize,
    /// Neither refuted nor proved.
    pub unknown: usize,
    pub gaps: Vec<Gap>,
}

/// The functions and properties of a file, also those in an `object`.
pub fn definitions(tree: &Tree, decls: Range<DeclId>) -> Vec<(DeclId, Def)> {
    let mut found = vec![];
    for &d in tree.get(decls) {
        match tree[d] {
            Decl::DefDecl { def } => found.push((d, def)),
            Decl::ModuleDecl { declarations, .. } => found.extend(definitions(tree, declarations)),
            _ => {}
        }
    }
    found
}

/// Everything that is run or defined, in order. Neither properties nor directives.
fn program(tree: &Tree, decls: Range<DeclId>) -> Vec<DeclId> {
    let mut found = vec![];
    for &d in tree.get(decls) {
        match tree[d] {
            Decl::DefDecl { def } if def.property => {}
            Decl::DirectiveDecl { .. } => {}
            Decl::ModuleDecl { declarations, .. } => found.extend(program(tree, declarations)),
            _ => found.push(d),
        }
    }
    found
}

/// Common slips in an expression, with the whole expression after each.
fn slips(tree: &mut Tree, e: ExprId) -> Vec<(Change, ExprId)> {
    let span = e.span(tree);
    let mut found = vec![];
    let mut here = |tree: &mut Tree, new: Expr| {
        let new = tree.expr(new, span);
        found.push((Change::Replaced { old: e, new }, new));
    };
    let inner: Vec<ExprId> = match tree[e] {
        Expr::BinaryOp { op, left, right } => {
            let with = |op| Expr::BinaryOp { op, left, right };
            match op {
                Op::Less => here(tree, with(Op::LessEq)),
                Op::LessEq => here(tree, with(Op::Less)),
                Op::More => here(tree, with(Op::MoreEq)),
                Op::MoreEq => here(tree, with(Op::More)),
                Op::Add => here(tree, with(Op::Sub)),
                Op::Sub => here(tree, with(Op::Add)),
                Op::AndAlso | Op::OrElse => {
                    found.extend([left, right].map(|part| (Change::Replaced { old: e, new: part }, part)));
                    let other = tree.expr(with(if op == Op::AndAlso { Op::OrElse } else { Op::AndAlso }), span);
                    found.push((Change::Replaced { old: e, new: other }, other));
                }
                _ => {}
            }
            vec![left, right]
        }
        Expr::If { condition, yes, no } => vec![condition, yes, no],
        Expr::Block { stmts, result } if stmts.is_empty() => vec![result],
        Expr::Match { cases, .. } => tree.get(cases).iter().map(|c| c.body).collect(),
        Expr::ZLit { value } => {
            let value = &tree.bigs[value.0 as usize] + BigInt::from(1);
            let value = tree.big(value);
            here(tree, Expr::ZLit { value });
            vec![]
        }
        Expr::LargeLit { value } => {
            let value = &tree.bigs[value.0 as usize] + BigInt::from(1);
            let value = tree.big(value);
            here(tree, Expr::LargeLit { value });
            vec![]
        }
        _ => vec![],
    };
    for (i, part) in inner.into_iter().enumerate() {
        for (change, new) in slips(tree, part) {
            let mut whole = tree[e];
            match &mut whole {
                Expr::BinaryOp { left, right, .. } => *[left, right][i] = new,
                Expr::If { condition, yes, no } => *[condition, yes, no][i] = new,
                Expr::Block { result, .. } => *result = new,
                Expr::Match { cases, .. } => {
                    let mut all = tree.get(*cases).to_vec();
                    all[i].body = new;
                    *cases = tree.list(&all);
                }
                _ => unreachable!("only these have parts"),
            }
            found.push((change, tree.expr(whole, span)));
        }
    }
    found
}

/// A function that is changed, with the changes that make a difference.
struct Case {
    at: DeclId,
    def: Def,
    /// The properties that mention it, also through other functions.
    related: Vec<Name>,
    mistakes: Vec<(Mistake, Values, String, String)>,
}

impl Elab {
    /// Values that meet every condition of a property. Empty if it has no variables, and none if no input was found.
    pub fn example_for(&mut self, property: Name) -> Option<Values> {
        let ty = self.def(property)?.ty;
        let (binders, _) = self.telescope(ty);
        if binders.is_empty() {
            return Some(vec![]);
        }
        // A counterexample to "the conditions never hold".
        let never = self.ind(sym::FALSE);
        let goal = self.pis(&binders, never);
        self.falsified(goal, MANY).map(|c| c.0)
    }

    /// The values that refute `goal`, with what it then says.
    fn falsified(&mut self, goal: Term, tests: usize) -> Option<(Values, String)> {
        let found = self.refuted_within(EMPTY, goal, tests).ok().flatten()?;
        Some((found.bindings, found.goal))
    }

    /// What the properties of the main file miss, after a check without errors. The search ends early with what it has once
    /// `stopped` is true. Afterwards the environment no longer has the declarations of the file.
    pub fn mistakes(&mut self, stopped: &dyn Fn() -> bool) -> Vec<Tried> {
        let Some(base) = self.now.base else { return vec![] };
        (self.now.holes_are_sorry, self.trace) = (false, None);
        let all = definitions(&self.tree, self.tree.top);
        let properties: Vec<(DeclId, Name, Term)> = all
            .iter()
            .filter(|(_, d)| d.property && !d.anonymous)
            .filter_map(|(at, d)| Some((*at, d.name, self.def(d.name)?.ty)))
            .collect();
        let mut cases = vec![];
        for (at, def) in all.iter().filter(|(_, d)| !d.property && !d.partial) {
            let related: Vec<(Name, Term)> =
                properties.iter().filter(|p| self.uses(p.2, def.name, &all)).map(|p| (p.1, p.2)).collect();
            if related.is_empty() {
                continue;
            }
            let mut mistakes = vec![];
            for m in self.possible(def) {
                if stopped() {
                    break;
                }
                if let Some((values, now, then)) = self.matters(def, *at, m.body, &related) {
                    mistakes.push((m, values, now, then));
                }
            }
            cases.push(Case { at: *at, def: *def, related: related.iter().map(|r| r.0).collect(), mistakes });
        }

        let code = program(&self.tree, self.tree.top);
        let mut found: Vec<Tried> = vec![];
        let mut cases = cases.into_iter().peekable();
        self.undo(base);
        for (i, &d) in code.iter().enumerate() {
            if let Some(case) = cases.next_if(|c| c.at == d) {
                let mut tried = Tried { function: case.def, count: 0, unknown: 0, gaps: vec![] };
                for (m, example, now, then) in case.mistakes {
                    if stopped() {
                        break;
                    }
                    let mark = self.mark();
                    let changed = self.tree.decl(Decl::DefDecl { def: Def { body: m.body, ..case.def } }, d.span(&self.tree));
                    let whole: Vec<DeclId> = std::iter::once(changed).chain(code[i + 1..].iter().copied()).collect();
                    if self.checks(&whole) {
                        tried.count += 1;
                        let related: Vec<(DeclId, Name, Term)> =
                            properties.iter().filter(|p| case.related.contains(&p.1)).copied().collect();
                        let holds = |e: &mut Elab, tests| related.iter().all(|p| e.falsified(p.2, tests).is_none());
                        if holds(self, FEW) {
                            if self.still_proved(&properties) {
                                tried.gaps.push(Gap { change: m.change, example, now, then });
                            } else if holds(self, MANY) {
                                tried.unknown += 1;
                            }
                        }
                    }
                    self.undo(mark);
                }
                found.push(tried);
            }
            if cases.peek().is_none() || !self.checks(&[d]) {
                break;
            }
        }
        found
    }

    /// Checks declarations whose errors nobody reads.
    fn checks(&mut self, decls: &[DeclId]) -> bool {
        self.log = Log::default();
        let quiet = std::mem::replace(&mut self.quiet, true);
        let accepted = self.check_decls(decls).is_ok();
        self.quiet = quiet;
        accepted
    }

    /// Whether `t` mentions a function, also through the functions of the file.
    fn uses(&self, t: Term, function: Name, all: &[(DeclId, Def)]) -> bool {
        let mut seen: Fast<Name, ()> = Fast::default();
        let mut open = vec![t];
        while let Some(t) = open.pop() {
            self.constants(t, |n| {
                if seen.insert(n, ()).is_none()
                    && all.iter().any(|(_, d)| d.name == n && !d.property)
                    && let Some(d) = self.def(n)
                {
                    open.push(d.body);
                }
            });
        }
        seen.contains_key(&function)
    }

    /// Common slips. The first ones are the most telling.
    fn possible(&mut self, def: &Def) -> Vec<Mistake> {
        let mut found = vec![];
        if let Some(result) = def.result
            && matches!(self.tree[result], Expr::Var { name: sym::BOOL })
        {
            let span = result.span(&self.tree);
            found.extend([true, false].map(|value| Mistake {
                change: Change::Always(value),
                body: self.tree.expr(Expr::BoolLit { value }, span),
            }));
        }
        found.extend(slips(&mut self.tree, def.body).into_iter().map(|(change, body)| Mistake { change, body }));
        found
    }

    /// Where a property applies the function, an input that tells the two versions apart, and both results.
    fn matters(&mut self, def: &Def, at: DeclId, body: ExprId, related: &[(Name, Term)]) -> Option<(Values, String, String)> {
        let mark = self.mark();
        let other = format!("{}$broken", self.text(def.name));
        let name = self.name(&other);
        // Its recursive calls are those of the right function, so it needs no measure of its own.
        let changed = Def { name, body, termination_by: None, decreasing_by: None, ..*def };
        let changed = self.tree.decl(Decl::DefDecl { def: changed }, at.span(&self.tree));
        let found = if self.checks(&[changed]) {
            related.iter().find_map(|r| self.tell_apart(r.1, def.name, name))
        } else {
            None
        };
        self.undo(mark);
        found
    }

    /// The input meets the conditions of the property that do not depend on the function.
    fn tell_apart(&mut self, property: Term, function: Name, other: Name) -> Option<(Values, String, String)> {
        let ty = self.def(function)?.ty;
        let (params, result) = self.telescope(ty);
        let (mut binders, claim) = self.telescope(property);
        let count = binders.len();
        let mut call = None;
        for (i, b) in binders.iter().enumerate() {
            if let Some(found) = self.call_in(b.ty, function, params.len()) {
                call = Some(self.shift(found, (count - i) as i32));
                break;
            }
        }
        let call = call.or_else(|| self.call_in(claim, function, params.len()))?;
        let args = self.split(call).1;
        let changed = self.constant(other);
        let changed = self.apps(changed, &args);
        let result = self.instantiate(result, &args);
        let equal = self.ind(sym::EQ);
        let goal = self.apps(equal, &[result, call, changed]);
        // Conditions about the function become True, which keeps the variables in place.
        let trivial = self.ind(sym::TRUE);
        for b in &mut binders {
            let mut about = false;
            self.constants(b.ty, |n| about |= n == function);
            if about {
                b.ty = trivial;
            }
        }
        let statement = self.pis(&binders, goal);
        let (values, says) = self.falsified(statement, MANY)?;
        let (now, then) = says.split_once(" === ").filter(|(_, then)| !then.contains(" === "))?;
        Some((values, now.to_owned(), then.to_owned()))
    }

    /// The first call outside of any inner binder.
    fn call_in(&self, t: Term, function: Name, arity: usize) -> Option<Term> {
        let (head, args) = self.split(t);
        if args.len() == arity && matches!(self.view(head), View::Const(n) if n == function) {
            return Some(t);
        }
        self.parts(t).into_iter().filter(|p| p.1 == 0).find_map(|p| self.call_in(p.0, function, arity))
    }

    /// Proves every property again, with its own proof or without one.
    fn still_proved(&mut self, properties: &[(DeclId, Name, Term)]) -> bool {
        properties.iter().all(|&(d, name, _)| {
            let proved = self.checks(&[d]) || {
                let Decl::DefDecl { def } = self.tree[d] else { return false };
                let span = d.span(&self.tree);
                let body = self.proof_by_search(span);
                let automatic = self.tree.decl(Decl::DefDecl { def: Def { body, ..def } }, span);
                self.checks(&[automatic])
            };
            proved && self.k.env.axioms(name).is_empty()
        })
    }

    fn proof_by_search(&mut self, span: Span) -> ExprId {
        let verify = self.tree.tactic(Tactic::AutoVerify { lemmas: Range::default(), depth: None }, span);
        let tactics = self.tree.list(&[verify]);
        self.tree.expr(Expr::TacticBlock { tactics }, span)
    }
}
