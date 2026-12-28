//! Explores the graph of all states of a `machine`: up to a depth, or `exhaustive` until no new state is found. It also
//! checks single steps. An exhaustive answer never rests on a part of the arguments.

use crate::context::EMPTY;
use crate::model::{ACTION_STEPS, Machine, PREDICATE_STEPS, trace_text};
use crate::refute::integers;
use crate::terms::View;
use crate::{Elab, Name, Tag, Term, json::Json, obj, sym};
use num_bigint::BigInt;
use std::collections::{HashSet, VecDeque};
use std::fmt::Write;
use tautic_kernel::Res as Answer;

/// How many values an integer parameter gets, and how many combinations of arguments an action.
const INTEGERS: usize = 16;
const TUPLES: usize = 64;
/// How many steps the kernel may take for the first state.
const INIT_STEPS: u32 = 200_000;

/// What to look for. The predicates are functions of a state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Safety,
    Reach(Term),
    Always(Term),
    /// A step from one state to another for which it does not hold. It is a function of both.
    Step(Term),
}

impl Mode {
    fn parts(self) -> (&'static str, Option<Term>) {
        match self {
            Mode::Safety => ("safety", None),
            Mode::Reach(p) => ("reach", Some(p)),
            Mode::Always(p) => ("always", Some(p)),
            Mode::Step(p) => ("step", Some(p)),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Report {
    pub machine: String,
    pub mode: &'static str,
    /// `pass`, `fail` or `inconclusive`.
    pub status: &'static str,
    /// `exhaustive`, `bounded`, `sampled` or `partial`.
    pub coverage: &'static str,
    /// Nothing for an exhaustive search.
    pub depth_limit: Option<usize>,
    pub state_limit: usize,
    /// Actions that did not get all of their arguments.
    pub sampled: Vec<String>,
    pub states: usize,
    pub transitions: usize,
    pub depth: usize,
    /// States that no action leaves.
    pub absorbing: usize,
    /// The steps to a state that was looked for, and that state.
    pub witness: Option<(Vec<String>, String)>,
    /// The same for a state that breaks a rule.
    pub violation: Option<(Vec<String>, String)>,
    /// The state before the violation, if a step was wrong.
    pub previous: Option<String>,
    pub summary: String,
}

impl Report {
    pub fn passed(&self) -> bool {
        self.status == "pass"
    }

    pub fn human(&self) -> String {
        let mut out = format!(
            "[MODEL CHECK {}] machine={} mode={}\n  states={} transitions={} maxDepth={} absorbing={}\n  coverage={} depthLimit={} stateLimit={}\n",
            self.status.to_uppercase(),
            self.machine,
            self.mode,
            self.states,
            self.transitions,
            self.depth,
            self.absorbing,
            self.coverage,
            self.depth_limit.map_or("unbounded".into(), |n| n.to_string()),
            self.state_limit
        );
        // Writing to a string cannot fail.
        if !self.sampled.is_empty() {
            let _ = writeln!(out, "  sampled arguments: {}", self.sampled.join(", "));
        }
        let _ = write!(out, "  {}", self.summary);
        if let Some((steps, state)) = &self.witness {
            let _ = write!(out, "\n  witness trace {}\n  reached state: {state}", trace_text(steps));
        }
        if let Some((steps, state)) = &self.violation {
            let _ = write!(out, "\n  counterexample trace {}", trace_text(steps));
            if let Some(previous) = &self.previous {
                let _ = write!(out, "\n  previous state: {previous}");
            }
            let _ = write!(out, "\n  violating state: {state}");
        }
        out
    }

    pub fn json(&self) -> Json {
        let (witness, witness_state) = self.witness.clone().unzip();
        let (violation, violation_state) = self.violation.clone().unzip();
        obj! {
            "machine": &self.machine,
            "mode": self.mode,
            "status": self.status,
            "coverage": self.coverage,
            "depthLimit": self.depth_limit,
            "stateLimit": self.state_limit,
            "sampledActions": self.sampled.clone(),
            "violationFrom": self.previous.clone(),
            "passed": self.passed(),
            "statesExplored": self.states,
            "transitionsExplored": self.transitions,
            "maxDepthReached": self.depth,
            "absorbingStates": self.absorbing,
            "witnessTrace": witness,
            "witnessState": witness_state,
            "violationTrace": violation,
            "violationState": violation_state,
            "summary": &self.summary,
        }
    }
}

/// A state that was reached, with the visit before it and the step from there.
struct Visit {
    state: Term,
    depth: usize,
    from: Option<(usize, String)>,
}

/// The steps to a visit.
fn trace(visits: &[Visit], mut at: usize) -> Vec<String> {
    let mut steps = vec![];
    while let Some((before, step)) = &visits[at].from {
        steps.push(step.clone());
        at = *before;
    }
    steps.reverse();
    steps
}

/// Combinations of arguments, as text and as terms.
type Tuples = Vec<(Vec<String>, Vec<Term>)>;

impl Elab {
    /// Without `depth` the search is exhaustive.
    pub fn check_graph(&mut self, name: Option<Name>, mode: Mode, depth: Option<usize>, states: usize) -> Result<Report, String> {
        if states == 0 {
            return Err("Expected depth >= 0 and maxStates > 0.".into());
        }
        if depth == Some(0) && matches!(mode, Mode::Step(_)) {
            return Err("A step check requires positive depth.".into());
        }
        let machine = self.find_machine(name)?;
        let mode = match mode {
            Mode::Safety => mode,
            Mode::Reach(p) => Mode::Reach(self.as_written(p)),
            Mode::Always(p) => Mode::Always(self.as_written(p)),
            Mode::Step(p) => Mode::Step(self.as_written(p)),
        };
        self.is_total_predicate(&machine, mode)?;
        let report = self.explore_graph(&machine, mode, depth, states);
        report.map_err(|e| format!("Model check could not evaluate '{}': {}", self.text(machine.name), e.message))
    }

    fn is_total_predicate(&mut self, machine: &Machine, mode: Mode) -> Result<(), String> {
        let Some(p) = mode.parts().1 else { return Ok(()) };
        let arity = if let Mode::Step(_) = mode { 2 } else { 1 };
        let (state, bool, prop) = (self.ind(machine.name), self.ind(sym::BOOL), self.sort(0));
        let valid = [bool, prop].into_iter().any(|result| {
            let ty = self.k.terms.pis(&vec![state; arity], result);
            self.check(EMPTY, p, ty).is_ok()
        });
        let mut partial = false;
        self.constants(p, |n| partial |= self.def(n).is_some_and(|d| d.partial));
        if valid && !partial {
            return Ok(());
        }
        let states = format!("{} => ", self.text(machine.name)).repeat(arity);
        Err(format!("Expected a total predicate of type {states}Bool (or Prop)."))
    }

    /// The value of a closed term as a term, and whether it is data.
    fn computed_data(&mut self, t: Term, steps: u32) -> Answer<(Term, bool)> {
        let v = self.compute(t, steps)?;
        let ground = self.k.is_ground(v)?;
        Ok((self.k.quote(0, v)?, ground))
    }

    fn test(&mut self, predicate: Term, state: Term, steps: u32) -> Answer<Option<bool>> {
        let t = self.app(predicate, state);
        let v = self.compute(t, steps)?;
        self.truth_value(v, &mut Elab::equal_data)
    }

    fn explore_graph(&mut self, machine: &Machine, mode: Mode, depth_limit: Option<usize>, state_limit: usize) -> Answer<Report> {
        let (label, predicate) = mode.parts();
        let init = self.constant(machine.init);
        let (first, is_data) = self.computed_data(init, INIT_STEPS)?;
        let invariant = self.constant(machine.invariant);
        let numbers = self.named_integers(machine, predicate);

        let mut sampled = vec![];
        let mut calls = vec![];
        for a in &machine.actions {
            let types: Vec<Term> = a.params.iter().map(|p| p.1).collect();
            let (tuples, partial) = self.argument_tuples(&types, &numbers)?;
            if partial {
                sampled.push(a.name.clone());
            }
            calls.push((&a.name, self.constant(a.function), tuples));
        }

        // Why the search cannot be complete.
        let mut unknown: Option<String> = None;
        let mut visits: Vec<Visit> = vec![];
        let mut visited = HashSet::new();
        let mut queue = VecDeque::new();
        if depth_limit.is_none() && !sampled.is_empty() {
            unknown = Some(format!("Cannot enumerate all arguments for: {}.", sampled.join(", ")));
        } else if !is_data {
            unknown = Some("Initial state did not reduce to ground data.".into());
        } else {
            visited.insert(self.k.terms.plain(first));
            visits.push(Visit { state: first, depth: 0, from: None });
            queue.push_back(0);
        }
        if calls.is_empty() || !machine.missing.is_empty() {
            unknown.get_or_insert("Missing executable action.".into());
        }
        for (name, _, tuples) in &calls {
            if tuples.is_empty() {
                unknown.get_or_insert(format!("No argument domain for action '{name}'."));
            }
        }

        let (mut states, mut transitions, mut depth, mut absorbing) = (0, 0, 0, 0);
        let mut cut = false;
        let mut witness: Option<usize> = None;
        // The steps, the state, the state before a wrong step, and what is wrong.
        let mut violation: Option<(Vec<String>, Term, Option<Term>, String)> = None;
        'search: while let Some(at) = queue.pop_front() {
            let current = visits[at].state;
            let here = visits[at].depth;
            states += 1;
            depth = depth.max(here);
            let holds = self.test(invariant, current, PREDICATE_STEPS)?;
            if holds == Some(false) {
                let message = format!("Invariant '{}' violated.", self.text(machine.invariant));
                violation = Some((trace(&visits, at), current, None, message));
                break;
            }
            if holds.is_none() {
                unknown.get_or_insert_with(|| format!("Undecidable invariant at {}.", self.show(current, EMPTY)));
            }
            if let Mode::Reach(p) | Mode::Always(p) = mode {
                let reach = matches!(mode, Mode::Reach(_));
                match self.test(p, current, PREDICATE_STEPS)? {
                    None => _ = unknown.get_or_insert_with(|| format!("Undecidable {label} predicate at {}.", self.show(current, EMPTY))),
                    Some(true) if reach && holds == Some(true) => {
                        witness = Some(at);
                        break;
                    }
                    Some(false) if !reach => {
                        violation = Some((trace(&visits, at), current, None, "'always' property violated.".into()));
                        break;
                    }
                    _ => {}
                }
            }
            cut |= depth_limit.is_some_and(|limit| here >= limit);
            if cut {
                continue;
            }
            let mut stays = !calls.is_empty();
            for (name, function, tuples) in &calls {
                stays &= !tuples.is_empty();
                for (texts, args) in tuples {
                    let step = if texts.is_empty() { name.to_string() } else { format!("{name}({})", texts.join(", ")) };
                    let call = self.app(*function, current);
                    let call = self.apps(call, args);
                    let (next, is_data) = self.computed_data(call, ACTION_STEPS)?;
                    transitions += 1;
                    stays &= self.k.terms.same(next, current);
                    if !is_data {
                        unknown.get_or_insert_with(|| format!("Action '{step}' did not reduce to ground data."));
                        continue;
                    }
                    // Steps back to a known state count too.
                    if let Mode::Step(p) = mode {
                        let from = self.app(p, current);
                        match self.test(from, next, PREDICATE_STEPS)? {
                            Some(true) => {}
                            Some(false) => {
                                depth = here + 1;
                                let mut steps = trace(&visits, at);
                                steps.push(step);
                                violation = Some((steps, next, Some(current), "Step property violated.".into()));
                                break 'search;
                            }
                            None => {
                                let what = || format!("Undecidable step predicate for '{step}' from {}.", self.show(current, EMPTY));
                                unknown.get_or_insert_with(what);
                            }
                        }
                    }
                    let plain = self.k.terms.plain(next);
                    if visited.contains(&plain) {
                        continue;
                    }
                    if visited.len() >= state_limit {
                        unknown.get_or_insert_with(|| format!("State limit {state_limit} omitted reachable states."));
                    } else {
                        visited.insert(plain);
                        visits.push(Visit { state: next, depth: here + 1, from: Some((at, step)) });
                        queue.push_back(visits.len() - 1);
                    }
                }
            }
            absorbing += stays as usize;
        }

        // A witness or a violation settles the question before every state is seen.
        let coverage = if unknown.is_some() || witness.is_some() || violation.is_some() {
            "partial"
        } else if !sampled.is_empty() {
            "sampled"
        } else if cut {
            "bounded"
        } else {
            "exhaustive"
        };
        let (status, summary) = match (&violation, unknown) {
            (Some(v), _) => ("fail", v.3.clone()),
            (None, Some(reason)) if depth_limit.is_none() || witness.is_none() => ("inconclusive", reason),
            _ if witness.is_some() => ("pass", format!("Target reached in {depth} step(s).")),
            _ if label == "reach" && coverage == "exhaustive" => ("fail", "Target unreachable in the complete reachable graph.".into()),
            _ if label == "reach" => ("fail", "Target not found within the checked bounds.".into()),
            _ if coverage == "exhaustive" => ("pass", format!("Explored all {states} reachable states and {transitions} transitions.")),
            _ => ("pass", format!("Checked {states} states and {transitions} transitions within the stated bounds.")),
        };
        let previous = violation.as_ref().and_then(|v| v.2).map(|t| self.show(t, EMPTY));
        Ok(Report {
            machine: self.text(machine.name).to_owned(),
            mode: label,
            status,
            coverage,
            depth_limit,
            state_limit,
            sampled,
            states,
            transitions,
            depth,
            absorbing,
            witness: witness.map(|at| (trace(&visits, at), self.show(visits[at].state, EMPTY))),
            violation: violation.map(|(steps, state, ..)| (steps, self.show(state, EMPTY))),
            previous,
            summary,
        })
    }

    /// The integers that the machine and the predicate name, behind the smallest ones.
    fn named_integers(&self, machine: &Machine, predicate: Option<Term>) -> Vec<BigInt> {
        let mut found = [0, 1, -1].map(BigInt::from).to_vec();
        let mut terms: Vec<Term> = predicate.map(|p| self.unfolded(p)).into_iter().collect();
        let functions = machine.actions.iter().map(|a| a.function);
        let definitions = [machine.init, machine.invariant].into_iter().chain(functions);
        terms.extend(definitions.filter_map(|n| self.def(n)).map(|d| d.body));
        let enter = |tag| tag != Tag::Farkas && tag != Tag::Mutual;
        terms.into_iter().for_each(|t| integers(self, t, &enter, &mut found));
        for n in [10, 50, 100, 500].map(BigInt::from) {
            if !found.contains(&n) {
                found.push(n);
            }
        }
        found.truncate(INTEGERS);
        found
    }

    /// Combinations of values for parameters of these types, and whether there may be others.
    fn argument_tuples(&mut self, types: &[Term], numbers: &[BigInt]) -> Answer<(Tuples, bool)> {
        let mut sampled = false;
        let mut axes: Vec<Vec<(String, Term)>> = vec![];
        for &ty in types {
            // A type that depends on an earlier argument is not enumerated.
            let ty = if self.k.terms.loose(ty) > 0 { ty } else { self.normalize(EMPTY, ty)? };
            axes.push(match self.view(ty) {
                View::IntType => {
                    sampled = true;
                    numbers.iter().map(|n| (format!("{n}z"), self.int(n))).collect()
                }
                View::StrType => {
                    sampled = true;
                    self.sampled_strings()
                }
                View::Ind(sym::BIG_UINT) => {
                    sampled = true;
                    self.sampled_numbers()
                }
                View::Ind(ind) => {
                    let Some(d) = self.inductive(ind) else { return Ok((vec![], true)) };
                    sampled |= !d.params.is_empty() || !d.indices.is_empty() || d.ctors.iter().any(|c| !c.fields.is_empty());
                    let ctors: Vec<Name> = d.ctors.iter().filter(|c| c.fields.is_empty()).map(|c| c.name).collect();
                    let is_bool = ind == sym::BOOL && d.ctors.len() == 2 && ctors == [sym::TRUE, sym::FALSE];
                    let text = |e: &Elab, c| match c {
                        sym::TRUE if is_bool => "true".to_owned(),
                        sym::FALSE if is_bool => "false".to_owned(),
                        _ => format!("{}.{}", e.text(ind), e.text(c)),
                    };
                    ctors.into_iter().map(|c| (text(self, c), self.ctor(ind, c))).collect()
                }
                _ => vec![],
            });
        }
        if axes.iter().any(|a| a.is_empty()) {
            return Ok((vec![], true));
        }
        let mut tuples: Tuples = vec![(vec![], vec![])];
        for axis in axes {
            sampled |= tuples.len() * axis.len() > TUPLES;
            let mut longer = vec![];
            for (texts, terms) in &tuples {
                for (text, term) in axis.iter().take(TUPLES - longer.len()) {
                    longer.push(([&texts[..], &[text.clone()]].concat(), [&terms[..], &[*term]].concat()));
                }
            }
            tuples = longer;
        }
        Ok((tuples, sampled))
    }
}
