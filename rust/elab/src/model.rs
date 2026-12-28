//! Explores the states of a `machine`, up to a depth and with some values for the arguments of its actions. The report
//! says what was tried, and an answer that rests on something left out is `incomplete`.

use crate::context::EMPTY;
use crate::refute::{distinct, integers};
use crate::terms::View;
use crate::{Elab, Name, Tag, Term, json::Json, obj, sym};
use num_bigint::BigInt;
use std::collections::{HashSet, VecDeque};
use std::fmt::{self, Write};
use tautic_kernel::Res as Answer;
use tautic_kernel::eval::{Cell, V, Val};

/// A `machine` with the definitions that belong to it.
#[derive(Clone, Debug)]
pub struct Machine {
    pub name: Name,
    pub init: Name,
    pub invariant: Name,
    pub actions: Vec<Action>,
    /// Constructors of the type of actions for which there is no function.
    pub missing: Vec<Name>,
}

#[derive(Clone, Debug)]
pub struct Action {
    pub name: String,
    pub function: Name,
    /// The names and types of its parameters.
    pub params: Vec<(Name, Term)>,
}

/// What to look for. The predicates are functions of a state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Safety,
    /// A state for which it holds.
    Reach(Term),
    /// A state for which it does not hold.
    Always(Term),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    pub depth: usize,
    pub states: usize,
    /// For each action how many combinations of arguments are tried.
    pub tuples: usize,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits { depth: 5, states: 200, tuples: 8 }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    Checked,
    Counterexample,
    Witness,
    Unreachable,
    Incomplete,
}

impl Status {
    pub fn label(self) -> &'static str {
        match self {
            Status::Checked => "checked",
            Status::Counterexample => "counterexample",
            Status::Witness => "witness",
            Status::Unreachable => "unreachable",
            Status::Incomplete => "incomplete",
        }
    }
}

/// An action with its arguments as text.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Step {
    pub action: String,
    pub args: Vec<String>,
}

impl fmt::Display for Step {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.args.is_empty() { f.write_str(&self.action) } else { write!(f, "{}({})", self.action, self.args.join(", ")) }
    }
}

impl Step {
    pub fn json(&self) -> Json {
        obj! { "action": &self.action, "args": self.args.clone() }
    }

    fn read(json: &Json) -> Result<Step, String> {
        let action = json.get("action").and_then(Json::str).filter(|a| !a.is_empty()).ok_or("Expected an action name")?;
        let args = json.get("args").and_then(Json::arr).ok_or("Expected an args array")?;
        let args: Option<Vec<String>> = args.iter().map(|a| a.str().map(str::to_owned)).collect();
        Ok(Step { action: action.to_owned(), args: args.ok_or("Each argument must be a string")? })
    }

    /// The steps that a report gives in `witnessSteps` or `violationSteps`.
    pub fn read_trace(json: &Json) -> Result<Vec<Step>, String> {
        let steps = json.arr().ok_or("Expected an array of model check steps")?;
        let read = |(i, s)| Step::read(s).map_err(|message| format!("Step {}: {message}", i + 1));
        steps.iter().enumerate().map(read).collect()
    }
}

/// The values that a parameter gets.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Domain {
    pub name: String,
    pub ty: String,
    /// `finite` if these are all values, `sampled`, or `unsupported`.
    pub kind: &'static str,
    pub values: Vec<String>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ActionScope {
    pub action: String,
    pub parameters: Vec<Domain>,
    pub scheduled: usize,
    /// How many combinations of arguments there are, if every parameter has values.
    pub total: Option<BigInt>,
}

/// Something that keeps the answer from being complete.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Issue {
    pub kind: &'static str,
    pub count: usize,
    pub first: String,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Report {
    pub machine: String,
    pub mode: &'static str,
    pub predicate: Option<String>,
    pub status: Status,
    pub limits: Limits,
    pub actions: Vec<ActionScope>,
    pub stop: &'static str,
    pub issues: Vec<Issue>,
    pub states: usize,
    pub transitions: usize,
    pub depth: usize,
    /// States that no action leaves.
    pub absorbing: usize,
    /// The steps to a state that was looked for, or to one that breaks a rule, and that state.
    pub found: Option<(Vec<Step>, String)>,
    pub summary: String,
}

fn joined(steps: &[impl fmt::Display]) -> String {
    steps.iter().map(|s| s.to_string()).collect::<Vec<_>>().join(" -> ")
}

pub(crate) fn trace_text(steps: &[impl fmt::Display]) -> String {
    format!("({} steps): {}", steps.len(), if steps.is_empty() { "(init)".into() } else { joined(steps) })
}

impl Report {
    pub fn passed(&self) -> bool {
        matches!(self.status, Status::Checked | Status::Witness)
    }

    fn is_shortest(&self) -> bool {
        self.found.is_some() && self.issues.is_empty()
    }

    pub fn human(&self) -> String {
        let label = match self.status {
            Status::Incomplete => "INCOMPLETE",
            Status::Checked => "PASS",
            Status::Witness => "WITNESS",
            Status::Unreachable => "NO WITNESS",
            Status::Counterexample => "FAIL",
        };
        let Limits { depth, states, tuples } = self.limits;
        let mut out = format!(
            "[MODEL CHECK {label}] machine={} mode={} status={}\n  states={} transitions={} maxDepth={} absorbing={}\n  \
             scope: depth<={depth}, maxStates={states}, maxArgumentTuples={tuples}; stop={}\n  {}",
            self.machine, self.mode, self.status.label(), self.states, self.transitions, self.depth, self.absorbing, self.stop, self.summary
        );
        // Writing to a string cannot fail.
        if let Some(p) = &self.predicate {
            let _ = write!(out, "\n  predicate: {p}");
        }
        for a in &self.actions {
            let parameters: Vec<String> =
                a.parameters.iter().map(|p| format!("{}: {} {} [{}]", p.name, p.ty, p.kind, p.values.join(", "))).collect();
            let total = a.total.as_ref().map_or("?".into(), |t| t.to_string());
            let _ = write!(out, "\n  {}({}): {}/{total} argument tuples", a.action, parameters.join(", "), a.scheduled);
        }
        for i in &self.issues {
            let _ = write!(out, "\n  {} ({}): {}", i.kind, i.count, i.first);
        }
        if let Some((steps, state)) = &self.found {
            let shortest = if self.is_shortest() { "shortest " } else { "" };
            let (what, reached) = if self.status == Status::Witness { ("witness", "reached") } else { ("counterexample", "violating") };
            let _ = write!(out, "\n  {shortest}{what} trace {}\n  {reached} state: {state}", trace_text(steps));
        }
        out
    }

    pub fn json(&self) -> Json {
        let parameter = |p: &Domain| obj! { "name": &p.name, "type": &p.ty, "kind": p.kind, "values": p.values.clone() };
        let action = |a: &ActionScope| {
            let total = a.total.as_ref().map(|t| i32::try_from(t).map_or_else(|_| Json::from(t.to_string()), Json::from));
            obj! {
                "action": &a.action,
                "parameters": a.parameters.iter().map(parameter).collect::<Json>(),
                "tuplesScheduled": a.scheduled,
                "tuplesTotal": total,
            }
        };
        let scope = obj! {
            "maxDepth": self.limits.depth,
            "maxStates": self.limits.states,
            "maxArgumentTuples": self.limits.tuples,
            "actions": self.actions.iter().map(action).collect::<Json>(),
        };
        let issue = |i: &Issue| obj! { "kind": i.kind, "count": i.count, "firstDetail": &i.first };
        let found = |status| self.found.as_ref().filter(|_| self.status == status);
        let trace = |status| found(status).map(|(steps, _)| steps.iter().map(|s| s.to_string()).collect::<Json>());
        let steps = |status| found(status).map(|(steps, _)| steps.iter().map(Step::json).collect::<Json>());
        let state = |status| found(status).map(|(_, state)| state);
        obj! {
            "machine": &self.machine,
            "mode": self.mode,
            "predicate": self.predicate.clone(),
            "status": self.status.label(),
            "passed": self.passed(),
            "scope": scope,
            "stopReason": self.stop,
            "issues": self.issues.iter().map(issue).collect::<Json>(),
            "statesExplored": self.states,
            "transitionsExplored": self.transitions,
            "maxDepthReached": self.depth,
            "absorbingStates": self.absorbing,
            "shortestTrace": self.is_shortest(),
            "witnessTrace": trace(Status::Witness),
            "witnessSteps": steps(Status::Witness),
            "witnessState": state(Status::Witness),
            "violationTrace": trace(Status::Counterexample),
            "violationSteps": steps(Status::Counterexample),
            "violationState": state(Status::Counterexample),
            "summary": &self.summary,
        }
    }
}

/// The state after some steps.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Replay {
    pub machine: String,
    pub steps: Vec<Step>,
    pub state: String,
}

impl Replay {
    pub fn human(&self) -> String {
        format!("[MODEL REPLAY] machine={} steps={}\n  state: {}", self.machine, self.steps.len(), self.state)
    }

    pub fn json(&self) -> Json {
        obj! { "machine": &self.machine, "steps": self.steps.iter().map(Step::json).collect::<Json>(), "state": &self.state }
    }
}

/// A state that was reached, with the visit before it and the step from there.
struct Visit {
    state: Term,
    depth: usize,
    from: Option<(usize, Step)>,
}

struct Plan {
    function: Name,
    scope: ActionScope,
    tuples: Vec<(Step, Vec<Term>)>,
}

#[derive(Default)]
struct Issues(Vec<Issue>);

impl Issues {
    fn add(&mut self, kind: &'static str, detail: impl FnOnce() -> String) {
        match self.0.iter_mut().find(|i| i.kind == kind) {
            Some(i) => i.count += 1,
            None => self.0.push(Issue { kind, count: 1, first: detail() }),
        }
    }
    fn has(&self, kind: &str) -> bool {
        self.0.iter().any(|i| i.kind == kind)
    }
}

/// How many steps the kernel may take for the first state, for an action and for a predicate.
const INIT_STEPS: u32 = 200_000;
pub(crate) const ACTION_STEPS: u32 = 80_000;
pub(crate) const PREDICATE_STEPS: u32 = 120_000;

impl Elab {
    // Machines.

    /// All machines that are declared, by name.
    pub fn machines(&mut self) -> Vec<Machine> {
        let mut names: Vec<Name> = self.env.order.iter().copied().filter(|&n| self.inductive(n).is_some()).collect();
        names.sort_by(|a, b| self.text(*a).cmp(self.text(*b)));
        names.dedup();
        names.into_iter().filter_map(|n| self.machine_of(n)).collect()
    }

    fn machine_of(&self, name: Name) -> Option<Machine> {
        let find = |suffix: &str| self.k.names.find(&format!("{}_{suffix}", self.text(name)));
        let function = |suffix: &str| find(suffix).filter(|&n| self.def(n).is_some());
        let (init, invariant) = (function("init")?, function("Inv")?);
        function("always_valid")?;
        let action_type = find("Action")?;
        let ctors = &self.inductive(action_type)?.ctors;
        let names = self.env.types.get(action_type).map_or(&[][..], |t| &t.fields[..]);
        let (mut actions, mut missing) = (vec![], vec![]);
        for (i, c) in ctors.iter().enumerate() {
            let text = self.text(c.name);
            let mut letters = text.chars();
            let lower: String = letters.next().into_iter().flat_map(char::to_lowercase).chain(letters).collect();
            let found = [lower, text.to_owned()].into_iter().find_map(|n| Some((function(&n)?, n)));
            let Some((function, name)) = found else {
                missing.push(c.name);
                continue;
            };
            let field = |j: usize| names.get(i).and_then(|f| f.get(j)).copied().unwrap_or(sym::WILD);
            let params = c.fields.iter().enumerate().map(|(j, &ty)| (field(j), ty)).collect();
            actions.push(Action { name, function, params });
        }
        Some(Machine { name, init, invariant, actions, missing })
    }

    /// The machine that the file calls `name`, or the first one.
    pub fn find_machine(&mut self, name: Option<Name>) -> Result<Machine, String> {
        let machines = self.machines();
        let wanted = name.map(|n| self.now.scope.global(&mut self.k.names, n));
        if let Some(m) = machines.iter().find(|m| wanted.is_none_or(|n| m.name == n)) {
            return Ok(m.clone());
        }
        let names: Vec<&str> = machines.iter().map(|m| self.text(m.name)).collect();
        let available = if names.is_empty() { "(none)".into() } else { names.join(", ") };
        let named = name.map_or(String::new(), |n| format!(" named '{}'", self.text(n)));
        Err(format!("No verified 'machine' found{named}. Available: {available}"))
    }

    /// `predicate` with its name as the checked file means it.
    pub(crate) fn as_written(&mut self, predicate: Term) -> Term {
        let View::Const(n) = self.view(predicate) else { return predicate };
        let global = self.now.scope.global(&mut self.k.names, n);
        self.constant(global)
    }

    /// The body of the definition that a term names, or the term.
    pub(crate) fn unfolded(&self, t: Term) -> Term {
        if let View::Const(n) = self.view(t) { self.def(n).map_or(t, |d| d.body) } else { t }
    }

    /// The value of a closed term, computed in at most `steps` steps. It is valid until the next question.
    pub(crate) fn compute(&mut self, t: Term, steps: u32) -> Answer<Val> {
        self.k.ask(&[]);
        self.k.heap.steps = steps;
        let v = self.k.delay(0, t);
        Ok(self.k.force(v)?.0)
    }

    // The search.

    pub fn check_machine(&mut self, name: Option<Name>, mode: Mode, limits: Limits) -> Result<Report, String> {
        if limits.states == 0 {
            return Err("Maximum states must be positive".into());
        }
        if limits.tuples == 0 {
            return Err("Maximum argument tuples must be positive".into());
        }
        let machine = self.find_machine(name)?;
        let mode = match mode {
            Mode::Safety => mode,
            Mode::Reach(p) => Mode::Reach(self.as_written(p)),
            Mode::Always(p) => Mode::Always(self.as_written(p)),
        };
        if let Mode::Reach(p) | Mode::Always(p) = mode {
            self.is_predicate(&machine, p)?;
        }
        Ok(self.explore(&machine, mode, limits))
    }

    /// The state after `steps`, which a report gave.
    pub fn replay_steps(&mut self, name: Option<Name>, steps: &[Step]) -> Result<Replay, String> {
        let machine = self.find_machine(name)?;
        let mut state = self.first_state(&machine)?;
        for (i, step) in steps.iter().enumerate() {
            state = self.replay_step(&machine, state, step).map_err(|message| format!("Step {}: {message}", i + 1))?;
        }
        Ok(Replay { machine: self.text(machine.name).to_owned(), steps: steps.to_vec(), state: self.show(state, EMPTY) })
    }

    fn replay_step(&mut self, machine: &Machine, state: Term, step: &Step) -> Result<Term, String> {
        let action = machine.actions.iter().find(|a| a.name == step.action).ok_or(format!("Unknown action '{}'", step.action))?;
        if action.params.len() != step.args.len() {
            return Err(format!("{} expects {} arguments", action.name, action.params.len()));
        }
        let mut args = vec![];
        for (&(name, ty), text) in action.params.iter().zip(&step.args) {
            args.push(self.read_argument(name, ty, text)?);
        }
        self.next_state(machine, state, action.function, &args)
    }

    fn read_argument(&mut self, name: Name, ty: Term, text: &str) -> Result<Term, String> {
        let normal = self.normalize(EMPTY, ty).map_err(|e| e.message)?;
        let shown = self.text(name).to_owned();
        match self.view(normal) {
            View::IntType => {
                let n: Option<BigInt> = text.strip_suffix('z').and_then(|n| n.parse().ok());
                let n = n.ok_or(format!("Invalid BigInt argument '{text}' for {shown}"))?;
                Ok(self.int(&n))
            }
            View::StrType => {
                let read = Json::parse(text)?;
                let content = read.str().ok_or(format!("Invalid String argument for {shown}"))?;
                let content = self.name(content);
                Ok(self.k.terms.str(content))
            }
            _ => {
                let (domain, values) = self.domain(name, ty, &[]);
                let at = domain.values.iter().position(|v| v == text);
                at.map(|i| values[i]).ok_or(format!("Invalid or unsupported argument '{text}' for {shown}"))
            }
        }
    }

    fn is_predicate(&mut self, machine: &Machine, predicate: Term) -> Result<(), String> {
        let name = self.text(machine.name);
        let expected = format!("{name} => Bool or {name} => Prop");
        let ty = self.infer(EMPTY, predicate).and_then(|ty| self.normalize(EMPTY, ty));
        let ty = ty.map_err(|e| format!("Invalid predicate ({expected}): {}", e.message))?;
        if let View::Pi(domain, result) = self.view(ty)
            && matches!(self.view(domain), View::Ind(n) if n == machine.name)
            && matches!(self.view(result), View::Ind(sym::BOOL) | View::Sort(0))
        {
            return Ok(());
        }
        Err(format!("Expected predicate of type {expected}, got {}", self.show(ty, EMPTY)))
    }

    /// The state that `t` computes.
    fn state(&mut self, machine: &Machine, t: Term, steps: u32) -> Result<Term, String> {
        let value = self.compute(t, steps).and_then(|v| Ok((self.k.heap.cell(v), self.k.quote(0, v)?)));
        let (c, state) = value.map_err(|e| e.message)?;
        if c.tag == V::Ctor && c.a == machine.name {
            return Ok(state);
        }
        Err(format!("Evaluation did not produce a {} state constructor", self.text(machine.name)))
    }

    pub fn first_state(&mut self, machine: &Machine) -> Result<Term, String> {
        let init = self.constant(machine.init);
        self.state(machine, init, INIT_STEPS)
    }

    pub fn next_state(&mut self, machine: &Machine, state: Term, function: Name, args: &[Term]) -> Result<Term, String> {
        let f = self.constant(function);
        let f = self.app(f, state);
        let t = self.apps(f, args);
        self.state(machine, t, ACTION_STEPS)
    }

    fn predicate_holds(&mut self, predicate: Term, what: &str, state: Term, issues: &mut Issues) -> Option<bool> {
        let t = self.app(predicate, state);
        match self.compute(t, PREDICATE_STEPS).and_then(|v| self.truth_of(v, &mut Elab::convertible_sides)) {
            Ok(None) => {
                issues.add("predicate-undecidable", || format!("{what} at {}", self.show(state, EMPTY)));
                None
            }
            Ok(known) => known,
            Err(e) => {
                issues.add("predicate-evaluation-failed", || format!("{what} at {}: {}", self.show(state, EMPTY), e.message));
                None
            }
        }
    }

    fn explore(&mut self, machine: &Machine, mode: Mode, limits: Limits) -> Report {
        let (label, predicate) = match mode {
            Mode::Safety => ("safety", None),
            Mode::Reach(p) => ("reach", Some(p)),
            Mode::Always(p) => ("always", Some(p)),
        };
        let numbers = self.sampled_integers(machine, predicate);
        let plans: Vec<Plan> = machine.actions.iter().map(|a| self.plan(a, &numbers, limits.tuples)).collect();
        let invariant = self.constant(machine.invariant);
        let name = self.text(machine.name).to_owned();

        let mut issues = Issues::default();
        let mut visits: Vec<Visit> = vec![];
        let mut visited = HashSet::new();
        let mut queue = VecDeque::new();
        let (mut states, mut transitions, mut depth, mut absorbing) = (0, 0, 0, 0);
        let (mut at_limit, mut covered) = (false, false);
        let mut finding: Option<(Status, usize, String)> = None;

        let first = self.first_state(machine);
        let started = first.is_ok();
        match first {
            Err(message) => issues.add("initial-evaluation-failed", || message),
            Ok(state) => {
                visited.insert(self.k.terms.plain(state));
                visits.push(Visit { state, depth: 0, from: None });
                queue.push_back(0);
            }
        }
        let has_successors = !machine.missing.is_empty() || plans.iter().any(|p| p.scope.total != Some(BigInt::ZERO));

        while let Some(at) = queue.pop_front() {
            let state = visits[at].state;
            states += 1;
            depth = visits[at].depth;
            if self.predicate_holds(invariant, "Invariant", state, &mut issues) == Some(false) {
                finding = Some((Status::Counterexample, at, format!("Invariant '{}' violated.", self.text(machine.invariant))));
                break;
            }
            match mode {
                Mode::Always(p) if self.predicate_holds(p, "Always predicate", state, &mut issues) == Some(false) => {
                    finding = Some((Status::Counterexample, at, "Bounded 'always' property violated.".into()));
                    break;
                }
                Mode::Reach(p) if self.predicate_holds(p, "Reach predicate", state, &mut issues) == Some(true) => {
                    finding = Some((Status::Witness, at, format!("Target state reached in {depth} step(s).")));
                    break;
                }
                _ => {}
            }
            if depth >= limits.depth {
                at_limit |= has_successors;
                continue;
            }
            if !covered {
                self.check_coverage(machine, &plans, &mut issues);
                covered = true;
            }
            let mut stays = !["unsupported-action", "unsupported-domain", "argument-limit"].iter().any(|k| issues.has(k));
            for plan in &plans {
                for (step, args) in &plan.tuples {
                    let next = match self.next_state(machine, state, plan.function, args) {
                        Ok(next) => next,
                        Err(message) => {
                            stays = false;
                            issues.add("transition-evaluation-failed", || format!("{step} at {}: {message}", self.show(state, EMPTY)));
                            continue;
                        }
                    };
                    transitions += 1;
                    stays &= self.k.terms.same(next, state);
                    let plain = self.k.terms.plain(next);
                    if visited.contains(&plain) {
                        continue;
                    }
                    if visited.len() < limits.states {
                        visited.insert(plain);
                        visits.push(Visit { state: next, depth: depth + 1, from: Some((at, step.clone())) });
                        queue.push_back(visits.len() - 1);
                    } else {
                        issues.add("state-limit", || {
                            format!("{step} from {} reached an unqueued state at depth {}", self.show(state, EMPTY), depth + 1)
                        });
                    }
                }
            }
            absorbing += stays as usize;
        }

        let stop = if !started {
            "evaluation-failed"
        } else if issues.has("state-limit") {
            "state-limit"
        } else if at_limit {
            "depth-limit"
        } else {
            "frontier-exhausted"
        };
        let (status, stop, summary) = match &finding {
            Some((status, _, summary)) => (*status, status.label(), summary.clone()),
            None if !issues.0.is_empty() => (Status::Incomplete, stop, "The declared search scope was not fully checked.".into()),
            None if label == "reach" => (Status::Unreachable, stop, "No witness in the declared argument domains and depth.".into()),
            None => (Status::Checked, stop, "No violation in the declared argument domains and depth.".into()),
        };
        let found = finding.map(|(_, mut at, _)| {
            let state = self.show(visits[at].state, EMPTY);
            let mut steps = vec![];
            while let Some((before, step)) = &visits[at].from {
                steps.push(step.clone());
                at = *before;
            }
            steps.reverse();
            (steps, state)
        });
        Report {
            machine: name,
            mode: label,
            predicate: predicate.map(|p| self.show(p, EMPTY)),
            status,
            limits,
            actions: plans.into_iter().map(|p| p.scope).collect(),
            stop,
            issues: issues.0,
            states,
            transitions,
            depth,
            absorbing,
            found,
            summary,
        }
    }

    fn check_coverage(&self, machine: &Machine, plans: &[Plan], issues: &mut Issues) {
        for &ctor in &machine.missing {
            issues.add("unsupported-action", || format!("No transition found for {}", self.text(ctor)));
        }
        for a in plans.iter().map(|p| &p.scope) {
            for p in a.parameters.iter().filter(|p| p.kind == "unsupported") {
                issues.add("unsupported-domain", || format!("{}.{}: {}", a.action, p.name, p.ty));
            }
            if let Some(total) = a.total.as_ref().filter(|t| **t > a.scheduled.into()) {
                issues.add("argument-limit", || format!("{}: scheduled {} of {total} argument tuples", a.action, a.scheduled));
            }
        }
    }

    // Arguments.

    fn plan(&mut self, action: &Action, numbers: &[BigInt], limit: usize) -> Plan {
        let domains: Vec<(Domain, Vec<Term>)> = action.params.iter().map(|&(name, ty)| self.domain(name, ty, numbers)).collect();
        let known = domains.iter().all(|d| d.0.kind != "unsupported");
        let total: Option<BigInt> = known.then(|| domains.iter().map(|d| BigInt::from(d.1.len())).product());
        let mut tuples: Vec<(Vec<String>, Vec<Term>)> = vec![];
        if total.as_ref().is_some_and(|t| *t > BigInt::ZERO) {
            tuples.push((vec![], vec![]));
            for (domain, values) in &domains {
                let longer = tuples.iter().flat_map(|(texts, terms)| {
                    domain.values.iter().zip(values).map(move |(text, &term)| {
                        let (mut texts, mut terms) = (texts.clone(), terms.clone());
                        texts.push(text.clone());
                        terms.push(term);
                        (texts, terms)
                    })
                });
                tuples = longer.take(limit).collect();
            }
        }
        let tuples: Vec<_> = tuples.into_iter().map(|(args, terms)| (Step { action: action.name.clone(), args }, terms)).collect();
        let parameters = domains.into_iter().map(|d| d.0).collect();
        let scope = ActionScope { action: action.name.clone(), parameters, scheduled: tuples.len(), total };
        Plan { function: action.function, scope, tuples }
    }

    /// The values for a parameter, as text and as terms.
    fn domain(&mut self, name: Name, ty: Term, numbers: &[BigInt]) -> (Domain, Vec<Term>) {
        let normal = self.normalize(EMPTY, ty);
        let shown = *normal.as_ref().unwrap_or(&ty);
        let view = normal.ok().map(|t| self.view(t));
        let (kind, values): (_, Vec<(String, Term)>) = match view {
            Some(View::IntType) => ("sampled", numbers.iter().map(|n| (format!("{n}z"), self.int(n))).collect()),
            Some(View::StrType) => ("sampled", self.sampled_strings()),
            Some(View::Ind(sym::BIG_UINT)) => ("sampled", self.sampled_numbers()),
            Some(View::Ind(ind)) => match self.inductive(ind) {
                Some(d) if d.params.is_empty() && d.indices.is_empty() && d.ctors.iter().all(|c| c.fields.is_empty()) => {
                    let ctors: Vec<Name> = d.ctors.iter().map(|c| c.name).collect();
                    let value = |e: &mut Elab, c| {
                        let t = e.ctor(ind, c);
                        (e.show(t, EMPTY), t)
                    };
                    ("finite", ctors.into_iter().map(|c| value(self, c)).collect())
                }
                _ => ("unsupported", vec![]),
            },
            _ => ("unsupported", vec![]),
        };
        let (texts, terms) = values.into_iter().unzip();
        (Domain { name: self.text(name).to_owned(), ty: self.show(shown, EMPTY), kind, values: texts }, terms)
    }

    pub(crate) fn sampled_strings(&mut self) -> Vec<(String, Term)> {
        let sample = |s: &str| {
            let name = self.name(s);
            (format!("\"{s}\""), self.k.terms.str(name))
        };
        ["a", ""].map(sample).to_vec()
    }

    pub(crate) fn sampled_numbers(&mut self) -> Vec<(String, Term)> {
        let (zero, succ) = (self.ctor(sym::BIG_UINT, sym::ZERO), self.ctor(sym::BIG_UINT, sym::SUCC));
        vec![("0".into(), zero), ("1".into(), self.app(succ, zero))]
    }

    /// The integers that the machine and the predicate name are the ones where something changes.
    fn sampled_integers(&self, machine: &Machine, predicate: Option<Term>) -> Vec<BigInt> {
        let mut terms: Vec<Term> = predicate.map(|p| self.unfolded(p)).into_iter().collect();
        let functions = machine.actions.iter().map(|a| a.function);
        let definitions = std::iter::once(machine.invariant).chain(functions).chain([machine.init]);
        terms.extend(definitions.filter_map(|n| self.def(n)).map(|d| d.body));
        let mut written = vec![];
        terms.into_iter().for_each(|t| integers(self, t, &|tag| tag != Tag::Farkas, &mut written));
        let near: Vec<BigInt> = written.iter().flat_map(|n| [n - 1, n + 1]).collect();
        let small = [0, 1, -1].map(BigInt::from);
        let large = [10, 50, 100, 500].map(BigInt::from);
        let mut all = distinct(small.into_iter().chain(written).chain(near).chain(large));
        all.truncate(7);
        all
    }

    // Equations.

    /// Whether the sides of the equation `c` are equal. A difference counts only between data that is certainly not the same.
    pub(crate) fn convertible_sides(&mut self, c: Cell) -> Answer<Option<bool>> {
        let [ty, l, r] = [0, 1, 2].map(|i| self.k.heap.arg(c, i));
        if self.k.convertible(0, l, r)? {
            return Ok(Some(true));
        }
        Ok(self.known_distinct(ty, l, r)?.then_some(false))
    }

    fn known_distinct(&mut self, ty: Val, left: Val, right: Val) -> Answer<bool> {
        self.k.step()?;
        let [ty, l, r] = [self.k.force(ty)?.1, self.k.force(left)?.1, self.k.force(right)?.1];
        match (ty.tag, l.tag, r.tag) {
            (V::IntType, V::Int | V::BigInt, V::Int | V::BigInt) | (V::StrType, V::Str, V::Str) => {
                return Ok((l.tag, l.a, l.b) != (r.tag, r.a, r.b));
            }
            (V::Ind, V::Ctor, V::Ctor) if ty.a == l.a && ty.a == r.a => {}
            _ => return Ok(false),
        }
        let Some(d) = self.inductive(ty.a) else { return Ok(false) };
        let params = d.params.len();
        let (Some(i), Some(j)) = (d.ctor(l.b), d.ctor(r.b)) else { return Ok(false) };
        let whole = |c: Cell, i: usize| c.len as usize == params + d.ctors[i].fields.len();
        if d.sort == 0 || !d.indices.is_empty() || ty.len as usize != params || !whole(l, i) || !whole(r, j) {
            return Ok(false);
        }
        if i != j {
            return Ok(true);
        }
        let ctor = d.ctors[i].clone();
        for (at, &field) in ctor.fields.iter().enumerate() {
            // A field whose type does not depend on the fields before it is equal in equal values.
            if ctor.proofs[at] || (0..at as u32).any(|v| self.mentions_var(field, v)) {
                continue;
            }
            let before: Vec<Val> = self.k.heap.args(ty).chain(self.k.heap.args(l).skip(params).take(at)).collect();
            let scope = before.into_iter().fold(0, |scope, v| self.k.heap.bind(scope, v));
            let field = self.k.delay(scope, field);
            let (x, y) = (self.k.heap.arg(l, params + at), self.k.heap.arg(r, params + at));
            if self.known_distinct(field, x, y)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
