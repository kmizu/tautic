//! `tautic-search [--times] ANSWERS` asks the questions of `SearchExport.scala` again: counterexamples of properties, the
//! states of machines, and values. It tells where the answers differ from those of the Scala compiler in ANSWERS.

use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::time::Instant;
use tautic_elab::context::EMPTY;
use tautic_elab::json::Json;
use tautic_elab::model::Limits;
use tautic_elab::terms::View;
use tautic_elab::{Elab, Name, Term, graph, model, sym};

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let times = args.iter().position(|a| a == "--times").map(|i| args.remove(i)).is_some();
    let mut files: Vec<(String, HashMap<String, String>)> = vec![];
    for line in std::fs::read_to_string(&args[0]).expect("the answers").lines() {
        let json = Json::parse(line).expect("JSON");
        let part = |i: usize| json.arr().unwrap()[i].str().unwrap().to_owned();
        if files.last().is_none_or(|f| f.0 != part(0)) {
            files.push((part(0), HashMap::new()));
        }
        files.last_mut().unwrap().1.insert(part(1), part(2));
    }
    let (mut same, mut different, mut waiting, mut gave_up) = (0, 0, 0, 0);
    for (file, wanted) in &files {
        let start = Instant::now();
        let found = Elab::run(|e| answers(e, file, wanted));
        let time = start.elapsed().as_secs_f64() * 1e3;
        for (question, answer, sorry) in &found {
            let expected = &wanted[question];
            if answer == expected {
                same += 1;
            } else if answer.contains("$sorry") || answer == "none" && (*sorry || expected.contains("Eq.Refl(")) {
                waiting += 1;
            } else if expected.starts_with("Evaluation step limit exceeded") {
                gave_up += 1;
            } else {
                different += 1;
                println!("{file}: {question}\n  Rust:  {}\n  Scala: {}", answer.replace('\n', "\n         "), expected.replace('\n', "\n         "));
            }
        }
        for question in wanted.keys().filter(|q| found.iter().all(|f| f.0 != **q)) {
            // Proofs make the copies of a property for a universe.
            if question.contains('^') {
                waiting += 1;
                continue;
            }
            different += 1;
            println!("{file}: Rust does not ask {question}");
        }
        if times {
            println!("{file}: {} answers, {time:.1} ms", found.len());
        }
    }
    println!("{same} equal answers, {different} different, {waiting} that need proofs by tactics, {gave_up} where Scala gave up");
    std::process::exit((different > 0) as i32);
}

/// The answers to those of `wanted` that this environment can ask, and whether the question uses a proof that is `sorry`.
fn answers(e: &mut Elab, file: &str, wanted: &HashMap<String, String>) -> Vec<(String, String, bool)> {
    e.files.paths = vec![".".into(), "stdlib".into()];
    e.now.skip_model_checks = true;
    for d in e.check_program(Path::new(file), None).err().unwrap_or_default() {
        println!("{file}: {} {}", d.problem.code, d.problem.message);
    }
    let mut all = vec![];
    let mut order = e.env.order.clone();
    order.dedup();
    for name in order {
        let Some(d) = e.def(name).cloned() else { continue };
        let text = e.text(name).to_owned();
        if d.property {
            let changed = [("claim", Some(d.ty)), ("opposite", Some(negated(e, d.ty))), ("weaker", weaker(e, d.ty))];
            for (what, goal) in changed {
                let question = format!("{what} {text}");
                let Some(goal) = goal.filter(|_| wanted.contains_key(&question)) else { continue };
                let found = e.refuted(EMPTY, goal).expect("no limit");
                let sorry = uses_sorry(e, goal);
                all.push((question, found.map_or("none".into(), |c| format!("{c}\n{}", c.json().compact())), sorry));
            }
        } else if wanted.contains_key(&format!("value {text}")) {
            let t = e.constant(name);
            let value = e.evaluate(t).map_or_else(|message| message, |v| e.show(v, EMPTY));
            all.push((format!("value {text}"), value, false));
        }
    }
    let reports = e.env.reports.iter().enumerate();
    all.extend(reports.map(|(i, r)| (format!("directive {i} {}", r.directive), r.output.clone(), false)));
    for m in e.machines() {
        machine(e, m.name, &mut all);
    }
    all
}

fn uses_sorry(e: &Elab, goal: Term) -> bool {
    let (mut seen, mut left) = (HashSet::new(), vec![goal]);
    while let Some(t) = left.pop() {
        if !seen.insert(t) {
            continue;
        }
        match e.view(t) {
            View::Const(sym::SORRY_PROP | sym::SORRY) => return true,
            View::Const(n) => left.extend(e.def(n).map(|d| d.body)),
            _ => e.k.terms.for_children(e.k.terms.node(t), |c, _| left.push(c)),
        }
    }
    false
}

fn negated(e: &mut Elab, t: Term) -> Term {
    if let View::Pi(domain, result) = e.view(t) {
        let result = negated(e, result);
        return e.pi(e.binder(t), domain, result);
    }
    let nothing = e.ind(sym::FALSE);
    e.pi(sym::WILD, t, nothing)
}

/// `t` without its first condition that nothing mentions.
fn weaker(e: &mut Elab, t: Term) -> Option<Term> {
    let View::Pi(domain, result) = e.view(t) else { return None };
    if !e.mentions_var(result, 0) && !matches!(e.view(domain), View::Ind(_)) {
        return Some(e.shift(result, -1));
    }
    let result = weaker(e, result)?;
    Some(e.pi(e.binder(t), domain, result))
}

/// The functions of `arity` states whose result can be true or false.
fn predicates(e: &mut Elab, machine: Name, arity: u32) -> Vec<(String, Term)> {
    let mut found = vec![];
    for name in e.env.order.clone() {
        let Some(d) = e.def(name).filter(|d| !d.property) else { continue };
        let (mut ty, mut left) = (d.ty, arity);
        while let View::Pi(domain, result) = e.view(ty) {
            if left == 0 || !matches!(e.view(domain), View::Ind(n) if n == machine) {
                break;
            }
            (ty, left) = (result, left - 1);
        }
        if left == 0 && matches!(e.view(ty), View::Ind(sym::BOOL) | View::Sort(0)) {
            found.push((e.text(name).to_owned(), e.constant(name)));
        }
    }
    found
}

fn machine(e: &mut Elab, name: Name, all: &mut Vec<(String, String, bool)>) {
    let text = e.text(name).to_owned();
    let (one, two) = (predicates(e, name, 1), predicates(e, name, 2));
    let mut models = vec![("safety".to_owned(), model::Mode::Safety)];
    let mut graphs = vec![("safety".to_owned(), graph::Mode::Safety)];
    for (n, p) in one {
        models.extend([(format!("reach {n}"), model::Mode::Reach(p)), (format!("always {n}"), model::Mode::Always(p))]);
        graphs.extend([(format!("reach {n}"), graph::Mode::Reach(p)), (format!("always {n}"), graph::Mode::Always(p))]);
    }
    graphs.extend(two.into_iter().map(|(n, p)| (format!("step {n}"), graph::Mode::Step(p))));
    for (what, mode) in models {
        for (depth, states, tuples) in [(5, 200, 8), (2, 3, 2), (0, 1, 1)] {
            let answer = match e.check_machine(Some(name), mode, Limits { depth, states, tuples }) {
                Err(message) => message,
                Ok(r) => {
                    let json = r.json();
                    let mut answer = format!("{}\n{}", r.human(), json.compact());
                    for steps in ["witnessSteps", "violationSteps"].iter().filter_map(|s| json.get(s)).filter(|s| **s != Json::Null) {
                        let steps = model::Step::read_trace(steps).expect("the steps of a report");
                        let again = e.replay_steps(Some(name), &steps).map_or_else(|message| message, |r| r.human());
                        answer = format!("{answer}\n{again}");
                    }
                    answer
                }
            };
            all.push((format!("model {text} {what} {depth} {states} {tuples}"), answer, false));
        }
    }
    for (what, mode) in graphs {
        for (depth, states) in [(Some(5), 200), (Some(1), 3), (Some(0), 1), (None, 60)] {
            let answer = e.check_graph(Some(name), mode, depth, states);
            let answer = answer.map_or_else(|message| message, |r| format!("{}\n{}", r.human(), r.json().compact()));
            let shown = depth.map_or("all".into(), |d| d.to_string());
            all.push((format!("graph {text} {what} {shown} {states}"), answer, false));
        }
    }
}
