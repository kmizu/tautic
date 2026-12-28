//! `tautic model-check`: explores the states of a `machine`, or replays the steps of an earlier answer.

use crate::args::Args;
use crate::check::{Input, with_program};
use crate::{Exit, fail_as, refuse};
use std::path::{Path, PathBuf};
use tautic_elab::json::Json;
use tautic_elab::{Elab, Name, Term, graph, model, obj};

pub fn run(args: &Args, paths: &[PathBuf]) -> Exit {
    if ["--exhaustive", "--mode", "--predicate"].iter().any(|f| args.has(f)) { graph(args, paths) } else { bounded(args, paths) }
}

fn say_report(json: bool, key: &str, ok: bool, report: Json, human: String) {
    if json {
        say!("{}", obj! { "ok": ok }.with(key, report).pretty());
    } else {
        say!("{human}");
    }
}

pub fn machine_name(e: &mut Elab, name: Option<&str>) -> Option<Name> {
    name.map(|n| e.name(n))
}

/// The function that `--reach`, `--always` or `--predicate` names.
pub fn predicate(e: &mut Elab, name: &str) -> Term {
    let name = e.name(name);
    e.constant(name)
}

/// Within limits for the depth, the states and the arguments of actions. Exit code 2 says that the answer is not known.
fn bounded(args: &Args, paths: &[PathBuf]) -> Exit {
    let json = args.has("--json");
    let fail = |message: String| fail_as(json, 2, &message);
    let is_value = |v: &&str| !v.starts_with("--");
    let integer = |flag: &str, default: usize, least: i32| {
        if !args.has(flag) {
            return Ok(default);
        }
        let n = args.value(flag).and_then(|v| v.parse::<i32>().ok()).filter(|n| *n >= least);
        n.map_or_else(|| fail_as(json, 2, &format!("{flag} requires an integer of at least {least}")), |n| Ok(n as usize))
    };
    let replay = args.value("--replay").filter(is_value);
    if args.has("--replay") && replay.is_none() {
        return fail("--replay requires a JSON file path".into());
    }
    let queries: Vec<&str> = ["--reach", "--always"].into_iter().filter(|f| args.has(f)).collect();
    let query = match queries[..] {
        [] => None,
        [flag] if replay.is_none() => match args.value(flag).filter(is_value).filter(|v| !v.is_empty()) {
            Some(name) => Some((flag, name)),
            None => return fail(format!("{} requires a predicate name", &flag[2..])),
        },
        _ => return fail("Choose one of --reach, --always, or --replay".into()),
    };
    let limits = model::Limits {
        depth: integer("--depth", 5, 0)?,
        states: integer("--max-states", 200, 1)?,
        tuples: integer("--max-argument-tuples", 8, 1)?,
    };
    let plain = args.plain(&["--depth", "--max-states", "--max-argument-tuples", "--reach", "--always", "--replay"]);
    let Some(file) = plain.first() else { return fail("'model-check' requires a source file path".into()) };
    // Run the requested check even if one in the file fails.
    let input = Input { skip_model_checks: true, ..Input::new(Path::new(file), paths) };
    with_program(input, |e, result| {
        result.or_else(|errors| refuse(json, &errors).map_err(|_| 2))?;
        let name = machine_name(e, plain.get(1).copied());
        if let Some(path) = replay {
            let answer = std::fs::read_to_string(path)
                .map_err(|error| format!("Cannot read trace '{path}': {error}"))
                .and_then(|text| Json::parse(&text))
                .and_then(|trace| model::Step::read_trace(&trace))
                .and_then(|steps| e.replay_steps(name, &steps));
            let report = answer.or_else(|m| fail_as(json, 2, &m))?;
            say_report(json, "replay", true, report.json(), report.human());
            return Ok(());
        }
        let mode = match query {
            None => model::Mode::Safety,
            Some(("--reach", p)) => model::Mode::Reach(predicate(e, p)),
            Some((_, p)) => model::Mode::Always(predicate(e, p)),
        };
        let report = e.check_machine(name, mode, limits).or_else(|m| fail_as(json, 2, &m))?;
        say_report(json, "report", report.passed(), report.json(), report.human());
        match report.status {
            _ if report.passed() => Ok(()),
            model::Status::Incomplete => Err(2),
            _ => Err(1),
        }
    })
}

/// Up to a depth, or all states with `--exhaustive`.
fn graph(args: &Args, paths: &[PathBuf]) -> Exit {
    let json = args.has("--json");
    let fail = |message: &str| fail_as(json, 1, message);
    let exhaustive = args.has("--exhaustive");
    if exhaustive && args.has("--depth") {
        return fail("Choose either --depth or --exhaustive.");
    }
    let flags = ["--depth", "--max-states", "--mode", "--predicate"];
    for flag in args.0.iter().map(String::as_str).filter(|a| a.starts_with("--")) {
        let has_value = flags.contains(&flag);
        if !has_value && flag != "--json" && flag != "--exhaustive" {
            return fail(&format!("Unknown option {flag}"));
        }
        if args.0.iter().filter(|a| *a == flag).count() > 1 {
            return fail(&format!("Duplicate option {flag}"));
        }
        if has_value && args.value(flag).is_none_or(|v| v.starts_with("--")) {
            return fail(&format!("Missing value for {flag}"));
        }
    }
    let limit = |flag: &str, default: i32| match args.value(flag).map(str::parse::<i32>) {
        None => Ok(default),
        Some(Ok(n)) => Ok(n),
        Some(Err(_)) => fail_as(json, 1, &format!("Invalid integer for {flag}")),
    };
    let (depth, states) = (limit("--depth", 5)?, limit("--max-states", 200)?);
    let mode = args.value("--mode").unwrap_or("safety");
    let name = args.value("--predicate").filter(|p| !p.is_empty());
    let make: Option<fn(Term) -> graph::Mode> = match (mode, name) {
        ("safety", None) => None,
        ("always", Some(_)) => Some(graph::Mode::Always),
        ("reach", Some(_)) => Some(graph::Mode::Reach),
        ("step", Some(_)) => Some(graph::Mode::Step),
        _ => return fail("Use safety without a predicate, or always/reach/step with a predicate name."),
    };
    let plain = args.plain(&flags);
    if plain.is_empty() || plain.len() > 2 {
        return fail("Expected a file path and optional machine name.");
    }
    with_program(Input::new(Path::new(plain[0]), paths), |e, result| {
        result.or_else(|errors| refuse(json, &errors))?;
        if depth < 0 || states < 1 {
            return fail_as(json, 1, "Expected depth >= 0 and maxStates > 0.");
        }
        let mode = match (make, name) {
            (Some(make), Some(name)) => make(predicate(e, name)),
            _ => graph::Mode::Safety,
        };
        let machine = machine_name(e, plain.get(1).copied());
        let report = e.check_graph(machine, mode, (!exhaustive).then_some(depth as usize), states as usize);
        let report = report.or_else(|m| fail_as(json, 1, &m))?;
        say_report(json, "report", report.passed(), report.json(), report.human());
        if report.passed() { Ok(()) } else { Err(1) }
    })
}
