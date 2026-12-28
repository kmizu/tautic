//! Writes the run-time code of the library and the examples, altered copies of it, and what [`crate::recheck`] says about
//! each. `OwnedReplay.lean` compares this with the checker that is proved to be sound.

use crate::recheck::{Arg, Ctx, Exp, Flow, Program, Set, check, early, flow};
use crate::translate::translate;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::Path;
use tautic_backend::{own, prepare, report};
use tautic_elab::Elab;

/// The program in `file`, or nothing if the compiler refuses it.
fn program(file: &Path) -> Option<Program> {
    Elab::run(|e| {
        e.files.paths = vec!["stdlib".into()];
        e.check_program(file, None).ok()?;
        let (mut module, _) = tautic_erase::extract(e, &Default::default()).ok()?;
        let facts = tautic_erase::facts::facts(e, &module);
        e.reading(|session| {
            prepare::prepare(&mut module, &mut session.names, &facts);
            let mut checked = own::check(module, &mut session.names, &facts);
            report::problems(&checked, session, &facts)
                .is_empty()
                .then(|| translate(&mut checked, &session.names))
        })
    })
}

/// Replaces each function by its place in `used`, which has only the functions that `e` calls.
fn local(e: &Exp, used: &mut Vec<u32>) -> Exp {
    match e {
        Exp::Own(a, b) => {
            let a = local(a, used);
            Exp::Own(a.into(), local(b, used).into())
        }
        Exp::Free(x, b) => Exp::Free(*x, local(b, used).into()),
        Exp::Cases(x, first, bs) => Exp::Cases(
            *x,
            *first,
            bs.iter().map(|(n, b)| (*n, local(b, used))).collect(),
        ),
        Exp::Call(f, args) => {
            let at = used.iter().position(|g| g == f).unwrap_or_else(|| {
                used.push(*f);
                used.len() - 1
            });
            Exp::Call(at as u32, args.clone())
        }
        other => other.clone(),
    }
}

/// The numbers of constructors do not matter for moves.
fn plain(e: &Exp) -> Exp {
    match e {
        Exp::Con(_, args) => Exp::Con(0, args.clone()),
        Exp::Own(a, b) => Exp::Own(plain(a).into(), plain(b).into()),
        Exp::Free(x, b) => Exp::Free(*x, plain(b).into()),
        Exp::Cases(x, _, bs) => Exp::Cases(*x, 0, bs.iter().map(|(n, b)| (*n, plain(b))).collect()),
        other => other.clone(),
    }
}

/// Copies of `e` with one change that breaks a rule or keeps it, at most `most`.
fn altered(e: &Exp, most: usize) -> Vec<Exp> {
    let mut all = match e {
        Exp::Move(x) => vec![Exp::Clone(*x), Exp::Move(x + 1)],
        Exp::Clone(x) => vec![Exp::Move(*x), Exp::Clone(x + 1)],
        Exp::Copy(x) => vec![Exp::Move(*x), Exp::Copy(x + 1)],
        Exp::Op(k, xs) if !xs.is_empty() => {
            let mut xs = xs.clone();
            xs[0] += 1;
            vec![Exp::Op(*k, xs)]
        }
        Exp::Con(c, args) => altered_args(args).map(|a| Exp::Con(*c, a)).collect(),
        Exp::Call(f, args) => altered_args(args).map(|a| Exp::Call(*f, a)).collect(),
        Exp::Own(a, b) => {
            let mut all: Vec<Exp> = altered(a, most)
                .into_iter()
                .map(|a| Exp::Own(a.into(), b.clone()))
                .collect();
            all.extend(
                altered(b, most - all.len())
                    .into_iter()
                    .map(|b| Exp::Own(a.clone(), b.into())),
            );
            all
        }
        Exp::Free(x, b) => {
            let mut all = vec![
                (**b).clone(),
                Exp::Free(x + 1, b.clone()),
                Exp::Free(*x, Exp::Free(*x, b.clone()).into()),
            ];
            all.extend(
                altered(b, most)
                    .into_iter()
                    .map(|b| Exp::Free(*x, b.into())),
            );
            all
        }
        Exp::Cases(x, first, bs) => {
            let mut all = vec![Exp::Cases(x + 1, *first, bs.clone())];
            for (i, (n, b)) in bs.iter().enumerate() {
                for b in altered(b, most.saturating_sub(all.len())) {
                    let mut bs = bs.clone();
                    bs[i] = (*n, b);
                    all.push(Exp::Cases(*x, *first, bs));
                }
            }
            all
        }
        _ => vec![],
    };
    all.truncate(most);
    all
}

fn altered_args(args: &[Arg]) -> impl Iterator<Item = Vec<Arg>> {
    args.iter().enumerate().flat_map(move |(i, a)| {
        let others = match *a {
            Arg::Move(x) => vec![Arg::Lend(x), Arg::Copy(x), Arg::Move(x + 1)],
            Arg::Lend(x) => vec![Arg::Move(x), Arg::Lend(x + 1)],
            Arg::Copy(x) => vec![Arg::Move(x), Arg::Copy(x + 1)],
            Arg::Word(_) => vec![Arg::Move(0)],
        };
        others.into_iter().map(move |a| {
            let mut args = args.to_vec();
            args[i] = a;
            args
        })
    })
}

/// How many values the code frees before a last call.
fn frees(e: &Exp) -> usize {
    match e {
        Exp::Free(_, b) => 1 + frees(b),
        Exp::Own(_, b) => frees(b),
        Exp::Cases(_, _, bs) => bs.iter().map(|b| frees(&b.1)).sum(),
        _ => 0,
    }
}

fn constructors(e: &Exp, out: &mut BTreeSet<u32>) {
    match e {
        Exp::Con(c, _) => drop(out.insert(*c)),
        Exp::Own(a, b) => {
            constructors(a, out);
            constructors(b, out);
        }
        Exp::Free(_, b) => constructors(b, out),
        Exp::Cases(_, first, bs) => {
            out.extend(*first..*first + bs.len() as u32);
            bs.iter().for_each(|b| constructors(&b.1, out));
        }
        _ => {}
    }
}

fn numbers<'a>(ns: impl IntoIterator<Item = &'a u32>) -> String {
    ns.into_iter()
        .map(u32::to_string)
        .collect::<Vec<_>>()
        .join(".")
}

fn show(e: &Exp, out: &mut Vec<String>) {
    let mut put =
        |parts: &[&dyn std::fmt::Display]| out.extend(parts.iter().map(|p| p.to_string()));
    match e {
        Exp::Word(n) => put(&[&"W", n]),
        Exp::Copy(x) => put(&[&"C", x]),
        Exp::Move(x) => put(&[&"M", x]),
        Exp::Clone(x) => put(&[&"D", x]),
        Exp::Op(k, xs) => {
            put(&[&"O", k, &xs.len()]);
            xs.iter().for_each(|x| put(&[x]));
        }
        Exp::Con(c, args) | Exp::Call(c, args) => {
            put(&[
                if matches!(e, Exp::Con(..)) {
                    &"K"
                } else {
                    &"F"
                },
                c,
                &args.len(),
            ]);
            args.iter().for_each(|a| match a {
                Arg::Word(n) => put(&[&"w", n]),
                Arg::Copy(x) => put(&[&"c", x]),
                Arg::Move(x) => put(&[&"m", x]),
                Arg::Lend(x) => put(&[&"l", x]),
            });
        }
        Exp::Own(a, b) => {
            put(&[&"B"]);
            show(a, out);
            show(b, out);
        }
        Exp::Free(x, b) => {
            put(&[&"E", x]);
            show(b, out);
        }
        Exp::Cases(x, first, bs) => {
            put(&[&"S", x, first, &bs.len()]);
            for (n, b) in bs {
                out.push(n.to_string());
                show(b, out);
            }
        }
        Exp::Fail => put(&[&"X"]),
        Exp::Lost => put(&[&"Y"]),
    }
}
fn shown(e: &Exp) -> String {
    let mut out = vec![];
    show(e, &mut out);
    out.join(" ")
}
fn flags(bs: &[bool]) -> String {
    std::iter::once('/')
        .chain(bs.iter().map(|b| if *b { '1' } else { '0' }))
        .collect()
}

/// The answer, the flags of the parameters, those of the called functions, and the code.
fn line(owned: &[bool], sig: &[Vec<bool>], e: &Exp) -> String {
    let answer = match check(sig, &Ctx::of(owned), vec![], e) {
        None => "no".into(),
        Some(moved) => {
            let places: BTreeSet<String> = moved
                .iter()
                .map(|(r, fs)| numbers(std::iter::once(r).chain(fs)))
                .collect();
            format!("yes,{}", places.into_iter().collect::<Vec<_>>().join(","))
        }
    };
    format!(
        "{answer}|{}|{}|{}",
        flags(owned),
        sig.iter().map(|s| flags(s)).collect::<String>(),
        shown(e)
    )
}

/// Where functions can go: the answer, the first function, the sets of the variables, those of the called functions (the
/// result first) and of the constructors, and the code.
fn flow_line(flow: &Flow, vars: &[Set], e: &Exp) -> String {
    let row = |sets: &mut dyn Iterator<Item = Set>| {
        sets.map(|s| format!(";{}", numbers(&*s)))
            .collect::<String>()
    };
    let mut fields = String::new();
    let owners: BTreeSet<u32> = flow.fields.keys().map(|k| k.0).collect();
    for c in owners {
        let last = flow
            .fields
            .range((c, 0)..=(c, u32::MAX))
            .next_back()
            .expect("a field")
            .0
            .1;
        fields += &format!("/{c}{}", row(&mut (0..=last).map(|i| flow.field(c, i))));
    }
    let mut called = String::new();
    for f in flow.results.keys() {
        let count = flow
            .params
            .range((*f, 0)..=(*f, u32::MAX))
            .next_back()
            .map_or(0, |p| p.0.1 + 1);
        called += &format!(
            "/{}",
            row(&mut std::iter::once(flow.result(*f)).chain((0..count).map(|i| flow.param(*f, i))))
        );
    }
    let answer = flow
        .check(vars, e)
        .map_or("no".into(), |s| format!("yes,{}", numbers(&*s)));
    // The file has the innermost variable first.
    let vars = row(&mut vars.iter().rev().cloned());
    format!(
        "{answer}|{}|{vars}|{called}|{fields}|{}",
        flow.first,
        shown(e)
    )
}

/// Copies of `flow` that lack one function in one set.
fn smaller(flow: &Flow) -> Vec<Flow> {
    fn without<K: Ord + Clone>(table: &BTreeMap<K, Set>) -> Vec<BTreeMap<K, Set>> {
        let one = |(k, s): (&K, &Set)| {
            let rest = s.iter().skip(1).copied().collect::<BTreeSet<u32>>();
            let mut table = table.clone();
            table.insert(k.clone(), rest.into());
            table
        };
        table
            .iter()
            .filter(|(_, s)| !s.is_empty())
            .map(one)
            .collect()
    }
    let mut all: Vec<Flow> = without(&flow.params)
        .into_iter()
        .map(|params| Flow {
            params,
            ..flow.clone()
        })
        .collect();
    all.extend(without(&flow.fields).into_iter().map(|fields| Flow {
        fields,
        ..flow.clone()
    }));
    all.extend(without(&flow.results).into_iter().map(|results| Flow {
        results,
        ..flow.clone()
    }));
    all
}

#[derive(Default)]
struct Lines {
    all: Vec<String>,
    seen: HashSet<String>,
}
impl Lines {
    fn add(&mut self, line: String) -> bool {
        let new = self.seen.insert(line.clone());
        if new {
            self.all.push(line);
        }
        new
    }
}

pub fn write(out: &Path) -> Result<(), String> {
    let mut files = vec![];
    for dir in ["stdlib", "examples"] {
        let all = std::fs::read_dir(dir).map_err(|e| format!("{dir}: {e}"))?;
        files.extend(
            all.filter_map(|f| f.ok())
                .map(|f| f.path())
                .filter(|f| f.extension().is_some_and(|e| e == "taut")),
        );
    }
    files.sort();
    let mut lines = Lines::default();
    let (mut outside, mut covered, mut freed, mut programs) =
        (BTreeSet::new(), BTreeSet::new(), 0, 0);
    let (mut once, mut spent) = (0, 0);
    for file in files {
        let Some(late) = program(&file) else { continue };
        programs += 1;
        once += late.once;
        spent += late
            .defs
            .iter()
            .filter(|d| d.name.starts_with("call once"))
            .count();
        covered.extend(
            late.defs
                .iter()
                .map(|d| d.name.clone())
                .filter(|n| !n.contains(' ')),
        );
        // The variables are freed at the end of their scope, and once more before the last call where possible.
        for (p, is_early) in [(&late, false), (&early(&late), true)] {
            let rejected = p.rejected();
            if !rejected.is_empty() {
                return Err(format!(
                    "{}: the second check rejects {}",
                    file.display(),
                    rejected.join(", ")
                ));
            }
            if p.unknown > 0 {
                return Err(format!(
                    "{}: {} function values are not covered",
                    file.display(),
                    p.unknown
                ));
            }
            outside.extend(p.outside.iter().cloned());
            freed += p.defs.iter().map(|d| frees(&d.body)).sum::<usize>();
            add_lines(p, is_early, &mut lines);
        }
    }
    std::fs::write(out, lines.all.join("\n") + "\n").map_err(|e| e.to_string())?;
    if !outside.is_empty() {
        println!(
            "Not covered: {}",
            outside.iter().cloned().collect::<Vec<_>>().join(", ")
        );
    }
    println!(
        "Wrote {} pieces of run-time code from {programs} programs; {} definitions covered, {} not; {once} function values \
         run once; {spent} kinds of last calls; {freed} values freed before a last call",
        lines.all.len(),
        covered.len(),
        outside.len()
    );
    Ok(())
}

fn add_lines(p: &Program, is_early: bool, lines: &mut Lines) {
    let sets = flow(p);
    for d in &p.defs {
        let mut used = vec![];
        let code = local(&d.body, &mut used);
        let e = plain(&code);
        let sig: Vec<Vec<bool>> = used.iter().map(|f| p.sig[*f as usize].clone()).collect();
        // The same for the sets, which matter only where functions occur.
        let mut near = BTreeSet::new();
        constructors(&code, &mut near);
        let numbered = || (0u32..).zip(used.iter().copied());
        let here = Flow {
            first: sets.first,
            params: numbered()
                .flat_map(|(k, f)| {
                    sets.params
                        .range((f, 0)..=(f, u32::MAX))
                        .map(move |((_, i), s)| ((k, *i), s.clone()))
                })
                .collect(),
            results: numbered().map(|(k, f)| (k, sets.result(f))).collect(),
            fields: sets
                .fields
                .iter()
                .filter(|(k, _)| near.contains(&k.0))
                .map(|(k, s)| (*k, s.clone()))
                .collect(),
        };
        let vars = sets.of_params(d);
        let matters = vars
            .iter()
            .chain(here.params.values())
            .chain(here.fields.values())
            .any(|s| !s.is_empty());
        if !is_early && matters && lines.add(flow_line(&here, &vars, &code)) {
            for f in smaller(&here).iter().take(2) {
                lines.add(flow_line(f, &vars, &code));
            }
        }
        // A definition that only finds the function to call has the same branch many times.
        if lines.add(line(&d.owned, &sig, &e)) && !d.generated() {
            for e in altered(&e, 12) {
                lines.add(line(&d.owned, &sig, &e));
            }
        }
    }
}
