//! Answers the questions of `verification/lean/Replay.lean` with the kernel, and compares the answers with those of Lean.

use crate::terms::*;
use num_bigint::BigInt;
use std::collections::BTreeSet;
use std::path::Path;
use tautic_kernel::check::Flags;
use tautic_kernel::term::{Level, PROP, Tag, Term, op};
use tautic_kernel::{Error, Kernel};

type Answer = Result<String, String>;
type Outcome = Result<bool, String>;

fn number<N: std::str::FromStr>(s: &str) -> Result<N, String> {
    s.parse().map_err(|_| format!("Not a number: {s}"))
}
fn sort(s: &str) -> Result<Level, String> {
    if s == "P" {
        Ok(PROP)
    } else {
        Ok(level(number(s)?))
    }
}
fn code(l: Level) -> String {
    if l == PROP {
        "P".into()
    } else {
        (l - level(0)).to_string()
    }
}
/// Whether the kernel accepts something. That it gave up is no answer.
fn accepted<A>(result: Result<A, Error>) -> Outcome {
    match result {
        Ok(_) => Ok(true),
        Err(e) if e.code == "K099" => Err(e.message),
        Err(_) => Ok(false),
    }
}

fn bot() -> T {
    ind("False")
}
fn equality(ctors: Vec<(String, Vec<T>, Vec<T>)>) -> Data {
    let d = Data::new("Eq", PROP, [])
        .params([universe(0), var(0)])
        .indices([var(1)]);
    Data { ctors, ..d }
}
fn refl(name: &str) -> (String, Vec<T>, Vec<T>) {
    (name.into(), vec![], vec![var(0)])
}
fn eq(ty: T, l: T, r: T) -> T {
    app(ind("Eq"), [ty, l, r])
}
fn le(l: T, r: T) -> T {
    eq(ind("Bool"), op(op::LE, [l, r]), ctor("Bool", "True"))
}
fn base(k: &mut Kernel) -> Result<(), String> {
    Data::new("False", PROP, []).declare(k)
}
fn arithmetic(k: &mut Kernel) -> Result<(), String> {
    base(k)?;
    equality(vec![refl("Refl")]).declare(k)?;
    Data::new("Bool", level(0), [maker("True", []), maker("False", [])]).declare(k)
}
fn conjunction() -> Data {
    Data::new("And", PROP, [maker("Intro", [var(1), var(1)])]).params([prop(), prop()])
}

/// Whether `t` has a type where the variables have the types `locals`.
fn has_type(k: &mut Kernel, locals: &[T], t: T) -> Outcome {
    let locals: Vec<_> = locals.iter().map(|t| (t.build(k), None)).collect();
    let t = t.build(k);
    accepted(k.infer_term(&locals, t))
}
fn proves(k: &mut Kernel, locals: &[T], t: T, goal: T) -> Outcome {
    let locals: Vec<_> = locals.iter().map(|t| (t.build(k), None)).collect();
    let (t, goal) = (t.build(k), goal.build(k));
    accepted(k.check_term(&locals, t, goal))
}

fn linear(
    k: &mut Kernel,
    equal: bool,
    w: BigInt,
    b: BigInt,
    a: BigInt,
    target: usize,
    second: bool,
) -> Outcome {
    arithmetic(k)?;
    let h = if equal {
        eq(T::IntType, var(0), int(b))
    } else {
        le(var(0), int(b))
    };
    let goal = eq(T::IntType, var(1), int(a.clone()));
    let target = [le(var(1), int(a)), goal.clone(), pi(goal, bot()), bot()][target].clone();
    let other = if second {
        vec![(var(0), -w.clone())]
    } else {
        vec![]
    };
    let cert = T::Farkas(target.clone().into(), vec![(var(0), w)], other);
    proves(k, &[T::IntType, h], cert, target)
}

fn product(k: &mut Kernel, [s, t, w, u, c]: [BigInt; 5]) -> Outcome {
    arithmetic(k)?;
    conjunction().declare(k)?;
    let times = |a, b| op(op::MUL, [a, b]);
    let bounds = app(
        ind("And"),
        [
            le(times(int(s), var(1)), int(0)),
            le(times(int(t), var(0)), int(0)),
        ],
    );
    let goal = le(times(int(u), times(var(1), var(2))), int(c));
    proves(
        k,
        &[T::IntType, T::IntType, bounds],
        farkas(goal.clone(), vec![(var(0), w)]),
        goal,
    )
}

fn comparison(k: &mut Kernel, factor: BigInt, c: BigInt, which: usize, expected: bool) -> Outcome {
    arithmetic(k)?;
    let a = op(
        op::NEG,
        [op(
            op::ADD,
            [op(op::MUL, [var(0), int(factor.clone())]), int(1)],
        )],
    );
    let b = op(op::SUB, [op(op::MUL, [int(-factor), var(0)]), int(c)]);
    let test = op([op::LE, op::LT, op::EQ][which], [a, b]);
    let target = eq(
        ind("Bool"),
        test,
        ctor("Bool", if expected { "True" } else { "False" }),
    );
    proves(k, &[T::IntType], farkas(target.clone(), vec![]), target)
}

fn logic(k: &mut Kernel, [i, j, body, goal]: [usize; 4]) -> Outcome {
    base(k)?;
    Data::new("P", PROP, []).declare(k)?;
    Data::new("Q", PROP, []).declare(k)?;
    conjunction().declare(k)?;
    Data::new("Or", PROP, [maker("L", [var(1)]), maker("R", [var(0)])])
        .params([prop(), prop()])
        .declare(k)?;
    let all = [bot(), ind("P"), ind("Q"), pi(ind("P"), bot())];
    let (a, b) = (all[i].clone(), all[j].clone());
    let of = |f: &str, x: &T, y: &T| app(ind(f), [x.clone(), y.clone()]);
    let (and, or, swapped, swapped_and) = (
        of("And", &a, &b),
        of("Or", &a, &b),
        of("Or", &b, &a),
        of("And", &b, &a),
    );
    let ab = [a.clone(), b.clone()];
    let split = |t: T, left: T, right: T| {
        lam(
            or.clone(),
            cases(
                "Or",
                &ab,
                lam(or.clone(), t),
                var(0),
                [case("L", 1, left), case("R", 1, right)],
            ),
        )
    };
    let injected = |c: &str| app(ctor("Or", c), [b.clone(), a.clone(), var(0)]);
    let fun = |t: T| lam(a.clone(), t);
    let body = match body {
        0 => fun(var(0)),
        1 => fun(var(1)),
        2 => fun(let_(b.clone(), var(0), var(0))),
        3 => fun(app(lam(b.clone(), var(0)), [var(0)])),
        4 => fun(cases("False", &[], lam(bot(), b.clone()), var(0), [])),
        5 => {
            let pair = app(ctor("And", "Intro"), [b.clone(), a.clone(), var(0), var(1)]);
            lam(
                and.clone(),
                cases(
                    "And",
                    &ab,
                    lam(and.clone(), swapped_and.clone()),
                    var(0),
                    [case("Intro", 2, pair)],
                ),
            )
        }
        6 => split(swapped.clone(), injected("R"), injected("L")),
        7 => split(a.clone(), var(0), var(0)),
        _ => return Err("No such proof".into()),
    };
    let goal = [
        bot(),
        pi(a.clone(), b),
        pi(and, swapped_and),
        pi(or.clone(), swapped),
        pi(or.clone(), a.clone()),
    ][goal]
        .clone();
    let (body, goal, name) = (body.build(k), goal.build(k), k.names.id("proof"));
    let ok = accepted(k.check_def(
        name,
        goal,
        body,
        Flags {
            property: true,
            ..Flags::default()
        },
    ))?;
    if ok {
        let told = |e: Error| e.message;
        let normal = k.normalize(&[], body).map_err(told)?;
        k.check_term(&[], normal, goal)
            .map_err(|e| format!("Normalization lost the type of a proof: {}", e.message))?;
        let again = k.normalize(&[], normal).map_err(told)?;
        if !k.terms.same(normal, again) {
            return Err("A normal form is not normal".into());
        }
    }
    Ok(ok)
}

fn coverage(k: &mut Kernel, n: u32, m: u32, variant: usize) -> Outcome {
    base(k)?;
    let ctors = (0..n)
        .map(|i| (i.to_string(), vec![T::IntType; i as usize % 2], vec![]))
        .collect();
    Data {
        ctors,
        ..Data::new("D", level(0), [])
    }
    .declare(k)?;
    let mut branches: Vec<Case> = (0..m)
        .map(|i| case(&i.to_string(), i % 2, int(0)))
        .collect();
    match variant {
        0 => {}
        1 => branches.reverse(),
        2 => branches.iter_mut().for_each(|b| b.1 = 1 - b.1),
        3 => branches.iter_mut().for_each(|b| b.0 = "0".into()),
        _ => return Err("No such variant".into()),
    }
    has_type(
        k,
        &[ind("D")],
        cases("D", &[], lam(ind("D"), T::IntType), var(0), branches),
    )
}

fn elimination(k: &mut Kernel, n: u32, form: u32) -> Outcome {
    base(k)?;
    let indexed = form == 1;
    let field = if form == 0 { bot() } else { T::IntType };
    let index = |t: T| if indexed { vec![t] } else { vec![] };
    let ctors = (0..n)
        .map(|i| (i.to_string(), vec![field.clone()], index(var(0))))
        .collect();
    Data {
        indices: index(T::IntType),
        ctors,
        ..Data::new("D", PROP, [])
    }
    .declare(k)?;
    let (scrutinee, motive) = if indexed {
        (
            app(ind("D"), [int(0)]),
            lam(T::IntType, lam(app(ind("D"), [var(0)]), T::IntType)),
        )
    } else {
        (ind("D"), lam(ind("D"), T::IntType))
    };
    has_type(
        k,
        &[scrutinee],
        cases(
            "D",
            &[],
            motive,
            var(0),
            (0..n).map(|i| case(&i.to_string(), 1, int(0))),
        ),
    )
}

fn recursion(k: &mut Kernel, path: usize, index: u32) -> Outcome {
    base(k)?;
    let nat = || ind("N");
    let zero = || ctor("N", "O");
    Data::new("N", level(0), [maker("O", []), maker("S", [nat()])]).declare(k)?;
    let split = |o: T, s: T| {
        cases(
            "N",
            &[],
            lam(nat(), nat()),
            var(0),
            [case("O", 0, o), case("S", 1, s)],
        )
    };
    // In the branch of the successor, the predecessor is 0, the argument 1 and the function itself 2 + index.
    let own = |i: u32, arg: T| app(var(i + index), [arg]);
    let call = match path {
        0 => own(2, var(1)),
        1 => own(2, var(0)),
        2 => let_(nat(), var(0), own(3, var(0))),
        3 => own(2, zero()),
        4 => own(2, split(var(0), var(1))),
        5 => own(2, split(var(0), var(2))),
        6 => own(2, split(var(0), zero())),
        _ => return Err("No such path".into()),
    };
    let ty = (0..=index).fold(nat(), |t, _| pi(nat(), t));
    let body = (0..=index).fold(split(zero(), call), |t, _| lam(nat(), t));
    let (ty, body) = (ty.build(k), body.build(k));
    accepted(k.terminates(&[(index, ty, body)]))
}

/// The motive depends on the index: the proof of the branch must have the type `Eq[BigInt, index](index)`, with the index
/// chosen from the fields.
fn indexed(k: &mut Kernel, n: u32, i: u32) -> Answer {
    arithmetic(k)?;
    let ctors = vec![("mk".into(), vec![T::IntType; n as usize], vec![var(i)])];
    Data {
        ctors,
        ..Data::new("Indexed", level(0), [])
    }
    .params([universe(0)])
    .indices([T::IntType])
    .declare(k)?;
    let scrutinee = (0..n).fold(app(ctor("Indexed", "mk"), [T::IntType]), |t, j| {
        app(t, [int(j)])
    });
    let of = app(ind("Indexed"), [T::IntType, var(0)]);
    let motive = lam(T::IntType, lam(of, eq(T::IntType, var(1), var(1))));
    let body = app(ctor("Eq", "Refl"), [T::IntType, var(i)]);
    let t = cases(
        "Indexed",
        &[T::IntType],
        motive,
        scrutinee,
        [case("mk", n, body)],
    )
    .build(k);
    let told = |e: Error| e.message;
    let ty = k.infer_term(&[], t).map_err(told)?;
    let result = k.normalize(&[], t).map_err(told)?;
    k.check_term(&[], result, ty).map_err(told)?;
    let (head, args) = k.terms.split_apps(result);
    let proof = ctor("Eq", "Refl").build(k);
    match args[..] {
        [ty, value]
            if k.terms.same(head, proof)
                && k.terms.node(ty).tag == Tag::IntType
                && k.terms.node(value).tag == Tag::Int =>
        {
            Ok(k.terms.int_value(value).to_string())
        }
        _ => Err("Unexpected result of a match".into()),
    }
}

fn positive(k: &mut Kernel, domains: u32, leaf: usize) -> Outcome {
    base(k)?;
    let of = |f: &str| app(ind(f), [ind("D")]);
    let tree = |i| app(ind("Tree"), [var(i)]);
    let nested = [
        Data::new(
            "Tree",
            level(0),
            [maker("Leaf", []), maker("Node", [var(0), tree(1), tree(2)])],
        )
        .params([universe(0)]),
        Data::new("Neg", level(0), [maker("C", [pi(var(0), T::IntType)])]).params([universe(0)]),
        Data::new("At", level(0), [])
            .params([universe(0)])
            .indices([var(0)]),
    ];
    for d in nested {
        d.declare(k)?;
    }
    // Neg has its parameter to the left of an arrow, and the index of At has the type D.
    let leaves = [
        T::IntType,
        of("F"),
        ind("D"),
        of("D"),
        of("Tree"),
        of("Neg"),
        app(ind("At"), [ind("D"), int(0)]),
    ];
    let leaf = leaves[leaf].clone();
    let ty = (0..6).fold(leaf, |t, i| {
        pi(
            if domains & 1 << i != 0 {
                ind("D")
            } else {
                T::IntType
            },
            t,
        )
    });
    let d = Data::new("D", level(0), [maker("C", [ty])]).build(k);
    accepted(k.is_positive(&[d]))
}

fn universe_of(k: &mut Kernel, locals: &[T], t: T) -> Result<Level, Error> {
    let locals: Vec<_> = locals.iter().map(|t| (t.build(k), None)).collect();
    let t = t.build(k);
    let ty = k.infer_term(&locals, t)?;
    let n = k.terms.node(ty);
    assert!(n.tag == Tag::Sort, "the type of a type is a universe");
    Ok(n.a)
}

fn evaluate(k: &mut Kernel, row: &[&str]) -> Answer {
    let all = |s: &[&str]| {
        s.iter()
            .map(|s| number(s))
            .collect::<Result<Vec<usize>, String>>()
    };
    let big = |s: &str| number::<BigInt>(s);
    let yes = |s: &str| s == "true";
    let outcome = match *row {
        ["succ", a] => {
            return match universe_of(k, &[], T::Sort(sort(a)?)) {
                Ok(l) => Ok(code(l)),
                Err(e) if e.code == "K002" => Ok("reject".into()),
                Err(e) => Err(e.message),
            };
        }
        ["pi", a, b] => {
            // The universe of a function type between variables that stand for types.
            let types = [T::Sort(sort(a)?), T::Sort(sort(b)?)];
            return universe_of(k, &types, pi(var(1), var(1)))
                .map(code)
                .map_err(|e| e.message);
        }
        ["leq", a, b] => {
            let ctx = k.ask(&[]);
            let (a, b) = (k.heap.sort(sort(a)?), k.heap.sort(sort(b)?));
            k.is_subtype(ctx.depth, a, b).map_err(|e| e.message)
        }
        ["field", a, b] => {
            base(k)?;
            let field = match b {
                "P" => bot(),
                "0" => T::IntType,
                b => universe(number::<u32>(b)? - 1),
            };
            let d = Data::new("D", sort(a)?, [maker("C", [field])]).build(k);
            accepted(k.check_inductives(&[d]))
        }
        ["match", n, m, v] => coverage(k, number(n)?, number(m)?, number(v)?),
        ["elim", n, form] => elimination(k, number(n)?, number(form)?),
        ["positive", domains, leaf] => positive(k, number(domains)?, number(leaf)?),
        ["fix", path, i] => recursion(k, number(path)?, number(i)?),
        ["iota", n, i] => return indexed(k, number(n)?, number(i)?),
        ["inst", i, count, inner] => {
            let args: Vec<Term> = (0..number::<u32>(count)?)
                .map(|j| k.terms.var(j * 10))
                .collect();
            let t = k.terms.var(number(i)?);
            let t = k.terms.instantiate(t, &args, number(inner)?);
            let n = k.terms.node(t);
            return if n.tag == Tag::Var {
                Ok(n.a.to_string())
            } else {
                Err("Expected a variable".into())
            };
        }
        ["bool", which, s] => {
            base(k)?;
            let (yes, no) = (maker("True", []), maker("False", []));
            let ctors = match number::<usize>(which)? {
                0 => vec![],
                1 => vec![yes],
                2 => vec![no],
                3 => vec![yes, no],
                4 => vec![no, yes],
                5 => vec![yes, maker("False", [bot()])],
                6 => vec![yes, no, maker("Extra", [])],
                _ => return Err("No such type".into()),
            };
            Data {
                ctors,
                ..Data::new("Bool", sort(s)?, [])
            }
            .declare(k)?;
            has_type(k, &[], op(op::EQ, [int(0), int(0)]))
        }
        ["eq", which] => {
            base(k)?;
            let ctors = match number::<usize>(which)? {
                0 => vec![],
                1 => vec![refl("Refl")],
                2 => vec![("Any".into(), vec![var(1)], vec![var(0)])],
                3 => vec![refl("Refl"), refl("Other")],
                _ => return Err("No such type".into()),
            };
            equality(ctors).declare(k)?;
            has_type(k, &[], farkas(eq(T::IntType, int(0), int(0)), vec![]))
        }
        ["linear", e, w, b, a, target, second] => linear(
            k,
            yes(e),
            big(w)?,
            big(b)?,
            big(a)?,
            number(target)?,
            yes(second),
        ),
        ["cmp", factor, c, which, expected] => {
            comparison(k, big(factor)?, big(c)?, number(which)?, yes(expected))
        }
        ["prod", s, t, w, u, c] => product(k, [big(s)?, big(t)?, big(w)?, big(u)?, big(c)?]),
        ["logic", ..] => logic(
            k,
            all(&row[1..])?
                .try_into()
                .map_err(|_| "Expected four numbers")?,
        ),
        _ => Err("Unknown question".into()),
    };
    outcome.map(|b| b.to_string())
}

/// How many questions Lean asks.
const QUESTIONS: usize = 4734;

pub fn compare(k: &mut Kernel, file: &Path) -> Result<(), String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut lines: Vec<&str> = text.lines().collect();
    if lines.pop() != Some("end") {
        return Err("The questions of Lean are not complete".into());
    }
    let (mut seen, mut families) = (BTreeSet::new(), BTreeSet::new());
    for line in &lines {
        let row: Vec<&str> = line.split(' ').collect();
        let (expected, question) = row.split_last().ok_or("An empty line")?;
        if !seen.insert(question.to_vec()) {
            return Err(format!("Lean asked twice: {line}"));
        }
        families.insert(question[0]);
        let mark = k.env.mark();
        let answer = evaluate(k, question).map_err(|e| format!("{line}: {e}"))?;
        k.env.undo(mark);
        if answer != *expected {
            return Err(format!("Lean says '{line}', and the kernel says {answer}"));
        }
    }
    if lines.len() != QUESTIONS {
        return Err(format!("{} questions instead of {QUESTIONS}", lines.len()));
    }
    println!(
        "Lean and the kernel: {} equal decisions of {} kinds",
        lines.len(),
        families.len()
    );
    Ok(())
}
