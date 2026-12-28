//! Comparisons of calls and matches that wait for a variable, and what programs compute.
//!
//! The kernel computes later than the model in `Recursive.lean`, and takes several arguments at once. So the results are
//! the same, but not the numbers of steps, which are not compared.

use super::*;

const COUNTER: &str = "Counter";
/// Enough steps of the model for each of the programs here.
const FUEL: u32 = 160;

fn node(tag: &str, parts: Vec<String>) -> String {
    format!("(.node (.rigid ({tag})) {})", chain(parts))
}

/// The value `v` under `d` variables.
fn value(k: &mut Kernel, d: u32, v: Val) -> Res<String> {
    if let Some((head, fields)) = head_and_fields(k, v)? {
        let fields = fields
            .into_iter()
            .map(|v| value(k, d, v))
            .collect::<Res<Vec<_>>>()?;
        return Ok(format!("(.node {head} {})", chain(fields)));
    }
    let (_, c) = k.force(v).map_err(told)?;
    if matches!(c.tag, V::Lam | V::Pi) {
        let body = opened_function(k, d, c)?;
        let body = value(k, d + 1, body)?;
        return Ok(if c.tag == V::Lam {
            node(".abstraction", vec![body])
        } else {
            node(".product", vec![value(k, d, Val(c.a))?, body])
        });
    }
    let (head, mut parts) = blocked(k, d, c)?;
    parts.insert(0, head);
    Ok(node(".neutral", parts))
}

/// The head of a blocked value, and what waits for it.
fn blocked(k: &mut Kernel, d: u32, c: Cell) -> Res<(String, Vec<String>)> {
    let within = |k: &mut Kernel, count: u32, t: Term| {
        let v = opened(k, d, count, c.b, t)?;
        value(k, d + count, v)
    };
    let head = match c.tag {
        V::Var if c.a < d => node(&format!(".variable {}", d - c.a - 1), vec![]),
        V::Fix => {
            let n = k.terms.node(Term(c.a));
            let parts = vec![within(k, 0, Term(n.b))?, within(k, 1, Term(n.c))?];
            node(&format!(".fix {}", n.a), parts)
        }
        V::Mutual => {
            let n = k.terms.node(Term(c.a));
            let mut members = vec![];
            for i in 0..n.c / 3 {
                let (at, ty, body) = k.terms.member(n, i);
                let parts = vec![within(k, 0, ty)?, within(k, n.c / 3, body)?];
                members.push(node(&format!(".member {at}"), parts));
            }
            node(&format!(".mutualFix {}", n.b), members)
        }
        tag => return Err(format!("Unexpected head: {tag:?}")),
    };
    let mut frames = vec![];
    for v in arguments(k, c) {
        frames.push(frame(k, d, v)?);
    }
    Ok((head, frames))
}

fn frame(k: &mut Kernel, d: u32, v: Val) -> Res<String> {
    let c = k.heap.cell(v);
    if c.tag != V::Match {
        return Ok(node(".apply", vec![value(k, d, v)?]));
    }
    let m = k.terms.match_parts(k.terms.node(Term(c.a)));
    let mut parts = vec![];
    for t in (0..m.num_params)
        .map(|i| k.terms.term_at(m.params + i))
        .chain([m.motive])
        .collect::<Vec<_>>()
    {
        let v = opened(k, d, 0, c.b, t)?;
        parts.push(value(k, d, v)?);
    }
    for i in 0..m.num_branches {
        let b = k.terms.branch(m, i);
        let body = opened(k, d, b.arity, c.b, b.body)?;
        let body = value(k, d + b.arity, body)?;
        parts.push(node(
            &format!(".branch {} {}", name(k, b.ctor), b.arity),
            vec![body],
        ));
    }
    Ok(node(
        &format!(".casesOnInd {} {}", name(k, m.ind), m.num_params),
        parts,
    ))
}

// The same for normal forms. This takes the outermost elimination off first, and does not look at values.

fn stack(k: &Kernel, t: Term) -> Res<(String, Vec<String>)> {
    let n = k.terms.node(t);
    Ok(match n.tag {
        Tag::App => {
            let (head, mut frames) = stack(k, Term(n.a))?;
            frames.push(node(".apply", vec![term(k, Term(n.b))?]));
            (head, frames)
        }
        Tag::Match => {
            let m = k.terms.match_parts(n);
            let (head, mut frames) = stack(k, m.scrutinee)?;
            let mut parts = vec![];
            for i in 0..m.num_params {
                parts.push(term(k, k.terms.term_at(m.params + i))?);
            }
            parts.push(term(k, m.motive)?);
            for i in 0..m.num_branches {
                let b = k.terms.branch(m, i);
                parts.push(node(
                    &format!(".branch {} {}", name(k, b.ctor), b.arity),
                    vec![term(k, b.body)?],
                ));
            }
            frames.push(node(
                &format!(".casesOnInd {} {}", name(k, m.ind), m.num_params),
                parts,
            ));
            (head, frames)
        }
        Tag::Var => (node(&format!(".variable {}", n.a), vec![]), vec![]),
        Tag::Fix => (
            node(
                &format!(".fix {}", n.a),
                vec![term(k, Term(n.b))?, term(k, Term(n.c))?],
            ),
            vec![],
        ),
        Tag::Mutual => {
            let mut members = vec![];
            for i in 0..n.c / 3 {
                let (at, ty, body) = k.terms.member(n, i);
                members.push(node(
                    &format!(".member {at}"),
                    vec![term(k, ty)?, term(k, body)?],
                ));
            }
            (node(&format!(".mutualFix {}", n.b), members), vec![])
        }
        tag => return Err(format!("Not the normal form of a blocked value: {tag:?}")),
    })
}

fn term(k: &Kernel, t: Term) -> Res<String> {
    let n = k.terms.node(t);
    match n.tag {
        Tag::Lam => return Ok(node(".abstraction", vec![term(k, Term(n.b))?])),
        Tag::Pi => {
            return Ok(node(
                ".product",
                vec![term(k, Term(n.a))?, term(k, Term(n.b))?],
            ));
        }
        _ => {}
    }
    let (head, args) = k.terms.split_apps(t);
    let head = k.terms.node(head);
    let head = match head.tag {
        Tag::Ind => format!("(.ind {})", name(k, head.a)),
        Tag::Ctor => format!("(.ctor {} {})", name(k, head.a), name(k, head.b)),
        _ => {
            let (head, mut frames) = stack(k, t)?;
            frames.insert(0, head);
            return Ok(node(".neutral", frames));
        }
    };
    let args = args
        .into_iter()
        .map(|t| term(k, t))
        .collect::<Res<Vec<_>>>()?;
    Ok(format!("(.node {head} {})", chain(args)))
}

/// A program, before anything is computed.
fn expr(k: &Kernel, t: Term) -> Res<String> {
    let n = k.terms.node(t);
    let of = |i: u32| expr(k, Term(i));
    let functions = |all: Vec<(u32, Term, Term)>| -> Res<String> {
        let all = all
            .into_iter()
            .map(|(at, ty, body)| Ok(format!("({at}, {}, {})", expr(k, ty)?, expr(k, body)?)));
        Ok(list(all.collect::<Res<Vec<_>>>()?))
    };
    Ok(match n.tag {
        Tag::Ind => format!("(.ind {})", name(k, n.a)),
        Tag::Ctor => format!("(.ctor {} {})", name(k, n.a), name(k, n.b)),
        Tag::Var => format!("(.var {})", n.a),
        Tag::Pi | Tag::Lam => format!("(.binder {} {} {})", n.tag == Tag::Pi, of(n.a)?, of(n.b)?),
        Tag::App => format!("(.app {} {})", of(n.a)?, of(n.b)?),
        Tag::Let => format!("(.letE {} {})", of(n.b)?, of(n.c)?),
        Tag::Match => {
            let m = k.terms.match_parts(n);
            let params = (0..m.num_params)
                .map(|i| expr(k, k.terms.term_at(m.params + i)))
                .collect::<Res<Vec<_>>>()?;
            let branches = (0..m.num_branches).map(|i| k.terms.branch(m, i));
            let branches = branches.map(|b| {
                Ok(format!(
                    "({}, {}, {})",
                    name(k, b.ctor),
                    b.arity,
                    expr(k, b.body)?
                ))
            });
            let (params, branches) = (list(params), list(branches.collect::<Res<Vec<_>>>()?));
            let (motive, scrutinee) = (expr(k, m.motive)?, expr(k, m.scrutinee)?);
            format!(
                "(.matchE {} {} {params} {motive} {scrutinee} {branches})",
                name(k, m.ind),
                m.num_params
            )
        }
        Tag::Fix => format!(
            "(.block false 0 {})",
            functions(vec![(n.a, Term(n.b), Term(n.c))])?
        ),
        Tag::Mutual => format!(
            "(.block true {} {})",
            n.b,
            functions((0..n.c / 3).map(|i| k.terms.member(n, i)).collect())?
        ),
        tag => return Err(format!("Unexpected part of a program: {tag:?}")),
    })
}

/// A value without variables and functions.
fn result(k: &mut Kernel, v: Val) -> Res<String> {
    let (_, c) = k.force(v).map_err(told)?;
    ensure(c.tag == V::Ctor, || {
        format!("Unexpected result: {:?}", c.tag)
    })?;
    let fields = arguments(k, c)
        .into_iter()
        .map(|v| result(k, v))
        .collect::<Res<Vec<_>>>()?;
    Ok(format!(
        "(.ctor {} {} {})",
        name(k, c.a),
        name(k, c.b),
        list(fields)
    ))
}

fn nat() -> T {
    ind(COUNTER)
}
fn zero() -> T {
    ctor(COUNTER, "Zero")
}
fn succ(n: T) -> T {
    app(ctor(COUNTER, "Succ"), [n])
}
fn pair() -> T {
    ind("Duo")
}

pub fn emit(o: &mut Observer) -> Res<()> {
    let mark = o.k.env.mark();
    Data::new(
        "Counter",
        level(0),
        [maker("Zero", []), maker("Succ", [nat()])],
    )
    .declare(o.k)?;
    Data::new("Duo", level(0), [maker("Make", [nat(), nat()])]).declare(o.k)?;
    let project = |i, first| {
        let body = case("Make", 2, var(i));
        cases("Duo", &[], lam(pair(), nat()), var(1), [body]).named([first, "right"])
    };
    let ty = || pi(nat(), nat());
    let walk = |own, base: T| {
        let branches = [
            case("Zero", 0, base),
            case("Succ", 1, app(var(own), [var(0)])),
        ];
        lam(
            nat(),
            cases(COUNTER, &[], lam(nat(), nat()), var(0), branches),
        )
    };
    let count = |name, base: T| app(fix(0, ty(), walk(2, base)).named([name]), [var(0)]);
    let mutual = |i, base: T| {
        app(
            T::Mutual(
                vec![(0, ty(), walk(2, zero())), (0, ty(), walk(3, base))],
                i,
            ),
            [var(0)],
        )
    };
    let nested = |i| {
        let branches = [case("Zero", 0, zero()), case("Succ", 1, var(0))];
        cases(COUNTER, &[], lam(nat(), nat()), project(i, "x"), branches)
    };
    let applied = |i| {
        let body = case("Make", 2, lam(nat(), var(i)));
        app(
            cases("Duo", &[], lam(pair(), ty()), var(1), [body]),
            [var(0)],
        )
    };
    let choose = |i| {
        app(
            fix(i, pi(nat(), ty()), lam(nat(), lam(nat(), var(1)))),
            [var(0), var(0)],
        )
    };
    let one = || succ(zero());
    let tests = [
        (project(1, "left"), project(1, "renamed"), true),
        (project(1, "left"), project(0, "left"), false),
        (project(2, "left"), project(2, "renamed"), true),
        (project(2, "left"), project(0, "left"), false),
        (nested(0), nested(0), true),
        (nested(0), nested(1), false),
        (applied(1), applied(1), true),
        (applied(1), applied(2), false),
        (choose(0), choose(1), false),
        (count("count", zero()), count("renamed", zero()), true),
        (count("count", zero()), count("count", one()), false),
        (mutual(0, one()), mutual(0, one()), true),
        (mutual(0, one()), mutual(1, one()), false),
        (mutual(0, one()), mutual(0, zero()), false),
    ];
    o.out += "open Tautic.Dependent.NbE.Stuck\n";
    let local = locals(o.k, &[pair(), nat()]);
    for (i, (l, r, expected)) in tests.iter().enumerate() {
        let (l, r) = (l.build(o.k), r.build(o.k));
        for t in [l, r] {
            o.k.infer_term(&local, t).map_err(told)?;
        }
        let Ctx { scope, depth } = o.k.ask(&local);
        let (l, r) = (
            o.k.eval(scope, l).map_err(told)?,
            o.k.eval(scope, r).map_err(told)?,
        );
        let answer = o.k.convertible(depth, l, r).map_err(told)?;
        ensure(answer == *expected, || {
            format!("Unexpected comparison {i} of blocked values")
        })?;
        for (side, v) in [("L", l), ("R", r)] {
            let c = o.k.force(v).map_err(told)?.1;
            let (head, frames) = blocked(o.k, depth, c).map_err(|e| format!("{i}{side}: {e}"))?;
            ensure(!frames.is_empty(), || {
                "Nothing waits for a blocked value".into()
            })?;
            let quoted = o.k.quote(depth, v).map_err(told)?;
            let (root, outer) = stack(o.k, quoted)?;
            let quoted = outer
                .into_iter()
                .fold(format!("(.root {root})"), |s, e| format!("(.elim {s} {e})"));
            let id = format!("{side}{i}");
            writeln!(
                o.out,
                "def h{id} : Part := {head}\ndef es{id} : List Part := {}\ndef q{id} : Quoted := {quoted}\n\
                 theorem read{id} : reassemble layout h{id} es{id} = q{id} := by rfl",
                list(frames)
            )
            .unwrap();
        }
        writeln!(
            o.out,
            "theorem stuck{i} : quotedEq 32 64 qL{i} qR{i} = {answer} := by\n  rw [← readL{i}, ← readR{i}]\n  \
             exact (stuck_agree layout 16 32 64 hL{i} hR{i} esL{i} esR{i} (by decide) {answer} (by decide +kernel)).symm"
        )
        .unwrap();
    }
    let close = |t: T, n: T| {
        let_(
            pair(),
            app(ctor("Duo", "Make"), [one(), zero()]),
            let_(nat(), n, t),
        )
    };
    let two = || succ(one());
    let programs = [
        app(lam(nat(), app(lam(nat(), var(1)), [zero()])), [one()]),
        close(project(1, "first"), zero()),
        close(project(0, "first"), zero()),
        close(project(2, "unused"), two()),
        close(nested(1), one()),
        close(count("walk", one()), two()),
        close(choose(1), two()),
        close(mutual(0, one()), one()),
        close(mutual(0, one()), two()),
        close(mutual(1, one()), two()),
    ];
    o.out += "open Tautic.Control Tautic.Control.Recursive\n";
    for (i, t) in programs.iter().enumerate() {
        let t = t.build(o.k);
        o.k.infer_term(&[], t).map_err(told)?;
        o.k.ask(&[]);
        let v = o.k.eval(0, t).map_err(told)?;
        let (program, answer) = (expr(o.k, t)?, result(o.k, v)?);
        writeln!(
            o.out,
            "def program{i} : Expr := {program}\n\
             theorem eval{i} : ((Caller.engine ({FUEL}+1)).eval [] program{i} {FUEL}).map Prod.fst =\n    some (.ok {answer}) := by\n  \
             rw [Caller.recursive_callers, Recursive.reference, ← Scala.all_calls, Scala.target_eq]\n  rfl"
        )
        .unwrap();
    }
    let raw = unchecked(o)?;
    o.k.env.undo(mark);
    println!(
        "Wrote {} comparisons of blocked values, {} programs and {raw} unchecked calls",
        tests.len(),
        programs.len()
    );
    Ok(())
}

/// Matches and calls that need not have a type.
fn unchecked(o: &mut Observer) -> Res<usize> {
    const FUEL: u32 = 48;
    let mut count = 0;
    let mut record = |o: &mut Observer, site: String, found: Result<Val, Error>| -> Res<()> {
        let observed = match found {
            Ok(v) => format!("(.ok {})", result(o.k, v)?),
            Err(Error { code: "K026", .. }) => "(.error .missingBranch)".into(),
            Err(Error { code: "K024", .. }) => "(.error .notData)".into(),
            Err(e) => return Err(told(e)),
        };
        writeln!(
            o.out,
            "def rawSite{count} : Caller.Site := {site}\n\
             theorem raw{count} : ((rawSite{count}.source (Caller.engine {FUEL})).run {FUEL}).map Prod.fst =\n    some {observed} := by rfl\n\
             theorem named{count} : Caller.named rawSite{count} (Scala.target (Caller.engine {FUEL}))\n    \
             (fun body => ((do tick; body : Step Value).run {FUEL}).map Prod.fst = some {observed}) := by\n  \
             exact (Caller.named_eq _ _ (fun st => (st.run {FUEL}).map Prod.fst = some {observed})).mpr raw{count}"
        )
        .unwrap();
        count += 1;
        Ok(())
    };
    let one = || succ(zero());
    // Everything happens in a scope with the number two.
    let captured = succ(one()).build(o.k);
    let scope = |k: &mut Kernel| {
        k.ask(&[]);
        let v = k.delay(0, captured);
        k.heap.bind(0, v)
    };
    let context = "[(.ctor \"Counter\" \"Succ\" [(.ctor \"Counter\" \"Succ\" [(.ctor \"Counter\" \"Zero\" [])])])]";
    let closed = |k: &mut Kernel, t: T| -> Res<String> {
        let t = t.build(k);
        k.ask(&[]);
        let v = k.eval(0, t).map_err(told)?;
        result(k, v)
    };
    let (z, s) = (closed(o.k, zero())?, closed(o.k, one())?);
    // The kernel takes the number of parameters from the match. That it is the declared one is checked with the types.
    // So a branch can have more or fewer fields than it says.
    for params in 0..3 {
        let last = 2.min(3 - params);
        let branches = [
            case("Other", 0, zero()),
            case("Make", 2, var(last as u32)),
            case("Make", 0, zero()),
        ];
        let z0 = "(.ctor \"Counter\" \"Zero\")";
        let shown = format!(
            "[⟨\"Other\", [], {z0}⟩,⟨\"Make\", [\"x\",\"y\"], (.var {last})⟩,⟨\"Make\", [], {z0}⟩]"
        );
        for (f, c) in [("Box", "Make"), ("Box", "Missing"), ("Duo", "Make")] {
            let scrutinee = app(ctor(f, c), [zero(), one(), zero()]);
            let t = cases(
                "Box",
                &vec![zero(); params],
                one(),
                scrutinee,
                branches.clone(),
            )
            .build(o.k);
            let scope = scope(o.k);
            let found = o.k.eval(scope, t);
            let params = list(vec![z.clone(); params]);
            record(
                o,
                format!(
                    ".cases (fun _ => none) \"Box\" {params} {s} {shown} {context} {f:?} {c:?} [{z},{s},{z}]"
                ),
                found,
            )?;
        }
    }
    let functions = vec![
        (0, nat(), lam(nat(), lam(nat(), var(1)))),
        (1, nat(), lam(nat(), lam(nat(), var(4)))),
    ];
    let mut shown = vec![];
    for (name, (at, ty, body)) in ["first", "second"].iter().zip(&functions) {
        let (ty, body) = (ty.build(o.k), body.build(o.k));
        shown.push(format!(
            "(⟨{name:?}, {at}, {}, {}⟩, (.ind \"Counter\" []))",
            expr(o.k, ty)?,
            expr(o.k, body)?
        ));
    }
    let shown = list(shown);
    for i in 0..2 {
        let f = T::Mutual(functions.clone(), i);
        let (last, whole) = (
            zero().build(o.k),
            app(f.clone(), [one(), zero()]).build(o.k),
        );
        let first = app(f, [one()]).build(o.k);
        let scope = scope(o.k);
        // Both arguments at once, and one after the other.
        let found = o.k.eval(scope, whole);
        let f = o.k.eval(scope, first).map_err(told)?;
        let last = o.k.delay(scope, last);
        let (a, b) = (
            found.clone().map_err(told)?,
            o.k.apply(f, &[last]).map_err(told)?,
        );
        ensure(result(o.k, a)? == result(o.k, b)?, || {
            "Arguments one by one give another result".into()
        })?;
        record(
            o,
            format!(".mutual {shown} {i} {context} [.app {s}] {z}"),
            found,
        )?;
    }
    // A function that the group does not have never gets to the evaluator.
    let ty = || pi(nat(), pi(nat(), nat()));
    let group = |i| T::Mutual(vec![(0, ty(), lam(nat(), lam(nat(), var(1))))], i);
    let (good, bad) = (group(0).build(o.k), group(1).build(o.k));
    o.k.infer_term(&[], good).map_err(told)?;
    ensure(
        o.k.infer_term(&[], bad).is_err_and(|e| e.code == "K020"),
        || "A selection of no function was accepted".into(),
    )?;
    Ok(count)
}
