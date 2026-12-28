//! Writes what the kernel answers about some terms as theorems about the models. Lean proves each of them by computing.
//!
//! The values are read from the heap of the kernel and not from their normal forms, so that the two can be compared.

mod blocked;
mod regressions;

use crate::raw::{list, sort};
use crate::terms::*;
use std::fmt::Write;
use std::path::Path;
use tautic_kernel::check::{Ctx, Local};
use tautic_kernel::eval::{Cell, Scope, V, Val};
use tautic_kernel::term::{PROP, Tag, Term};
use tautic_kernel::{Error, Kernel};

type Res<A> = Result<A, String>;

fn told(e: Error) -> String {
    format!("{} {}", e.code, e.message)
}
fn ensure(ok: bool, what: impl FnOnce() -> String) -> Res<()> {
    if ok { Ok(()) } else { Err(what()) }
}

fn locals(k: &mut Kernel, types: &[T]) -> Vec<Local> {
    types.iter().map(|t| (t.build(k), None)).collect()
}
fn accepts(k: &mut Kernel, types: &[T], t: &T, ty: &T) -> bool {
    let locals = locals(k, types);
    let (t, ty) = (t.build(k), ty.build(k));
    k.check_term(&locals, t, ty).is_ok()
}

/// The body in `scope` with `count` new variables from the depth `d` on.
fn opened(k: &mut Kernel, d: u32, count: u32, scope: Scope, body: Term) -> Res<Val> {
    let mut scope = scope;
    for i in 0..count {
        let v = k.heap.var(d + i);
        scope = k.heap.bind(scope, v);
    }
    k.eval(scope, body).map_err(told)
}
fn opened_function(k: &mut Kernel, d: u32, c: Cell) -> Res<Val> {
    let body = k.body(c);
    opened(k, d, 1, c.b, body)
}
fn arguments(k: &Kernel, c: Cell) -> Vec<Val> {
    k.heap.args(c).collect()
}
fn name(k: &Kernel, n: u32) -> String {
    format!("{:?}", k.names.get(n))
}
fn chain(all: Vec<String>) -> String {
    all.into_iter()
        .rfold(".nil".to_owned(), |rest, x| format!("(.cons {x} {rest})"))
}

/// A term of the dependent fragment: universes, functions and variables.
fn encode(k: &Kernel, t: Term) -> Res<String> {
    let n = k.terms.node(t);
    let two = |tag: &str| {
        Ok(format!(
            "({tag} {} {})",
            encode(k, Term(n.a))?,
            encode(k, Term(n.b))?
        ))
    };
    match n.tag {
        Tag::Sort => Ok(format!("(sort {})", sort(n.a))),
        Tag::Var => Ok(format!("(var {})", n.a)),
        Tag::Pi => two("pi"),
        Tag::Lam => two("lam"),
        Tag::App => two("app"),
        tag => Err(format!("Outside of the dependent fragment: {tag:?}")),
    }
}

/// A value of the dependent fragment under `depth` variables.
fn view(k: &mut Kernel, v: Val, depth: u32) -> Res<String> {
    let (_, c) = k.force(v).map_err(told)?;
    Ok(match c.tag {
        V::Sort => format!("(.universe {})", sort(c.a)),
        V::Pi => {
            let (domain, body) = (view(k, Val(c.a), depth)?, opened_function(k, depth, c)?);
            format!("(.prod {domain} (fun _ => {}))", view(k, body, depth + 1)?)
        }
        V::Lam => {
            let body = opened_function(k, depth, c)?;
            format!("(.fn (fun _ => {}))", view(k, body, depth + 1)?)
        }
        V::Var if c.a < depth => {
            let mut out = format!("(.free {})", depth - c.a - 1);
            for arg in arguments(k, c) {
                ensure(k.heap.cell(arg).tag != V::Match, || {
                    "A match in a list of arguments".into()
                })?;
                out = format!("(.spine {out} {})", view(k, arg, depth)?);
            }
            out
        }
        tag => return Err(format!("Outside of the dependent fragment: {tag:?}")),
    })
}

struct Observer<'a> {
    k: &'a mut Kernel,
    out: String,
    comparisons: usize,
    observations: usize,
}

pub fn write(k: &mut Kernel, file: &Path) -> Res<()> {
    let mut o = Observer {
        k,
        out: HEADER.into(),
        comparisons: 0,
        observations: 0,
    };
    o.dependent()?;
    data(&mut o)?;
    blocked::emit(&mut o)?;
    regressions::emit(&mut o)?;
    std::fs::write(file, o.out).map_err(|e| e.to_string())?;
    println!(
        "Wrote {} observations of the kernel and {} comparisons of values",
        o.observations, o.comparisons
    );
    Ok(())
}

const HEADER: &str = "import Tautic.Checker
import Tautic.Direct
import Tautic.ConstructorEta
import Tautic.Stuck
import Tautic.Fuel
import Tautic.ScalaControl
import Tautic.CallerNamed
import Tautic.KernelCounterexample
import Tautic.KernelPolyCheck
import Tautic.KernelRawCheck
import Tautic.BetaAlgorithm
import Tautic.KernelNat
import Tautic.KernelComputedIndex
import Tautic.KernelBuiltinTests
import Tautic.KernelLinkedNat
import Tautic.KernelSourceConversion
import Tautic.KernelGenericCompute
import Tautic.KernelBranchTests
import Tautic.KernelLinearExample
open Tautic.Dependent Tautic.Dependent.Tm Tautic.Dependent.Checker
open Tautic.Dependent.NbE.Direct
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
";

const REFUSED: &str = "
#guard Tautic.Dependent.Beta.checkedCompare 32 (sort .prop) (sort (.type 1)) (sort (.type 0)) (sort (.type 1)) == some false
#guard Tautic.Dependent.Beta.checkedCompare 32 (var 0) (sort .prop) (sort .prop) (sort (.type 0)) == none
example : run 0 32 (var 0) (var 0) = none := by decide +kernel
example : run 8 32 (lam (sort .prop) (var 0)) (sort .prop) = some false := by decide +kernel
example : NbE.convertible 32 (sort .prop) (sort (.type 0)) = false := by decide +kernel
example : check 32 [] (sort .prop) (sort .prop) = false := by decide +kernel
example : inferred 32 [] (app (sort .prop) (sort .prop)) = none := by decide +kernel
example : agrees 32 { row0 with inferredType := var 0 } = false := by decide +kernel
example : agrees 32 { row0 with readback := var 0 } = false := by decide +kernel
";

fn id(a: T) -> T {
    lam(a, var(0))
}

impl Observer<'_> {
    fn raw(&mut self, t: &T) -> Res<String> {
        let t = t.build(self.k);
        encode(self.k, t)
    }

    fn compare(&mut self, a: &T, b: &T, expected: bool, types: &[T]) -> Res<()> {
        let locals = locals(self.k, types);
        let (s, t) = (a.build(self.k), b.build(self.k));
        let Ctx { scope, depth } = self.k.ask(&locals);
        let (x, y) = (
            self.k.eval(scope, s).map_err(told)?,
            self.k.eval(scope, t).map_err(told)?,
        );
        let answer = self.k.convertible(depth, x, y).map_err(told)?;
        ensure(answer == expected, || {
            format!("Unexpected comparison of {a:?} and {b:?}")
        })?;
        let (x, y) = (view(self.k, x, depth)?, view(self.k, y, depth)?);
        let (s, t, i) = (encode(self.k, s)?, encode(self.k, t)?, self.comparisons);
        writeln!(
            self.out,
            "theorem direct{i} : observation {x} {y} {s} {t} {answer} 16 32 := by"
        )
        .unwrap();
        self.out += "  apply observed (by decide) (by rfl) (by rfl) <;> decide +kernel\n";
        self.comparisons += 1;
        Ok(())
    }

    /// `t` and the equal term `other` have the type `expected`, or else the one that the kernel finds.
    fn observe(&mut self, t: &T, other: &T, expected: Option<&T>) -> Res<()> {
        let (a, b) = (t.build(self.k), other.build(self.k));
        let ty = self.k.infer_term(&[], a).map_err(told)?;
        let target = expected.map_or(ty, |t| t.build(self.k));
        let normal = self.k.normalize(&[], a).map_err(told)?;
        for t in [a, b] {
            self.k.check_term(&[], t, target).map_err(told)?;
        }
        self.compare(t, other, true, &[])?;
        let mut fields = vec![];
        for t in [a, ty, target, normal, b] {
            fields.push(encode(self.k, t)?);
        }
        let i = self.observations;
        let strong = ["term", "other", "inferredType", "expected"];
        let strong = strong
            .map(|f| format!("Tautic.Kernel.SN r (Tautic.Kernel.Embed.raw row{i}.{f})"))
            .join(" ∧ ");
        writeln!(
            self.out,
            "def row{i} : Observation := ⟨{}⟩\n\
             theorem verified{i} : Valid row{i} := correspondence (n := 32) (by decide +kernel)\n\
             theorem normalized{i} {{r}} (ok : Tautic.Kernel.Stable r) : {strong} := Tautic.Dependent.Sem.observation ok verified{i}\n\
             #guard Tautic.Dependent.Beta.checkedCompare 32 row{i}.term row{i}.expected row{i}.other row{i}.expected == some true",
            fields.join(", ")
        )
        .unwrap();
        self.observations += 1;
        Ok(())
    }

    fn cumulative(&mut self, t: &T, expected: &T, answer: bool) -> Res<()> {
        ensure(accepts(self.k, &[], t, expected) == answer, || {
            format!("Unexpected answer for {t:?} against {expected:?}")
        })?;
        let (t, expected) = (self.raw(t)?, self.raw(expected)?);
        writeln!(self.out, "example : Tautic.Dependent.Cumulative.check 32 [] {t} {expected} = {answer} := by decide +kernel").unwrap();
        Ok(())
    }

    fn same(&mut self, t: &T, name: &str) -> Res<()> {
        let t = self.raw(t)?;
        writeln!(self.out, "example : {t} = {name} := by rfl").unwrap();
        Ok(())
    }

    fn dependent(&mut self) -> Res<()> {
        let u = universe;
        let p = prop();
        let poly = lam(u(0), id(var(0)));
        self.observe(&poly, &poly, None)?;
        self.observe(&app(poly.clone(), [p.clone()]), &id(p.clone()), None)?;
        let every = pi(p.clone(), var(0));
        self.observe(&app(poly, [p.clone(), every.clone()]), &every, None)?;
        for i in 0..3 {
            let a = u(i);
            self.observe(&a, &a, Some(&u(i + 2)))?;
            let redex = app(id(u(i + 1)), [a.clone()]);
            self.observe(&redex, &a, None)?;
            let fun = pi(a.clone(), a.clone());
            let eta = lam(fun.clone(), lam(a.clone(), app(var(1), [var(0)])));
            self.observe(&eta, &id(fun.clone()), None)?;
            self.observe(&id(fun.clone()), &eta, None)?;
            self.observe(&id(redex), &id(a.clone()), Some(&fun))?;
            self.observe(
                &lam(a.clone(), app(lam(a.clone(), var(1)), [var(0)])),
                &id(a.clone()),
                None,
            )?;
            let of = |x: [&'static str; 2]| {
                pi(a.clone(), pi(var(0), var(1)).named([x[1]])).named([x[0]])
            };
            self.observe(&of(["A", "x"]), &of(["T", "z"]), None)?;
        }
        let prop_id = lam(p.clone(), id(var(0)));
        let prop_id_ty = pi(p.clone(), pi(var(0), var(1)));
        let own = app(prop_id.clone(), [prop_id_ty.clone(), prop_id.clone()]);
        self.observe(&prop_id, &prop_id, Some(&prop_id_ty))?;
        self.observe(&own, &prop_id, Some(&prop_id_ty))?;
        self.same(&prop_id, "Tautic.Kernel.SystemF.poly")?;
        self.same(&prop_id_ty, "Tautic.Kernel.SystemF.idTy")?;
        self.same(&own, "Tautic.Kernel.SystemF.self")?;
        let pred = pi(var(0), p.clone());
        let px = app(var(1), [var(0)]);
        let dependent = |a: T| lam(a, lam(pred.clone(), lam(var(1), id(px.clone()))));
        let dependent_ty = |a: T| {
            pi(
                a,
                pi(
                    pred.clone(),
                    pi(var(1), pi(px.clone(), app(var(2), [var(1)]))),
                ),
            )
        };
        let (dep, dep_ty) = (dependent(p.clone()), dependent_ty(p.clone()));
        self.observe(&dep, &dep, Some(&dep_ty))?;
        self.same(&dep, "Tautic.Kernel.CC.Example.dependentId")?;
        self.same(&dep_ty, "Tautic.Kernel.CC.Example.dependentIdTy")?;
        let beta_target = pi(p.clone(), pi(var(0), app(id(p.clone()), [var(1)])));
        let endo = pi(p.clone(), p.clone());
        let functional = pi(endo.clone(), p.clone());
        let eta_id = lam(functional.clone(), lam(endo.clone(), id(px.clone())));
        let eta_body = app(var(2), [lam(p.clone(), app(var(2), [var(0)]))]);
        let eta_target = pi(functional, pi(endo, pi(px.clone(), eta_body)));
        let hidden = app(id(p.clone()), [pi(var(0), var(1))]);
        let apply_hidden = lam(
            p.clone(),
            lam(hidden.clone(), lam(var(1), app(var(1), [var(0)]))),
        );
        let hidden_ty = pi(p.clone(), pi(hidden, pi(var(1), var(2))));
        self.observe(&prop_id, &prop_id, Some(&beta_target))?;
        self.observe(&eta_id, &eta_id, Some(&eta_target))?;
        self.observe(&apply_hidden, &apply_hidden, Some(&hidden_ty))?;
        // The terms and their types as the kernel has them, without annotations.
        let certified = [
            (&prop_id, &prop_id_ty),
            (&own, &prop_id_ty),
            (&dep, &dep_ty),
            (&prop_id, &beta_target),
            (&eta_id, &eta_target),
            (&apply_hidden, &hidden_ty),
        ];
        for (t, ty) in certified {
            let (t, ty) = (self.raw(t)?, self.raw(ty)?);
            writeln!(
                self.out,
                "example : Tautic.Kernel.CC.certified 32 {t} {ty} := by decide +kernel"
            )
            .unwrap();
        }
        // Types in universes above those of the older kind checker. They do not depend on the universes of Lean.
        let high = dependent(u(64));
        self.observe(&high, &high, None)?;
        // At `Prop`, both sides of the arrow are known.
        let at_prop = app(high, [p.clone()]);
        let normal = lam(pi(p.clone(), p.clone()), lam(p.clone(), id(px.clone())));
        self.observe(&at_prop, &normal, None)?;
        let high_ty = dependent_ty(u(64));
        self.observe(&high_ty, &high_ty, None)?;

        let constant = lam(p.clone(), p.clone());
        let wide = pi(p.clone(), u(8));
        self.cumulative(&constant, &wide, true)?;
        self.cumulative(
            &lam(p.clone(), lam(var(0), p.clone())),
            &pi(p.clone(), pi(var(0), u(8))),
            true,
        )?;
        let passed = app(lam(wide.clone(), app(var(0), [every])), [constant.clone()]);
        self.cumulative(&passed, &u(8), true)?;
        self.cumulative(&lam(p.clone(), u(0)), &pi(p.clone(), u(0)), false)?;
        self.cumulative(&constant, &pi(u(0), u(8)), false)?;
        self.cumulative(&id(p.clone()), &wide, false)?;
        ensure(self.observations == 33, || {
            "Another number of observations".into()
        })?;

        let fun = pi(p.clone(), p.clone());
        self.compare(&p, &u(0), false, &[])?;
        self.compare(&fun, &pi(u(0), p.clone()), false, &[])?;
        self.compare(&fun, &pi(p.clone(), u(0)), false, &[])?;
        let binary = pi(p.clone(), fun.clone());
        let local = [binary.clone(), binary, p.clone(), p.clone()];
        let call = |f, a, b| app(var(f), [var(a), var(b)]);
        self.compare(&call(3, 1, 0), &call(3, 1, 0), true, &local)?;
        for other in [
            call(2, 1, 0),
            call(3, 0, 0),
            call(3, 1, 1),
            app(var(3), [var(1)]),
        ] {
            self.compare(&call(3, 1, 0), &other, false, &local)?;
        }
        let twice = |a, b| lam(p.clone(), lam(p.clone(), app(var(5), [var(a), var(b)])));
        for (t, equal) in [(twice(1, 0), true), (twice(0, 1), false)] {
            self.compare(&var(3), &t, equal, &local)?;
            self.compare(&t, &var(3), equal, &local)?;
        }
        let different = [pi(u(0), p.clone()), pi(fun.clone(), p.clone())];
        let (l, r) = (app(var(0), [id(p.clone())]), app(var(1), [p.clone()]));
        ensure(
            [&l, &r].iter().all(|t| accepts(self.k, &different, t, &p)),
            || "Two calls without a type".into(),
        )?;
        self.compare(&l, &r, false, &different)?;
        let poly = [pi(u(0), var(0))];
        let specialized = app(var(0), [fun.clone()]);
        let expanded = lam(p.clone(), app(var(1), [fun.clone(), var(0)]));
        let all = [&specialized, &expanded, &id(p.clone())]
            .iter()
            .all(|t| accepts(self.k, &poly, t, &fun));
        ensure(all, || "A function without a type".into())?;
        self.compare(&specialized, &expanded, true, &poly)?;
        self.compare(&expanded, &specialized, true, &poly)?;
        self.compare(&specialized, &id(p.clone()), false, &poly)?;
        let higher = pi(fun.clone(), fun.clone());
        let same = [
            pi(u(0), pi(var(0), var(1))),
            pi(fun.clone(), pi(higher, p.clone())),
        ];
        let short = |a: &T| app(var(1), [a.clone()]);
        let long = |a: &T| lam(a.clone(), app(var(2), [a.clone(), var(0)]));
        let (short, long) = (
            app(var(0), [short(&p), short(&fun)]),
            app(var(0), [long(&p), long(&fun)]),
        );
        ensure(
            [&short, &long]
                .iter()
                .all(|t| accepts(self.k, &same, t, &p)),
            || "A call without a type".into(),
        )?;
        self.compare(&short, &long, true, &same)?;
        self.compare(&long, &short, true, &same)?;
        for rigid in [&p, &fun] {
            self.compare(&id(p.clone()), rigid, false, &[])?;
            self.compare(rigid, &id(p.clone()), false, &[])?;
        }
        ensure(self.comparisons == 55, || {
            "Another number of comparisons".into()
        })?;
        let applied = app(p.clone(), [p.clone()]).build(self.k);
        let refused = !accepts(self.k, &[], &p, &p) && self.k.infer_term(&[], applied).is_err();
        ensure(refused, || {
            "A term with a type that it does not have".into()
        })?;
        self.out += REFUSED;
        Ok(())
    }
}

fn head_and_fields(k: &mut Kernel, v: Val) -> Res<Option<(String, Vec<Val>)>> {
    let (_, c) = k.force(v).map_err(told)?;
    Ok(match c.tag {
        V::Ind => Some((format!("(.ind {})", name(k, c.a)), arguments(k, c))),
        V::Ctor => Some((
            format!("(.ctor {} {})", name(k, c.a), name(k, c.b)),
            arguments(k, c),
        )),
        _ => None,
    })
}

/// A value of the dependent fragment with its normal form.
fn leaf(k: &mut Kernel, v: Val, depth: u32) -> Res<String> {
    let t = k.quote(depth, v).map_err(told)?;
    Ok(format!("{}, {}", view(k, v, depth)?, encode(k, t)?))
}

fn tree(k: &mut Kernel, v: Val) -> Res<String> {
    let Some((head, fields)) = head_and_fields(k, v)? else {
        return Ok(format!(
            "(.leaf ⟨{}, by repeat constructor⟩)",
            leaf(k, v, 0)?
        ));
    };
    let fields = fields
        .into_iter()
        .map(|v| tree(k, v))
        .collect::<Res<Vec<String>>>()?;
    Ok(format!("(.node {head} {})", chain(fields)))
}

/// A constructor or its expansion to a function, with the levels of variables until each function is opened.
fn expanded(k: &mut Kernel, v: Val, depth: u32) -> Res<String> {
    let (_, c) = k.force(v).map_err(told)?;
    if c.tag == V::Lam {
        let body = opened_function(k, depth, c)?;
        return Ok(format!("(.fn {})", expanded(k, body, depth + 1)?));
    }
    ensure(c.tag == V::Ctor, || {
        "Expected a constructor or its expansion".into()
    })?;
    let (head, fields) = head_and_fields(k, v)?.ok_or("Expected a constructor")?;
    let mut all = vec![];
    for field in fields {
        let (field, c) = k.force(field).map_err(told)?;
        all.push(match c.tag {
            V::Var if c.len == 0 => format!("(.leaf ⟨{}, by constructor⟩)", leaf(k, field, depth)?),
            V::Ind | V::Ctor if c.len == 0 => tree(k, field)?,
            tag => return Err(format!("Unexpected argument: {tag:?}")),
        });
    }
    Ok(format!("(.head {head} {})", chain(all)))
}

/// Comparisons of constructors, whose proofs do not matter.
fn data(o: &mut Observer) -> Res<()> {
    let mark = o.k.env.mark();
    let (witness, mark_) = (ind("Witness"), ind("Mark"));
    let family = [
        Data::new("Witness", PROP, [maker("A", []), maker("B", [])]),
        Data::new("Other", PROP, [maker("A", [])]),
        Data::new("Mark", level(0), [maker("On", []), maker("Off", [])]),
        Data::new(
            "Box",
            level(0),
            [maker("Pack", [mark_.clone(), var(1), pi(prop(), prop())])],
        )
        .params([prop()]),
        Data::new(
            "Wrap",
            level(0),
            [maker("In", [app(ind("Box"), [witness.clone()])])],
        ),
        Data::new("Indexed", level(0), []).indices([mark_.clone()]),
    ];
    let mut proofs = vec![];
    for d in &family {
        d.declare(o.k)?;
        let id = o.k.names.id(d.name);
        let decl = o.k.inductive(id).ok_or("A type that is not there")?;
        let tautic_kernel::env::Decl::Inductive(known, ..) = &*decl else {
            unreachable!()
        };
        proofs.push(
            known
                .ctors
                .iter()
                .map(|c| c.proofs.clone())
                .collect::<Vec<_>>(),
        );
    }
    ensure(proofs[3] == [[false, true, false]], || {
        "Another field of Box is a proof".into()
    })?;
    o.out += "open Tautic.Dependent.NbE.Data\ndef layout : Table := fun f c =>\n";
    for (d, proofs) in family.iter().zip(&proofs) {
        for ((c, ..), proofs) in d.ctors.iter().zip(proofs) {
            let (count, fields) = (d.params.len(), list(proofs.iter().map(bool::to_string)));
            writeln!(
                o.out,
                "  if f = {:?} ∧ c = {c:?} then ⟨{count}, {fields}⟩ else",
                d.name
            )
            .unwrap();
        }
    }
    o.out += "  ⟨0, []⟩\n";
    for (i, d) in family.iter().enumerate() {
        for (j, (c, fields, _)) in d.ctors.iter().enumerate() {
            let mut scope = locals(o.k, &d.params);
            let mut sorts = vec![];
            for field in fields {
                let field = field.build(o.k);
                let ty = o.k.infer_term(&scope, field).map_err(told)?;
                let ty = o.k.terms.node(ty);
                ensure(ty.tag == Tag::Sort, || "A field that is no type".into())?;
                sorts.push(sort(ty.a));
                scope.push((field, None));
            }
            let (f, count, sorts) = (d.name, d.params.len(), list(sorts));
            writeln!(
                o.out,
                "theorem flags{i}_{j} (k : Nat) : skip layout (.ctor {f:?} {c:?}) k = true ↔
        ∃ z, k = {count} + z ∧ ({sorts} : List Tautic.SortK)[z]? = some .prop :=
  checked_skip (env := layout) (f := {f:?}) (c := {c:?}) (sorts := {sorts}) (by decide +kernel) k"
            )
            .unwrap();
        }
    }
    let (on, off) = (ctor("Mark", "On"), ctor("Mark", "Off"));
    let pack = |f: &str, m: &T, proof: &str, fun: T| {
        app(
            ctor("Box", "Pack"),
            [ind(f), m.clone(), ctor(f, proof), fun],
        )
    };
    let p = || id(prop());
    let a = pack("Witness", &on, "A", p());
    let b = pack("Witness", &on, "B", p());
    let c = pack("Witness", &off, "A", p());
    let wrap = |x: &T| app(ctor("Wrap", "In"), [x.clone()]);
    let proof = |f, c| ctor(f, c);
    let of = |f: &str, x: &T| app(ind(f), [x.clone()]);
    let tests = [
        (a.clone(), b.clone(), true),
        (b.clone(), a.clone(), true),
        (a.clone(), c.clone(), false),
        (a.clone(), pack("Other", &on, "A", p()), false),
        (
            a.clone(),
            pack("Witness", &on, "B", lam(prop(), pi(prop(), var(0)))),
            false,
        ),
        (wrap(&a), wrap(&b), true),
        (wrap(&a), wrap(&c), false),
        (of("Indexed", &on), of("Indexed", &off), false),
        (of("Box", &witness), of("Box", &ind("Other")), false),
        (proof("Witness", "A"), proof("Witness", "B"), false),
        (proof("Witness", "A"), proof("Other", "A"), false),
        (ind("Box"), of("Box", &witness), false),
    ];
    for (i, (l, r, expected)) in tests.iter().enumerate() {
        let (l, r) = (l.build(o.k), r.build(o.k));
        for t in [l, r] {
            o.k.infer_term(&[], t).map_err(told)?;
        }
        o.k.ask(&[]);
        let (l, r) = (o.k.eval(0, l).map_err(told)?, o.k.eval(0, r).map_err(told)?);
        let answer = o.k.convertible(0, l, r).map_err(told)?;
        ensure(answer == *expected, || {
            format!("Unexpected comparison {i} of data")
        })?;
        let (l, r) = (tree(o.k, l)?, tree(o.k, r)?);
        writeln!(
            o.out,
            "def lhs{i} : Tree Arg := {l}\ndef rhs{i} : Tree Arg := {r}\n\
             theorem data{i} : syntaxEq 32 32 (read layout lhs{i}) (read layout rhs{i}) = {answer} :=\n  \
             data_agree layout (n := 16) (by decide) lhs{i} rhs{i} (by decide +kernel)"
        )
        .unwrap();
    }
    let head = app(ctor("Box", "Pack"), [witness.clone()]);
    let with = |m: T, proof: T| lam(witness.clone(), app(head.clone(), [m, proof]));
    let partial = app(head.clone(), [var(0)]);
    let eta = with(var(1), var(0));
    let changed = with(on, var(0));
    let one_proof = with(var(1), ctor("Witness", "A"));
    let two = lam(mark_.clone(), eta.clone());
    let etas = [
        (&partial, &eta, true),
        (&eta, &partial, true),
        (&partial, &changed, false),
        (&changed, &partial, false),
        (&partial, &one_proof, true),
        (&head, &two, true),
        (&two, &head, true),
    ];
    let local = locals(o.k, &[mark_]);
    for (i, (l, r, expected)) in etas.into_iter().enumerate() {
        let (l, r) = (l.build(o.k), r.build(o.k));
        let ty = o.k.infer_term(&local, l).map_err(told)?;
        o.k.check_term(&local, r, ty).map_err(told)?;
        let Ctx { scope, depth } = o.k.ask(&local);
        let (l, r) = (
            o.k.eval(scope, l).map_err(told)?,
            o.k.eval(scope, r).map_err(told)?,
        );
        let answer = o.k.convertible(depth, l, r).map_err(told)?;
        ensure(answer == expected, || {
            format!("Unexpected comparison {i} of a constructor and its expansion")
        })?;
        let (l, r) = (expanded(o.k, l, depth)?, expanded(o.k, r, depth)?);
        writeln!(
            o.out,
            "def el{i} : Opened Arg := {l}\ndef er{i} : Opened Arg := {r}\n\
             theorem eta{i} : compareQuoted layout 32 32 8 (quoteOpened layout el{i}) (quoteOpened layout er{i}) = {answer} :=\n  \
             (constructor_eta layout (n := 16) (m := 32) (by decide) 32 8 el{i} er{i} {answer} (by decide +kernel)).symm"
        )
        .unwrap();
    }
    o.k.env.undo(mark);
    println!(
        "Wrote {} comparisons of data and 7 of constructors with their expansions",
        tests.len()
    );
    Ok(())
}
