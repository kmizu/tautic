//! The programs that theorems of Lean are about. Each has to be the same term in the kernel and in Lean, and the kernel has
//! to accept or refuse it as Lean does.

use super::*;
use crate::raw;
use num_bigint::BigInt;
use tautic_kernel::check::Flags;
use tautic_kernel::env::Decl;
use tautic_kernel::term::op;

const TESTS: &str = "Dependent.Link.Inductive.Tests";

struct Section<'a, 'b> {
    o: &'a mut Observer<'b>,
}

/// Runs `f` in a namespace of the output, with the types `data`, which are gone afterwards.
fn section(o: &mut Observer, data: &[&Data], f: impl FnOnce(&mut Section) -> Res<()>) -> Res<()> {
    let mark = o.k.env.mark();
    for d in data {
        d.declare(o.k)?;
    }
    o.out += "\nnamespace Tautic.Kernel.Regression\n";
    f(&mut Section { o })?;
    o.out += "end Tautic.Kernel.Regression\n";
    o.k.env.undo(mark);
    Ok(())
}

impl Section<'_, '_> {
    fn line(&mut self, line: impl AsRef<str>) {
        writeln!(self.o.out, "{}", line.as_ref()).unwrap();
    }
    fn raw(&mut self, t: &T) -> String {
        let t = t.build(self.o.k);
        raw::encode(self.o.k, t)
    }
    /// Each term is the one with this name in Lean.
    fn same(&mut self, all: &[(&str, &T)]) {
        for (name, t) in all {
            let t = self.raw(t);
            self.line(format!("example : {t} = {name} := by rfl"));
        }
    }
    fn data(&mut self, name: &str) -> Res<(String, Vec<Term>)> {
        let id = self.o.k.names.id(name);
        let decl = self.o.k.inductive(id).ok_or("A type that is not there")?;
        let Decl::Inductive(d, _, ctors) = &*decl else {
            unreachable!()
        };
        Ok((raw::family(self.o.k, d), ctors.clone()))
    }
    fn normal(&mut self, t: &T) -> Res<Term> {
        let t = t.build(self.o.k);
        self.o.k.normalize(&[], t).map_err(told)
    }
    fn computes(&mut self, t: &T, to: &T) -> Res<()> {
        let (found, to) = (self.normal(t)?, to.build(self.o.k));
        ensure(self.o.k.terms.same(found, to), || {
            format!("Unexpected result of {t:?}")
        })
    }
    fn accept(&mut self, t: &T, ty: &T) -> Res<()> {
        let (a, b) = (t.build(self.o.k), ty.build(self.o.k));
        self.o
            .k
            .check_term(&[], a, b)
            .map_err(|e| format!("{} for {t:?}", told(e)))
    }
    fn refuse(&mut self, t: &T, ty: &T, code: &str) -> Res<()> {
        let (a, b) = (t.build(self.o.k), ty.build(self.o.k));
        let result = self.o.k.check_term(&[], a, b).map(|_| ());
        self.refused(result, code, t)
    }
    /// The term has no type at all.
    fn refuse_all(&mut self, t: &T, code: &str) -> Res<()> {
        let a = t.build(self.o.k);
        let result = self.o.k.infer_term(&[], a).map(|_| ());
        self.refused(result, code, t)
    }
    fn refused(&self, result: Result<(), Error>, code: &str, t: &T) -> Res<()> {
        match result {
            Err(e) if e.code == code => Ok(()),
            Err(e) => Err(format!("{} instead of {code} for {t:?}", told(e))),
            Ok(()) => Err(format!("The kernel accepted {t:?}")),
        }
    }
    fn define(&mut self, name: &str, ty: &T, body: &T, flags: Flags) -> Result<(), Error> {
        let (name, ty, body) = (
            self.o.k.names.id(name),
            ty.build(self.o.k),
            body.build(self.o.k),
        );
        self.o.k.check_def(name, ty, body, flags)
    }
}

const OPEN: Flags = Flags {
    transparent: true,
    property: false,
    partial: false,
    ground_only: false,
};
const PROPERTY: Flags = Flags {
    transparent: true,
    property: true,
    partial: false,
    ground_only: false,
};
const GROUND: Flags = Flags {
    ground_only: true,
    ..OPEN
};
const CLOSED: Flags = Flags {
    transparent: false,
    ..OPEN
};

pub fn emit(o: &mut Observer) -> Res<()> {
    declaration(o)?;
    naturals(o)?;
    guards(o)?;
    programs(o)?;
    vectors(o)?;
    generics(o)?;
    scalars(o)?;
    arithmetic(o)?;
    empty(o)
}

fn boolean(yes: &str, no: &str, name: &'static str) -> Data {
    Data::new(name, level(0), [maker(yes, []), maker(no, [])])
}
fn equality() -> Data {
    Data::new("Eq", PROP, [("Refl".into(), vec![], vec![var(0)])])
        .params([universe(0), var(0)])
        .indices([var(1)])
}
fn falsity() -> Data {
    Data::new("False", PROP, [])
}

/// A type that refers to itself through an equality that does not hold.
fn declaration(o: &mut Observer) -> Res<()> {
    let bit = || ind("Bit");
    let i = || ind("I");
    let transport = |c: &str, sort: T, yes: T, no: T, witness: T| {
        let at = |b| app(ctor("I", c), [ctor("Bit", b)]);
        let family = |z: T| {
            let branches = ["C", "D"].map(|name| {
                let inner = || {
                    let branches = [case("T", 0, yes.clone()), case("F", 0, no.clone())];
                    cases("Bit", &[], lam(bit(), sort.clone()), var(0), branches)
                };
                case(name, 1, if name == c { inner() } else { no.clone() })
            });
            cases("I", &[], lam(i(), sort.clone()), z, branches)
        };
        let equal = |u: T| app(ind("Eq"), [i(), at("T"), u]);
        let motive = lam(i(), lam(equal(var(0)), family(var(1))));
        let body = cases(
            "Eq",
            &[i(), at("T")],
            motive,
            var(0),
            [case("Refl", 0, witness)],
        );
        let_(
            equal(at("F")),
            app(ctor("Eq", "Refl"), [i(), at("T")]),
            body,
        )
    };
    let empty = || ind("False");
    let function = || pi(bit(), bit());
    // The witnesses are under the variable of the equation.
    let bogus = transport("C", universe(1), universe(0), prop(), bit());
    let absurd = transport(
        "D",
        prop(),
        pi(empty(), empty()),
        empty(),
        lam(empty(), var(0)),
    );
    let delta = lam(
        bit(),
        app(
            transport("D", universe(0), bit(), function(), var(1)),
            [var(0)],
        ),
    );
    let own = app(
        delta.clone(),
        [transport("D", universe(0), function(), bit(), delta)],
    );
    section(
        o,
        &[&boolean("T", "F", "Bit"), &falsity(), &equality()],
        |s| {
            for (name, t) in [("bogus", &bogus), ("absurd", &absurd), ("loop", &own)] {
                let t = s.raw(t);
                s.line(format!("def {name} : Kernel.Term := {t}\ntheorem {name}_exact : {name} = Old.{name} := by rfl"));
            }
            let d =
                Data::new("I", level(0), [maker("C", [bit()]), maker("D", [bogus])]).build(s.o.k);
            ensure(s.o.k.check_inductives(&[d]).is_err(), || {
                "The kernel accepted a type that is not there yet".into()
            })
        },
    )
}

fn nat() -> T {
    ind("N")
}
fn zero() -> T {
    ctor("N", "Z")
}
fn succ(n: T) -> T {
    app(ctor("N", "S"), [n])
}
fn numbers() -> Data {
    Data::new("N", level(0), [maker("Z", []), maker("S", [nat()])])
}
fn number(n: u32) -> T {
    (0..n).fold(zero(), |n, _| succ(n))
}
fn step() -> T {
    pi(nat(), nat())
}
/// Counts down with function `j` of a group.
fn down(j: u32) -> T {
    lam(
        nat(),
        cases(
            "N",
            &[],
            lam(nat(), nat()),
            var(0),
            [
                case("Z", 0, zero()),
                case("S", 1, app(var(j + 2), [var(0)])),
            ],
        ),
    )
}
fn countdown() -> T {
    fix(0, step(), down(0))
}
fn alternate(i: u32) -> T {
    T::Mutual(vec![(0, step(), down(0)), (0, step(), down(1))], i)
}

fn naturals(o: &mut Observer) -> Res<()> {
    let twice = lam(step(), lam(nat(), app(var(1), [app(var(1), [var(0)])])));
    let client = app(twice, [alternate(1), succ(app(countdown(), [zero()]))]);
    let predicate = || pi(nat(), prop());
    let goal = |f| app(var(f), [client.clone()]);
    let proof = lam(predicate(), lam(goal(0), var(0)));
    let ty = pi(predicate(), pi(goal(0), goal(1)));
    let at_index = |x: T| pi(predicate(), pi(app(var(0), [x.clone()]), app(var(1), [x])));
    let at_zero = lam(predicate(), lam(app(var(0), [zero()]), var(0)));
    let functions = [
        ("NatExample.countdown", countdown()),
        ("NatExample.alternate false", alternate(0)),
        ("NatExample.alternate true", alternate(1)),
    ];
    section(o, &[&numbers()], |s| {
        s.line("open Tautic.Dependent.Link.Source.Dynamic.Tests");
        let normal = s.normal(&client)?;
        let normal = raw::encode(s.o.k, normal);
        s.line(format!("example : {normal} = NatExample.zero := by rfl"));
        s.same(&[
            ("atIndex NatExample.zero", &at_index(zero())),
            ("identityAt NatExample.zero", &at_zero),
        ]);
        s.same(&functions.each_ref().map(|(name, t)| (*name, t)));
        s.line("open Tautic.Dependent.Link.Naturals");
        for (name, t) in [
            ("client", &client),
            ("theoremTerm", &proof),
            ("theoremType", &ty),
        ] {
            s.same(&[(&format!("subst values (Embed.raw {name})"), t)]);
        }
        for (_, f) in &functions {
            s.accept(f, &step())?;
            for n in 0..12 {
                s.computes(&app(f.clone(), [number(n)]), &zero())?;
            }
        }
        s.accept(&client, &nat())?;
        s.accept(&proof, &ty)?;
        s.accept(&proof, &at_index(zero()))?;
        s.accept(&at_zero, &ty)?;
        s.refuse(&proof, &at_index(number(1)), "K011")
    })
}

fn guards(o: &mut Observer) -> Res<()> {
    let ord = || ind("Ord");
    let domain = || pi(T::IntType, ord());
    let ordinal = Data::new(
        "Ord",
        level(0),
        [maker("Leaf", []), maker("Lim", [domain()])],
    );
    let signature = pi(T::IntType, pi(ord(), ord()));
    let below = let_(
        domain(),
        var(0),
        app(var(4), [var(3), app(var(0), [var(3)])]),
    );
    let branches = [case("Leaf", 0, ctor("Ord", "Leaf")), case("Lim", 1, below)];
    let body = lam(
        T::IntType,
        lam(
            ord(),
            cases("Ord", &[], lam(ord(), ord()), var(0), branches),
        ),
    );
    let descend = fix(1, signature.clone(), body);
    let own = fix(0, step(), lam(nat(), app(var(1), [var(0)])));
    let bad = T::Mutual(
        vec![
            (0, step(), down(0)),
            (0, step(), lam(nat(), app(var(2), [var(0)]))),
        ],
        0,
    );
    section(o, &[&numbers(), &ordinal], |s| {
        for (name, d) in [("number", "N"), ("ordinal", "Ord")] {
            let d = s.data(d)?.0;
            // The model is about the declaration, which does not say yet which fields are proofs.
            let declared = "constructors.map ({ · with fieldIsProp := [] })";
            s.line(format!(
                "example : let d := {d}; {{ d with constructors := d.{declared} }} = \
                 Dependent.Link.Source.Dynamic.Tests.{name} := by rfl"
            ));
        }
        let all = [
            ("signature", &signature),
            ("descend", &descend),
            ("loop", &own),
            ("badGroup", &bad),
        ];
        for (name, t) in all {
            s.same(&[(&format!("Sized.Tests.{name}"), t)]);
        }
        s.accept(&descend, &signature)?;
        let leaf = ctor("Ord", "Leaf");
        let limit = (0..5).fold(leaf.clone(), |x, _| {
            app(ctor("Ord", "Lim"), [lam(T::IntType, x)])
        });
        s.computes(&app(descend, [int(7), limit]), &leaf)?;
        s.refuse_all(&own, "K020")?;
        s.refuse_all(&bad, "K020")
    })
}

fn programs(o: &mut Observer) -> Res<()> {
    let predicate = || pi(nat(), prop());
    let alias = universe(0);
    let own = || constant("Number");
    let id_ty = pi(own(), own());
    let id_body = lam(nat(), var(0));
    let premise = app(var(1), [app(constant("id"), [var(0)])]);
    let conversion = pi(
        predicate(),
        pi(nat(), pi(premise.clone(), app(var(2), [var(1)]))),
    );
    let converted = lam(predicate(), lam(own(), lam(premise, var(0))));
    let first = let_(
        universe(0),
        nat(),
        lam(var(0), app(alternate(1), [succ(var(0))])),
    );
    let second = app(constant("run"), [app(countdown(), [zero()])]);
    let at = |i| app(var(i), [constant("result")]);
    let goal = pi(predicate(), pi(at(0), at(1)));
    let proof = lam(predicate(), lam(at(0), var(0)));
    section(o, &[&numbers()], |s| {
        let all = [
            ("aliasTy.ty", &alias),
            ("aliasTy.value.body", &nat()),
            ("ident.ty", &id_ty),
            ("ident.value.body", &id_body),
            ("goal", &conversion),
            ("proof", &converted),
        ];
        for (name, t) in all {
            s.same(&[(&format!("Dependent.Link.Source.Conversion.{name}"), t)]);
        }
        let all = [
            ("first.ty", &step()),
            ("first.value.body", &first),
            ("second.ty", &nat()),
            ("second.value.body", &second),
            ("goal", &goal),
            ("proof", &proof),
        ];
        for (name, t) in all {
            s.same(&[(&format!("Dependent.Link.Source.Example.{name}"), t)]);
        }
        let start = s.o.k.env.mark();
        ensure(s.define("result", &nat(), &second, CLOSED).is_err(), || {
            "A call of nothing was accepted".into()
        })?;
        s.define("run", &step(), &first, GROUND).map_err(told)?;
        s.computes(&second, &zero())?;
        s.define("result", &nat(), &second, CLOSED).map_err(told)?;
        s.accept(&proof, &goal)?;
        s.refuse(&proof, &nat(), "K011")?;
        s.computes(&constant("result"), &constant("result"))?;
        s.o.k.env.undo(start);
        // The proof needs the body of the function, which is hidden the second time.
        s.define("Number", &alias, &nat(), OPEN).map_err(told)?;
        let aliased = s.o.k.env.mark();
        s.define("id", &id_ty, &id_body, OPEN).map_err(told)?;
        s.accept(&converted, &conversion)?;
        s.o.k.env.undo(aliased);
        s.define("id", &id_ty, &id_body, CLOSED).map_err(told)?;
        s.refuse(&converted, &conversion, "K011")
    })
}

fn vec_of(n: T) -> T {
    app(ind("V"), [n])
}
fn cons(k: T, a: T, t: T) -> T {
    app(ctor("V", "Cons"), [k, a, t])
}
fn vector() -> Data {
    let ctors = [
        ("Nil".into(), vec![], vec![zero()]),
        (
            "Cons".into(),
            vec![nat(), T::IntType, vec_of(var(1))],
            vec![succ(var(2))],
        ),
    ];
    Data::new("V", level(0), ctors).indices([nat()])
}
fn vec_motive() -> T {
    lam(nat(), vec_of(var(0)))
}

fn vectors(o: &mut Observer) -> Res<()> {
    let nil = || ctor("V", "Nil");
    let more = lam(nat(), lam(vec_of(var(0)), cons(var(1), int(0), var(0))));
    let below = app(more, [var(0), app(var(2), [var(0)])]);
    let branches = [case("Z", 0, nil()), case("S", 1, below)];
    let build = fix(
        0,
        pi(nat(), app(vec_motive(), [var(0)])),
        lam(nat(), cases("N", &[], vec_motive(), var(0), branches)),
    );
    let size_ty = || pi(nat(), pi(vec_of(var(0)), nat()));
    let size_body = |own| {
        let branches = [
            case("Nil", 0, zero()),
            case("Cons", 3, succ(app(var(own), [var(2), var(0)]))),
        ];
        let motive = lam(nat(), lam(vec_of(var(0)), nat()));
        lam(
            nat(),
            lam(vec_of(var(0)), cases("V", &[], motive, var(0), branches)),
        )
    };
    let size = fix(1, size_ty(), size_body(5));
    let own_body = || lam(nat(), lam(vec_of(var(0)), app(var(2), [var(1), var(0)])));
    let own = fix(1, size_ty(), own_body());
    let twins = |body| T::Mutual(vec![(1, size_ty(), size_body(5)), (1, size_ty(), body)], 0);
    let (alternating, bad) = (twins(size_body(6)), twins(own_body()));
    let prepend = lam(
        nat(),
        lam(
            T::IntType,
            lam(vec_of(var(1)), cons(var(2), var(1), var(0))),
        ),
    );
    let round_trip = |n: T| app(size.clone(), [n.clone(), app(build.clone(), [n])]);
    let predicate = || pi(nat(), pi(vec_of(var(0)), prop()));
    let premise = |p, n| app(var(p), [var(n), app(build.clone(), [var(n)])]);
    let proof = lam(predicate(), lam(nat(), lam(premise(1, 0), var(0))));
    let goal = pi(predicate(), pi(nat(), pi(premise(1, 0), premise(2, 1))));
    let wrong = pi(nat(), vec_of(succ(var(0))));
    section(o, &[&numbers(), &vector()], |s| {
        s.line("open Tautic.Dependent.Link.Inductive");
        let (numbers, (vectors, ctors)) = (s.data("N")?.0, s.data("V")?);
        for (name, d) in [("numbers", &numbers), ("vectors", &vectors)] {
            s.line(format!("example : {d} = {TESTS}.{name} := by rfl"));
        }
        s.same(&[
            (&format!("{TESTS}.prepend"), &prepend),
            (&format!("{TESTS}.loop"), &own),
            (&format!("{TESTS}.twins {TESTS}.back"), &alternating),
            (&format!("{TESTS}.twins {TESTS}.loopBody"), &bad),
        ]);
        s.line(format!(
            "example : Vector.registry.inductives \"V\" = some {vectors} := by rfl"
        ));
        s.same(&[
            ("Vector.goal", &goal),
            ("Vector.proof", &proof),
            ("Vector.wrong", &wrong),
        ]);
        let cons_ty = raw::encode(s.o.k, ctors[1]);
        s.line(format!("example : {cons_ty} = Vector.consTy := by rfl"));
        let open = round_trip(var(0));
        s.same(&[
            ("Vectors.build", &build),
            ("Vectors.size", &size),
            ("Vectors.roundTrip (Term.var 0)", &open),
        ]);
        let t = prepend.build(s.o.k);
        s.o.k.check_term(&[], t, ctors[1]).map_err(told)?;
        s.accept(&build, &pi(nat(), vec_of(var(0))))?;
        s.accept(&size, &size_ty())?;
        s.accept(&alternating, &size_ty())?;
        s.accept(&proof, &goal)?;
        s.refuse(&build, &wrong, "K011")?;
        s.refuse(&nil(), &vec_of(number(1)), "K011")?;
        s.refuse_all(&own, "K020")?;
        s.refuse_all(&bad, "K020")?;
        s.computes(
            &app(alternating, [number(2), app(build.clone(), [number(2)])]),
            &number(2),
        )?;
        for n in 0..12 {
            let made = app(build.clone(), [number(n)]);
            s.accept(&made, &vec_of(number(n)))?;
            s.refuse(&made, &vec_of(number(n + 1)), "K011")?;
            s.computes(&round_trip(number(n)), &number(n))?;
        }
        Ok(())
    })
}

fn generics(o: &mut Observer) -> Res<()> {
    let u = || universe(0);
    let of = |a: T| app(ind("L"), [a]);
    let none = |a: T| app(ctor("L", "Empty"), [a]);
    let push = |a: T, x: T, xs: T| app(ctor("L", "Push"), [a, x, xs]);
    let lists = Data::new(
        "L",
        level(0),
        [maker("Empty", []), maker("Push", [var(0), of(var(1))])],
    )
    .params([u()]);
    let length_ty = pi(u(), pi(of(var(0)), nat()));
    let branches = [
        case("Empty", 0, zero()),
        case("Push", 2, succ(app(var(4), [var(3), var(0)]))),
    ];
    let body = cases("L", &[var(1)], lam(of(var(1)), nat()), var(0), branches);
    let length = fix(1, length_ty.clone(), lam(u(), lam(of(var(0)), body)));
    let concat_ty = pi(u(), pi(of(var(0)), pi(of(var(1)), of(var(2)))));
    let concat_motive = lam(of(var(2)), of(var(3)));
    let more = push(var(4), var(1), app(var(5), [var(4), var(3), var(0)]));
    let branches = [case("Empty", 0, var(1)), case("Push", 2, more)];
    let body = cases("L", &[var(2)], concat_motive.clone(), var(0), branches);
    let concat = fix(
        2,
        concat_ty.clone(),
        lam(u(), lam(of(var(0)), lam(of(var(1)), body))),
    );
    let single = push(nat(), zero(), none(nat()));
    let count = app(
        length.clone(),
        [
            nat(),
            app(concat.clone(), [nat(), single.clone(), single.clone()]),
        ],
    );
    let branches = [
        case("Z", 0, ctor("V", "Nil")),
        case("S", 1, ctor("V", "Nil")),
    ];
    let bad = lam(nat(), cases("N", &[], vec_motive(), var(0), branches));
    let bad = fix(0, pi(nat(), app(vec_motive(), [var(0)])), bad);
    section(o, &[&numbers(), &lists, &vector()], |s| {
        let family = s.data("L")?.0;
        s.line(format!("example : {family} = {TESTS}.lists := by rfl"));
        for (name, t) in [
            ("length", &length),
            ("concat", &concat),
            ("badBuild", &bad),
            ("countN", &count),
        ] {
            s.same(&[(&format!("{TESTS}.{name}"), t)]);
        }
        let result = s.normal(&count)?;
        let result = raw::encode(s.o.k, result);
        s.line(format!(
            "example : Steps {TESTS}.listRules {TESTS}.countN {result} := {TESTS}.count_reduces"
        ));
        // The type of the body of a branch, under its fields.
        let (motive, param) = (concat_motive, var(2));
        let at = |inner: u32| {
            // The motive under the fields.
            lam(of(var(2 + inner)), of(var(3 + inner)))
        };
        let empty = app(motive, [none(param)]);
        let pushed = app(at(2), [push(var(4), var(1), var(0))]);
        for (i, branch) in [empty, pushed].iter().enumerate() {
            let branch = s.raw(branch);
            s.line(format!(
                "example : {branch} = Dependent.Link.Inductive.Branches.branchBodyType {TESTS}.lists \
                 {TESTS}.lists.constructors[{i}] [Term.var 2] {TESTS}.concatMot := by rfl"
            ));
        }
        s.accept(&length, &length_ty)?;
        s.accept(&concat, &concat_ty)?;
        s.accept(&count, &nat())?;
        s.computes(&count, &number(2))?;
        s.refuse_all(&push(nat(), single, none(nat())), "K011")?;
        s.refuse_all(&bad, "K011")
    })
}

fn scalars(o: &mut Observer) -> Res<()> {
    let increment = |x: T| op(op::ADD, [x, int(1)]);
    let at = |s: T| op(op::LE, [increment(op(op::TO_INT, [s])), int(5)]);
    let predicate = || pi(ind("Bool"), prop());
    let premise = app(var(1), [at(var(0))]);
    let goal = pi(
        predicate(),
        pi(T::StrType, pi(premise.clone(), app(var(2), [at(var(1))]))),
    );
    let proof = lam(predicate(), lam(T::StrType, lam(premise, var(0))));
    let function = lam(T::IntType, increment(var(0)));
    let five = app(constant("inc"), [int(4)]);
    section(o, &[&boolean("True", "False", "Bool")], |s| {
        for (name, t) in [
            ("goal", &goal),
            ("proof", &proof),
            ("f.value.body", &function),
            ("five", &five),
        ] {
            s.same(&[(
                &format!("Dependent.Link.Source.Dynamic.ScalarTests.{name}"),
                t,
            )]);
        }
        s.accept(&proof, &goal)?;
        s.define("inc", &pi(T::IntType, T::IntType), &function, OPEN)
            .map_err(told)?;
        s.computes(&five, &int(5))?;
        s.refuse_all(&lam(T::StrType, increment(var(0))), "K011")?;
        s.refuse_all(&op(op::ADD, [int(2)]), "K034")
    })
}

fn arithmetic(o: &mut Observer) -> Res<()> {
    let holds = |x: T| app(ind("Eq"), [ind("Bool"), x, ctor("Bool", "True")]);
    let upper = |x: T| holds(op(op::LE, [x, int(0)]));
    let lower = |x: T| holds(op(op::LT, [int(0), x]));
    let one = || BigInt::from(1);
    let translated = holds(op(op::LE, [op(op::ADD, [var(2), int(1)]), int(1)]));
    let inner = farkas(translated, vec![(var(1), one())]);
    let derive = farkas(ind("False"), vec![(inner.clone(), one()), (var(0), one())]);
    let missing = farkas(ind("False"), vec![(inner, one())]);
    let bind = |body: &T| {
        lam(
            T::IntType,
            lam(upper(var(0)), lam(lower(var(1)), body.clone())),
        )
    };
    let ty = pi(
        T::IntType,
        pi(upper(var(0)), pi(lower(var(1)), ind("False"))),
    );
    section(
        o,
        &[&falsity(), &boolean("True", "False", "Bool"), &equality()],
        |s| {
            for (name, t) in [
                ("theoremType", &ty),
                ("theoremTerm", &bind(&derive)),
                ("derive", &derive),
                ("missing", &missing),
            ] {
                s.same(&[(&format!("Linear.Test.{name}"), t)]);
            }
            s.define("incompatible", &ty, &bind(&derive), PROPERTY)
                .map_err(told)?;
            let result = s.define("missing", &ty, &bind(&missing), PROPERTY);
            s.refused(result, "K035", &missing)
        },
    )
}

fn empty(o: &mut Observer) -> Res<()> {
    let bot = || ind("False");
    let goal = pi(prop(), pi(bot(), var(1)));
    let ex_falso = lam(
        prop(),
        lam(bot(), cases("False", &[], lam(bot(), var(2)), var(0), [])),
    );
    let alias = let_(goal.clone(), constant("absurdElim"), var(0));
    section(o, &[&falsity()], |s| {
        for (name, t) in [("goal", &goal), ("exFalso", &ex_falso), ("alias", &alias)] {
            s.same(&[(&format!("RawCheck.Tests.{name}"), t)]);
        }
        s.define("absurdElim", &goal, &ex_falso, GROUND)
            .map_err(told)?;
        let name = s.o.k.names.id("absurdElim");
        let known =
            s.o.k
                .env
                .def(name)
                .is_some_and(|d| d.transparent && d.ground_only && !d.partial && d.arity == 2);
        ensure(known, || {
            "The kernel changed how a definition is used".into()
        })?;
        s.accept(&alias, &goal)?;
        s.refuse(&alias, &bot(), "K011")
    })
}
