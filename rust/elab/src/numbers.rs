//! Evaluates programs with an integer inside each `BigUInt`, so that numbers can be large.
//!
//! A proof sees `Succ(Succ(Zero))`. Here the same number is `Succ` with the integer 2 in its field, and `Zero` has the
//! integer 0. A `match` puts the integer 1 back into a number for `case Succ(n)`. This rewrites a checked program just
//! before it runs. The kernel checks only the program as it was written.

use crate::terms::View;
use crate::{Elab, Fast, Name, Term, sym};
use num_bigint::BigInt;
use std::path::Path;
use tautic_kernel::env::Def;
use tautic_kernel::term::op;

/// How many steps `#eval` may take. A step is less work than one of the Scala evaluator, which stopped after 50,000.
const EVAL_STEPS: u32 = 1_000_000;

/// The functions of the library that need no recursion with this representation.
const OPERATIONS: [Name; 8] =
    [sym::ADD, sym::MUL, sym::SUB, sym::BEQ, sym::BLE, sym::BLT, sym::BIG_UINT_TO_BIG_INT, sym::BIG_INT_TO_BIG_UINT];
/// The same for those that the library defines in `WellFounded`.
const DIVISIONS: [Name; 2] = [sym::DIV_BIG_UINT, sym::MOD_BIG_UINT];

/// Rewrites terms. Names such as `BigUInt.add`, which no program has, stand for the operations on integers.
struct Lowering {
    /// Whether `BigUInt` is the usual type.
    active: bool,
    operations: Vec<Name>,
    plus: Name,
    before: Name,
    done: Fast<Term, Term>,
}

impl Elab {
    /// The value of the closed term `t` for `#eval`, as text can show it, or why there is none.
    pub fn evaluate(&mut self, t: Term) -> Result<Term, String> {
        let (t, program) = self.program(t);
        let result = self.k.with_program(program, |k| {
            k.heap.steps = EVAL_STEPS;
            let v = k.delay(0, t);
            k.quote(0, v)
        });
        result.map_err(|e| match e.code {
            crate::env::LIMIT => format!("Evaluation step limit exceeded ({EVAL_STEPS} steps): {}", e.message),
            _ => e.message,
        })
    }

    /// `root` and the definitions that it reaches, with integers for numbers and with partial functions that unfold.
    /// They are for [`tautic_kernel::Kernel::with_program`].
    pub fn program(&mut self, root: Term) -> (Term, Vec<(Name, Def)>) {
        let mut l = self.lowering();
        let root = self.lower(&mut l, root);
        let mut program = if l.active { self.computed(&l) } else { vec![] };
        let mut seen: Fast<Name, ()> = Fast::default();
        let mut waiting = vec![root];
        while let Some(t) = waiting.pop() {
            let mut found = vec![];
            self.constants(t, |n| {
                if seen.insert(n, ()).is_none() {
                    found.push(n);
                }
            });
            for n in found {
                let Some(d) = self.def(n).filter(|d| !d.property).cloned() else { continue };
                let body = self.lower(&mut l, d.body);
                waiting.push(body);
                program.push((n, Def { body, transparent: d.transparent || d.partial, ..d }));
            }
        }
        (root, program)
    }

    /// Whether `module` is that of the standard library. A program can have its own versions of the library's files. So
    /// this file must come from the directory of `Prelude`, and so must every loaded file that this directory has too.
    pub fn from_library(&self, module: Name) -> bool {
        let Some(library) = self.library_directory() else { return false };
        self.env.modules.get(module).is_some_and(|&file| self.in_library(file))
            && self.env.modules.iter().all(|(_, &file)| {
                let name = Path::new(&self.sources[file as usize].path).file_name();
                self.in_library(file) || !name.is_some_and(|n| library.join(n).exists())
            })
    }

    fn lowering(&mut self) -> Lowering {
        let number = self.ind(sym::BIG_UINT);
        let active = self.inductive(sym::BIG_UINT).is_some_and(|d| {
            let ctors: Vec<_> = d.ctors.iter().map(|c| (c.name, &c.fields[..])).collect();
            d.params.is_empty() && ctors == [(sym::ZERO, &[][..]), (sym::SUCC, &[number][..])]
        });
        let mut operations = vec![];
        if active && self.from_library(sym::BIG_UINT) {
            operations.extend(OPERATIONS);
            if self.from_library(sym::WELL_FOUNDED) {
                operations.extend(DIVISIONS);
            }
        }
        let (plus, before) = (self.name("BigUInt.plus"), self.name("BigUInt.before"));
        Lowering { active, operations, plus, before, done: Fast::default() }
    }

    fn compact_name(&mut self, name: Name) -> Name {
        let text = format!("BigUInt.{}", self.text(name));
        self.name(&text)
    }

    /// The number with the integer `n`.
    fn number(&mut self, n: &BigInt) -> Term {
        let ctor = self.ctor(sym::BIG_UINT, if *n > BigInt::ZERO { sym::SUCC } else { sym::ZERO });
        let n = self.int(n);
        self.app(ctor, n)
    }

    fn lower(&mut self, l: &mut Lowering, t: Term) -> Term {
        if !l.active {
            return t;
        }
        if let Some(&done) = l.done.get(&t) {
            return done;
        }
        let new = match self.view(t) {
            View::Const(n) if l.operations.contains(&n) => {
                let n = self.compact_name(n);
                self.constant(n)
            }
            View::Ctor(sym::BIG_UINT, sym::ZERO) => self.number(&BigInt::ZERO),
            View::Ctor(sym::BIG_UINT, sym::SUCC) => {
                let (n, v, ty) = (self.name("n"), self.var(0), self.ind(sym::BIG_UINT));
                let next = self.plus(l, v, 1);
                self.lam(n, ty, next)
            }
            View::App(f, _) => match self.view(f) {
                View::Ctor(sym::BIG_UINT, sym::SUCC) => {
                    // A literal is a long chain of `Succ`.
                    let (mut count, mut rest) = (0u64, t);
                    while let View::App(f, n) = self.view(rest)
                        && let View::Ctor(sym::BIG_UINT, sym::SUCC) = self.view(f)
                    {
                        count += 1;
                        rest = n;
                    }
                    if let View::Ctor(sym::BIG_UINT, sym::ZERO) = self.view(rest) {
                        self.number(&count.into())
                    } else {
                        let rest = self.lower(l, rest);
                        self.plus(l, rest, count)
                    }
                }
                View::Const(sym::BIG_UINT_LITERAL) if !l.operations.is_empty() => match self.big_uint_value(t) {
                    Some(n) => self.number(&n),
                    None => self.lower_parts(l, t),
                },
                _ => self.lower_parts(l, t),
            },
            View::Match(m) if m.ind == sym::BIG_UINT => {
                // The field has the integer. The branch for `Succ` expects the number before.
                let scrutinee = self.lower(l, m.scrutinee);
                let names = self.k.terms.name_list(t).to_vec();
                let n = self.name("n");
                let mut branches = vec![];
                for i in 0..m.num_branches {
                    let b = self.k.terms.branch(m, i);
                    let body = self.lower(l, b.body);
                    let body = if b.arity == 0 {
                        self.shift(body, 1)
                    } else {
                        let (ty, v, before) = (self.ind(sym::BIG_UINT), self.var(0), self.constant(l.before));
                        let value = self.app(before, v);
                        let body = self.shift_from(body, 1, 1);
                        self.let_(names.first().copied().unwrap_or(n), ty, value, body)
                    };
                    branches.push((b.ctor, 1, body));
                }
                let motive = self.sort(0);
                let new = self.k.terms.match_(sym::BIG_UINT, &[], motive, scrutinee, &branches);
                self.k.terms.named_list(new, &vec![n; branches.len()])
            }
            _ => self.lower_parts(l, t),
        };
        l.done.insert(t, new);
        new
    }

    fn lower_parts(&mut self, l: &mut Lowering, t: Term) -> Term {
        let parts = self.parts(t);
        if parts.is_empty() {
            return t;
        }
        let new: Vec<Term> = parts.iter().map(|p| self.lower(l, p.0)).collect();
        self.k.terms.rebuild(self.k.terms.node(t), &new)
    }

    /// `n + k` for a number `n`.
    fn plus(&mut self, l: &Lowering, n: Term, k: u64) -> Term {
        let (f, k) = (self.constant(l.plus), self.int(&k.into()));
        self.apps(f, &[n, k])
    }

    /// What the operations compute. They wait until their arguments are known.
    fn computed(&mut self, l: &Lowering) -> Vec<(Name, Def)> {
        let (motive, number, int) = (self.sort(0), self.ind(sym::BIG_UINT), self.k.terms.int_type());
        let [v0, v1] = [0, 1].map(|i| self.var(i));
        // The integer in a number.
        let field = self.k.terms.match_(sym::BIG_UINT, &[], motive, v0, &[(sym::ZERO, 1, v0), (sym::SUCC, 1, v0)]);
        let field = self.k.terms.lam(number, field);
        // The number for an integer. Below 0 it is 0.
        let (zero, succ) = (self.number(&BigInt::ZERO), self.ctor(sym::BIG_UINT, sym::SUCC));
        let nothing = self.int(&BigInt::ZERO);
        let positive = self.k.terms.op(op::LT, &[nothing, v0]);
        let some = self.app(succ, v0);
        let make = self.k.terms.match_(sym::BOOL, &[], motive, positive, &[(sym::TRUE, 0, some), (sym::FALSE, 0, zero)]);
        let make = self.k.terms.lam(int, make);

        let one = self.int(&BigInt::from(1));
        let (a, b) = (self.app(field, v1), self.app(field, v0));
        let mut all = vec![];
        let mut add = |e: &mut Elab, name, arity, body| {
            let body = (0..arity).fold(body, |t, _| e.k.terms.lam(int, t));
            let flags = Def { ty: motive, body, transparent: true, property: false, partial: false, ground_only: true, arity };
            all.push((name, flags));
        };
        let sum = self.k.terms.op(op::ADD, &[a, v0]);
        let sum = self.app(make, sum);
        add(self, l.plus, 2, sum);
        let less = self.k.terms.op(op::SUB, &[v0, one]);
        let less = self.app(make, less);
        add(self, l.before, 1, less);
        for &name in &l.operations {
            let (o, is_number) = match name {
                sym::ADD => (op::ADD, true),
                sym::MUL => (op::MUL, true),
                sym::SUB => (op::SUB, true),
                sym::DIV_BIG_UINT => (op::DIV, true),
                sym::MOD_BIG_UINT => (op::REM, true),
                sym::BEQ => (op::EQ, false),
                sym::BLE => (op::LE, false),
                sym::BLT => (op::LT, false),
                _ => {
                    let compact = self.compact_name(name);
                    let body = if name == sym::BIG_UINT_TO_BIG_INT { b } else { self.app(make, v0) };
                    add(self, compact, 1, body);
                    continue;
                }
            };
            let compact = self.compact_name(name);
            let result = self.k.terms.op(o, &[a, b]);
            let result = if is_number { self.app(make, result) } else { result };
            add(self, compact, 2, result);
        }
        all
    }
}
