//! The trusted kernel of Tautic. It accepts a declaration only after checking all of it.
//!
//! The rules are those of `kernel/src/main/scala`, and `trace` compares the answers of the two.
//! `control` and `policy` are generated from Lean, which also compares the functions that call them. See `verification/lean`.
//! The layout differs. Terms and values are fixed-size records in arrays and refer to each other by
//! 32-bit numbers. Equal terms have equal numbers. Values belong to one question and are dropped with it.

pub mod check;
mod control;
pub mod env;
pub mod eval;
pub mod farkas;
mod names;
mod normal;
pub mod pack;
pub mod program;
mod policy;
mod positivity;
mod termination;
pub mod term;
pub mod trace;

use env::Env;
use term::{Name, Names, Terms};

/// Why a declaration is not accepted. The codes are those of the Scala kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub code: &'static str,
    pub message: String,
}

pub type Res<T> = Result<T, Error>;

#[cold]
pub fn fail<T>(code: &'static str, message: impl Into<String>) -> Res<T> {
    Err(Error { code, message: message.into() })
}

/// Names that a rule of the kernel mentions.
#[derive(Clone, Copy)]
pub struct Known {
    pub bool_: Name,
    pub true_: Name,
    pub false_: Name,
    pub eq: Name,
    pub refl: Name,
    pub and: Name,
    pub intro: Name,
}

pub struct Kernel {
    pub names: Names,
    pub terms: Terms,
    pub env: Env,
    pub known: Known,
    pub heap: eval::Heap,
    /// Only for a [`program::Program`]. A kernel that checks has none.
    natives: Vec<program::Native>,
    pub(crate) guard: termination::Guard,
    memory: normal::Memory,
}

/// The stack that [`with_stack`] gives to a kernel. Pages that are not used cost nothing.
const STACK: usize = if cfg!(target_family = "wasm") { 64 << 20 } else { 1 << 30 };

/// Run `f` with a kernel on a stack that is large enough for deep terms.
/// A term that is too deep even for this stack is refused, like one that takes too many steps.
pub fn with_stack<T: Send>(f: impl FnOnce(&mut Kernel) -> T + Send) -> T {
    with_stack_of(STACK, |names| f(&mut Kernel::new(names, STACK)))
}

/// Run `f` on such a stack. It makes its own kernel, with [`Kernel::on_stack`].
pub fn on_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    with_stack_of(STACK, |_| f())
}

fn with_stack_of<T: Send>(size: usize, f: impl FnOnce(Names) -> T + Send) -> T {
    // There are no threads. The linker gives the program a stack of this size.
    if cfg!(target_family = "wasm") {
        return f(Names::default());
    }
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(size)
            .spawn_scoped(s, || f(Names::default()))
            .expect("a thread for the kernel")
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

impl Kernel {
    /// A kernel for the function given to [`on_stack`]. Its names go on after `names`.
    pub fn on_stack(names: Names) -> Kernel {
        Kernel::new(names, STACK)
    }

    /// `stack` is the size of the current thread's stack, of which almost nothing is used yet.
    fn new(mut names: Names, stack: usize) -> Kernel {
        let known = Known {
            bool_: names.id("Bool"),
            true_: names.id("True"),
            false_: names.id("False"),
            eq: names.id("Eq"),
            refl: names.id("Refl"),
            and: names.id("And"),
            intro: names.id("Intro"),
        };
        Kernel {
            names,
            terms: Terms::default(),
            env: Env::default(),
            known,
            heap: eval::Heap::new(eval::stack_position().saturating_sub(stack - (4 << 20))),
            natives: vec![],
            guard: Default::default(),
            memory: Default::default(),
        }
    }
}

/// What the Scala kernel cannot be asked. All other tests are the comparison with it, see `trace`.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::Flags;
    use crate::env::{Constructor, Inductive};
    use crate::term::{Name, Term};

    /// `N` with `Zero` and `Succ`. Returns the type and the constructors.
    fn numbers(k: &mut Kernel) -> (Name, Term, Term, Term) {
        let [n, zero, succ] = ["N", "Zero", "Succ"].map(|s| k.names.id(s));
        let ty = k.terms.ind(n);
        let ctors = vec![Constructor { name: zero, ..Default::default() }, Constructor { name: succ, fields: vec![ty], ..Default::default() }];
        k.check_inductives(&[Inductive { name: n, sort: 1, ctors, ..Default::default() }]).unwrap();
        (n, ty, k.terms.ctor(n, zero), k.terms.ctor(n, succ))
    }

    fn number(k: &mut Kernel, zero: Term, succ: Term, n: usize) -> Term {
        (0..n).fold(zero, |t, _| k.terms.app(succ, t))
    }

    #[test]
    fn normal_forms_keep_names() {
        with_stack(|k| {
            let (_, ty, zero, _) = numbers(k);
            let [x, y, add] = ["x", "y", "add"].map(|s| k.names.id(s));
            let v = k.terms.var(0);
            // (x => (y => y))(Zero), next to the same function with another name.
            let inner = k.terms.lam(ty, v);
            let (named, other) = (k.terms.named(inner, y), k.terms.named(inner, x));
            let outer = k.terms.lam(ty, named);
            let t = k.terms.app(outer, zero);
            let normal = k.normalize(&[], t).unwrap();
            assert_eq!((normal, k.terms.name(normal)), (named, Some(y)));
            assert!(named != other && k.terms.same(named, other) && k.terms.plain(other) == inner);
            // A recursive function that waits for a variable is still called `add`.
            let f = k.terms.pi(ty, ty);
            let fix = k.terms.fix(0, f, inner);
            let fix = k.terms.named(fix, add);
            let normal = k.normalize(&[], fix).unwrap();
            assert_eq!(k.terms.name(normal), Some(add));
        });
    }

    #[test]
    fn deep_terms_are_checked_or_refused() {
        let answer = |size, depth| {
            with_stack_of(size, |names| {
                let k = &mut Kernel::new(names, size);
                let (_, ty, zero, succ) = numbers(k);
                let t = number(k, zero, succ, depth);
                k.check_term(&[], t, ty).and_then(|()| k.normalize(&[], t)).map(|n| n == t).map_err(|e| e.code)
            })
        };
        assert_eq!(answer(STACK, 100_000), Ok(true));
        assert_eq!(answer(16 << 20, 100_000), Err("K099"));
    }

    #[test]
    fn long_computations_are_given_up() {
        with_stack(|k| {
            let (n, ty, zero, succ) = numbers(k);
            // `double(m)` is `2 * m`, and `power(m)` applies it m times.
            let [z, s, double, power] = ["Zero", "Succ", "double", "power"].map(|s| k.names.id(s));
            let motive = k.terms.lam(ty, ty);
            let recursion = |k: &mut Kernel, name, first, step: &dyn Fn(&mut Kernel, Term) -> Term| {
                let (own, m) = (k.terms.var(2), k.terms.var(0));
                let call = k.terms.app(own, m);
                let next = step(k, call);
                let body = k.terms.match_(n, &[], motive, m, &[(z, 0, first), (s, 1, next)]);
                let (body, f) = (k.terms.lam(ty, body), k.terms.pi(ty, ty));
                let body = k.terms.fix(0, f, body);
                k.check_def(name, f, body, Flags { transparent: true, ..Default::default() }).unwrap();
                k.terms.constant(name)
            };
            let double = recursion(k, double, zero, &|k, call| {
                let once = k.terms.app(succ, call);
                k.terms.app(succ, once)
            });
            let one = number(k, zero, succ, 1);
            let power = recursion(k, power, one, &|k, call| k.terms.app(double, call));
            let mut result = |m, expected| {
                let (m, expected) = (number(k, zero, succ, m), number(k, zero, succ, expected));
                let t = k.terms.app(power, m);
                k.normalize(&[], t).map(|n| n == expected).map_err(|e| e.code)
            };
            assert_eq!(result(10, 1024), Ok(true));
            assert_eq!(result(60, 0), Err("K099"));
        });
    }
}
