//! The terms of the kernel in the syntax of Lean.

use tautic_kernel::Kernel;
use tautic_kernel::env::Inductive;
use tautic_kernel::term::{Level, PROP, Tag, Term};

/// The names of the operations in `KernelTerms.lean`, by their numbers in the kernel.
const INTEGERS: [&str; 10] = [
    "neg", "add", "sub", "mul", "div", "rem", "mod", "eq", "le", "lt",
];
const STRINGS: [&str; 14] = [
    "concat",
    "len",
    "eq",
    "contains",
    "slice",
    "fromZ",
    "isZ",
    "toZ",
    "indexOf",
    "replace",
    "trim",
    "startsWith",
    "codeAt",
    "fromCode",
];

pub fn list(all: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", all.into_iter().collect::<Vec<_>>().join(","))
}

pub fn sort(l: Level) -> String {
    if l == PROP {
        ".prop".into()
    } else {
        format!("(.type {})", l - PROP - 1)
    }
}

pub fn encode(k: &Kernel, t: Term) -> String {
    let n = k.terms.node(t);
    let of = |i: u32| encode(k, Term(i));
    let part = |i: usize| encode(k, k.terms.term_at(i));
    let name = |i: u32| format!("{:?}", k.names.get(i));
    match n.tag {
        Tag::Sort => format!("(Kernel.sort {})", sort(n.a)),
        Tag::Var => format!("(Kernel.Term.var {})", n.a),
        Tag::Const => format!("(Kernel.const {})", name(n.a)),
        Tag::Ind => format!("(Kernel.ind {})", name(n.a)),
        Tag::Ctor => format!("(Kernel.ctor {} {})", name(n.a), name(n.b)),
        Tag::Pi => format!("(Kernel.pi {} {})", of(n.a), of(n.b)),
        Tag::Lam => format!("(Kernel.lam {} {})", of(n.a), of(n.b)),
        Tag::App => format!("(Kernel.app {} {})", of(n.a), of(n.b)),
        Tag::Let => format!("(Kernel.letE {} {} {})", of(n.a), of(n.b), of(n.c)),
        Tag::Fix => format!("(Kernel.fix {} {} {})", n.a, of(n.b), of(n.c)),
        Tag::IntType => "Kernel.intTy".into(),
        Tag::StrType => "Kernel.strTy".into(),
        Tag::Int | Tag::BigInt => format!("(Kernel.intLit ({}))", k.terms.int_value(t)),
        Tag::Str => panic!("no comparison has a string"),
        Tag::Match => {
            let m = k.terms.match_parts(n);
            let params = list((0..m.num_params).map(|i| part(m.params + i)));
            let branches = (0..m.num_branches).map(|i| k.terms.branch(m, i));
            let branches = list(
                branches.map(|b| format!("({},{},{})", name(b.ctor), b.arity, encode(k, b.body))),
            );
            let (motive, scrutinee) = (encode(k, m.motive), encode(k, m.scrutinee));
            format!(
                "(Kernel.casesOn {} {params} {motive} {scrutinee} {branches})",
                name(m.ind)
            )
        }
        Tag::Mutual => {
            let members = (0..n.c / 3).map(|i| k.terms.member(n, i));
            let members = list(
                members
                    .map(|(at, ty, body)| format!("({at},{},{})", encode(k, ty), encode(k, body))),
            );
            format!("(Kernel.group {members} {})", n.b)
        }
        Tag::Op => {
            let args = list(k.terms.words(n).map(part));
            match n.b.checked_sub(16) {
                None => format!("(Kernel.intOp .{} {args})", INTEGERS[n.b as usize]),
                Some(op) => format!("(Kernel.strOp .{} {args})", STRINGS[op as usize]),
            }
        }
        Tag::Farkas => {
            let (first, second) = k.terms.witnesses(n);
            let all = |ws: Vec<(Term, Term)>| {
                list(
                    ws.iter()
                        .map(|w| format!("({},({}))", encode(k, w.0), k.terms.int_value(w.1))),
                )
            };
            format!(
                "(Kernel.farkas {} {} {})",
                part(n.a as usize),
                all(first),
                all(second)
            )
        }
    }
}

pub fn family(k: &Kernel, d: &Inductive) -> String {
    let terms = |ts: &[Term]| list(ts.iter().map(|t| encode(k, *t)));
    let ctors = d.ctors.iter().map(|c| {
        let proofs = list(c.proofs.iter().map(bool::to_string));
        format!(
            "⟨{:?},{},{},{proofs}⟩",
            k.names.get(c.name),
            terms(&c.fields),
            terms(&c.indices)
        )
    });
    let (name, params, indices) = (k.names.get(d.name), terms(&d.params), terms(&d.indices));
    format!(
        "(⟨{name:?},{params},{indices},{},{},{}⟩ : Kernel.Family)",
        sort(d.sort),
        list(ctors),
        d.singleton
    )
}
