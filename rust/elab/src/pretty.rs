//! Terms as text, in the syntax of the language where it has one.

use crate::terms::View;
use crate::{Ctx, Elab, Name, Term, sym};
use num_bigint::BigInt;
use tautic_kernel::term::{META, OPEN, op};

pub fn sort(level: u32) -> String {
    match level {
        0 => "Prop".into(),
        1 => "Type".into(),
        n => format!("Type{}", n - 1),
    }
}

/// How many leading type arguments of a function are not shown.
fn hidden_type_args(f: &str) -> Option<usize> {
    Some(match f {
        "map" | "foldLeft" | "vecMap" | "swap" => 2,
        "length" | "append" | "reverse" | "filter" | "treeSize" | "mirror" | "flatten" | "vecHead" | "vecAppend" | "enqueue"
        | "dequeue" | "peek" | "toList" => 1,
        _ => return None,
    })
}

fn fresh(base: &str, used: &[String]) -> String {
    let is_used = |s: &str| used.iter().any(|u| u == s);
    if base.is_empty() || base == "_" {
        return "_".into();
    }
    if !is_used(base) {
        return base.into();
    }
    (1..).map(|i| format!("{base}{i}")).find(|s| !is_used(s)).unwrap()
}

fn escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n").replace('\r', "\\r").replace('\t', "\\t")
}

fn constructor(ind: &str, ctor: &str) -> String {
    match (ind, ctor) {
        ("And", "Intro") => "And".into(),
        ("Or", "Inl") => "Or.Left".into(),
        ("Or", "Inr") => "Or.Right".into(),
        _ => format!("{ind}.{ctor}"),
    }
}

struct Printer<'a> {
    e: &'a Elab,
    /// The names of the variables, the outermost first.
    names: Vec<String>,
    out: String,
    /// Whether functions are written out instead of named.
    full: bool,
}

impl Elab {
    pub fn show(&self, t: Term, ctx: Ctx) -> String {
        let names = self.contexts.names(ctx);
        self.show_with(t, &names)
    }

    /// `names` are those of the variables, the outermost first.
    pub fn show_with(&self, t: Term, names: &[Name]) -> String {
        self.print(t, names, false)
    }

    pub fn show_full(&self, t: Term) -> String {
        self.print(t, &[], true)
    }

    fn print(&self, t: Term, names: &[Name], full: bool) -> String {
        if self.quiet {
            return String::new();
        }
        let names = names.iter().map(|n| self.text(*n).to_string()).collect();
        let mut p = Printer { e: self, names, out: String::new(), full };
        p.term(t, 0);
        p.out
    }

    /// The number that a closed term of `BigUInt` stands for.
    pub fn big_uint_value(&self, mut t: Term) -> Option<BigInt> {
        let mut count = 0u64;
        loop {
            match self.view(t) {
                View::App(f, x) => match self.view(f) {
                    View::Ctor(sym::BIG_UINT, sym::SUCC) => {
                        count += 1;
                        t = x;
                    }
                    View::Ctor(sym::BIG_UINT, sym::ZERO) if count == 0 && matches!(self.view(x), View::Int) => {
                        return Some(count.into());
                    }
                    View::Const(sym::BIG_UINT_LITERAL) => return Some(self.digits_value(x)? + count),
                    _ => return None,
                },
                View::Ctor(sym::BIG_UINT, sym::ZERO) => return Some(count.into()),
                // The evaluator of programs keeps an integer in the number.
                View::Int if count == 1 => return Some(self.k.terms.int_value(t)),
                _ => return None,
            }
        }
    }

    fn digits_value(&self, mut t: Term) -> Option<BigInt> {
        let mut n = BigInt::ZERO;
        let mut bit = 0;
        loop {
            match self.view(t) {
                View::Ctor(sym::BINARY_DIGITS, sym::END) => return Some(n),
                View::App(f, rest) => {
                    match self.view(f) {
                        View::Ctor(sym::BINARY_DIGITS, sym::ODD) => n.set_bit(bit, true),
                        View::Ctor(sym::BINARY_DIGITS, sym::EVEN) => {}
                        _ => return None,
                    }
                    bit += 1;
                    t = rest;
                }
                _ => return None,
            }
        }
    }

    /// A literal of `BigUInt` that is too large for a chain of `Succ`: its binary digits, the lowest one first.
    pub fn large_number(&mut self, n: &BigInt) -> Term {
        let mut digits = self.ctor(sym::BINARY_DIGITS, sym::END);
        for i in (0..n.bits()).rev() {
            let digit = self.ctor(sym::BINARY_DIGITS, if n.bit(i) { sym::ODD } else { sym::EVEN });
            digits = self.app(digit, digits);
        }
        let f = self.constant(sym::BIG_UINT_LITERAL);
        self.app(f, digits)
    }

    /// The name of a constant or of a function that is written out.
    pub fn function_name(&self, t: Term) -> Option<Name> {
        match self.view(t) {
            View::Const(n) => Some(n),
            View::Fix(..) => Some(self.binder(t)),
            View::Mutual(_, selected) => self.k.terms.name_list(t).get(selected as usize).copied(),
            _ => None,
        }
    }

    fn list_elements(&self, mut t: Term) -> Option<Vec<Term>> {
        let mut found = vec![];
        loop {
            let (head, args) = self.split(t);
            match (self.view(head), &args[..]) {
                (View::Ctor(sym::LIST, sym::NIL), [_]) => return Some(found),
                (View::Ctor(sym::LIST, sym::CONS), &[_, x, rest]) => {
                    found.push(x);
                    t = rest;
                }
                _ => return None,
            }
        }
    }
}

impl Printer<'_> {
    fn put(&mut self, s: &str) {
        self.out.push_str(s);
    }

    /// Write with `f`, in parentheses if `paren`.
    fn paren(&mut self, paren: bool, f: impl FnOnce(&mut Self)) {
        if paren {
            self.put("(");
        }
        f(self);
        if paren {
            self.put(")");
        }
    }

    /// `left word right`, whose own level is `own`.
    fn infix(&mut self, prec: u32, own: u32, (l, lp): (Term, u32), word: &str, (r, rp): (Term, u32)) {
        self.paren(prec > own, |p| {
            p.term(l, lp);
            p.put(" ");
            p.put(word);
            p.put(" ");
            p.term(r, rp);
        });
    }

    fn list(&mut self, terms: &[Term]) {
        for (i, &t) in terms.iter().enumerate() {
            if i > 0 {
                self.put(", ");
            }
            self.term(t, 0);
        }
    }

    fn call(&mut self, f: &str, args: &[Term]) {
        self.put(f);
        self.put("(");
        self.list(args);
        self.put(")");
    }

    /// Write `t` where a variable called `name` is bound.
    fn under(&mut self, name: String, t: Term, prec: u32) {
        self.names.push(name);
        self.term(t, prec);
        self.names.pop();
    }

    fn term(&mut self, t: Term, prec: u32) {
        let e = self.e;
        if !self.full {
            if let Some(n) = e.big_uint_value(t) {
                return self.put(&n.to_string());
            }
            if let Some(elements) = e.list_elements(t) {
                self.put("[");
                self.list(&elements);
                return self.put("]");
            }
        }
        match e.view(t) {
            View::Sort(level) => self.put(&sort(level)),
            View::Var(i) => match self.names.len().checked_sub(i as usize + 1) {
                Some(at) => {
                    let name = self.names[at].clone();
                    self.put(&name);
                }
                None => self.put(&format!("#v{i}")),
            },
            View::Const(n) => self.constant(n),
            View::Ind(n) => self.put(e.text(n)),
            View::Ctor(sym::BOOL, sym::TRUE) if !self.full => self.put("true"),
            View::Ctor(sym::BOOL, sym::FALSE) if !self.full => self.put("false"),
            View::Ctor(ind, ctor) => self.put(&constructor(e.text(ind), e.text(ctor))),
            View::IntType => self.put("BigInt"),
            View::Int => self.put(&format!("{}z", e.k.terms.int_value(t))),
            View::StrType => self.put("String"),
            View::Str(s) => self.put(&format!("\"{}\"", escape(e.text(s)))),
            View::Farkas(_) => self.put("<z-farkas>"),
            View::Op(o) => {
                let args: Vec<Term> = e.parts(t).into_iter().map(|p| p.0).collect();
                self.operation(o, &args, prec);
            }
            View::Pi(domain, codomain) => self.paren(prec > 1, |p| {
                if e.mentions_var(codomain, 0) {
                    p.function(t, domain, codomain);
                } else {
                    p.term(domain, 2);
                    p.put(" => ");
                    p.under("_".into(), codomain, 1);
                }
            }),
            View::Lam(domain, body) => self.paren(prec > 1, |p| p.function(t, domain, body)),
            View::App(..) => self.application(t, prec),
            View::Let(ty, value, body) => {
                let name = fresh(e.text(e.binder(t)), &self.names);
                self.paren(prec > 0, |p| {
                    p.put(&format!("{{ val {name}: "));
                    p.term(ty, 0);
                    p.put(" = ");
                    p.term(value, 0);
                    p.put("; ");
                    p.under(name, body, 0);
                    p.put(" }");
                });
            }
            View::Match(m) => self.paren(prec > 0, |p| {
                p.term(m.scrutinee, 8);
                p.put(" match { ");
                let mut fields = e.k.terms.name_list(t).iter();
                let depth = p.names.len();
                for i in 0..m.num_branches {
                    let b = e.k.terms.branch(m, i);
                    for _ in 0..b.arity {
                        let name = fresh(fields.next().map_or("_", |n| e.text(*n)), &p.names);
                        p.names.push(name);
                    }
                    let shown = if b.arity == 0 { String::new() } else { format!("({})", p.names[depth..].join(", ")) };
                    let separator = if i > 0 { "; " } else { "" };
                    p.put(&format!("{separator}case {}{shown} => ", constructor(e.text(m.ind), e.text(b.ctor))));
                    p.term(b.body, 0);
                    p.names.truncate(depth);
                }
                p.put(" }");
            }),
            View::Fix(decreasing, ty, body) => {
                let own = e.text(e.binder(t));
                if !self.full {
                    return self.put(own);
                }
                let name = fresh(own, &self.names);
                self.put(&format!("fix {name}[{decreasing}]: "));
                self.term(ty, 0);
                self.put(" = ");
                self.under(name, body, 0);
            }
            View::Mutual(n, selected) => {
                let own: Vec<&str> = e.k.terms.name_list(t).iter().map(|n| e.text(*n)).collect();
                let chosen = own.get(selected as usize).map_or(format!("mutual#{selected}"), |s| s.to_string());
                if !self.full {
                    return self.put(&chosen);
                }
                self.put("mutual { ");
                let depth = self.names.len();
                for (i, name) in own.iter().enumerate() {
                    let (decreasing, ty, body) = e.k.terms.member(n, i as u32);
                    self.put(&format!("{}{name}[{decreasing}]: ", if i > 0 { "; " } else { "" }));
                    self.term(ty, 0);
                    self.put(" = ");
                    for f in &own {
                        let f = fresh(f, &self.names);
                        self.names.push(f);
                    }
                    self.term(body, 0);
                    self.names.truncate(depth);
                }
                self.put(&format!(" }}.{chosen}"));
            }
        }
    }

    fn constant(&mut self, n: Name) {
        match n {
            META.. => self.put(&format!("$meta_{}", n - META)),
            // The goal knows what the hole is called.
            OPEN.. => self.put(&format!("?{}", self.e.hole_name(n))),
            _ => self.put(self.e.text(n)),
        }
    }

    /// `(x: domain) => body`
    fn function(&mut self, t: Term, domain: Term, body: Term) {
        let name = fresh(self.e.text(self.e.binder(t)), &self.names);
        self.put(&format!("({name}: "));
        self.term(domain, 0);
        self.put(") => ");
        self.under(name, body, 1);
    }

    fn operation(&mut self, o: u32, args: &[Term], prec: u32) {
        let (infix, own, right) = match o {
            op::ADD => ("+", 6, 7),
            op::SUB => ("-", 6, 7),
            op::MUL => ("*", 7, 8),
            op::DIV => ("/", 7, 8),
            op::REM => ("%", 7, 8),
            op::CONCAT => ("++", 6, 7),
            op::EQ | op::STR_EQ => ("==", 4, 5),
            op::LE => ("<=", 4, 5),
            op::LT => ("<", 4, 5),
            op::NEG => {
                return self.paren(prec > 7, |p| {
                    p.put("-");
                    p.term(args[0], 8);
                });
            }
            _ => return self.call(self.e.text(primitive_name(o)), args),
        };
        let left = if own == 4 { 5 } else { own };
        self.infix(prec, own, (args[0], left), infix, (args[1], right));
    }

    fn application(&mut self, t: Term, prec: u32) {
        let e = self.e;
        let (head, args) = e.split(t);
        if !self.full {
            // A hole stands before the variables that it may use.
            if let View::Const(n @ OPEN..META) = e.view(head) {
                let rest = &args[(e.goals.depth(n) as usize).min(args.len())..];
                self.constant(n);
                if !rest.is_empty() {
                    self.call("", rest);
                }
                return;
            }
            match (e.view(head), &args[..]) {
                (View::Ind(sym::EQ), &[_, l, r]) => return self.infix(prec, 4, (l, 5), "===", (r, 5)),
                (View::Ind(sym::AND), &[l, r]) => return self.infix(prec, 3, (l, 4), "and", (r, 3)),
                (View::Ind(sym::OR), &[l, r]) => return self.infix(prec, 2, (l, 3), "or", (r, 2)),
                (View::Const(sym::NOT), &[x]) => {
                    return self.paren(prec > 7, |p| {
                        p.put("~");
                        p.term(x, 7);
                    });
                }
                (View::Ctor(sym::AND, sym::INTRO), &[_, _, ref values @ ..]) if values.len() == 2 => {
                    return self.call("And", values);
                }
                (View::Ctor(sym::OR, c @ (sym::INL | sym::INR)), &[_, _, ref values @ ..]) if values.len() == 1 => {
                    return self.call(if c == sym::INL { "Or.Left" } else { "Or.Right" }, values);
                }
                (View::Ctor(sym::LIST, sym::CONS), &[_, l, r]) => return self.infix(prec, 5, (l, 6), "::", (r, 5)),
                (View::Ind(n @ (sym::LIST | sym::OPTION | sym::TREE)), &[_]) | (View::Ind(n @ sym::PAIR), &[_, _]) => {
                    self.put(e.text(n));
                    self.put("[");
                    self.list(&args);
                    return self.put("]");
                }
                (View::Ind(sym::VEC), &[ty, len]) => {
                    self.put("Vec[");
                    self.term(ty, 0);
                    self.put("](");
                    self.term(len, 0);
                    return self.put(")");
                }
                _ => {}
            }
            if let Some(f) = e.function_name(head).filter(|n| *n < OPEN) {
                let f = e.text(f);
                match (f, &args[..]) {
                    ("add", &[l, r]) => return self.infix(prec, 6, (l, 6), "+", (r, 7)),
                    ("sub", &[l, r]) => return self.infix(prec, 6, (l, 6), "-", (r, 7)),
                    ("mul", &[l, r]) => return self.infix(prec, 7, (l, 7), "*", (r, 8)),
                    ("append", &[_, l, r]) => return self.infix(prec, 5, (l, 6), "++", (r, 5)),
                    ("ble", &[l, r]) => return self.infix(prec, 4, (l, 5), "<=", (r, 5)),
                    ("blt", &[l, r]) => return self.infix(prec, 4, (l, 5), "<", (r, 5)),
                    ("beq", &[l, r]) => return self.infix(prec, 4, (l, 5), "==", (r, 5)),
                    ("andBool", &[l, r]) => return self.infix(prec, 3, (l, 4), "&&", (r, 4)),
                    ("orBool", &[l, r]) => return self.infix(prec, 2, (l, 3), "||", (r, 2)),
                    ("notBool", &[x]) => {
                        return self.paren(prec > 7, |p| {
                            p.put("!");
                            p.term(x, 7);
                        });
                    }
                    _ => {}
                }
                if let Some(rest) = hidden_type_args(f).and_then(|n| args.get(n..)).filter(|r| !r.is_empty()) {
                    return self.paren(prec > 8, |p| p.call(f, rest));
                }
            }
        }
        self.paren(prec > 8, |p| {
            p.term(head, 9);
            p.call("", &args);
        });
    }
}

/// The name in programs of an operation that has no sign of its own.
pub fn primitive_name(o: u32) -> Name {
    match o {
        op::MOD => sym::BIG_INT_MOD,
        op::LEN => sym::STR_LEN,
        op::CONTAINS => sym::STR_CONTAINS,
        op::SLICE => sym::STR_SLICE,
        op::FROM_INT => sym::BIG_INT_TO_STRING,
        op::IS_INT => sym::STR_IS_BIG_INT,
        op::TO_INT => sym::STR_TO_BIG_INT,
        op::INDEX_OF => sym::STR_INDEX_OF,
        op::REPLACE => sym::STR_REPLACE,
        op::TRIM => sym::STR_TRIM,
        op::CODE_AT => sym::STR_CODE_AT,
        op::FROM_CODE => sym::STR_FROM_CODE,
        op::STARTS_WITH => sym::STR_STARTS_WITH,
        _ => unreachable!("operation {o} is written with a sign"),
    }
}
