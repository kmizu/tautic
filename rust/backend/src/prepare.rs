//! Two passes before the ownership check: clones for the values of traits, and integers for `BigUInt`.

use tautic_extracted::Facts;
use num_bigint::BigInt;
use tautic_extracted::{At, Branch, Expr, IntOp, Module, Node, Seq, Ty, Type};
use tautic_kernel::term::{Fast, Name, Names};

/// `clone` is the identity in proofs. Native code copies the value.
pub const CLONE: &str = "clone";

/// Makes a program ready for the ownership check.
pub fn prepare(module: &mut Module, names: &mut Names, facts: &Facts) {
    if module.data.iter().any(|d| facts.traits.contains_key(&d.name)) {
        share(module, names, facts);
    }
    integers(module, names, facts);
}

/// The second pass alone, for a target with a garbage collector.
pub fn integers(module: &mut Module, names: &mut Names, facts: &Facts) {
    if facts.numbers {
        lower(module, names, facts.divisions);
    }
}

trait Build {
    fn plain(&mut self, node: Node) -> Expr;
    /// `node` in place of `e`.
    fn instead(&mut self, e: Expr, node: Node) -> Expr;
    fn list(&mut self, items: &[Expr]) -> Seq<Expr>;
}
impl Build for Module {
    fn plain(&mut self, node: Node) -> Expr {
        self.add(node, At::default())
    }
    fn instead(&mut self, e: Expr, node: Node) -> Expr {
        self.add(node, self.at(e))
    }
    fn list(&mut self, items: &[Expr]) -> Seq<Expr> {
        self.exprs.add(items.iter().copied())
    }
}

/// Applies `f` to the parts of `e`. The result is `e` if nothing changes.
fn map(m: &mut Module, e: Expr, f: &mut impl FnMut(&mut Module, Expr) -> Expr) -> Expr {
    fn all(m: &mut Module, args: Seq<Expr>, f: &mut impl FnMut(&mut Module, Expr) -> Expr) -> Seq<Expr> {
        let new: Vec<Expr> = args.iter().map(|i| f(m, m.exprs.at(i))).collect();
        if new == m.exprs.get(args) { args } else { m.exprs.add(new) }
    }
    let old = m.get(e);
    let new = match old {
        Node::App(a, b) => Node::App(f(m, a), f(m, b)),
        Node::Let(n, a, b) => Node::Let(n, f(m, a), f(m, b)),
        Node::Lam(n, t, b) => Node::Lam(n, t, f(m, b)),
        Node::IntOp(op, args) => Node::IntOp(op, all(m, args, f)),
        Node::TextOp(op, args) => Node::TextOp(op, all(m, args, f)),
        Node::Ctor { ind, ctor, types, args } => Node::Ctor { ind, ctor, types, args: all(m, args, f) },
        Node::Match(ind, value, branches) => {
            let value = f(m, value);
            let mut new = m.branches.get(branches).to_vec();
            new.iter_mut().for_each(|b| b.body = f(m, b.body));
            Node::Match(ind, value, if new == m.branches.get(branches) { branches } else { m.branches.add(new) })
        }
        _ => old,
    };
    if new == old { e } else { m.instead(e, new) }
}

/// Clones the value of a trait at each use. The compiler passes these values to `using` parameters, so nobody could
/// write the `clone` that the ownership check would ask for.
fn share(m: &mut Module, names: &mut Names, facts: &Facts) {
    let mut fields: Fast<(Name, Name), Vec<Ty>> = Fast::default();
    for d in &m.data {
        for c in &d.constructors {
            fields.insert((d.name, c.name), c.fields.iter().map(|f| f.1).collect());
        }
    }
    let traits = m.types.clone();
    let share = Share { clone: names.id(CLONE), names, fields, is_trait: &|t| matches!(traits.get(t), Type::Data(n, _) if facts.traits.contains_key(&n)) };
    for i in 0..m.defs.len() {
        let mut scope = Scope::default();
        for (n, t) in &m.defs[i].params {
            share.add(&mut scope, *n, *t);
        }
        m.defs[i].body = share.visit(m, m.defs[i].body, &scope);
    }
}

/// The variables with values of traits.
type Scope = Vec<(Name, Ty)>;

struct Share<'a> {
    clone: Name,
    names: &'a Names,
    fields: Fast<(Name, Name), Vec<Ty>>,
    is_trait: &'a dyn Fn(Ty) -> bool,
}

impl Share<'_> {
    fn add(&self, scope: &mut Scope, name: Name, ty: Ty) {
        scope.retain(|v| v.0 != name);
        if (self.is_trait)(ty) {
            scope.push((name, ty));
        }
    }
    fn clone_of(&self, m: &mut Module, name: Name, ty: Ty) -> Node {
        let types = m.type_args.add([ty]);
        let f = m.plain(Node::Const(self.clone, types));
        let x = m.plain(Node::Var(name));
        Node::App(f, x)
    }
    /// The body of a function, below its parameters.
    fn function(&self, m: &mut Module, e: Expr, scope: &Scope) -> Expr {
        let Node::Lam(n, t, body) = m.get(e) else { return self.visit(m, e, scope) };
        let mut inner = scope.clone();
        self.add(&mut inner, n, t);
        let new = self.function(m, body, &inner);
        if new == body { e } else { m.instead(e, Node::Lam(n, t, new)) }
    }
    fn visit(&self, m: &mut Module, e: Expr, scope: &Scope) -> Expr {
        match m.get(e) {
            Node::Var(n) => match scope.iter().find(|v| v.0 == n) {
                Some(&(_, ty)) => {
                    let node = self.clone_of(m, n, ty);
                    m.instead(e, node)
                }
                None => e,
            },
            // A clone that is written down already.
            Node::App(f, a) if matches!((m.get(f), m.get(a)), (Node::Const(c, _), Node::Var(_)) if c == self.clone) => e,
            Node::Lam(..) => {
                // A closure takes what it uses with it, so each one gets a clone of its own.
                let mut inside = self.function(m, e, scope);
                let mut used: Vec<_> = scope.iter().copied().filter(|(n, _)| m.mentions(e, *n)).collect();
                used.sort_by(|a, b| self.names.get(a.0).encode_utf16().cmp(self.names.get(b.0).encode_utf16()));
                for (n, ty) in used {
                    let copy = self.clone_of(m, n, ty);
                    let copy = m.plain(copy);
                    inside = m.instead(e, Node::Let(n, copy, inside));
                }
                inside
            }
            Node::Let(n, value, body) => {
                let new = self.visit(m, value, scope);
                let mut inner = scope.clone();
                inner.retain(|v| v.0 != n);
                let rest = self.visit(m, body, &inner);
                if (new, rest) == (value, body) { e } else { m.instead(e, Node::Let(n, new, rest)) }
            }
            Node::Match(ind, value, branches) => {
                let value = self.visit(m, value, scope);
                let mut new = Vec::with_capacity(branches.len());
                for i in branches.iter() {
                    let b = m.branches.at(i);
                    let mut inner = scope.clone();
                    let bound = m.names.get(b.fields);
                    inner.retain(|v| !bound.contains(&v.0));
                    let types = self.fields.get(&(ind, b.ctor)).map_or(&[][..], |f| f);
                    for (n, t) in bound.iter().zip(types) {
                        self.add(&mut inner, *n, *t);
                    }
                    new.push(Branch { body: self.visit(m, b.body, &inner), ..b });
                }
                let new = m.branches.add(new);
                m.instead(e, Node::Match(ind, value, new))
            }
            _ => map(m, e, &mut |m, a| self.visit(m, a, scope)),
        }
    }
}

/// What a definition of the library computes.
#[derive(Clone, Copy)]
enum Shortcut {
    Op(IntOp),
    /// 0 if the first number is not greater than the second one, or their difference.
    Minus,
    First,
    /// 0 for a negative number.
    AtLeast0,
}

/// Represents the library's `BigUInt` as an integer.
///
/// Proofs see the numbers `Zero`, `Succ(Zero)` and so on, and a compiled program computes with `BigInt`: `Succ(n)` adds
/// 1, a `match` compares with 0 and subtracts 1, and the operations of the library that recurse on the number become
/// those of `BigInt`.
fn lower(m: &mut Module, names: &mut Names, divisions: bool) {
    let mut fast: Fast<Name, Shortcut> = Fast::default();
    use Shortcut::*;
    let mut set = |n: &str, f| fast.insert(names.id(n), f);
    for (n, f) in [("add", Op(IntOp::Add)), ("mul", Op(IntOp::Mul)), ("beq", Op(IntOp::Eq)), ("ble", Op(IntOp::Le)), ("blt", Op(IntOp::Lt))] {
        set(n, f);
    }
    set("sub", Minus);
    set("bigUIntToBigInt", First);
    set("bigIntToBigUInt", AtLeast0);
    if divisions {
        set("divBigUInt", Op(IntOp::Div));
        set("modBigUInt", Op(IntOp::Rem));
    }
    let mut id = |s: &str| names.id(s);
    let known = Known {
        number: id("BigUInt"),
        zero: id("Zero"),
        succ: id("Succ"),
        literal: id("bigUIntLiteral"),
        digits: id("BinaryDigits"),
        end: id("End"),
        odd: id("Odd"),
        bool: id("Bool"),
        yes: id("True"),
        no: id("False"),
    };
    let zero = m.plain(Node::Int(0));
    let mut l = Lower { known, names, zero, count: 0, types: Vec::new() };
    let number = l.known.number;
    m.data.retain(|d| d.name != number);
    for i in 0..m.data.len() {
        for k in 0..m.data[i].constructors.len() {
            for f in 0..m.data[i].constructors[k].fields.len() {
                let t = m.data[i].constructors[k].fields[f].1;
                m.data[i].constructors[k].fields[f].1 = l.ty(m, t);
            }
        }
    }
    for i in 0..m.defs.len() {
        let old = m.defs[i].body;
        let body = match fast.get(&m.defs[i].name) {
            None => l.expr(m, old),
            Some(f) => {
                let params: Vec<Name> = m.defs[i].params.iter().map(|p| p.0).collect();
                let xs: Vec<Expr> = params.into_iter().map(|n| m.plain(Node::Var(n))).collect();
                let e = match *f {
                    Op(op) => l.op(m, op, &xs),
                    Minus => {
                        let (small, rest) = (l.op(m, IntOp::Le, &xs), l.op(m, IntOp::Sub, &xs));
                        l.choose(m, small, zero, rest)
                    }
                    First => xs[0],
                    AtLeast0 => {
                        let small = l.op(m, IntOp::Le, &[&xs[..], &[zero]].concat());
                        l.choose(m, small, zero, xs[0])
                    }
                };
                m.locate(e, m.at(old));
                e
            }
        };
        m.defs[i].body = body;
        for k in 0..m.defs[i].params.len() {
            let t = m.defs[i].params[k].1;
            m.defs[i].params[k].1 = l.ty(m, t);
        }
        let result = m.defs[i].result;
        m.defs[i].result = l.ty(m, result);
    }
}

struct Known {
    number: Name,
    zero: Name,
    succ: Name,
    literal: Name,
    digits: Name,
    end: Name,
    odd: Name,
    bool: Name,
    yes: Name,
    no: Name,
}

struct Lower<'a> {
    known: Known,
    names: &'a mut Names,
    /// The node that stands for every new 0. It has no place.
    zero: Expr,
    count: u32,
    types: Vec<Option<Ty>>,
}

impl Lower<'_> {
    fn fresh(&mut self) -> Name {
        self.count += 1;
        self.names.id(&format!("number${}", self.count))
    }
    fn op(&self, m: &mut Module, op: IntOp, args: &[Expr]) -> Expr {
        let args = m.list(args);
        m.plain(Node::IntOp(op, args))
    }
    fn choose(&self, m: &mut Module, condition: Expr, yes: Expr, no: Expr) -> Expr {
        let k = &self.known;
        let branch = |ctor, body| Branch { ctor, fields: Seq::default(), body };
        let branches = m.branches.add([branch(k.yes, yes), branch(k.no, no)]);
        m.plain(Node::Match(k.bool, condition, branches))
    }
    fn ty(&mut self, m: &mut Module, t: Ty) -> Ty {
        let i = t.0 as usize;
        if let Some(Some(new)) = self.types.get(i) {
            return *new;
        }
        let number = self.known.number;
        let new = m.types.map(t, &mut |types, t| matches!(types.get(t), Type::Data(n, args) if n == number && args.is_empty()).then_some(Ty::INT));
        self.types.resize(self.types.len().max(i + 1), None);
        self.types[i] = Some(new);
        new
    }
    fn tys(&mut self, m: &mut Module, args: Seq<Ty>) -> Seq<Ty> {
        let new: Vec<Ty> = args.iter().map(|i| self.ty(m, m.type_args.at(i))).collect();
        if new == m.type_args.get(args) { args } else { m.type_args.add(new) }
    }
    fn plus(&self, m: &mut Module, e: Expr, n: BigInt) -> Expr {
        let node = match m.number(m.get(e)) {
            Some(old) => m.int(old + n),
            None => {
                let n = m.int(n);
                let n = m.plain(n);
                return self.op(m, IntOp::Add, &[e, n]);
            }
        };
        m.plain(node)
    }
    /// The only argument of a constructor.
    fn only(m: &Module, args: Seq<Expr>) -> Option<Expr> {
        if let [a] = m.exprs.get(args) { Some(*a) } else { None }
    }
    /// The number that a chain of binary digits stands for.
    fn digits(&self, m: &Module, mut e: Expr) -> Option<BigInt> {
        let mut bits = Vec::new();
        loop {
            match m.get(e) {
                Node::Ctor { ind, ctor, args, .. } if ind == self.known.digits => {
                    if ctor == self.known.end {
                        break;
                    }
                    bits.push(ctor == self.known.odd);
                    e = Self::only(m, args)?;
                }
                _ => return None,
            }
        }
        Some(bits.iter().rev().fold(BigInt::ZERO, |n, odd| n * 2 + *odd as u32))
    }
    fn expr(&mut self, m: &mut Module, e: Expr) -> Expr {
        let k = &self.known;
        let new = match m.get(e) {
            Node::Ctor { ind, ctor, .. } if ind == k.number && ctor == k.zero => self.zero,
            Node::Ctor { ind, args, .. } if ind == k.number && args.is_empty() => {
                let n = self.fresh();
                let x = m.plain(Node::Var(n));
                let body = self.plus(m, x, 1.into());
                m.plain(Node::Lam(n, Ty::INT, body))
            }
            Node::Ctor { ind, .. } if ind == k.number => {
                // A literal is a long chain of `Succ`.
                let (mut n, mut rest) = (0u64, e);
                while let Node::Ctor { ind, ctor, args, .. } = m.get(rest)
                    && (ind, ctor) == (k.number, k.succ)
                    && let Some(inner) = Self::only(m, args)
                {
                    n += 1;
                    rest = inner;
                }
                let rest = self.expr(m, rest);
                self.plus(m, rest, n.into())
            }
            Node::App(f, digits) if matches!(m.get(f), Node::Const(n, _) if n == k.literal) => match self.digits(m, digits) {
                Some(n) => {
                    let n = m.int(n);
                    m.plain(n)
                }
                None => {
                    let f = m.plain(Node::Const(k.literal, Seq::default()));
                    let digits = self.expr(m, digits);
                    m.plain(Node::App(f, digits))
                }
            },
            Node::Match(ind, value, branches) if ind == k.number => {
                let value = self.expr(m, value);
                let taken = |n: Name| m.branches.get(branches).iter().any(|b| m.names.get(b.fields).contains(&n));
                match m.get(value) {
                    // The branch may bind the name of the number again.
                    Node::Var(n) if !taken(n) => self.on(m, value, branches),
                    _ => {
                        let n = self.fresh();
                        let x = m.plain(Node::Var(n));
                        let body = self.on(m, x, branches);
                        m.plain(Node::Let(n, value, body))
                    }
                }
            }
            Node::Const(n, types) => {
                let new = self.tys(m, types);
                if new == types { e } else { m.instead(e, Node::Const(n, new)) }
            }
            Node::Ctor { ind, ctor, types, args } => {
                let new = self.tys(m, types);
                let args: Vec<Expr> = args.iter().map(|i| self.expr(m, m.exprs.at(i))).collect();
                let args = m.list(&args);
                m.instead(e, Node::Ctor { ind, ctor, types: new, args })
            }
            Node::Lam(n, t, body) => {
                let (new, inner) = (self.ty(m, t), self.expr(m, body));
                if (new, inner) == (t, body) { e } else { m.instead(e, Node::Lam(n, new, inner)) }
            }
            _ => map(m, e, &mut |m, a| self.expr(m, a)),
        };
        if new != self.zero {
            m.locate(new, m.at(e));
        }
        new
    }
    /// A `match` on the number `s`.
    fn on(&mut self, m: &mut Module, s: Expr, branches: Seq<Branch>) -> Expr {
        let (mut zero, mut succ) = (None, None);
        for i in branches.iter() {
            let b = m.branches.at(i);
            let mut inner = self.expr(m, b.body);
            // The smaller number is only computed where it is used.
            if let Some(&n) = m.names.get(b.fields).first()
                && m.mentions(b.body, n)
            {
                let one = m.plain(Node::Int(1));
                let less = self.op(m, IntOp::Sub, &[s, one]);
                inner = m.plain(Node::Let(n, less, inner));
            }
            *(if b.ctor == self.known.zero { &mut zero } else { &mut succ }) = Some(inner);
        }
        let test = self.op(m, IntOp::Eq, &[s, self.zero]);
        self.choose(m, test, zero.expect("a branch for Zero"), succ.expect("a branch for Succ"))
    }
}
