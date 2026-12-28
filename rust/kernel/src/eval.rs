//! Normalization by evaluation. A value is known up to its outermost constructor. What is inside, and
//! the arguments of functions, are computed when they are needed, and at most once.

use crate::env::Decl;
use crate::term::{Name, Node, PROP, Tag, Term, op, small};
use crate::{Kernel, Res, fail};
use num_bigint::{BigInt, Sign};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Val(pub u32);

/// The values of the variables, the innermost first. 0 is the empty scope.
pub type Scope = u32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum V {
    /// `a` is the level.
    Sort,
    /// Domain `a`. The type is the term `c`, whose codomain is in scope `b`.
    Pi,
    /// Domain `a`. The function is the term `c`, whose body is in scope `b`.
    Lam,
    /// Type `a` with `len` arguments from `c`.
    Ind,
    /// Constructor `b` of the type `a` with `len` arguments from `c`.
    Ctor,
    IntType,
    /// The low half `a` and the high half `b`.
    Int,
    BigInt,
    StrType,
    Str,
    // Neutral values. Each has `len` eliminators from `c`: arguments and matches.
    /// The variable bound at depth `a`, counted from the outside.
    Var,
    Const,
    /// The term `a` in scope `b`, as the next two.
    Fix,
    Mutual,
    Farkas,
    /// Operation `b`, whose arguments start at `a`.
    Op,
    // Not values by themselves.
    /// The match `a` in scope `b`, among eliminators.
    Match,
    /// The term `a` in scope `b`, not computed yet.
    Delayed,
    /// Computed: the value of the term `c` in scope `b` is `a`.
    Done,
}

#[derive(Clone, Copy, Debug)]
pub struct Cell {
    pub tag: V,
    /// Whether the value is known to be data without variables.
    ground: bool,
    pub len: u16,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

pub(crate) const NONE: u32 = u32::MAX;
const RECENT: usize = 1 << 12;
/// How many steps one judgment may take.
const STEPS: u32 = 2_000_000;
/// How many values one question may use. They take 16 bytes each.
const MAX_VALUES: usize = 1 << 27;

/// How many values the elaborator keeps from one question to the next.
const KEEP: usize = 1 << 18;

pub struct Heap {
    pub(crate) cells: Vec<Cell>,
    /// Arguments of constructors and operations, and eliminators of neutral values.
    pub(crate) args: Vec<u32>,
    /// For each scope the value and type of its innermost variable, and the scope around it.
    pub(crate) scopes: Vec<(Val, Val, Scope)>,
    /// Arguments of the calls that are being computed.
    pub stack: Vec<Val>,
    /// The values of closed terms by term number, if the first part is the current question.
    closed: Vec<(u32, Val)>,
    pub types: Vec<(u32, Val)>,
    pub(crate) question: u32,
    /// Terms that were delayed lately: the question, the term, its scope and the value. Terms share many parts.
    recent: Vec<[u32; 4]>,
    /// The normal forms of values that have parts, by value number, each with the depth for which it holds.
    quoted: Vec<(u32, Term)>,
    /// The version of the declarations for which the values hold.
    version: u64,
    pub steps: u32,
    stack_end: usize,
    /// Whether the last computation that was stopped used up the stack.
    pub too_deep: bool,
}

/// An address in the current stack frame. Stacks grow towards smaller addresses.
#[inline]
pub fn stack_position() -> usize {
    let here = 0u8;
    std::hint::black_box(&here) as *const u8 as usize
}

impl Heap {
    pub fn new(stack_end: usize) -> Heap {
        let none = Val(NONE);
        Heap {
            cells: vec![],
            args: vec![],
            scopes: vec![(none, none, 0)],
            stack: vec![],
            closed: vec![],
            types: vec![],
            quoted: vec![],
            question: 0,
            recent: vec![[0; 4]; RECENT],
            version: 0,
            steps: STEPS,
            stack_end,
            too_deep: false,
        }
    }

    /// Forget all values.
    pub fn reset(&mut self) {
        self.cells.clear();
        self.quoted.clear();
        self.args.clear();
        self.scopes.truncate(1);
        self.stack.clear();
        self.steps = STEPS;
        self.question += 1;
        self.version = 0;
    }

    /// Forget all values if they are about other declarations, or too many.
    pub fn reset_if(&mut self, version: u64) {
        if self.version != version || self.cells.len() > KEEP {
            self.reset();
            self.version = version;
        }
        self.stack.clear();
        self.steps = STEPS;
    }

    /// A number that changes when all values are forgotten.
    pub fn question(&self) -> u32 {
        self.question
    }

    #[inline]
    pub fn cell(&self, v: Val) -> Cell {
        self.cells[v.0 as usize]
    }

    #[inline]
    fn put(&mut self, tag: V, len: usize, a: u32, b: u32, c: u32) -> Val {
        debug_assert!(len <= u16::MAX as usize);
        self.cells.push(Cell { tag, ground: false, len: len as u16, a, b, c });
        Val(self.cells.len() as u32 - 1)
    }

    #[inline]
    pub fn arg(&self, c: Cell, i: usize) -> Val {
        Val(self.args[c.c as usize + i])
    }

    /// Argument `i` of the operation at the head of `c`.
    pub fn op_arg(&self, c: Cell, i: u32) -> Val {
        debug_assert!(c.tag == V::Op && i < c.b >> 8);
        Val(self.args[(c.a + i) as usize])
    }

    pub fn args(&self, c: Cell) -> impl DoubleEndedIterator<Item = Val> + '_ {
        self.args[c.c as usize..c.c as usize + c.len as usize].iter().map(|&v| Val(v))
    }

    /// `c` with the values from position `from` of the stack added to its arguments or eliminators.
    fn extend(&mut self, c: Cell, from: usize) -> Res<Val> {
        let (at, len) = (c.c as usize, c.len as usize);
        if len + self.stack.len() - from > u16::MAX as usize {
            return fail("K099", "Too many arguments");
        }
        let start = if at + len == self.args.len() {
            at // The last arguments written are its own, so there is room behind them.
        } else {
            let start = self.args.len();
            self.args.extend_from_within(at..at + len);
            start
        };
        let added = &self.stack[from..];
        self.args.extend(added.iter().map(|v| v.0));
        let len = len + added.len();
        Ok(self.put(c.tag, len, c.a, c.b, start as u32))
    }

    #[inline]
    pub fn bind(&mut self, scope: Scope, value: Val) -> Scope {
        self.declare(scope, value, Val(NONE))
    }

    /// A scope with one more variable, for checking terms in it.
    #[inline]
    pub fn declare(&mut self, scope: Scope, value: Val, ty: Val) -> Scope {
        self.scopes.push((value, ty, scope));
        self.scopes.len() as u32 - 1
    }

    #[inline]
    fn lookup(&self, mut scope: Scope, mut index: u32) -> Option<(Val, Val)> {
        while index > 0 && scope != 0 {
            scope = self.scopes[scope as usize].2;
            index -= 1;
        }
        let (value, ty, _) = self.scopes[scope as usize];
        (scope != 0).then_some((value, ty))
    }

    /// The value of the innermost variable of a scope that is not empty.
    pub(crate) fn innermost(&self, scope: Scope) -> Val {
        self.scopes[scope as usize].0
    }

    /// `scope` without its innermost variable.
    pub(crate) fn outer(&self, scope: Scope) -> Scope {
        self.scopes[scope as usize].2
    }

    pub(crate) fn stack_end(&self) -> usize {
        self.stack_end
    }

    pub fn type_of(&self, scope: Scope, index: u32) -> Option<Val> {
        self.lookup(scope, index).map(|v| v.1)
    }

    pub fn var(&mut self, depth: u32) -> Val {
        self.put(V::Var, 0, depth, 0, 0)
    }

    pub fn sort(&mut self, level: u32) -> Val {
        self.put(V::Sort, 0, level, 0, 0)
    }

    pub fn atom(&mut self, tag: V) -> Val {
        self.put(tag, 0, 0, 0, 0)
    }

    pub fn ind(&mut self, name: Name, args: &[Val]) -> Val {
        let start = self.args.len() as u32;
        self.args.extend(args.iter().map(|v| v.0));
        self.put(V::Ind, args.len(), name, 0, start)
    }

    pub fn ctor(&mut self, ind: Name, ctor: Name, args: &[Val]) -> Val {
        let start = self.args.len() as u32;
        self.args.extend(args.iter().map(|v| v.0));
        self.put(V::Ctor, args.len(), ind, ctor, start)
    }

    pub fn remembered(table: &[(u32, Val)], question: u32, t: Term) -> Option<Val> {
        table.get(t.0 as usize).filter(|e| e.0 == question).map(|e| e.1)
    }

    pub fn known_type(&self, t: Term) -> Option<Val> {
        Self::remembered(&self.types, self.question, t)
    }

    pub fn remember_type(&mut self, t: Term, ty: Val, terms: usize) {
        if self.types.len() < terms {
            self.types.resize(terms, (0, Val(NONE)));
        }
        self.types[t.0 as usize] = (self.question, ty);
    }
}

fn is_neutral(tag: V) -> bool {
    matches!(tag, V::Var | V::Const | V::Fix | V::Mutual | V::Farkas | V::Op)
}

impl Kernel {
    /// Count a step, and stop when there are too many or the stack is nearly used up.
    #[inline]
    pub fn step(&mut self) -> Res<()> {
        self.heap.steps -= 1;
        if self.heap.steps == 0 || stack_position() < self.heap.stack_end || self.heap.cells.len() > MAX_VALUES {
            self.heap.steps = 1;
            self.heap.too_deep = stack_position() < self.heap.stack_end;
            return fail("K099", "Normalization step limit exceeded");
        }
        Ok(())
    }

    #[inline]
    pub fn new_judgment(&mut self) {
        self.heap.steps = STEPS;
    }

    /// The value of `t` in `scope`, computed later unless that is trivial.
    pub fn delay(&mut self, scope: Scope, t: Term) -> Val {
        let n = self.terms.node(t);
        if n.tag == Tag::Var {
            if let Some((v, _)) = self.heap.lookup(scope, n.a) {
                return v;
            }
        }
        if self.terms.loose(t) == 0 {
            if let Some(v) = Heap::remembered(&self.heap.closed, self.heap.question, t) {
                return v;
            }
            let v = self.heap.put(V::Delayed, 0, t.0, 0, 0);
            if self.heap.closed.len() <= t.0 as usize {
                self.heap.closed.resize(self.terms.len(), (0, Val(NONE)));
            }
            self.heap.closed[t.0 as usize] = (self.heap.question, v);
            return v;
        }
        let slot = (t.0.wrapping_mul(0x9E37_79B1) >> 7).wrapping_add(scope) as usize % RECENT;
        if let [question, from, within, v] = self.heap.recent[slot]
            && (question, from, within) == (self.heap.question, t.0, scope)
        {
            return Val(v);
        }
        let v = self.heap.put(V::Delayed, 0, t.0, scope, 0);
        self.heap.recent[slot] = [self.heap.question, t.0, scope, v.0];
        v
    }

    /// The computed value for `v`, and its cell.
    #[inline]
    pub fn force(&mut self, v: Val) -> Res<(Val, Cell)> {
        let c = self.heap.cell(v);
        match c.tag {
            V::Done => Ok((Val(c.a), self.heap.cell(Val(c.a)))),
            V::Delayed => {
                let done = self.eval(c.b, Term(c.a))?;
                let cell = &mut self.heap.cells[v.0 as usize];
                cell.tag = V::Done;
                cell.c = cell.a;
                cell.a = done.0;
                Ok((done, self.heap.cell(done)))
            }
            _ => Ok((v, c)),
        }
    }

    /// Follow `v` to its computed value if there is one.
    #[inline]
    pub(crate) fn follow(&self, v: Val) -> Val {
        let c = self.heap.cell(v);
        if c.tag == V::Done { Val(c.a) } else { v }
    }

    /// Whether every variable of `t` is certainly the same in both scopes.
    fn same_scope(&self, t: Term, mut left: Scope, mut right: Scope) -> bool {
        for _ in 0..self.terms.loose(t) {
            if left == right {
                return true;
            }
            let (l, r) = (self.heap.scopes[left as usize], self.heap.scopes[right as usize]);
            if self.follow(l.0) != self.follow(r.0) {
                return false;
            }
            (left, right) = (l.2, r.2);
        }
        true
    }

    /// Like [`Kernel::eval`] of a term that was computed before in the same question, if it is closed.
    fn eval_closed(&mut self, t: Term) -> Res<Val> {
        let v = self.delay(0, t);
        Ok(self.force(v)?.0)
    }

    pub fn eval(&mut self, mut scope: Scope, mut t: Term) -> Res<Val> {
        let base = self.heap.stack.len();
        loop {
            self.step()?;
            let n = self.terms.node(t);
            return Ok(match n.tag {
                Tag::Sort => self.heap.sort(n.a),
                Tag::Var => match self.heap.lookup(scope, n.a) {
                    Some((v, _)) => self.force(v)?.0,
                    None => return fail("K012", "Unbound variable in a value"),
                },
                Tag::Const => match self.env.def(n.a) {
                    Some(d) if d.transparent && !(d.ground_only && d.arity > 0) => {
                        let body = d.body;
                        self.eval_closed(body)?
                    }
                    _ => self.heap.put(V::Const, 0, n.a, 0, 0),
                },
                Tag::Ind => self.heap.put(V::Ind, 0, n.a, 0, 0),
                Tag::Ctor => self.heap.put(V::Ctor, 0, n.a, n.b, 0),
                Tag::Pi | Tag::Lam => {
                    let domain = self.delay(scope, Term(n.a));
                    let tag = if n.tag == Tag::Pi { V::Pi } else { V::Lam };
                    let scope = self.needed(Term(n.b), 1, scope);
                    self.heap.put(tag, 0, domain.0, scope, t.0)
                }
                Tag::App => {
                    // Push the last argument first, so that the first one ends on top, then turn them around.
                    let mut head = n;
                    loop {
                        let arg = self.delay(scope, Term(head.b));
                        self.heap.stack.push(arg);
                        t = Term(head.a);
                        head = self.terms.node(t);
                        if head.tag != Tag::App {
                            break;
                        }
                    }
                    self.heap.stack[base..].reverse();
                    let f = self.eval(scope, t)?;
                    self.apply_stack(f, base)?
                }
                Tag::Let => {
                    let value = self.delay(scope, Term(n.b));
                    scope = self.heap.bind(scope, value);
                    t = Term(n.c);
                    continue;
                }
                Tag::Match => {
                    let m = self.terms.match_parts(n);
                    let (_, s) = self.scrutinee(scope, m.scrutinee)?;
                    match self.branch_for(n, scope, s)? {
                        Some(next) => {
                            (scope, t) = next;
                            continue;
                        }
                        None => {
                            let elim = self.heap.put(V::Match, 0, t.0, scope, 0);
                            self.heap.stack.push(elim);
                            let v = self.heap.extend(s, base)?;
                            self.heap.stack.truncate(base);
                            v
                        }
                    }
                }
                Tag::Fix => {
                    let scope = self.needed(t, 0, scope);
                    self.heap.put(V::Fix, 0, t.0, scope, 0)
                }
                Tag::Mutual => {
                    let scope = self.needed(t, 0, scope);
                    self.heap.put(V::Mutual, 0, t.0, scope, 0)
                }
                Tag::Farkas => {
                    let scope = self.needed(t, 0, scope);
                    self.heap.put(V::Farkas, 0, t.0, scope, 0)
                }
                Tag::IntType => self.heap.atom(V::IntType),
                Tag::StrType => self.heap.atom(V::StrType),
                Tag::Int => self.heap.put(V::Int, 0, n.a, n.b, 0),
                Tag::BigInt => self.heap.put(V::BigInt, 0, n.a, 0, 0),
                Tag::Str => self.heap.put(V::Str, 0, n.a, 0, 0),
                Tag::Op => self.eval_op(scope, n)?,
            });
        }
    }

    /// `scope`, or the empty one if `t` uses only the innermost `bound` variables. Values with one scope are equal sooner.
    #[inline]
    fn needed(&self, t: Term, bound: u32, scope: Scope) -> Scope {
        if self.terms.loose(t) <= bound { 0 } else { scope }
    }

    fn scrutinee(&mut self, scope: Scope, t: Term) -> Res<(Val, Cell)> {
        if self.terms.loose(t) == 0 || self.terms.node(t).tag == Tag::Var {
            let v = self.delay(scope, t);
            return self.force(v);
        }
        let v = self.eval(scope, t)?;
        Ok((v, self.heap.cell(v)))
    }

    /// The scope and body with which the match `n` goes on for the value `s`, or nothing if `s` is neutral.
    fn branch_for(&mut self, n: Node, scope: Scope, s: Cell) -> Res<Option<(Scope, Term)>> {
        let m = self.terms.match_parts(n);
        if is_neutral(s.tag) {
            return Ok(None);
        }
        if s.tag != V::Ctor || s.a != m.ind {
            return fail("K024", "Cannot match on a value of another type");
        }
        for i in 0..m.num_branches {
            let b = self.terms.branch(m, i);
            if b.ctor == s.b {
                let mut inner = scope;
                for i in m.num_params..s.len as usize {
                    let field = self.heap.arg(s, i);
                    inner = self.heap.bind(inner, field);
                }
                return Ok(Some((inner, b.body)));
            }
        }
        fail("K026", "No branch for a constructor")
    }

    pub fn apply(&mut self, f: Val, args: &[Val]) -> Res<Val> {
        let base = self.heap.stack.len();
        self.heap.stack.extend_from_slice(args);
        let f = self.force(f)?.0;
        self.apply_stack(f, base)
    }

    /// Apply `f` to the values from position `base` of the stack, and remove them.
    fn apply_stack(&mut self, mut f: Val, base: usize) -> Res<Val> {
        let mut next = base;
        while next < self.heap.stack.len() {
            self.step()?;
            let c = self.heap.cell(f);
            match c.tag {
                V::Lam => {
                    let mut scope = self.heap.bind(c.b, self.heap.stack[next]);
                    let mut body = self.body(c);
                    next += 1;
                    // Bind further arguments directly instead of making a function for each.
                    while next < self.heap.stack.len() {
                        let n = self.terms.node(body);
                        if n.tag != Tag::Lam {
                            break;
                        }
                        scope = self.heap.bind(scope, self.heap.stack[next]);
                        body = Term(n.b);
                        next += 1;
                    }
                    f = self.eval(scope, body)?;
                    continue;
                }
                V::Fix | V::Mutual => {
                    let n = self.terms.node(Term(c.a));
                    let (count, decreasing, body) = if c.tag == V::Fix {
                        (1, n.a, Term(n.c))
                    } else {
                        let (decreasing, _, body) = self.terms.member(n, n.b);
                        (n.c / 3, decreasing, body)
                    };
                    let (old, new) = (c.len as usize, self.heap.stack.len() - next);
                    let at = decreasing as usize;
                    // An earlier decreasing argument is not a constructor, or the function would be unfolded already.
                    if at >= old && at < old + new {
                        let (_, arg) = self.force(self.heap.stack[next + at - old])?;
                        if arg.tag == V::Ctor && self.heap.args(c).all(|e| self.heap.cell(e).tag != V::Match) {
                            let mut scope = c.b;
                            for i in 0..count {
                                let own = if c.tag == V::Fix { Term(c.a) } else { self.terms.select(n, i) };
                                let own = self.heap.put(c.tag, 0, own.0, c.b, 0);
                                scope = self.heap.bind(scope, own);
                            }
                            // The arguments so far go in front of those on the stack.
                            let before: Vec<Val> = self.heap.args(c).collect();
                            self.heap.stack.splice(base..next, before);
                            next = base;
                            f = self.unfold(scope, body, &mut next)?;
                            continue;
                        }
                    }
                }
                V::Const => {
                    if let Some(d) = self.env.def(c.a).filter(|d| d.transparent && d.ground_only && d.arity > 0) {
                        let (arity, body) = (d.arity as usize, d.body);
                        let (old, new) = (c.len as usize, self.heap.stack.len() - next);
                        if old < arity && arity <= old + new && self.all_ground(c, next, arity)? {
                            let before: Vec<Val> = self.heap.args(c).collect();
                            self.heap.stack.splice(base..next, before);
                            next = base;
                            if let Some(v) = self.native(c.a, base, arity)? {
                                next += arity;
                                f = v;
                                continue;
                            }
                            f = self.eval_closed(body)?;
                            continue;
                        }
                    }
                }
                V::Ind | V::Ctor | V::Var | V::Farkas | V::Op => {}
                _ => return fail("K016", "Cannot apply a value that is not a function"),
            }
            f = self.heap.extend(c, next)?;
            break;
        }
        self.heap.stack.truncate(base);
        Ok(f)
    }

    /// Evaluate the body of a function, binding the arguments that wait on the stack to its parameters at once.
    fn unfold(&mut self, mut scope: Scope, mut body: Term, next: &mut usize) -> Res<Val> {
        while *next < self.heap.stack.len() {
            let n = self.terms.node(body);
            if n.tag != Tag::Lam {
                break;
            }
            scope = self.heap.bind(scope, self.heap.stack[*next]);
            body = Term(n.b);
            *next += 1;
        }
        self.eval(scope, body)
    }

    /// Whether the first `count` of the arguments of `c` and those on the stack are data without variables.
    fn all_ground(&mut self, c: Cell, next: usize, count: usize) -> Res<bool> {
        for i in 0..c.len as usize {
            let arg = self.heap.arg(c, i);
            if self.heap.cell(arg).tag == V::Match || !self.is_ground(arg)? {
                return Ok(false);
            }
        }
        for i in 0..count - c.len as usize {
            if !self.is_ground(self.heap.stack[next + i])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `v` is data without variables.
    pub fn is_ground(&mut self, v: Val) -> Res<bool> {
        // The last part is checked in the loop, so that long lists and numbers do not nest.
        let mut chain = vec![];
        let mut next = v;
        loop {
            self.step()?;
            let (v, c) = self.force(next)?;
            if c.ground {
                break;
            }
            match c.tag {
                V::Int | V::BigInt | V::Str | V::IntType | V::StrType | V::Sort => break,
                V::Ctor | V::Ind => {
                    chain.push(v);
                    if c.len == 0 {
                        break;
                    }
                    for i in 0..c.len as usize - 1 {
                        let arg = self.heap.arg(c, i);
                        if !self.is_ground(arg)? {
                            return Ok(false);
                        }
                    }
                    next = self.heap.arg(c, c.len as usize - 1);
                }
                _ => return Ok(false),
            }
        }
        for v in chain {
            self.heap.cells[v.0 as usize].ground = true;
        }
        Ok(true)
    }

    pub(crate) fn bool(&mut self, b: bool) -> Val {
        let k = self.known;
        self.heap.put(V::Ctor, 0, k.bool_, if b { k.true_ } else { k.false_ }, 0)
    }

    pub(crate) fn int(&mut self, n: &BigInt) -> Val {
        let (tag, a, b) = self.terms.int_words(n);
        self.heap.put(if tag == Tag::Int { V::Int } else { V::BigInt }, 0, a, b, 0)
    }

    fn small_int(&mut self, n: i64) -> Val {
        self.heap.put(V::Int, 0, n as u32, (n >> 32) as u32, 0)
    }

    pub(crate) fn string(&mut self, s: &str) -> Val {
        let id = self.names.id(s);
        self.heap.put(V::Str, 0, id, 0, 0)
    }

    pub(crate) fn big(&self, c: Cell) -> BigInt {
        if c.tag == V::BigInt { self.terms.big(c.a).clone() } else { small(c.a, c.b).into() }
    }

    fn eval_op(&mut self, scope: Scope, n: Node) -> Res<Val> {
        let count = n.c as usize;
        let mut vals = [Val(NONE); 3];
        let mut cells = [Cell { tag: V::Done, ground: false, len: 0, a: 0, b: 0, c: 0 }; 3];
        for i in 0..count {
            let v = self.delay(scope, self.terms.term_at(n.a as usize + i));
            (vals[i], cells[i]) = self.force(v)?;
        }
        if let Some(v) = self.compute(n.b, &vals[..count], &cells[..count])? {
            return Ok(v);
        }
        let start = self.heap.args.len() as u32;
        self.heap.args.extend(vals[..count].iter().map(|v| v.0));
        Ok(self.heap.put(V::Op, 0, start, n.b | n.c << 8, 0))
    }

    /// The result of an operation, if its arguments are known.
    fn compute(&mut self, o: u32, vals: &[Val], cells: &[Cell]) -> Res<Option<Val>> {
        if let (op::STR_EQ, [l, r]) = (o, cells) {
            // Putting a string for a variable must keep a comparison of equal terms true.
            if is_neutral(l.tag) && is_neutral(r.tag) {
                return Ok(if self.identical(vals[0], vals[1])? { Some(self.bool(true)) } else { None });
            }
        }
        let int = |c: &Cell| matches!(c.tag, V::Int | V::BigInt);
        let known = |c: &Cell| int(c) || c.tag == V::Str;
        if !cells.iter().all(known) {
            return Ok(None);
        }
        if o < op::STR {
            return Ok(Some(self.compute_int(o, cells)));
        }
        if o == op::CONCAT {
            let id = self.names.concat(cells[0].a, cells[1].a);
            return Ok(Some(self.heap.put(V::Str, 0, id, 0, 0)));
        }
        let text = |i: usize| self.names.get(cells[i].a);
        let boolean;
        let number;
        let made: String = match o {
            op::SLICE => {
                let s = text(0);
                let len = s.chars().count();
                let clamp = |n: BigInt| if n.sign() == Sign::Minus { 0 } else { usize::try_from(n).map_or(len, |n| n.min(len)) };
                let from = clamp(self.big(cells[1]));
                let to = clamp(self.big(cells[2])).max(from);
                let byte = |n: usize| s.char_indices().nth(n).map_or(s.len(), |c| c.0);
                let id = self.names.part(cells[0].a, byte(from)..byte(to));
                return Ok(Some(self.heap.put(V::Str, 0, id, 0, 0)));
            }
            op::FROM_INT => self.big(cells[0]).to_string(),
            op::REPLACE if text(1).is_empty() => text(0).to_string(),
            op::REPLACE => text(0).replace(text(1), text(2)),
            op::TRIM => text(0).trim_matches([' ', '\t', '\n', '\r']).to_string(),
            op::FROM_CODE => {
                let c = u32::try_from(self.big(cells[0])).ok().and_then(char::from_u32);
                c.map(String::from).unwrap_or_default()
            }
            op::STR_EQ | op::CONTAINS | op::STARTS_WITH | op::IS_INT => {
                boolean = match o {
                    op::STR_EQ => cells[0].a == cells[1].a,
                    op::CONTAINS => text(0).contains(text(1)),
                    op::STARTS_WITH => text(0).starts_with(text(1)),
                    _ => parse_int(text(0)).is_some(),
                };
                return Ok(Some(self.bool(boolean)));
            }
            _ => {
                number = match o {
                    op::LEN => text(0).chars().count().into(),
                    op::TO_INT => parse_int(text(0)).unwrap_or_default(),
                    op::INDEX_OF => match text(0).find(text(1)) {
                        Some(at) => text(0)[..at].chars().count().into(),
                        None => BigInt::from(-1),
                    },
                    op::CODE_AT => {
                        let at = usize::try_from(self.big(cells[1])).ok();
                        at.and_then(|i| text(0).chars().nth(i)).map_or(BigInt::from(-1), |c| (c as u32).into())
                    }
                    _ => return Ok(None),
                };
                return Ok(Some(self.int(&number)));
            }
        };
        Ok(Some(self.string(&made)))
    }

    fn compute_int(&mut self, o: u32, cells: &[Cell]) -> Val {
        if let [Cell { tag: V::Int, a, b, .. }, Cell { tag: V::Int, a: c, b: d, .. }] = cells {
            let (x, y) = (small(*a, *b), small(*c, *d));
            let result = match o {
                op::ADD => x.checked_add(y),
                op::SUB => x.checked_sub(y),
                op::MUL => x.checked_mul(y),
                op::DIV | op::REM | op::MOD if y == 0 => Some(0),
                op::DIV => x.checked_div(y),
                op::REM => x.checked_rem(y),
                op::MOD => x.checked_rem_euclid(y),
                op::EQ => return self.bool(x == y),
                op::LE => return self.bool(x <= y),
                _ => return self.bool(x < y),
            };
            if let Some(n) = result {
                return self.small_int(n);
            }
        }
        let x = self.big(cells[0]);
        if o == op::NEG {
            return self.int(&-x);
        }
        let y = self.big(cells[1]);
        let zero = y.sign() == Sign::NoSign;
        let result = match o {
            op::ADD => x + y,
            op::SUB => x - y,
            op::MUL => x * y,
            op::DIV | op::REM | op::MOD if zero => BigInt::ZERO,
            op::DIV => x / y,
            op::REM => x % y,
            op::MOD => {
                let r = x % &y;
                if r.sign() == Sign::Minus { r + BigInt::from(y.magnitude().clone()) } else { r }
            }
            op::EQ => return self.bool(x == y),
            op::LE => return self.bool(x <= y),
            _ => return self.bool(x < y),
        };
        self.int(&result)
    }

    /// Whether two values are written alike, up to the names of variables and to values that they do not use.
    fn identical(&mut self, left: Val, right: Val) -> Res<bool> {
        self.step()?;
        if left == right {
            return Ok(true);
        }
        let ((left, l), (right, r)) = (self.force(left)?, self.force(right)?);
        if left == right {
            return Ok(true);
        }
        if l.tag != r.tag || l.len != r.len {
            return Ok(false);
        }
        let heads = match l.tag {
            V::Pi | V::Lam => return Ok(self.terms.same(self.body(l), self.body(r)) && self.identical(Val(l.a), Val(r.a))? && self.identical_scope(self.body(l), 1, l.b, r.b)?),
            V::Fix | V::Mutual | V::Farkas | V::Match => self.terms.same(Term(l.a), Term(r.a)) && self.identical_scope(Term(l.a), 0, l.b, r.b)?,
            V::Op => {
                l.b == r.b && {
                    let mut all = true;
                    for i in 0..l.b >> 8 {
                        let (x, y) = (self.heap.op_arg(l, i), self.heap.op_arg(r, i));
                        all = all && self.identical(x, y)?;
                    }
                    all
                }
            }
            _ => l.a == r.a && l.b == r.b,
        };
        if !heads {
            return Ok(false);
        }
        for i in 0..l.len as usize {
            if !self.identical(self.heap.arg(l, i), self.heap.arg(r, i))? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn identical_scope(&mut self, t: Term, bound: u32, mut left: Scope, mut right: Scope) -> Res<bool> {
        for _ in 0..self.terms.loose(t).saturating_sub(bound) {
            if left == right {
                return Ok(true);
            }
            let (l, r) = (self.heap.scopes[left as usize], self.heap.scopes[right as usize]);
            if !self.identical(l.0, r.0)? {
                return Ok(false);
            }
            (left, right) = (l.2, r.2);
        }
        Ok(true)
    }

    /// The codomain or body of `c`, under one more variable.
    #[inline]
    pub fn body(&self, c: Cell) -> Term {
        Term(self.terms.node(Term(c.c)).b)
    }

    /// Whether two functions, or two function types, have the same body in the same scope.
    #[inline]
    fn same_body(&self, l: Cell, r: Cell) -> bool {
        l.b == r.b && self.terms.same(self.body(l), self.body(r))
    }

    /// The codomain or body of `c` for the argument `arg`.
    pub fn open(&mut self, c: Cell, arg: Val) -> Res<Val> {
        let scope = self.heap.bind(c.b, arg);
        self.eval(scope, self.body(c))
    }

    /// The same as [`Kernel::open`], computed later.
    pub fn open_later(&mut self, c: Cell, arg: Val) -> Val {
        let scope = self.heap.bind(c.b, arg);
        self.delay(scope, self.body(c))
    }

    fn open_many(&mut self, mut scope: Scope, t: Term, depth: u32, count: u32) -> Val {
        for i in 0..count {
            let v = self.heap.var(depth + i);
            scope = self.heap.bind(scope, v);
        }
        self.delay(scope, t)
    }

    /// Whether a value of type `sub` is one of type `sup`. Universes are cumulative, also in the result of a function.
    pub fn is_subtype(&mut self, mut depth: u32, mut sub: Val, mut sup: Val) -> Res<bool> {
        loop {
            self.step()?;
            let ((sub_, l), (sup_, r)) = (self.force(sub)?, self.force(sup)?);
            if sub_ == sup_ {
                return Ok(true);
            }
            match (l.tag, r.tag) {
                (V::Sort, V::Sort) => return Ok(l.a == r.a || l.a != PROP && r.a != PROP && l.a <= r.a),
                (V::Pi, V::Pi) => {
                    if l.a == r.a && self.same_body(l, r) {
                        return Ok(true);
                    }
                    if !self.convertible(depth, Val(l.a), Val(r.a))? {
                        return Ok(false);
                    }
                    let v = self.heap.var(depth);
                    depth += 1;
                    (sub, sup) = (self.open(l, v)?, self.open(r, v)?);
                }
                _ => return self.convertible(depth, sub_, sup_),
            }
        }
    }

    /// Definitional equality, with eta for functions and irrelevance of the proofs in constructors.
    pub fn convertible(&mut self, mut depth: u32, mut left: Val, mut right: Val) -> Res<bool> {
        loop {
            self.step()?;
            if left == right {
                return Ok(true);
            }
            let (l, r);
            ((left, l), (right, r)) = (self.force(left)?, self.force(right)?);
            if left == right {
                return Ok(true);
            }
            let can_apply = |tag| matches!(tag, V::Ind | V::Ctor) || is_neutral(tag);
            match (l.tag, r.tag) {
                (V::Pi, V::Pi) => {
                    if !self.convertible(depth, Val(l.a), Val(r.a))? {
                        return Ok(false);
                    }
                    if self.same_body(l, r) {
                        return Ok(true);
                    }
                    let v = self.heap.var(depth);
                    (left, right) = (self.open(l, v)?, self.open(r, v)?);
                    depth += 1;
                }
                (V::Lam, V::Lam) => {
                    if self.same_body(l, r) {
                        return Ok(true);
                    }
                    let v = self.heap.var(depth);
                    (left, right) = (self.open(l, v)?, self.open(r, v)?);
                    depth += 1;
                }
                (V::Lam, tag) if can_apply(tag) => {
                    let v = self.heap.var(depth);
                    (left, right) = (self.open(l, v)?, self.apply(right, &[v])?);
                    depth += 1;
                }
                (tag, V::Lam) if can_apply(tag) => {
                    let v = self.heap.var(depth);
                    (left, right) = (self.apply(left, &[v])?, self.open(r, v)?);
                    depth += 1;
                }
                (V::Ind, V::Ind) | (V::Ctor, V::Ctor) => {
                    if l.a != r.a || l.b != r.b || l.len != r.len {
                        return Ok(false);
                    }
                    let len = l.len as usize;
                    let mut last = None;
                    for i in 0..len {
                        if l.tag == V::Ctor && self.is_proof(l, i) {
                            continue;
                        }
                        // Compare the last arguments in the loop, so that long lists and numbers do not nest.
                        if let Some((x, y)) = last.replace((self.heap.arg(l, i), self.heap.arg(r, i))) {
                            if !self.convertible(depth, x, y)? {
                                return Ok(false);
                            }
                        }
                    }
                    match last {
                        Some(pair) => (left, right) = pair,
                        None => return Ok(true),
                    }
                }
                (a, b) if a == b && is_neutral(a) => {
                    if l.len != r.len || !self.heads_equal(depth, l, r)? {
                        return Ok(false);
                    }
                    for i in 0..l.len as usize {
                        if !self.eliminators_equal(depth, self.heap.arg(l, i), self.heap.arg(r, i))? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                (a, b) => return Ok(a == b && l.a == r.a && l.b == r.b && !matches!(a, V::Ind | V::Ctor)),
            }
        }
    }

    /// Whether argument `i` of a constructor is a field that holds a proof.
    fn is_proof(&self, c: Cell, i: usize) -> bool {
        let Some(Decl::Inductive(d, ..)) = self.env.get(c.a).map(|d| &**d) else { return false };
        let ctor = d.ctors.iter().find(|x| x.name == c.b);
        ctor.is_some_and(|x| i >= d.params.len() && x.proofs.get(i - d.params.len()) == Some(&true))
    }

    pub fn heads_equal(&mut self, depth: u32, l: Cell, r: Cell) -> Res<bool> {
        match l.tag {
            V::Var | V::Const => Ok(l.a == r.a),
            V::Op => {
                if l.b != r.b {
                    return Ok(false);
                }
                for i in 0..l.b >> 8 {
                    let (x, y) = (self.heap.op_arg(l, i), self.heap.op_arg(r, i));
                    if !self.convertible(depth, x, y)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => {
                if self.terms.same(Term(l.a), Term(r.a)) && self.same_scope(Term(l.a), l.b, r.b) {
                    return Ok(true);
                }
                let (m, n) = (self.terms.node(Term(l.a)), self.terms.node(Term(r.a)));
                match l.tag {
                    // Two proofs of one goal.
                    V::Farkas => self.convertible_terms(depth, l.b, self.terms.term_at(m.a as usize), r.b, self.terms.term_at(n.a as usize), 0),
                    V::Fix => Ok(m.a == n.a
                        && self.convertible_terms(depth, l.b, Term(m.b), r.b, Term(n.b), 0)?
                        && self.convertible_terms(depth, l.b, Term(m.c), r.b, Term(n.c), 1)?),
                    _ => {
                        if m.b != n.b || m.c != n.c {
                            return Ok(false);
                        }
                        let count = m.c / 3;
                        for i in 0..count {
                            let ((d1, ty1, body1), (d2, ty2, body2)) = (self.terms.member(m, i), self.terms.member(n, i));
                            if d1 != d2
                                || !self.convertible_terms(depth, l.b, ty1, r.b, ty2, 0)?
                                || !self.convertible_terms(depth, l.b, body1, r.b, body2, count)?
                            {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                }
            }
        }
    }

    /// Compare terms in their scopes, each under `count` more variables.
    fn convertible_terms(&mut self, depth: u32, left: Scope, l: Term, right: Scope, r: Term, count: u32) -> Res<bool> {
        if count == 0 && self.terms.same(l, r) && self.same_scope(l, left, right) {
            return Ok(true);
        }
        let (l, r) = (self.open_many(left, l, depth, count), self.open_many(right, r, depth, count));
        self.convertible(depth + count, l, r)
    }

    fn eliminators_equal(&mut self, depth: u32, left: Val, right: Val) -> Res<bool> {
        let (l, r) = (self.heap.cell(left), self.heap.cell(right));
        match (l.tag, r.tag) {
            (V::Match, V::Match) => {
                if self.terms.same(Term(l.a), Term(r.a)) && self.same_scope(Term(l.a), l.b, r.b) {
                    return Ok(true);
                }
                let (m, n) = (self.terms.node(Term(l.a)), self.terms.node(Term(r.a)));
                let (m, n) = (self.terms.match_parts(m), self.terms.match_parts(n));
                if m.ind != n.ind || m.num_params != n.num_params || m.num_branches != n.num_branches {
                    return Ok(false);
                }
                for i in 0..m.num_params {
                    let (p, q) = (self.terms.term_at(m.params + i), self.terms.term_at(n.params + i));
                    if !self.convertible_terms(depth, l.b, p, r.b, q, 0)? {
                        return Ok(false);
                    }
                }
                if !self.convertible_terms(depth, l.b, m.motive, r.b, n.motive, 0)? {
                    return Ok(false);
                }
                for i in 0..m.num_branches {
                    let (p, q) = (self.terms.branch(m, i), self.terms.branch(n, i));
                    if p.ctor != q.ctor || p.arity != q.arity || !self.convertible_terms(depth, l.b, p.body, r.b, q.body, p.arity)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (V::Match, _) | (_, V::Match) => Ok(false),
            _ => self.convertible(depth, left, right),
        }
    }

    /// The normal form of `v` as a term under `depth` variables.
    pub fn quote(&mut self, depth: u32, v: Val) -> Res<Term> {
        self.step()?;
        if let Some(t) = self.already_normal(depth, v) {
            return Ok(t);
        }
        let (v, c) = self.force(v)?;
        let parts = c.len > 0 || matches!(c.tag, V::Pi | V::Lam | V::Op | V::Fix | V::Mutual | V::Farkas);
        if !parts {
            return self.quote_parts(depth, c);
        }
        let i = v.0 as usize;
        if let Some(&(_, t)) = self.heap.quoted.get(i).filter(|q| q.0 == depth) {
            return Ok(t);
        }
        let t = self.quote_parts(depth, c)?;
        if self.heap.quoted.len() <= i {
            self.heap.quoted.resize(self.heap.cells.len(), (NONE, Term(0)));
        }
        self.heap.quoted[i] = (depth, t);
        Ok(t)
    }

    fn quote_parts(&mut self, depth: u32, c: Cell) -> Res<Term> {
        let head = match c.tag {
            V::Sort => return Ok(self.terms.sort(c.a)),
            V::Pi | V::Lam => {
                let domain = self.quote(depth, Val(c.a))?;
                let var = self.heap.var(depth);
                let body = self.open(c, var)?;
                let body = self.quote(depth + 1, body)?;
                let t = if c.tag == V::Pi { self.terms.pi(domain, body) } else { self.terms.lam(domain, body) };
                let label = self.terms.node(Term(c.c)).label;
                return Ok(self.terms.labelled_as(t, label));
            }
            V::IntType => return Ok(self.terms.int_type()),
            V::StrType => return Ok(self.terms.str_type()),
            V::Int => return Ok(self.terms.int_node(Tag::Int, c.a, c.b)),
            V::BigInt => return Ok(self.terms.int_node(Tag::BigInt, c.a, 0)),
            V::Str => return Ok(self.terms.str(c.a)),
            V::Ind => self.terms.ind(c.a),
            V::Ctor => self.terms.ctor(c.a, c.b),
            V::Var => match depth.checked_sub(c.a + 1) {
                Some(i) => self.terms.var(i),
                None => return fail("K012", "Unbound variable in a value"),
            },
            V::Const => self.terms.constant(c.a),
            V::Op => {
                let mut args = vec![];
                for i in 0..c.b >> 8 {
                    args.push(self.quote(depth, self.heap.op_arg(c, i))?);
                }
                self.terms.op(c.b & 0xff, &args)
            }
            V::Fix => {
                let n = self.terms.node(Term(c.a));
                let ty = self.quote_term(c.b, Term(n.b), depth, 0)?;
                let body = self.quote_term(c.b, Term(n.c), depth, 1)?;
                let t = self.terms.fix(n.a, ty, body);
                self.terms.labelled_as(t, n.label)
            }
            V::Mutual => {
                let n = self.terms.node(Term(c.a));
                let mut functions = vec![];
                for i in 0..n.c / 3 {
                    let (decreasing, ty, body) = self.terms.member(n, i);
                    functions.push((decreasing, self.quote_term(c.b, ty, depth, 0)?, self.quote_term(c.b, body, depth, n.c / 3)?));
                }
                let t = self.terms.mutual(&functions, n.b);
                self.terms.labelled_as(t, n.label)
            }
            V::Farkas => {
                let n = self.terms.node(Term(c.a));
                let goal = self.quote_term(c.b, self.terms.term_at(n.a as usize), depth, 0)?;
                let (mut first, mut second) = self.terms.witnesses(n);
                for w in first.iter_mut().chain(&mut second) {
                    w.0 = self.quote_term(c.b, w.0, depth, 0)?;
                }
                self.terms.farkas(goal, &first, &second)
            }
            V::Match | V::Delayed | V::Done => unreachable!("not a value"),
        };
        let mut result = head;
        for i in 0..c.len as usize {
            let arg = self.heap.arg(c, i);
            let e = self.heap.cell(arg);
            if e.tag != V::Match {
                let arg = self.quote(depth, arg)?;
                result = self.terms.app(result, arg);
                continue;
            }
            let n = self.terms.node(Term(e.a));
            let m = self.terms.match_parts(n);
            let mut params = vec![];
            for i in 0..m.num_params {
                params.push(self.quote_term(e.b, self.terms.term_at(m.params + i), depth, 0)?);
            }
            let motive = self.quote_term(e.b, m.motive, depth, 0)?;
            let mut branches = vec![];
            for i in 0..m.num_branches {
                let b = self.terms.branch(m, i);
                branches.push((b.ctor, b.arity, self.quote_term(e.b, b.body, depth, b.arity)?));
            }
            result = self.terms.match_(m.ind, &params, motive, result, &branches);
            result = self.terms.labelled_as(result, n.label);
        }
        Ok(result)
    }

    fn quote_term(&mut self, scope: Scope, t: Term, depth: u32, count: u32) -> Res<Term> {
        let v = self.open_many(scope, t, depth, count);
        self.quote(depth + count, v)
    }
}

/// The number that a string stands for, with an optional sign and spaces and control characters around it.
fn parse_int(s: &str) -> Option<BigInt> {
    let s = s.trim_matches(|c| c <= ' ');
    let digits = s.strip_prefix(['+', '-']).unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse().ok()
}
