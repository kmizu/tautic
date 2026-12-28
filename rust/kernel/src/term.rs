//! Core terms with de Bruijn indices. Building a term that exists already gives its number again,
//! so two terms are written alike exactly when their numbers are equal.
//!
//! A binder may have a label, the name that a person gave to it. Labels never decide what the kernel accepts:
//! [`Terms::same`] compares two terms without them.

use num_bigint::BigInt;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

pub type Name = u32;

/// A constant from here on is not a declaration but stands for a term that is not known yet. The kernel refuses it.
/// From `OPEN` on it belongs to a goal of a proof, and from `META` on to the elaboration of an expression.
pub const OPEN: Name = 1 << 30;
pub const META: Name = 1 << 31;

/// A multiplicative hash, good enough for small keys that we number ourselves.
#[derive(Default, Clone, Copy)]
pub struct Mix(u64);

impl Mix {
    #[inline]
    fn add(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(26) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
}

impl Hasher for Mix {
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 32)
    }
    fn write(&mut self, bytes: &[u8]) {
        for c in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..c.len()].copy_from_slice(c);
            self.add(u64::from_le_bytes(word));
        }
    }
    fn write_u32(&mut self, x: u32) {
        self.add(x as u64);
    }
    fn write_u64(&mut self, x: u64) {
        self.add(x);
    }
}

pub type Fast<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

/// Numbers for names and for the contents of string literals.
#[derive(Clone, Default)]
pub struct Names {
    ids: Fast<Box<str>, Name>,
    all: Vec<Box<str>>,
}

impl Names {
    pub fn id(&mut self, s: &str) -> Name {
        if let Some(&n) = self.ids.get(s) {
            return n;
        }
        let n = self.all.len() as Name;
        self.all.push(s.into());
        self.ids.insert(s.into(), n);
        n
    }

    /// The number of `s`, if it has one.
    pub fn find(&self, s: &str) -> Option<Name> {
        self.ids.get(s).copied()
    }

    pub fn get(&self, n: Name) -> &str {
        self.all.get(n as usize).map_or("?", |s| s)
    }

    pub fn len(&self) -> usize {
        self.all.len()
    }

    pub fn is_empty(&self) -> bool {
        self.all.is_empty()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Term(pub u32);

/// The level of a universe: `Prop` is 0 and `Type(i)` is `i + 1`.
pub type Level = u32;
pub const PROP: Level = 0;
/// `Type(Int.MaxValue)`, which has no universe above it. Larger numbers stand for invalid levels.
pub const LAST_LEVEL: Level = 1 << 31;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Tag {
    /// `a` is the level.
    Sort,
    /// `a` is the index.
    Var,
    /// `a` is the name.
    Const,
    /// `a` is the name.
    Ind,
    /// Constructor `b` of the type `a`.
    Ctor,
    /// Domain `a` and codomain `b`, under one more variable.
    Pi,
    /// Domain `a` and body `b`, under one more variable.
    Lam,
    /// `a` applied to `b`.
    App,
    /// Type `a`, value `b` and body `c`, under one more variable.
    Let,
    /// More: type, number of parameters, parameters, motive, scrutinee, number of branches, and
    /// for each branch the constructor, the number of fields and the body under them.
    Match,
    /// Decreasing argument `a`, type `b` and body `c`, under one more variable.
    Fix,
    /// Selects function `b`. More: for each function the decreasing argument, type and body under all of them.
    Mutual,
    IntType,
    /// The number is `b` and `a`, the high and low half.
    Int,
    /// `a` is the position among the numbers that need more than 64 bits.
    BigInt,
    StrType,
    /// `a` is the name with the same characters.
    Str,
    /// Operation `b`. More: the arguments.
    Op,
    /// More: goal, number of pairs in the first list, and pairs of proof and weight.
    Farkas,
}

/// The primitive operations, with the numbers that `KernelTrace` gives to them. Those on strings start at 16.
pub mod op {
    pub const NEG: u32 = 0;
    pub const ADD: u32 = 1;
    pub const SUB: u32 = 2;
    pub const MUL: u32 = 3;
    pub const DIV: u32 = 4;
    pub const REM: u32 = 5;
    pub const MOD: u32 = 6;
    pub const EQ: u32 = 7;
    pub const LE: u32 = 8;
    pub const LT: u32 = 9;
    pub const STR: u32 = 16;
    pub const CONCAT: u32 = 16;
    pub const LEN: u32 = 17;
    pub const STR_EQ: u32 = 18;
    pub const CONTAINS: u32 = 19;
    pub const SLICE: u32 = 20;
    pub const FROM_INT: u32 = 21;
    pub const IS_INT: u32 = 22;
    pub const TO_INT: u32 = 23;
    pub const INDEX_OF: u32 = 24;
    pub const REPLACE: u32 = 25;
    pub const TRIM: u32 = 26;
    pub const STARTS_WITH: u32 = 27;
    pub const CODE_AT: u32 = 28;
    pub const FROM_CODE: u32 = 29;

    #[derive(Clone, Copy, PartialEq, Eq)]
    pub enum Ty {
        Int,
        Str,
        Bool,
    }

    /// The types of the arguments and of the result, or nothing if there is no such operation.
    pub fn signature(op: u32) -> Option<(&'static [Ty], Ty)> {
        use Ty::*;
        Some(match op {
            NEG => (&[Int], Int),
            ADD | SUB | MUL | DIV | REM | MOD => (&[Int, Int], Int),
            EQ | LE | LT => (&[Int, Int], Bool),
            CONCAT => (&[Str, Str], Str),
            STR_EQ | CONTAINS | STARTS_WITH => (&[Str, Str], Bool),
            INDEX_OF => (&[Str, Str], Int),
            LEN | TO_INT => (&[Str], Int),
            IS_INT => (&[Str], Bool),
            TRIM => (&[Str], Str),
            SLICE => (&[Str, Int, Int], Str),
            REPLACE => (&[Str, Str, Str], Str),
            FROM_INT | FROM_CODE => (&[Int], Str),
            CODE_AT => (&[Str, Int], Int),
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Node {
    pub tag: Tag,
    pub label: Label,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

/// What a term calls its bound variables: a name in functions, function types, `Let` and `Fix`, and the number of a list
/// of names in `Match` and `Mutual`. In terms that [`Terms::has_place`] lists, it is the number of a place in a source.
/// 0 stands for none. It fits next to the tag. From [`WRITTEN`], it is the number of a pair of such a name or list and a
/// place, for terms that have both.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Label([u8; 3]);

const WRITTEN: u32 = 1 << 23;

impl Label {
    fn new(n: u32) -> Label {
        let [a, b, c, high] = n.to_le_bytes();
        // A program with millions of names loses some of them in messages.
        if high == 0 { Label([a, b, c]) } else { Label::default() }
    }
    pub fn number(self) -> u32 {
        let [a, b, c] = self.0;
        u32::from_le_bytes([a, b, c, 0])
    }
}

/// The parts of a match, as positions in the array of further words.
#[derive(Clone, Copy)]
pub struct MatchParts {
    pub ind: Name,
    pub params: usize,
    pub num_params: usize,
    pub motive: Term,
    pub scrutinee: Term,
    pub branches: usize,
    pub num_branches: usize,
}

#[derive(Clone, Copy)]
pub struct Branch {
    pub ctor: Name,
    pub arity: u32,
    pub body: Term,
}

#[derive(Clone, Default)]
pub struct Terms {
    nodes: Vec<Node>,
    /// One more than the largest free index, or 0 for a closed term. The highest bits, `OPEN` and `META`, tell whether
    /// the term has a constant of that kind.
    loose: Vec<u32>,
    /// The same term without labels.
    plain: Vec<Term>,
    more: Vec<u32>,
    /// Lists of names for labels.
    lists: Vec<Box<[Name]>>,
    list_ids: HashMap<Box<[Name]>, u32>,
    /// The labels and places of the terms that have both.
    written: Vec<(Label, u32)>,
    written_ids: HashMap<(u32, u32), u32>,
    /// Term numbers plus one by the hash of the node. The length is a power of two.
    table: Vec<u32>,
    bigs: Vec<BigInt>,
    big_ids: HashMap<BigInt, u32>,
    /// How often [`Terms::map_vars`] was called.
    maps: u32,
    /// Recent results of it: the call, the term, the binders around it and the new term. Terms share many parts.
    mapped: Vec<[u32; 4]>,
}

const MAPPED: usize = 1 << 12;

impl Terms {
    #[inline]
    pub fn node(&self, t: Term) -> Node {
        self.nodes[t.0 as usize]
    }

    #[inline]
    pub fn loose(&self, t: Term) -> u32 {
        self.loose[t.0 as usize] & (OPEN - 1)
    }

    /// Whether `t` has a constant for a goal.
    #[inline]
    pub fn has_open(&self, t: Term) -> bool {
        self.loose[t.0 as usize] & OPEN != 0
    }

    /// Whether `t` has a constant for a part of an expression that is not known yet.
    #[inline]
    pub fn has_meta(&self, t: Term) -> bool {
        self.loose[t.0 as usize] & META != 0
    }

    /// `t` without labels.
    #[inline]
    pub fn plain(&self, t: Term) -> Term {
        self.plain[t.0 as usize]
    }

    /// Whether two terms are equal up to the names of bound variables.
    #[inline]
    pub fn same(&self, a: Term, b: Term) -> bool {
        a == b || self.plain(a) == self.plain(b)
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// The bytes that the arrays of terms take.
    pub fn bytes(&self) -> usize {
        self.nodes.len() * size_of::<Node>() + (self.loose.len() + self.plain.len() + self.more.len() + self.table.len()) * 4
    }

    #[inline]
    pub fn word(&self, at: usize) -> u32 {
        self.more[at]
    }

    #[inline]
    pub fn term_at(&self, at: usize) -> Term {
        Term(self.more[at])
    }

    /// The words of a node that has more of them.
    pub fn words(&self, n: Node) -> std::ops::Range<usize> {
        n.a as usize..(n.a + n.c) as usize
    }

    fn has_more(tag: Tag) -> bool {
        matches!(tag, Tag::Match | Tag::Mutual | Tag::Op | Tag::Farkas)
    }

    fn hash(&self, n: Node) -> usize {
        let mut h = Mix((n.label.number() as u64) << 8 | n.tag as u64);
        if Self::has_more(n.tag) {
            h.add(n.b as u64);
            for w in &self.more[self.words(n)] {
                h.add(*w as u64);
            }
        } else {
            h.add((n.a as u64) << 32 | n.b as u64);
            h.add(n.c as u64);
        }
        h.finish() as usize
    }

    fn grow(&mut self) {
        let size = (self.table.len() * 2).max(1 << 12);
        self.table = vec![0; size];
        for i in 0..self.nodes.len() {
            let mut slot = self.hash(self.nodes[i]) & (size - 1);
            while self.table[slot] != 0 {
                slot = (slot + 1) & (size - 1);
            }
            self.table[slot] = i as u32 + 1;
        }
    }

    /// The number of `n`. If `n` has more words, they are the last ones, and are removed again if the term exists.
    fn intern(&mut self, n: Node) -> Term {
        if (self.nodes.len() + 1) * 2 > self.table.len() {
            self.grow();
        }
        let mask = self.table.len() - 1;
        let mut slot = self.hash(n) & mask;
        while self.table[slot] != 0 {
            let id = self.table[slot] - 1;
            let old = self.nodes[id as usize];
            let equal = if Self::has_more(n.tag) {
                old.tag == n.tag && old.label == n.label && old.b == n.b && old.c == n.c && self.more[self.words(old)] == self.more[self.words(n)]
            } else {
                old == n
            };
            if equal {
                if Self::has_more(n.tag) {
                    self.more.truncate(n.a as usize);
                }
                return Term(id);
            }
            slot = (slot + 1) & mask;
        }
        let loose = self.compute_loose(n);
        let id = self.nodes.len() as u32;
        assert!(id < u32::MAX - 1, "too many terms");
        self.nodes.push(n);
        self.loose.push(loose);
        self.plain.push(Term(id));
        self.table[slot] = id + 1;
        let mut labelled = n.label != Label::default();
        self.for_children(n, |t, _| labelled |= self.plain(t) != t);
        if labelled {
            let mut parts = vec![];
            self.for_children(n, |t, _| parts.push(self.plain(t)));
            self.plain[id as usize] = self.rebuild(Node { label: Label::default(), ..n }, &parts);
        }
        Term(id)
    }

    /// `n` with other parts, in the order of [`Terms::for_children`].
    pub fn rebuild(&mut self, n: Node, parts: &[Term]) -> Term {
        let part = |i: usize| parts[i].0;
        match n.tag {
            Tag::Pi | Tag::Lam | Tag::App => self.intern(Node { a: part(0), b: part(1), ..n }),
            Tag::Let => self.intern(Node { a: part(0), b: part(1), c: part(2), ..n }),
            Tag::Fix => self.intern(Node { b: part(0), c: part(1), ..n }),
            Tag::Match | Tag::Mutual | Tag::Op | Tag::Farkas => {
                let mut words: Vec<u32> = self.more[self.words(n)].to_vec();
                let mut parts = parts.iter();
                let mut put = |at: usize| words[at] = parts.next().unwrap().0;
                match n.tag {
                    Tag::Match => {
                        let m = self.match_parts(n);
                        (0..m.num_params + 2).for_each(|i| put(2 + i));
                        (0..m.num_branches).for_each(|i| put(m.num_params + 5 + 3 * i + 2));
                    }
                    Tag::Mutual => (0..n.c as usize).filter(|i| i % 3 != 0).for_each(put),
                    Tag::Op => (0..n.c as usize).for_each(put),
                    _ => {
                        put(0);
                        (2..n.c as usize).step_by(2).for_each(put);
                    }
                }
                self.with_more(n.tag, n.label, n.b, words)
            }
            _ => self.intern(n),
        }
    }

    /// `t` with `name` for the variable that it binds, or for the function if it is a `Fix`.
    pub fn named(&mut self, t: Term, name: Name) -> Term {
        let n = self.node(t);
        debug_assert!(matches!(n.tag, Tag::Pi | Tag::Lam | Tag::Let | Tag::Fix));
        self.intern(Node { label: Self::name_label(name), ..n })
    }

    fn name_label(name: u32) -> Label {
        if name < WRITTEN { Label::new(name) } else { Label::default() }
    }

    /// Whether the label of such a term is a number that says where it was written. It has no names to keep.
    pub fn has_place(tag: Tag) -> bool {
        use Tag::*;
        matches!(tag, Var | Const | Ind | Ctor | App | Int | BigInt | Str | Op)
    }

    /// The names of a label and its place, for a term that can have both.
    fn label_parts(&self, label: Label) -> (Label, u32) {
        let number = label.number();
        if number < WRITTEN { (label, 0) } else { self.written[(number - WRITTEN) as usize] }
    }

    /// `t` with a number that says where it was written, if it can have one.
    pub fn placed(&mut self, t: Term, place: u32) -> Term {
        let n = self.node(t);
        if Self::has_place(n.tag) {
            return self.labelled_as(t, Label::new(place));
        }
        if !matches!(n.tag, Tag::Lam | Tag::Let | Tag::Match) {
            return t;
        }
        let names = self.label_parts(n.label).0;
        let next = WRITTEN + self.written.len() as u32;
        let label = *self.written_ids.entry((names.number(), place)).or_insert(next);
        if label == next {
            self.written.push((names, place));
        }
        // With too many of them, the term keeps its names only.
        let label = Label::new(label);
        self.labelled_as(t, if label == Label::default() { names } else { label })
    }

    /// `t` without the numbers of places. The names of variables stay. `known` has the answers for this and earlier terms.
    pub fn unplaced(&mut self, t: Term, known: &mut Fast<Term, Term>) -> Term {
        if self.plain(t) == t {
            return t;
        }
        if let Some(&u) = known.get(&t) {
            return u;
        }
        let mut n = self.node(t);
        if Self::has_place(n.tag) {
            n.label = Label::default();
        } else {
            n.label = self.label_parts(n.label).0;
        }
        let mut parts = vec![];
        self.for_children(n, |p, _| parts.push(p));
        for p in &mut parts {
            *p = self.unplaced(*p, known);
        }
        let u = self.rebuild(n, &parts);
        known.insert(t, u);
        u
    }

    /// The number that says where `t` was written, or 0.
    pub fn place(&self, t: Term) -> u32 {
        let n = self.node(t);
        if Self::has_place(n.tag) { n.label.number() } else { self.label_parts(n.label).1 }
    }

    /// `t`, a match or a mutual group, with the names of all fields or functions in order.
    pub fn named_list(&mut self, t: Term, names: &[Name]) -> Term {
        let n = self.node(t);
        debug_assert!(matches!(n.tag, Tag::Match | Tag::Mutual));
        let label = if names.is_empty() { 0 } else { self.list(names) };
        let words: Vec<u32> = self.more[self.words(n)].to_vec();
        self.with_more(n.tag, Self::name_label(label), n.b, words)
    }

    fn list(&mut self, names: &[Name]) -> u32 {
        if let Some(&id) = self.list_ids.get(names) {
            return id;
        }
        self.lists.push(names.into());
        let id = self.lists.len() as u32;
        self.list_ids.insert(names.into(), id);
        id
    }

    /// The name that `t` gives to the variable that it binds, or to itself if it is a `Fix`.
    pub fn name(&self, t: Term) -> Option<Name> {
        let n = self.node(t);
        let label = self.label_parts(n.label).0.number();
        (label != 0 && matches!(n.tag, Tag::Pi | Tag::Lam | Tag::Let | Tag::Fix)).then_some(label)
    }

    /// The names of the fields of a match or of the functions of a group, or nothing if they have none.
    pub fn name_list(&self, t: Term) -> &[Name] {
        let n = self.node(t);
        let label = self.label_parts(n.label).0.number();
        if label == 0 || !matches!(n.tag, Tag::Match | Tag::Mutual) { &[] } else { &self.lists[label as usize - 1] }
    }

    /// `t` with the label of `from`, which binds the same number of variables.
    #[inline]
    pub fn labelled_as(&mut self, t: Term, from: Label) -> Term {
        if from == Label::default() {
            return t;
        }
        let n = self.node(t);
        // The type of a function was not written where the function was.
        let from = if n.tag == Tag::Pi { self.label_parts(from).0 } else { from };
        if Self::has_more(n.tag) {
            let words: Vec<u32> = self.more[self.words(n)].to_vec();
            return self.with_more(n.tag, from, n.b, words);
        }
        self.intern(Node { label: from, ..n })
    }

    fn compute_loose(&self, n: Node) -> u32 {
        let (mut max, mut marks) = match n.tag {
            // Indices that large cannot occur in a term that fits in memory.
            Tag::Var => (n.a.saturating_add(1).min(OPEN - 1), 0),
            Tag::Const => (0, if n.a >= META { META } else { n.a & OPEN }),
            _ => (0, 0),
        };
        self.for_children(n, |t, binders| {
            max = max.max(self.loose(t).saturating_sub(binders));
            marks |= self.loose[t.0 as usize] & (OPEN | META);
        });
        max | marks
    }

    /// Call `f` with each direct part of a term and the number of variables bound around it.
    #[inline]
    pub fn for_children(&self, n: Node, mut f: impl FnMut(Term, u32)) {
        match n.tag {
            Tag::Pi | Tag::Lam => {
                f(Term(n.a), 0);
                f(Term(n.b), 1);
            }
            Tag::App => {
                f(Term(n.a), 0);
                f(Term(n.b), 0);
            }
            Tag::Let => {
                f(Term(n.a), 0);
                f(Term(n.b), 0);
                f(Term(n.c), 1);
            }
            Tag::Fix => {
                f(Term(n.b), 0);
                f(Term(n.c), 1);
            }
            Tag::Match => {
                let m = self.match_parts(n);
                for i in 0..m.num_params {
                    f(self.term_at(m.params + i), 0);
                }
                f(m.motive, 0);
                f(m.scrutinee, 0);
                for i in 0..m.num_branches {
                    let b = self.branch(m, i);
                    f(b.body, b.arity);
                }
            }
            Tag::Mutual => {
                for i in 0..n.c / 3 {
                    let (_, ty, body) = self.member(n, i);
                    f(ty, 0);
                    f(body, n.c / 3);
                }
            }
            Tag::Op => self.words(n).for_each(|i| f(self.term_at(i), 0)),
            Tag::Farkas => {
                f(self.term_at(n.a as usize), 0);
                for i in (n.a + 2..n.a + n.c).step_by(2) {
                    f(self.term_at(i as usize), 0);
                }
            }
            Tag::Sort | Tag::Var | Tag::Const | Tag::Ind | Tag::Ctor => {}
            Tag::IntType | Tag::Int | Tag::BigInt | Tag::StrType | Tag::Str => {}
        }
    }

    #[inline]
    pub fn match_parts(&self, n: Node) -> MatchParts {
        let at = n.a as usize;
        let num_params = self.word(at + 1) as usize;
        let rest = at + 2 + num_params;
        MatchParts {
            ind: self.word(at),
            params: at + 2,
            num_params,
            motive: self.term_at(rest),
            scrutinee: self.term_at(rest + 1),
            branches: rest + 3,
            num_branches: self.word(rest + 2) as usize,
        }
    }

    #[inline]
    pub fn branch(&self, m: MatchParts, i: usize) -> Branch {
        let at = m.branches + 3 * i;
        Branch { ctor: self.word(at), arity: self.word(at + 1), body: self.term_at(at + 2) }
    }

    /// Function `i` of a mutual group: decreasing argument, type and body.
    #[inline]
    pub fn member(&self, n: Node, i: u32) -> (u32, Term, Term) {
        let at = (n.a + 3 * i) as usize;
        (self.word(at), self.term_at(at + 1), self.term_at(at + 2))
    }

    /// The first list of a certificate, and the second. Each pair is a proof and its weight.
    pub fn witnesses(&self, n: Node) -> (Vec<(Term, Term)>, Vec<(Term, Term)>) {
        let first = self.word(n.a as usize + 1) as usize;
        let mut all: Vec<_> = self.more[self.words(n)][2..].chunks(2).map(|w| (Term(w[0]), Term(w[1]))).collect();
        let second = all.split_off(first);
        (all, second)
    }

    fn simple(&mut self, tag: Tag, a: u32, b: u32, c: u32) -> Term {
        self.intern(Node { tag, label: Label::default(), a, b, c })
    }

    fn with_more(&mut self, tag: Tag, label: Label, b: u32, words: impl IntoIterator<Item = u32>) -> Term {
        let a = self.more.len();
        self.more.extend(words);
        let c = (self.more.len() - a) as u32;
        assert!(self.more.len() < u32::MAX as usize, "too many terms");
        self.intern(Node { tag, label, a: a as u32, b, c })
    }

    pub fn sort(&mut self, level: Level) -> Term {
        self.simple(Tag::Sort, level, 0, 0)
    }
    pub fn var(&mut self, index: u32) -> Term {
        self.simple(Tag::Var, index, 0, 0)
    }
    pub fn constant(&mut self, name: Name) -> Term {
        self.simple(Tag::Const, name, 0, 0)
    }
    pub fn ind(&mut self, name: Name) -> Term {
        self.simple(Tag::Ind, name, 0, 0)
    }
    pub fn ctor(&mut self, ind: Name, ctor: Name) -> Term {
        self.simple(Tag::Ctor, ind, ctor, 0)
    }
    pub fn pi(&mut self, domain: Term, codomain: Term) -> Term {
        self.simple(Tag::Pi, domain.0, codomain.0, 0)
    }
    pub fn lam(&mut self, domain: Term, body: Term) -> Term {
        self.simple(Tag::Lam, domain.0, body.0, 0)
    }
    pub fn app(&mut self, f: Term, arg: Term) -> Term {
        self.simple(Tag::App, f.0, arg.0, 0)
    }
    pub fn let_(&mut self, ty: Term, value: Term, body: Term) -> Term {
        self.simple(Tag::Let, ty.0, value.0, body.0)
    }
    pub fn fix(&mut self, decreasing: u32, ty: Term, body: Term) -> Term {
        self.simple(Tag::Fix, decreasing, ty.0, body.0)
    }
    pub fn int_type(&mut self) -> Term {
        self.simple(Tag::IntType, 0, 0, 0)
    }
    pub fn str_type(&mut self) -> Term {
        self.simple(Tag::StrType, 0, 0, 0)
    }
    pub fn str(&mut self, text: Name) -> Term {
        self.simple(Tag::Str, text, 0, 0)
    }

    pub fn int_words(&mut self, n: &BigInt) -> (Tag, u32, u32) {
        if let Ok(small) = i64::try_from(n) {
            return (Tag::Int, small as u32, (small >> 32) as u32);
        }
        let id = self.big_ids.get(n).copied().unwrap_or_else(|| {
            let id = self.bigs.len() as u32;
            self.bigs.push(n.clone());
            self.big_ids.insert(n.clone(), id);
            id
        });
        (Tag::BigInt, id, 0)
    }

    pub(crate) fn int_node(&mut self, tag: Tag, a: u32, b: u32) -> Term {
        self.simple(tag, a, b, 0)
    }

    pub fn int(&mut self, n: &BigInt) -> Term {
        let (tag, a, b) = self.int_words(n);
        self.simple(tag, a, b, 0)
    }

    pub fn big(&self, id: u32) -> &BigInt {
        &self.bigs[id as usize]
    }

    /// The number of a literal.
    pub fn int_value(&self, t: Term) -> BigInt {
        let n = self.node(t);
        match n.tag {
            Tag::BigInt => self.big(n.a).clone(),
            _ => small(n.a, n.b).into(),
        }
    }

    /// Each branch is a constructor, its number of fields and the body under them.
    pub fn match_(&mut self, ind: Name, params: &[Term], motive: Term, scrutinee: Term, branches: &[(Name, u32, Term)]) -> Term {
        let words = [ind, params.len() as u32].into_iter().chain(params.iter().map(|p| p.0));
        let words = words.chain([motive.0, scrutinee.0, branches.len() as u32]);
        self.with_more(Tag::Match, Label::default(), 0, words.chain(branches.iter().flat_map(|b| [b.0, b.1, b.2.0])))
    }

    /// Each function is its decreasing argument, its type and its body under the whole group.
    pub fn mutual(&mut self, functions: &[(u32, Term, Term)], selected: u32) -> Term {
        self.with_more(Tag::Mutual, Label::default(), selected, functions.iter().flat_map(|f| [f.0, f.1.0, f.2.0]))
    }

    /// The same group as `n`, selecting function `selected`.
    pub fn select(&mut self, n: Node, selected: u32) -> Term {
        let words: Vec<u32> = self.more[self.words(n)].to_vec();
        self.with_more(Tag::Mutual, n.label, selected, words)
    }

    pub fn op(&mut self, op: u32, args: &[Term]) -> Term {
        self.with_more(Tag::Op, Label::default(), op, args.iter().map(|a| a.0))
    }

    /// The weights are integer literals.
    pub fn farkas(&mut self, goal: Term, first: &[(Term, Term)], second: &[(Term, Term)]) -> Term {
        let words = [goal.0, first.len() as u32].into_iter();
        self.with_more(Tag::Farkas, Label::default(), 0, words.chain(first.iter().chain(second).flat_map(|w| [w.0.0, w.1.0])))
    }

    pub fn apps(&mut self, f: Term, args: impl IntoIterator<Item = Term>) -> Term {
        args.into_iter().fold(f, |f, a| self.app(f, a))
    }

    pub fn pis(&mut self, domains: &[Term], result: Term) -> Term {
        domains.iter().rev().fold(result, |t, &d| self.pi(d, t))
    }

    /// The head of an application and its arguments.
    pub fn split_apps(&self, mut t: Term) -> (Term, Vec<Term>) {
        let mut args = vec![];
        loop {
            let n = self.node(t);
            if n.tag != Tag::App {
                args.reverse();
                return (t, args);
            }
            args.push(Term(n.b));
            t = Term(n.a);
        }
    }

    pub fn head(&self, mut t: Term) -> Node {
        loop {
            let n = self.node(t);
            if n.tag != Tag::App {
                return n;
            }
            t = Term(n.a);
        }
    }

    /// Replace each variable that is free in `t`. `f` gets its index from the outside of `t` and the number of binders in
    /// between, and gives the same for the same.
    pub fn map_vars(&mut self, t: Term, under: u32, f: &mut dyn FnMut(&mut Terms, u32, u32) -> Term) -> Term {
        if self.loose(t) <= under {
            return t;
        }
        self.maps += 1;
        self.mapped.resize(MAPPED, [0; 4]);
        self.map_part(self.maps, t, under, f)
    }

    fn map_part(&mut self, map: u32, t: Term, under: u32, f: &mut dyn FnMut(&mut Terms, u32, u32) -> Term) -> Term {
        if self.loose(t) <= under {
            return t;
        }
        let n = self.node(t);
        if n.tag == Tag::Var {
            let to = f(self, n.a - under, under);
            return if self.node(to).tag == Tag::Var { self.labelled_as(to, n.label) } else { to };
        }
        let slot = (t.0.wrapping_mul(0x9E37_79B1) >> 7).wrapping_add(under) as usize % MAPPED;
        if let [m, from, binders, result] = self.mapped[slot]
            && (m, from, binders) == (map, t.0, under)
        {
            return Term(result);
        }
        let result = self.map_parts(map, n, under, f);
        self.mapped[slot] = [map, t.0, under, result.0];
        result
    }

    fn map_parts(&mut self, map: u32, n: Node, under: u32, f: &mut dyn FnMut(&mut Terms, u32, u32) -> Term) -> Term {
        match n.tag {
            Tag::Pi | Tag::Lam | Tag::App => {
                let a = self.map_part(map, Term(n.a), under, f);
                let b = self.map_part(map, Term(n.b), under + (n.tag != Tag::App) as u32, f);
                self.intern(Node { a: a.0, b: b.0, ..n })
            }
            _ => {
                let mut parts = vec![];
                self.for_children(n, |t, binders| parts.push((t, binders)));
                let parts: Vec<Term> = parts.into_iter().map(|(t, binders)| self.map_part(map, t, under + binders, f)).collect();
                self.rebuild(n, &parts)
            }
        }
    }

    pub fn shift(&mut self, t: Term, by: i32) -> Term {
        if by == 0 {
            return t;
        }
        self.map_vars(t, 0, &mut |terms, i, under| terms.var((i + under).wrapping_add_signed(by)))
    }

    /// Put `args` for the outermost variables of a telescope, where `inner` more variables are bound after them.
    pub fn instantiate(&mut self, t: Term, args: &[Term], inner: u32) -> Term {
        let k = args.len() as u32;
        self.map_vars(t, inner, &mut |terms, i, under| match i {
            i if i < k => terms.shift(args[(k - 1 - i) as usize], under as i32),
            i => terms.var(i - k + under),
        })
    }

    /// Whether `t` has one of the variables `0..count` free.
    pub fn mentions_vars(&self, t: Term, count: u32) -> bool {
        fn go(terms: &Terms, t: Term, from: u32, to: u32) -> bool {
            if terms.loose(t) <= from {
                return false;
            }
            let n = terms.node(t);
            let mut found = n.tag == Tag::Var && n.a >= from && n.a < to;
            terms.for_children(n, |t, binders| found = found || go(terms, t, from + binders, to + binders));
            found
        }
        go(self, t, 0, count)
    }

    /// Whether the variable `index` is free in `t`.
    pub fn has_var(&self, t: Term, index: u32) -> bool {
        if self.loose(t) <= index {
            return false;
        }
        let n = self.node(t);
        let mut found = n.tag == Tag::Var && n.a == index;
        self.for_children(n, |t, binders| found = found || self.has_var(t, index + binders));
        found
    }

    /// Call `f` with each node of `t` that is not in `seen` yet, once however often it occurs.
    pub fn visit(&self, t: Term, seen: &mut Fast<Term, ()>, f: &mut impl FnMut(Node)) {
        let mut waiting = vec![t];
        while let Some(t) = waiting.pop() {
            if seen.insert(t, ()).is_none() {
                let n = self.node(t);
                f(n);
                self.for_children(n, |t, _| waiting.push(t));
            }
        }
    }

    /// Whether `t` mentions one of the types `names`.
    pub fn mentions(&self, t: Term, names: &[Name]) -> bool {
        let mut found = false;
        self.visit(t, &mut Default::default(), &mut |n| {
            found |= match n.tag {
                Tag::Ind | Tag::Ctor => names.contains(&n.a),
                Tag::Match => names.contains(&self.word(n.a as usize)),
                _ => false,
            }
        });
        found
    }
}

#[inline]
pub fn small(low: u32, high: u32) -> i64 {
    ((high as u64) << 32 | low as u64) as i64
}
