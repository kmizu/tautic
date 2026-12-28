//! Checked declarations in a compact form, for the library that comes with the compiler.
//!
//! A term is the sequence of its nodes, each before its parts. What a node is tells how many parts it has, so there are no
//! pointers and no lengths. A node with parts that occurs again in the same module is the number of its first occurrence.
//! The same few thousand kinds of nodes make up all terms, so a table has them once, and each place in the sequence
//! takes as many bits as the largest number needs. Everything is read once from front to back.
//!
//! The kernel trusts what is read here. Whoever loads an image has to know that this compiler made it.

use crate::Kernel;
use crate::env::{Constructor, Decl, Def, Entry, Inductive};
use crate::term::{Fast, Name, Names, Tag, Term, Terms};
use num_bigint::BigInt;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

const TAGS: [Tag; 19] = [
    Tag::Sort, Tag::Var, Tag::Const, Tag::Ind, Tag::Ctor, Tag::Pi, Tag::Lam, Tag::App, Tag::Let, Tag::Match, Tag::Fix,
    Tag::Mutual, Tag::IntType, Tag::Int, Tag::BigInt, Tag::StrType, Tag::Str, Tag::Op, Tag::Farkas,
];

/// A node without its parts.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Kind {
    tag: u8,
    /// The names of the variables that it binds.
    label: Vec<Name>,
    words: Vec<u32>,
}

impl Kind {
    fn of(terms: &Terms, names: &mut Names, t: Term) -> Kind {
        let n = terms.node(t);
        let (mut label, mut words) = (terms.name_list(t).to_vec(), vec![]);
        label.extend(terms.name(t));
        match n.tag {
            Tag::Sort | Tag::Var | Tag::Const | Tag::Ind | Tag::Str | Tag::Fix => words.push(n.a),
            Tag::Ctor | Tag::Int => words.extend([n.a, n.b]),
            Tag::BigInt => words.push(names.id(&terms.big(n.a).to_string())),
            Tag::Op => words.extend([n.b, n.c]),
            Tag::Match => {
                let m = terms.match_parts(n);
                words.extend([m.ind, m.num_params as u32, m.num_branches as u32]);
                for i in 0..m.num_branches {
                    let b = terms.branch(m, i);
                    words.extend([b.ctor, b.arity]);
                }
            }
            Tag::Mutual => {
                words.push(n.b);
                words.extend((0..n.c / 3).map(|i| terms.member(n, i).0));
            }
            // The weights are numbers, not parts.
            Tag::Farkas => {
                let (first, second) = terms.witnesses(n);
                words.push(first.len() as u32);
                words.extend(first.iter().chain(&second).map(|w| names.id(&terms.int_value(w.1).to_string())));
            }
            Tag::Pi | Tag::Lam | Tag::App | Tag::Let | Tag::IntType | Tag::StrType => (),
        }
        Kind { tag: TAGS.iter().position(|t| *t == n.tag).unwrap() as u8, label, words }
    }

    fn is_name(tag: Tag, word: usize) -> bool {
        match tag {
            Tag::Const | Tag::Ind | Tag::Ctor | Tag::BigInt | Tag::Str => true,
            Tag::Match => word == 0 || word >= 3 && word % 2 == 1,
            Tag::Farkas => word > 0,
            _ => false,
        }
    }

    /// The number of parts.
    fn arity(&self) -> usize {
        let word = |i: usize| self.words[i] as usize;
        match TAGS[self.tag as usize] {
            Tag::Pi | Tag::Lam | Tag::App | Tag::Fix => 2,
            Tag::Let => 3,
            Tag::Match => word(1) + 2 + word(2),
            Tag::Mutual => 2 * (self.words.len() - 1),
            Tag::Op => word(1),
            // The goal, and a proof for each weight.
            Tag::Farkas => self.words.len(),
            _ => 0,
        }
    }

    fn build(&self, terms: &mut Terms, names: &Names, parts: &[Term]) -> Term {
        let (w, p) = (&self.words, parts);
        let t = match TAGS[self.tag as usize] {
            Tag::Sort => terms.sort(w[0]),
            Tag::Var => terms.var(w[0]),
            Tag::Const => terms.constant(w[0]),
            Tag::Ind => terms.ind(w[0]),
            Tag::Ctor => terms.ctor(w[0], w[1]),
            Tag::Pi => terms.pi(p[0], p[1]),
            Tag::Lam => terms.lam(p[0], p[1]),
            Tag::App => terms.app(p[0], p[1]),
            Tag::Let => terms.let_(p[0], p[1], p[2]),
            Tag::Fix => terms.fix(w[0], p[0], p[1]),
            Tag::Match => {
                let params = w[1] as usize;
                let branches: Vec<_> = w[3..].chunks(2).zip(&p[params + 2..]).map(|(b, t)| (b[0], b[1], *t)).collect();
                terms.match_(w[0], &p[..params], p[params], p[params + 1], &branches)
            }
            Tag::Mutual => {
                let functions: Vec<_> = w[1..].iter().zip(p.chunks(2)).map(|(d, f)| (*d, f[0], f[1])).collect();
                terms.mutual(&functions, w[0])
            }
            Tag::IntType => terms.int_type(),
            Tag::Int => terms.int_node(Tag::Int, w[0], w[1]),
            Tag::BigInt => terms.int(&number(names, w[0])),
            Tag::StrType => terms.str_type(),
            Tag::Str => terms.str(w[0]),
            Tag::Op => terms.op(w[0], p),
            Tag::Farkas => {
                let weights: Vec<Term> = w[1..].iter().map(|n| terms.int(&number(names, *n))).collect();
                let pairs: Vec<_> = p[1..].iter().copied().zip(weights).collect();
                let (first, second) = pairs.split_at(w[0] as usize);
                terms.farkas(p[0], first, second)
            }
        };
        match (&self.label[..], TAGS[self.tag as usize]) {
            ([], _) => t,
            (names, Tag::Match | Tag::Mutual) => terms.named_list(t, names),
            (names, _) => terms.named(t, names[0]),
        }
    }
}

fn number(names: &Names, n: Name) -> BigInt {
    names.get(n).parse().expect("a number")
}

fn put(out: &mut Vec<u8>, mut n: u32) {
    while n >= 0x80 {
        out.push(n as u8 | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

/// One module of an image that is being made.
#[derive(Default)]
pub struct Part {
    words: Vec<u8>,
    /// A kind, or the number of an earlier node.
    nodes: Vec<Result<u32, u32>>,
    /// The bodies of properties, which few programs need. They can refer to nodes before them, but nothing refers to them.
    hidden: Vec<Term>,
    seen: Fast<Term, u32>,
}

/// Makes an image.
#[derive(Default)]
pub struct Writer {
    kinds: HashMap<Kind, u32>,
    all_kinds: Vec<Kind>,
    strings: HashMap<String, u32>,
    all_strings: Vec<String>,
    parts: Vec<Part>,
    pub part: Part,
}

impl Writer {
    pub fn word(&mut self, n: u32) {
        put(&mut self.part.words, n);
    }

    pub fn string(&mut self, s: &str) {
        let n = self.string_id(s);
        self.word(n);
    }

    fn string_id(&mut self, s: &str) -> u32 {
        *self.strings.entry(s.to_owned()).or_insert_with(|| {
            self.all_strings.push(s.to_owned());
            self.all_strings.len() as u32 - 1
        })
    }

    pub fn name(&mut self, k: &Kernel, n: Name) {
        self.string(k.names.get(n));
    }

    pub fn term(&mut self, k: &mut Kernel, t: Term) {
        enum Step {
            Visit(Term),
            Done(Term),
        }
        let mut steps = vec![Step::Visit(t)];
        while let Some(step) = steps.pop() {
            let t = match step {
                Step::Done(t) => {
                    let number = self.part.seen.len() as u32;
                    self.part.seen.insert(t, number);
                    continue;
                }
                Step::Visit(t) => t,
            };
            if let Some(&earlier) = self.part.seen.get(&t) {
                self.part.nodes.push(Err(earlier));
                continue;
            }
            let mut kind = Kind::of(&k.terms, &mut k.names, t);
            for (i, w) in kind.words.iter_mut().enumerate() {
                if Kind::is_name(TAGS[kind.tag as usize], i) {
                    *w = self.string_id(k.names.get(*w));
                }
            }
            for w in &mut kind.label {
                *w = self.string_id(k.names.get(*w));
            }
            let arity = kind.arity();
            let id = *self.kinds.entry(kind).or_insert_with_key(|kind| {
                self.all_kinds.push(kind.clone());
                self.all_kinds.len() as u32 - 1
            });
            self.part.nodes.push(Ok(id));
            if arity > 0 {
                steps.push(Step::Done(t));
                let at = steps.len();
                k.terms.for_children(k.terms.node(t), |c, _| steps.push(Step::Visit(c)));
                assert_eq!(steps.len() - at, arity);
                steps[at..].reverse();
            }
        }
    }

    fn terms(&mut self, k: &mut Kernel, all: &[Term]) {
        self.word(all.len() as u32);
        all.iter().for_each(|t| self.term(k, *t));
    }

    fn names(&mut self, k: &Kernel, all: &[Name]) {
        self.word(all.len() as u32);
        all.iter().for_each(|n| self.name(k, *n));
    }

    /// The declaration `name` of `k`, with the axioms on which it depends.
    pub fn declaration(&mut self, k: &mut Kernel, name: Name) {
        let axioms = k.env.axioms(name).to_vec();
        self.names(k, &axioms);
        let decl = k.env.get(name).expect("a declaration").clone();
        match &*decl {
            Decl::Def(d) => {
                self.word(0);
                let flags = [d.transparent, d.property, d.partial, d.ground_only];
                self.word(flags.iter().rev().fold(0, |all, f| all << 1 | *f as u32));
                self.word(d.arity);
                self.term(k, d.ty);
                if d.property {
                    self.word(self.part.hidden.len() as u32);
                    self.part.hidden.push(d.body);
                } else {
                    self.term(k, d.body);
                }
            }
            Decl::Axiom(ty) => {
                self.word(1);
                self.term(k, *ty);
            }
            Decl::Inductive(d, ..) => {
                self.word(2);
                self.word(d.sort);
                self.word(d.singleton as u32);
                self.names(k, &d.block);
                self.names(k, &d.containers);
                self.terms(k, &d.params);
                self.terms(k, &d.indices);
                self.word(d.ctors.len() as u32);
                for c in &d.ctors {
                    self.name(k, c.name);
                    self.terms(k, &c.fields);
                    self.terms(k, &c.indices);
                    c.proofs.iter().for_each(|p| self.word(*p as u32));
                }
            }
            Decl::Family(_) => unreachable!("a block that is being checked"),
        }
    }

    /// End the present module.
    pub fn end_part(&mut self, k: &mut Kernel) {
        // Where each hidden term starts, after the words.
        let shown = self.part.seen.len();
        let mut starts = vec![];
        for t in std::mem::take(&mut self.part.hidden) {
            starts.push(self.part.nodes.len() as u32);
            self.term(k, t);
            self.part.seen.retain(|_, n| (*n as usize) < shown);
        }
        self.part.hidden = starts.into_iter().map(Term).collect();
        self.parts.push(std::mem::take(&mut self.part));
    }

    /// The image, without the head that says for what it is good.
    pub fn finish(self) -> Vec<u8> {
        let most = self.parts.iter().flat_map(|p| p.nodes.iter().filter_map(|n| n.err())).max().unwrap_or(0);
        let kinds = self.all_kinds.len() as u32;
        let width = 32 - (kinds + most).leading_zeros();
        let mut out = vec![];
        let word = |out: &mut Vec<u8>, n: usize| out.extend((n as u32).to_le_bytes());
        [self.all_strings.len(), kinds as usize, self.parts.len(), width as usize].into_iter().for_each(|n| word(&mut out, n));
        // Where each string, kind and part ends, and then these themselves.
        let mut body = vec![];
        for s in &self.all_strings {
            body.extend(s.as_bytes());
            word(&mut out, body.len());
        }
        for kind in &self.all_kinds {
            put(&mut body, kind.tag as u32);
            for list in [&kind.label, &kind.words] {
                put(&mut body, list.len() as u32);
                list.iter().for_each(|n| put(&mut body, *n));
            }
            word(&mut out, body.len());
        }
        for part in &self.parts {
            // The nodes come first, then the starts of the hidden terms, and then the words.
            let (mut bits, mut used) = (0u64, 0);
            word(&mut body, (part.nodes.len() * width as usize).div_ceil(8));
            word(&mut body, part.hidden.len());
            for n in &part.nodes {
                bits |= (n.unwrap_or_else(|earlier| kinds + earlier) as u64) << used;
                used += width;
                while used >= 8 {
                    body.push(bits as u8);
                    bits >>= 8;
                    used -= 8;
                }
            }
            if used > 0 {
                body.push(bits as u8);
            }
            part.hidden.iter().for_each(|h| word(&mut body, h.0 as usize));
            body.extend(&part.words);
            word(&mut out, body.len());
        }
        out.extend(body);
        // A node is read as a whole word, also the last one.
        out.extend([0; 8]);
        out
    }
}

/// An image that is read in parts.
pub struct Image {
    data: Arc<[u8]>,
    /// Where the image starts, after its head.
    start: usize,
    /// Where the strings, kinds and parts start.
    body: usize,
    strings: usize,
    kinds: usize,
    width: u32,
    names: Vec<Option<Name>>,
    known_kinds: Vec<Option<Rc<Kind>>>,
    pub parts: Vec<Reader>,
}

/// A position in a part.
#[derive(Default, Clone)]
pub struct Reader {
    words: usize,
    /// Where the nodes start, and the number of the next one.
    nodes: usize,
    next: usize,
    hidden: usize,
    /// The nodes with parts that were read.
    known: Vec<Term>,
}

impl Image {
    /// `data` has an image from `start` on.
    pub fn new(data: Arc<[u8]>, start: usize) -> Image {
        let mut image =
            Image { data, start, body: 0, strings: 0, kinds: 0, width: 0, names: vec![], known_kinds: vec![], parts: vec![] };
        let [strings, kinds, parts, width] = [0, 1, 2, 3].map(|i| image.fixed(start + 4 * i));
        (image.strings, image.kinds, image.width) = (strings, kinds, width as u32);
        image.body = start + 4 * (4 + strings + kinds + parts);
        (image.names, image.known_kinds) = (vec![None; strings], vec![None; kinds]);
        for i in 0..parts {
            let at = image.range(strings + kinds + i).start;
            let (nodes, hidden) = (image.fixed(at), image.fixed(at + 4));
            let hidden_at = at + 8 + nodes;
            image.parts.push(Reader { words: hidden_at + 4 * hidden, nodes: at + 8, next: 0, hidden: hidden_at, known: vec![] });
        }
        image
    }

    fn fixed(&self, at: usize) -> usize {
        u32::from_le_bytes(self.data[at..at + 4].try_into().unwrap()) as usize
    }

    fn range(&self, item: usize) -> std::ops::Range<usize> {
        let end = |i: usize| self.fixed(self.start + 4 * (4 + i));
        self.body + if item == 0 { 0 } else { end(item - 1) }..self.body + end(item)
    }

    fn varint(&self, at: &mut usize) -> u32 {
        let (mut n, mut shift) = (0, 0);
        loop {
            let byte = self.data[*at];
            *at += 1;
            n |= ((byte & 0x7f) as u32) << shift;
            if byte < 0x80 {
                return n;
            }
            shift += 7;
        }
    }

    pub fn word(&self, r: &mut Reader) -> u32 {
        self.varint(&mut r.words)
    }

    fn text(&self, id: u32) -> &str {
        std::str::from_utf8(&self.data[self.range(id as usize)]).expect("text")
    }

    pub fn string(&self, r: &mut Reader) -> &str {
        self.text(self.word(r))
    }

    fn name_of(&mut self, names: &mut Names, id: u32) -> Name {
        if let Some(n) = self.names[id as usize] {
            return n;
        }
        let n = names.id(self.text(id));
        self.names[id as usize] = Some(n);
        n
    }

    pub fn name(&mut self, names: &mut Names, r: &mut Reader) -> Name {
        let id = self.word(r);
        self.name_of(names, id)
    }

    pub fn names(&mut self, names: &mut Names, r: &mut Reader) -> Vec<Name> {
        (0..self.word(r)).map(|_| self.name(names, r)).collect()
    }

    fn kind(&mut self, names: &mut Names, id: u32) -> Rc<Kind> {
        if let Some(k) = &self.known_kinds[id as usize] {
            return k.clone();
        }
        let mut at = self.range(self.strings + id as usize).start;
        let tag = self.varint(&mut at) as u8;
        let label = (0..self.varint(&mut at)).map(|_| self.varint(&mut at)).collect::<Vec<_>>();
        let label = label.into_iter().map(|n| self.name_of(names, n)).collect();
        let mut words: Vec<u32> = (0..self.varint(&mut at)).map(|_| self.varint(&mut at)).collect();
        for (i, w) in words.iter_mut().enumerate() {
            if Kind::is_name(TAGS[tag as usize], i) {
                *w = self.name_of(names, *w);
            }
        }
        let kind = Rc::new(Kind { tag, label, words });
        self.known_kinds[id as usize] = Some(kind.clone());
        kind
    }

    fn node(&self, r: &mut Reader) -> u32 {
        let bit = r.next * self.width as usize;
        r.next += 1;
        let at = r.nodes + bit / 8;
        let word = u64::from_le_bytes(self.data[at..at + 8].try_into().unwrap());
        (word >> (bit % 8)) as u32 & ((1u64 << self.width) - 1) as u32
    }

    pub fn term(&mut self, k: &mut Kernel, r: &mut Reader) -> Term {
        // The nodes around the present one, with how many of `parts` there were before their own.
        let mut open: Vec<(Rc<Kind>, usize)> = vec![];
        let mut parts: Vec<Term> = vec![];
        loop {
            let n = self.node(r);
            let mut done = match n.checked_sub(self.kinds as u32) {
                Some(earlier) => r.known[earlier as usize],
                None => {
                    let kind = self.kind(&mut k.names, n);
                    if kind.arity() > 0 {
                        open.push((kind, parts.len()));
                        continue;
                    }
                    kind.build(&mut k.terms, &k.names, &[])
                }
            };
            loop {
                parts.push(done);
                let Some((kind, from)) = open.last() else { return done };
                if parts.len() - from < kind.arity() {
                    break;
                }
                done = kind.build(&mut k.terms, &k.names, &parts[*from..]);
                r.known.push(done);
                parts.truncate(*from);
                open.pop();
            }
        }
    }

    fn terms(&mut self, k: &mut Kernel, r: &mut Reader) -> Vec<Term> {
        (0..self.word(r)).map(|_| self.term(k, r)).collect()
    }

    /// Hidden term `i` of a part whose words were all read.
    pub fn hidden(&mut self, k: &mut Kernel, part: usize, i: u32) -> Term {
        let mut r = std::mem::take(&mut self.parts[part]);
        let shown = r.known.len();
        r.next = self.fixed(r.hidden + 4 * i as usize);
        let t = self.term(k, &mut r);
        r.known.truncate(shown);
        self.parts[part] = r;
        t
    }

    /// Read a declaration. The body of a property is not read: it is the name itself, and the number of the hidden term
    /// comes with it. The kernel never looks into the body of a property.
    pub fn declaration(&mut self, k: &mut Kernel, r: &mut Reader, name: Name) -> (Entry, Option<u32>) {
        let mut axioms = self.names(&mut k.names, r);
        axioms.sort_unstable();
        let mut hidden = None;
        let decl = match self.word(r) {
            0 => {
                let flags = self.word(r);
                let [transparent, property, partial, ground_only] = [0, 1, 2, 3].map(|i| flags >> i & 1 == 1);
                let arity = self.word(r);
                let ty = self.term(k, r);
                let body = if property {
                    hidden = Some(self.word(r));
                    k.terms.constant(name)
                } else {
                    self.term(k, r)
                };
                Decl::Def(Def { ty, body, transparent, property, partial, ground_only, arity })
            }
            1 => Decl::Axiom(self.term(k, r)),
            _ => {
                let (sort, singleton) = (self.word(r), self.word(r) == 1);
                let (block, containers) = (self.names(&mut k.names, r), self.names(&mut k.names, r));
                let (params, indices) = (self.terms(k, r), self.terms(k, r));
                let ctors = (0..self.word(r))
                    .map(|_| {
                        let name = self.name(&mut k.names, r);
                        let (fields, indices) = (self.terms(k, r), self.terms(k, r));
                        let proofs = fields.iter().map(|_| self.word(r) == 1).collect();
                        Constructor { name, fields, indices, proofs }
                    })
                    .collect();
                k.complete(Inductive { name, params, indices, sort, ctors, singleton, block, containers })
            }
        };
        ((Rc::new(decl), Rc::new(axioms)), hidden)
    }
}

impl Kernel {
    /// Add a declaration from an image without checking it. This compiler has checked it when it made the image.
    pub fn trust(&mut self, name: Name, entry: Entry) {
        self.env.insert(name, entry);
    }
}
