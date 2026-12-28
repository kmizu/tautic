//! Questions to the kernel with the answers of the Scala kernel, as `KernelTrace.scala` writes them.

use crate::check::{Flags, Local};
use crate::env::{Constructor, Decl, Def, Entry, Inductive};
use crate::term::{Fast, Name, PROP, Tag, Term};
use crate::{Error, Kernel};
use num_bigint::BigInt;
use std::rc::Rc;
use std::time::{Duration, Instant};

/// What a question asks, with the environment as its number.
enum Question {
    Inductives(Vec<Inductive>),
    Def(Name, Term, Term, Flags),
    Axiom(Name, Term),
    Partial(Vec<(Name, Term, Term)>),
    Infer(Vec<Local>, Term),
    Check(Vec<Local>, Term, Term),
    Normalize(Vec<Local>, Term),
    /// The number of a decision procedure and a goal, in the environment of a file. The kernel does not answer it.
    Goal(usize, Vec<Local>, Term),
}

/// What `tautic-elab` answers: the number of a decision procedure, a goal, and whether the Scala one proves it.
/// There is no answer where it gave up.
pub struct Goal<'a> {
    pub procedure: usize,
    pub locals: &'a [Local],
    pub target: Term,
    pub proved: Option<bool>,
}

enum Answer {
    /// The declarations that were added.
    Added(Vec<usize>),
    Term(Term),
    Yes,
    Refused(Name),
}

pub struct Trace {
    names: Vec<Name>,
    terms: Vec<Term>,
    entries: Vec<(Name, Entry)>,
    /// For each environment the one that it extends, and the entries that it adds or replaces.
    envs: Vec<(usize, Vec<usize>)>,
    questions: Vec<(usize, Question, Answer)>,
}

#[derive(Default)]
pub struct Report {
    pub accepted: usize,
    pub refused: usize,
    /// Both refuse, with different codes.
    pub other_code: usize,
    /// The Scala kernel gave up, because of too many steps or too deep recursion.
    pub gave_up: usize,
    pub time: Duration,
    pub slowest: Vec<(Duration, String)>,
    pub differences: Vec<String>,
}

struct Reader<'a> {
    data: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn number(&mut self) -> usize {
        let (mut n, mut shift) = (0usize, 0);
        loop {
            let b = self.data[self.at];
            self.at += 1;
            n |= ((b & 0x7f) as usize) << shift;
            if b & 0x80 == 0 {
                return n;
            }
            shift += 7;
        }
    }

    fn signed(&mut self) -> i64 {
        let n = self.number() as i64;
        (n >> 1) ^ -(n & 1)
    }

    fn flag(&mut self) -> bool {
        self.number() != 0
    }

    fn list<T>(&mut self, mut f: impl FnMut(&mut Self) -> T) -> Vec<T> {
        (0..self.number()).map(|_| f(self)).collect()
    }

    /// `Type(i)` is written as the signed `i`, plus one. A negative level becomes one that is too large.
    fn sort(&mut self) -> u32 {
        match self.number() {
            0 => PROP,
            n => {
                let n = n as i64 - 1;
                u32::try_from(((n >> 1) ^ -(n & 1)) + 1).ok().filter(|&n| n != PROP).unwrap_or(u32::MAX)
            }
        }
    }
}

impl Trace {
    /// Read a trace. Its terms are built in `kernel`. A trace is written by our own test, so a wrong one may panic.
    pub fn read(kernel: &mut Kernel, data: &[u8]) -> Trace {
        let mut t = Trace { names: vec![], terms: vec![], entries: vec![], envs: vec![(0, vec![])], questions: vec![] };
        let mut r = Reader { data, at: 0 };
        while r.at < data.len() {
            match r.number() {
                1 => {
                    let len = r.number();
                    let text = std::str::from_utf8(&data[r.at..r.at + len]).expect("UTF-8");
                    r.at += len;
                    t.names.push(kernel.names.id(text));
                }
                2 => {
                    let term = t.read_term(kernel, &mut r);
                    t.terms.push(term);
                }
                3 => {
                    let entry = t.read_entry(kernel, &mut r);
                    t.entries.push(entry);
                }
                4 => {
                    let env = (r.number(), r.list(Reader::number));
                    t.envs.push(env);
                }
                5 => {
                    let question = t.read_question(&mut r);
                    t.questions.push(question);
                }
                tag => panic!("unknown record {tag}"),
            }
        }
        t
    }

    /// All declarations that the Scala kernel accepted, with their names.
    pub fn declarations(&self) -> impl Iterator<Item = (Name, &Decl)> {
        self.entries.iter().map(|(name, (decl, _))| (*name, &**decl))
    }

    pub fn goals<'a>(&'a self, k: &Kernel) -> impl Iterator<Item = Goal<'a>> + use<'a> {
        let none = k.names.find("none");
        self.questions.iter().filter_map(move |(_, question, answer)| {
            let &Question::Goal(procedure, ref locals, target) = question else { return None };
            let proved = match answer {
                Answer::Refused(code) => (Some(*code) == none).then_some(false),
                _ => Some(true),
            };
            Some(Goal { procedure, locals, target, proved })
        })
    }

    pub fn len(&self) -> usize {
        self.questions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.questions.is_empty()
    }

    fn name(&self, r: &mut Reader) -> Name {
        self.names[r.number()]
    }

    fn term(&self, r: &mut Reader) -> Term {
        self.terms[r.number()]
    }

    fn read_term(&self, k: &mut Kernel, r: &mut Reader) -> Term {
        let index = |n: i64| u32::try_from(n).unwrap_or(u32::MAX - 1);
        let witnesses = |k: &mut Kernel, r: &mut Reader| {
            r.list(|r| {
                let proof = self.term(r);
                let weight: BigInt = k.names.get(self.name(r)).parse().expect("an integer");
                (proof, k.terms.int(&weight))
            })
        };
        match r.number() {
            0 => k.terms.sort(r.sort()),
            1 => k.terms.var(index(r.signed())),
            2 => k.terms.constant(self.name(r)),
            3 => k.terms.ind(self.name(r)),
            4 => k.terms.ctor(self.name(r), self.name(r)),
            5 => k.terms.pi(self.term(r), self.term(r)),
            6 => k.terms.lam(self.term(r), self.term(r)),
            7 => k.terms.app(self.term(r), self.term(r)),
            8 => k.terms.let_(self.term(r), self.term(r), self.term(r)),
            9 => {
                let ind = self.name(r);
                let params = r.list(|r| self.term(r));
                let (motive, scrutinee) = (self.term(r), self.term(r));
                let branches = r.list(|r| (self.name(r), r.number() as u32, self.term(r)));
                k.terms.match_(ind, &params, motive, scrutinee, &branches)
            }
            10 => k.terms.fix(index(r.signed()), self.term(r), self.term(r)),
            11 => {
                let selected = index(r.signed());
                let functions = r.list(|r| (index(r.signed()), self.term(r), self.term(r)));
                k.terms.mutual(&functions, selected)
            }
            12 => k.terms.int_type(),
            13 => {
                let n: BigInt = k.names.get(self.name(r)).parse().expect("an integer");
                k.terms.int(&n)
            }
            tag @ (14 | 18) => {
                let op = r.number() as u32 + if tag == 14 { 0 } else { crate::term::op::STR };
                let args = r.list(|r| self.term(r));
                k.terms.op(op, &args)
            }
            15 => {
                let goal = self.term(r);
                let first = witnesses(k, r);
                let second = witnesses(k, r);
                k.terms.farkas(goal, &first, &second)
            }
            16 => k.terms.str_type(),
            17 => k.terms.str(self.name(r)),
            19 => {
                let t = self.term(r);
                let names = r.list(|r| self.name(r));
                match k.terms.node(t).tag {
                    Tag::Match | Tag::Mutual => k.terms.named_list(t, &names),
                    _ => k.terms.named(t, names[0]),
                }
            }
            tag => panic!("unknown term {tag}"),
        }
    }

    fn names(&self, r: &mut Reader) -> Vec<Name> {
        let mut names = r.list(|r| self.name(r));
        names.sort_unstable();
        names
    }

    fn inductive(&self, r: &mut Reader) -> Inductive {
        let name = self.name(r);
        let params = r.list(|r| self.term(r));
        let indices = r.list(|r| self.term(r));
        let sort = r.sort();
        let ctors = r.list(|r| Constructor {
            name: self.name(r),
            fields: r.list(|r| self.term(r)),
            indices: r.list(|r| self.term(r)),
            proofs: r.list(Reader::flag),
        });
        Inductive { name, params, indices, sort, ctors, singleton: r.flag(), block: self.names(r), containers: self.names(r) }
    }

    fn read_entry(&self, k: &mut Kernel, r: &mut Reader) -> (Name, Entry) {
        let (name, decl) = match r.number() {
            0 => {
                let name = self.name(r);
                let (ty, body) = (self.term(r), self.term(r));
                let (transparent, property, partial, ground_only) = (r.flag(), r.flag(), r.flag(), r.flag());
                (name, Decl::Def(Def { ty, body, transparent, property, partial, ground_only, arity: r.number() as u32 }))
            }
            1 => {
                let d = self.inductive(r);
                (d.name, k.complete(d))
            }
            _ => (self.name(r), Decl::Axiom(self.term(r))),
        };
        (name, (Rc::new(decl), Rc::new(self.names(r))))
    }

    fn read_question(&self, r: &mut Reader) -> (usize, Question, Answer) {
        let (kind, env) = (r.number(), r.number());
        let locals = |r: &mut Reader| r.list(|r| (self.term(r), r.list(|r| self.term(r)).pop()));
        let question = match kind {
            0 => Question::Inductives(r.list(|r| {
                let d = self.inductive(r);
                self.names(r);
                d
            })),
            1 => Question::Def(
                self.name(r),
                self.term(r),
                self.term(r),
                Flags { transparent: r.flag(), property: r.flag(), partial: r.flag(), ground_only: r.flag() },
            ),
            2 => Question::Axiom(self.name(r), self.term(r)),
            3 => Question::Partial(r.list(|r| (self.name(r), self.term(r), self.term(r)))),
            4 => Question::Infer(locals(r), self.term(r)),
            5 => Question::Check(locals(r), self.term(r), self.term(r)),
            6 => Question::Normalize(locals(r), self.term(r)),
            _ => Question::Goal(r.number(), locals(r), self.term(r)),
        };
        let answer = match (r.number(), kind) {
            (0, 0..=3) => Answer::Added(r.list(Reader::number)),
            (0, 5 | 7) => Answer::Yes,
            (0, _) => Answer::Term(self.term(r)),
            _ => Answer::Refused(self.name(r)),
        };
        (env, question, answer)
    }

    /// All environments from `env` to the empty one, the outermost last.
    fn history(&self, mut env: usize) -> Vec<usize> {
        let mut all = vec![env];
        while env != 0 {
            env = self.envs[env].0;
            all.push(env);
        }
        all
    }

    /// Ask all questions again, and compare the answers.
    /// Ask all questions. With `labels`, bound variables get names that say nothing, and those of a question differ
    /// from those of the declarations before it. The answers must be the same.
    pub fn replay(&self, k: &mut Kernel, labels: bool) -> Report {
        let declared: Vec<(Name, Entry)> = if labels {
            let mut labels = Labels::default();
            let relabel = |(name, (decl, axioms)): &(Name, Entry)| (*name, (Rc::new(map_decl(decl, |t| labels.put(k, t))), axioms.clone()));
            self.entries.iter().map(relabel).collect()
        } else {
            self.entries.clone()
        };
        let mut report = Report::default();
        let mut now = 0;
        k.env.clear();
        for (number, (env, question, answer)) in self.questions.iter().enumerate() {
            if *env != now {
                let mut steps = self.history(*env);
                match steps.iter().position(|&e| e == now) {
                    Some(i) => steps.truncate(i),
                    None => k.env.clear(),
                }
                for (name, entry) in steps.iter().rev().flat_map(|&e| &self.envs[e].1).map(|&e| &declared[e]) {
                    k.env.insert(*name, entry.clone());
                }
                now = *env;
            }
            let labelled = labels.then(|| {
                let mut labels = Labels { salt: number as u32 + 1, ..Default::default() };
                map_question(question, |t| labels.put(k, t))
            });
            let start = Instant::now();
            let result = ask(k, labelled.as_ref().unwrap_or(question));
            let time = start.elapsed();
            report.time += time;
            report.compare(self, k, number, question, answer, result);
            if time > Duration::from_millis(1) {
                report.slowest.push((time, describe(k, question)));
            }
            // The next environment starts from the one of the question.
            match question {
                Question::Inductives(block) => block.iter().for_each(|d| self.restore(k, &declared, *env, d.name)),
                Question::Def(name, ..) | Question::Axiom(name, _) => self.restore(k, &declared, *env, *name),
                Question::Partial(group) => group.iter().for_each(|f| self.restore(k, &declared, *env, f.0)),
                _ => {}
            }
        }
        report.slowest.sort_by(|a, b| b.0.cmp(&a.0));
        report
    }

    /// Give `name` the declaration that it has in `env`, if it has one.
    fn restore(&self, k: &mut Kernel, declared: &[(Name, Entry)], env: usize, name: Name) {
        if k.env.get(name).is_none() {
            return;
        }
        k.env.remove(name);
        for e in self.history(env) {
            if let Some(&i) = self.envs[e].1.iter().find(|&&i| declared[i].0 == name) {
                return k.env.insert(name, declared[i].1.clone());
            }
        }
    }
}

/// Gives each binder of a term a name that depends on `salt`.
#[derive(Default)]
struct Labels {
    salt: u32,
    done: Fast<Term, Term>,
}

impl Labels {
    fn put(&mut self, k: &mut Kernel, t: Term) -> Term {
        if let Some(&done) = self.done.get(&t) {
            return done;
        }
        let n = k.terms.node(t);
        let mut parts = vec![];
        k.terms.for_children(n, |t, _| parts.push(t));
        let parts: Vec<Term> = parts.into_iter().map(|t| self.put(k, t)).collect();
        let name = |i: u32| 1 + (t.0.wrapping_add(self.salt).wrapping_mul(31) + i) % 97;
        let made = k.terms.rebuild(n, &parts);
        let made = match n.tag {
            Tag::Pi | Tag::Lam | Tag::Let | Tag::Fix => k.terms.named(made, name(0)),
            Tag::Match | Tag::Mutual => k.terms.named_list(made, &(0..3).map(name).collect::<Vec<_>>()),
            _ => made,
        };
        self.done.insert(t, made);
        made
    }
}

fn map_inductive(d: &Inductive, mut f: impl FnMut(Term) -> Term) -> Inductive {
    let mut all = |ts: &[Term]| ts.iter().map(|&t| f(t)).collect::<Vec<_>>();
    let (params, indices) = (all(&d.params), all(&d.indices));
    let ctors = d.ctors.iter().map(|c| Constructor { fields: all(&c.fields), indices: all(&c.indices), ..c.clone() }).collect();
    Inductive { params, indices, ctors, ..d.clone() }
}

fn map_decl(d: &Decl, mut f: impl FnMut(Term) -> Term) -> Decl {
    match d {
        Decl::Def(d) => Decl::Def(Def { ty: f(d.ty), body: f(d.body), ..d.clone() }),
        Decl::Inductive(d, ty, ctors) => Decl::Inductive(map_inductive(d, &mut f), f(*ty), ctors.iter().map(|&t| f(t)).collect()),
        Decl::Axiom(t) => Decl::Axiom(f(*t)),
        Decl::Family(t) => Decl::Family(f(*t)),
    }
}

fn map_question(q: &Question, mut f: impl FnMut(Term) -> Term) -> Question {
    let locals = |all: &[Local], f: &mut dyn FnMut(Term) -> Term| all.iter().map(|l| (f(l.0), l.1.map(&mut *f))).collect::<Vec<_>>();
    match q {
        Question::Inductives(block) => Question::Inductives(block.iter().map(|d| map_inductive(d, &mut f)).collect()),
        &Question::Def(name, ty, body, flags) => Question::Def(name, f(ty), f(body), flags),
        &Question::Axiom(name, ty) => Question::Axiom(name, f(ty)),
        Question::Partial(group) => Question::Partial(group.iter().map(|&(name, ty, body)| (name, f(ty), f(body))).collect()),
        Question::Infer(l, t) => Question::Infer(locals(l, &mut f), f(*t)),
        Question::Check(l, t, ty) => Question::Check(locals(l, &mut f), f(*t), f(*ty)),
        Question::Normalize(l, t) => Question::Normalize(locals(l, &mut f), f(*t)),
        Question::Goal(p, l, t) => Question::Goal(*p, locals(l, &mut f), f(*t)),
    }
}

fn ask(k: &mut Kernel, question: &Question) -> Result<Option<Term>, Error> {
    match question {
        Question::Inductives(block) => k.check_inductives(block).map(|()| None),
        &Question::Def(name, ty, body, flags) => k.check_def(name, ty, body, flags).map(|()| None),
        &Question::Axiom(name, ty) => k.check_axiom(name, ty).map(|()| None),
        Question::Partial(group) => k.check_partial_group(group).map(|()| None),
        Question::Infer(locals, t) => k.infer_term(locals, *t).map(Some),
        Question::Check(locals, t, ty) => k.check_term(locals, *t, *ty).map(|()| None),
        Question::Normalize(locals, t) => k.normalize(locals, *t).map(Some),
        Question::Goal(..) => unreachable!("only the elaborator answers it"),
    }
}

fn describe(k: &Kernel, question: &Question) -> String {
    let name = |n: Name| k.names.get(n);
    match question {
        Question::Inductives(block) => format!("type {}", block.first().map_or("", |d| name(d.name))),
        Question::Def(n, ..) => format!("definition {}", name(*n)),
        Question::Axiom(n, _) => format!("axiom {}", name(*n)),
        Question::Partial(group) => format!("partial definition {}", group.first().map_or("", |f| name(f.0))),
        Question::Infer(..) => "type of a term".into(),
        Question::Check(..) => "check of a term".into(),
        Question::Normalize(..) => "normal form of a term".into(),
        Question::Goal(..) => "goal".into(),
    }
}

impl Report {
    fn compare(&mut self, t: &Trace, k: &Kernel, number: usize, q: &Question, expected: &Answer, found: Result<Option<Term>, Error>) {
        let mut differ = |what: String| self.differences.push(format!("question {number}, {}: {what}", describe(k, q)));
        match (expected, found) {
            (Answer::Refused(code), found) if matches!(k.names.get(*code), "K099" | "StackOverflowError" | "FuelExceededException") => {
                self.gave_up += 1;
                let _ = found;
            }
            (Answer::Refused(code), Err(e)) => {
                self.refused += 1;
                if e.code == "K099" {
                    differ(format!("Scala refuses with {}, Rust gives up", k.names.get(*code)));
                } else if e.code != k.names.get(*code) {
                    self.other_code += 1;
                }
            }
            (Answer::Refused(code), Ok(_)) => differ(format!("only Rust accepts, Scala refuses with {}", k.names.get(*code))),
            (_, Err(e)) => differ(format!("only Scala accepts, Rust refuses with {} {}", e.code, e.message)),
            (Answer::Added(entries), Ok(_)) => {
                self.accepted += 1;
                for (name, (decl, axioms)) in entries.iter().map(|&i| &t.entries[i]) {
                    if k.env.get(*name).map(|d| map_decl(d, |t| k.terms.plain(t))).as_ref() != Some(&**decl) {
                        differ(format!("different declarations of {}: Scala {decl:?}, Rust {:?}", k.names.get(*name), k.env.get(*name)));
                    } else if k.env.axioms(*name) != &axioms[..] {
                        differ(format!("different axioms for {}", k.names.get(*name)));
                    }
                }
            }
            (Answer::Term(expected), Ok(found)) => {
                self.accepted += 1;
                if found.map(|t| k.terms.plain(t)) != Some(*expected) {
                    differ("different normal forms".into());
                }
            }
            (Answer::Yes, Ok(_)) => self.accepted += 1,
        }
    }
}
