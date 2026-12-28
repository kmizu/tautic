//! Compares this part of the compiler with the one in Scala. `BackendExport` in `src/test/scala` writes the files that
//! `replay` reads.
//!
//! `program` begins an erased program, and `mutant` replaces some of its definitions. The lines with `=` are the answers
//! of the Scala compiler: the text of errors, and hashes of everything else.

use crate::{debug, entry, llvm, own, prepare, report, wasm};
use std::path::PathBuf;
use std::time::{Duration, Instant};
use tautic_extracted::*;
use tautic_syntax::{FileId, Name, Problem, Session, Span};

fn hash(bytes: &[u8]) -> String {
    format!("{:x}", bytes.iter().fold(0xcbf29ce484222325u64, |h, b| (h ^ *b as u64).wrapping_mul(0x100000001b3)))
}

fn escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('\n', "\\n").replace('\r', "\\r")
}

fn unescape(s: &str) -> String {
    let mut out = String::new();
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        out.push(match c {
            '\\' => match chars.next() {
                Some('n') => '\n',
                Some('r') => '\r',
                _ => '\\',
            },
            c => c,
        });
    }
    out
}

#[derive(Default)]
pub struct Report {
    pub programs: usize,
    pub answers: usize,
    pub refused: usize,
    pub differences: Vec<String>,
    /// How long the check, LLVM IR and WebAssembly took, without the copies of programs with mistakes.
    pub times: [Duration; 3],
}

/// Where the byte with an offset in UTF-16 units is.
struct Units(Vec<u32>);

struct Reader<'a> {
    session: Session,
    strings: Vec<Name>,
    files: Vec<(FileId, Units)>,
    module: Module,
    types: Vec<Ty>,
    exprs: Vec<Expr>,
    facts: Facts,
    main: FileId,
    line: std::str::SplitAsciiWhitespace<'a>,
}

impl Reader<'_> {
    fn new() -> Self {
        Reader {
            session: Session::default(),
            strings: vec![],
            files: vec![],
            module: Module::default(),
            types: vec![],
            exprs: vec![],
            facts: Facts::default(),
            main: 0,
            line: "".split_ascii_whitespace(),
        }
    }
    /// A string or a file, which the following programs may use.
    fn header(&mut self, kind: &str, rest: &str) {
        if kind == "s" {
            let n = self.session.names.id(&unescape(rest));
            self.strings.push(n);
            return;
        }
        let path = unescape(rest);
        let text = std::fs::read_to_string(&path).unwrap_or_default();
        let units = if text.is_ascii() {
            vec![]
        } else {
            text.char_indices().flat_map(|(i, c)| std::iter::repeat_n(i as u32, c.len_utf16())).chain([text.len() as u32]).collect()
        };
        let id = self.session.add(path, text.into());
        self.files.push((id, Units(units)));
    }
    fn word(&mut self) -> &str {
        self.line.next().expect("a word")
    }
    fn n(&mut self) -> usize {
        self.word().parse().expect("a number")
    }
    fn name(&mut self) -> Name {
        let n = self.n();
        self.strings[n]
    }
    fn ty(&mut self) -> Ty {
        let n = self.n();
        self.types[n]
    }
    fn expr(&mut self) -> Expr {
        let n = self.n();
        self.exprs[n]
    }
    fn many<T>(&mut self, mut one: impl FnMut(&mut Self) -> T) -> Vec<T> {
        (0..self.n()).map(|_| one(self)).collect()
    }
    fn at(&mut self) -> At {
        let (file, start, end) = (self.n(), self.n(), self.n());
        let (id, units) = &self.files[file];
        let byte = |n: usize| if units.0.is_empty() { n as u32 } else { units.0[n] };
        At { file: *id, span: Span { start: byte(start), end: byte(end) } }
    }
    fn add_type(&mut self) {
        let kind = self.word().to_owned();
        let t = match &*kind {
            "v" => {
                let n = self.name();
                self.module.types.var(n)
            }
            "f" => {
                let (a, b) = (self.ty(), self.ty());
                self.module.types.fun(a, b)
            }
            _ => {
                let (n, args) = (self.name(), self.many(Self::ty));
                self.module.types.data(n, &args)
            }
        };
        self.types.push(t);
    }
    fn args(&mut self) -> Seq<Expr> {
        let args = self.many(Self::expr);
        self.module.exprs.add(args)
    }
    fn type_args(&mut self) -> Seq<Ty> {
        let args = self.many(Self::ty);
        self.module.type_args.add(args)
    }
    fn add_expr(&mut self) {
        let kind = self.word().to_owned();
        let node = match &*kind {
            "u" => Node::Unit,
            "i" => {
                let n = self.word().parse().expect("a number");
                self.module.int(n)
            }
            "x" => Node::Text(self.name()),
            "o" => Node::IntOp(IntOp::ALL[self.n()], self.args()),
            "y" => Node::TextOp(TextOp::ALL[self.n()], self.args()),
            "r" => Node::Unreachable(self.name()),
            "v" => Node::Var(self.name()),
            "c" => Node::Const(self.name(), self.type_args()),
            "k" => Node::Ctor { ind: self.name(), ctor: self.name(), types: self.type_args(), args: self.args() },
            "l" => Node::Lam(self.name(), self.ty(), self.expr()),
            "a" => Node::App(self.expr(), self.expr()),
            "L" => Node::Let(self.name(), self.expr(), self.expr()),
            "m" => {
                let (ind, value) = (self.name(), self.expr());
                let branches = self.many(|r| {
                    let (ctor, fields) = (r.name(), r.many(Self::name));
                    Branch { ctor, fields: r.module.names.add(fields), body: r.expr() }
                });
                Node::Match(ind, value, self.module.branches.add(branches))
            }
            other => panic!("unknown expression {other}"),
        };
        let at = if self.line.next().is_some() { self.at() } else { At::default() };
        let e = self.module.add(node, at);
        self.exprs.push(e);
    }
    fn def(&mut self) -> Def {
        let (name, type_params) = (self.name(), self.many(Self::name));
        let params = self.many(|r| (r.name(), r.ty()));
        Def { name, type_params, params, result: self.ty(), body: self.expr() }
    }
    fn passing(&mut self) -> Option<Passing> {
        use Passing::*;
        let word = self.word().replace('_', " ");
        [Borrow, Own, Once, OwnOnce].into_iter().find(|p| p.word() == word)
    }
    fn begin(&mut self) {
        self.module = Module::default();
        self.facts = Facts::default();
        self.types = vec![Ty::UNIT, Ty::INT, Ty::STRING, Ty::ANY];
        self.exprs.clear();
        let name = self.name();
        self.module.name = self.session.names.get(name).to_owned();
        let main = self.n();
        self.main = self.files[main].0;
        self.facts.numbers = self.n() == 1;
        self.facts.divisions = self.n() == 1;
    }
    /// Reads a line of a program.
    fn fact(&mut self, kind: &str) {
        match kind {
            "t" => self.add_type(),
            "e" => self.add_expr(),
            "d" => {
                let (name, is_record, params) = (self.name(), self.n() == 1, self.many(Self::name));
                let constructors = self.many(|r| Constructor { name: r.name(), fields: r.many(|r| (r.name(), r.ty())) });
                self.module.data.push(Data { name, params, is_record, constructors });
            }
            "D" => {
                let d = self.def();
                self.module.defs.push(d);
            }
            "T" | "F" | "U" => {
                let n = self.name();
                let set = match kind {
                    "T" => &mut self.facts.traits,
                    "F" => &mut self.facts.fast,
                    _ => &mut self.facts.unexported,
                };
                set.insert(n, ());
            }
            "S" => {
                let (n, at) = (self.name(), self.at());
                self.facts.sites.insert(n, at);
            }
            "A" => {
                let p = Param { def: self.name(), name: self.name(), passing: self.passing(), at: self.at() };
                self.facts.params.push(p);
            }
            other => panic!("unknown line {other}"),
        }
    }
}

fn show(session: &Session, p: &Problem) -> String {
    let source = &session.sources[p.file as usize];
    let path = if p.file == 0 { "<synthetic>" } else { &source.path };
    let (from, to) = (source.offset(p.span.start), source.offset(p.span.end));
    format!("{} {path}:{from}-{to} {} | {}", p.code, p.message, p.hint.as_deref().unwrap_or(""))
}

type Answers = Vec<(&'static str, Vec<u8>)>;

/// The answers for one program, in the order of the Scala side.
fn answers(session: &mut Session, module: Module, facts: &Facts, main: FileId, all: bool, report: &mut Report) -> Answers {
    let mut out: Answers = vec![];
    let mut plain = module.clone();
    let start = Instant::now();
    let mut prepared = module;
    prepare::prepare(&mut prepared, &mut session.names, facts);
    let checked = own::check(prepared, &mut session.names, facts);
    let checking = start.elapsed();
    out.extend(checked.errors.iter().map(|e| ("error", show(session, &report::problem_of(e, session, facts)).into())));
    let signature = |s: &own::Signature, name: &str| {
        let params: Vec<_> = s.params.iter().map(|(n, p)| format!("{}:{}", session.names.get(*n), p.word())).collect();
        format!("{name} {}", params.join(" "))
    };
    let signatures: Vec<_> = checked.signatures.iter().map(|s| signature(s, session.names.get(s.def))).collect();
    out.push(("signatures", signatures.join("\n").into()));
    if all {
        let r = report::report(&checked, session, facts, main);
        let mut lines: Vec<_> = r.errors.iter().map(|e| show(session, e)).collect();
        lines.extend(r.signatures.iter().map(|s| signature(s, &tautic_syntax::names::readable(session.names.get(s.def)))));
        lines.extend(r.imported.iter().map(|f| f.to_string()));
        out.push(("report", lines.join("\n").into()));
    }
    let attempt = |r: Result<Vec<u8>, String>| r.unwrap_or_else(|e| format!("!{e}").into());
    let start = Instant::now();
    prepare::integers(&mut plain, &mut session.names, facts);
    let bytes = wasm::emit(&plain, &session.names);
    let wasm_time = start.elapsed();
    // The Scala side writes bytes as characters.
    let bytes = bytes.map(|b| b.iter().map(|b| *b as char).collect::<String>().into_bytes());
    out.push(("wasm", attempt(bytes)));
    out.push(("requests", entry::uses_requests(&plain, &session.names).to_string().into()));
    let mut llvm_time = Duration::ZERO;
    if checked.errors.is_empty() {
        let mut emit = |debug: bool, narrow: bool| {
            let start = Instant::now();
            let info = debug.then(|| debug::Debug::new(&checked.program, session, facts, main));
            let options = llvm::Options { narrow, target: llvm::Target::host() };
            let r = llvm::emit(&checked.program, session, facts, info, options);
            let r = r.map(|o| format!("{}; {}", o.ir, o.flags.join(" ")).into_bytes());
            if !debug && !narrow {
                llvm_time = start.elapsed();
            }
            attempt(r)
        };
        out.push(("llvm", emit(false, false)));
        if all {
            out.push(("narrow", emit(false, true)));
            out.push(("debug", emit(true, false)));
        }
    }
    if all {
        for (sum, t) in report.times.iter_mut().zip([checking, llvm_time, wasm_time]) {
            *sum += t;
        }
    }
    out
}

/// Calls `each` with the programs in a trace: the main file, the program and what is known about it.
pub fn programs(trace: &str, mut each: impl FnMut(&Session, FileId, &Module, &Facts)) {
    let mut r = Reader::new();
    let mut open = false;
    for line in trace.lines() {
        let (kind, rest) = line.split_once(' ').unwrap_or((line, ""));
        match kind {
            "s" | "f" => r.header(kind, rest),
            "program" => {
                r.line = rest.split_ascii_whitespace();
                r.begin();
                open = true;
            }
            "=" if open => {
                each(&r.session, r.main, &r.module, &r.facts);
                open = false;
            }
            _ if open => {
                r.line = rest.split_ascii_whitespace();
                r.fact(kind);
            }
            // The copies with mistakes add types and expressions, which only they use.
            _ => (),
        }
    }
}

/// Compares the answers in a trace. With `texts`, a directory gets those of which the trace has only hashes.
pub fn replay(trace: &str, texts: Option<PathBuf>, report: &mut Report) {
    let mut r = Reader::new();
    let mut lines = trace.lines().peekable();
    let (mut program, mut copy) = (0usize, 0);
    // What a mutant changes.
    let mut defs: Vec<(usize, Def)> = vec![];
    let mut param = None;
    while let Some(line) = lines.next() {
        let (kind, rest) = line.split_once(' ').unwrap_or((line, ""));
        r.line = rest.split_ascii_whitespace();
        match kind {
            "s" | "f" => r.header(kind, rest),
            "program" => {
                r.begin();
                program += 1;
                copy = 0;
            }
            "mutant" => copy += 1,
            "D" if copy > 0 => {
                let i = r.n();
                defs.push((i, r.def()));
            }
            "A" if copy > 0 => param = Some((r.name(), r.name(), r.passing())),
            "=" => {
                let mut theirs = vec![rest.split_once(' ').unwrap_or((rest, ""))];
                while let Some(next) = lines.next_if(|l| l.starts_with("= ")) {
                    theirs.push(next[2..].split_once(' ').unwrap_or((&next[2..], "")));
                }
                let (mut module, mut facts) = (r.module.clone(), r.facts.clone());
                for (i, d) in defs.drain(..) {
                    module.defs[i] = d;
                }
                if let Some((def, name, passing)) = param.take() {
                    facts.params.iter_mut().filter(|p| p.def == def && p.name == name).for_each(|p| p.passing = passing);
                }
                let mine = answers(&mut r.session, module, &facts, r.main, copy == 0, report);
                report.programs += 1;
                report.refused += mine.iter().any(|m| m.0 == "error") as usize;
                let shown: Vec<_> = mine
                    .iter()
                    .map(|(name, a)| (*name, if *name == "error" || a.starts_with(b"!") { escape(&String::from_utf8_lossy(a)) } else { hash(a) }))
                    .collect();
                if let Some(dir) = &texts {
                    for (name, a) in mine.iter().filter(|m| m.0 != "error") {
                        std::fs::write(dir.join(format!("{}.{copy}.{name}", program - 1)), a).expect("a directory for texts");
                    }
                }
                let place = format!("{} {}.{copy}", r.session.sources[r.main as usize].path, program - 1);
                for i in 0..shown.len().max(theirs.len()) {
                    report.answers += 1;
                    let (a, b) = (shown.get(i).map(|s| (s.0, &*s.1)), theirs.get(i).copied());
                    // The Scala compiler does not explain its internal errors.
                    let both_failed = b.is_some_and(|b| b.1 == "!failed") && a.is_some_and(|a| a.0 == b.unwrap_or_default().0 && a.1.starts_with('!'));
                    if a != b && !both_failed {
                        report.differences.push(format!("{place}\n  Scala: {b:?}\n  Rust:  {a:?}"));
                        if a.map(|a| a.0) != b.map(|b| b.0) {
                            break;
                        }
                    }
                }
            }
            kind => r.fact(kind),
        }
    }
}
