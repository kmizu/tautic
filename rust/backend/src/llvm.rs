//! Textual LLVM IR from code with explicit moves. `llvm/value.c` describes the values.
//!
//! A value that a function owns is in a stack slot until it is moved out, which leaves `TAUT_NONE` behind. Slots are
//! freed at the end of their scope, or before a call in tail position if the call does not refer to them. LLVM turns the
//! slots into registers.
//!
//! A definition that computes with `BigInt` has a second version, in which these are plain 64-bit numbers. When a result
//! does not fit, that version starts over in the general one, or continues in general code if it already changed
//! something. [`Pure`] finds the expressions that can be abandoned like that.

mod function;
mod value;

use crate::code::*;
use crate::debug::{Debug, MOVED};
use crate::entry::{Entry, entry};
use crate::foreign::Foreign;
use crate::last_use;
use crate::library::{Library, Special};
use crate::paths::Paths;
use crate::pure::Pure;
use function::{Fn, Site};
use num_bigint::BigInt;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;
use std::rc::Rc;
use tautic_extracted::{Expr, Facts, Module, Node, Ty, Type};
use tautic_kernel::term::{Fast, Name, Names};
use tautic_syntax::Session;
use value::{List, Val};

#[derive(Clone, Copy, Debug)]
pub struct Target {
    pub windows: bool,
    /// Whether the calling convention of the rare functions in `value.c` saves most registers.
    pub preserve_most: bool,
}

impl Target {
    pub fn host() -> Target {
        let windows = cfg!(windows);
        Target { windows, preserve_most: cfg!(any(target_arch = "x86_64", target_arch = "aarch64")) && !windows }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// Treats all but tiny numbers as too large, so that tests reach the general code.
    pub narrow: bool,
    pub target: Target,
}

pub struct Output {
    pub ir: String,
    /// What the linker needs for the C functions of the program.
    pub flags: Vec<String>,
}

/// The message says what the program does that compiled code cannot do.
pub fn emit(p: &Program, session: &Session, facts: &Facts, debug: Option<Debug>, options: Options) -> Result<Output, String> {
    let lib = Rc::new(Library::new(p, &session.names, facts, session));
    let mut e = Emitter {
        p,
        m: &p.module,
        names: &session.names,
        moved: if debug.is_none() { 1 } else { MOVED },
        pure: Pure::new(lib.clone()),
        lib,
        debug,
        paths: Paths::default(),
        globals: String::new(),
        functions: String::new(),
        literals: HashMap::new(),
        texts: Fast::default(),
        counter: 0,
        applies: BTreeSet::new(),
        variants: vec![],
        symbols: HashMap::new(),
        values: vec![],
        raw_callee: Fast::default(),
        steps: Fast::default(),
        last: vec![false; p.len()],
        last_done: Fast::default(),
        foreign: Foreign::new(options.target.windows),
        failed: None,
    };
    let ir = e.program(options);
    match e.failed {
        Some(message) => Err(message),
        None => Ok(Output { ir, flags: e.foreign.flags() }),
    }
}

/// Constructors that the C runtime builds or inspects, with the name that it uses.
const TAGS: &[(&str, &str, &[&str])] = &[
    (
        "io_",
        "IO",
        &[
            "Pure", "Raise", "Print", "PrintLine", "ReadLine", "ReadFile", "WriteFile", "GetArgs", "ReplaceFile", "CompareReplace",
            "FoldLines", "ReadBoth", "StreamGroup", "Local", "Host",
        ],
    ),
    (
        "host_",
        "HostOp",
        &[
            "ReadInput", "PrintError", "SetExitCode", "GetEnv", "Now", "AppendFile", "DeleteFile", "ListFiles", "ReadBytes", "ReadLines",
            "WriteBytes", "AppendBytes", "MoveFile", "SyncFile", "RandomBytes", "Connect", "Listen", "Accept", "Receive", "Send",
            "SendSome", "Ready", "Close", "StartTls", "ServeTls", "Dial", "Dialed", "Run", "CallC",
        ],
    ),
    ("reply_", "HostReply", &["Failed", "Texts", "Data", "Values"]),
    ("value_", "CValue", &["Number", "Text", "Data", "Null"]),
];
const NAMED_TAGS: &[(&str, &str, &str)] = &[
    ("true", "Bool", "True"),
    ("false", "Bool", "False"),
    ("unit", "Unit", "Mk"),
    ("nil", "List", "Nil"),
    ("cons", "List", "Cons"),
    ("none", "Option", "None"),
    ("some", "Option", "Some"),
    ("left", "Either", "Left"),
    ("right", "Either", "Right"),
    ("pair", "Pair", "Mk"),
    ("done", "Region", "Done"),
    ("cell_read", "Region", "Read"),
    ("cell_write", "Region", "Write"),
];

const PRELUDE: &str = include_str!("prelude.ll");

/// The functions that every program has. `SLOW` stands for a calling convention there.
fn prelude(options: Options) -> String {
    let text = PRELUDE.replace("SLOW", if options.target.preserve_most { "preserve_mostcc" } else { "ccc" });
    if !options.narrow {
        return text;
    }
    text.replace(
        "  %over = or i1 %bad, false\n",
        "  %n0 = add i64 %r, 20\n  %n1 = icmp ugt i64 %n0, 40\n  %over = or i1 %bad, %n1\n",
    )
    .replace("  ret i1 %large\n", "  %n0 = add i64 %v, 41\n  %n1 = icmp ugt i64 %n0, 82\n  %r = or i1 %large, %n1\n  ret i1 %r\n")
}

/// `Raw` takes integers as plain numbers. `Enter` looks at them and calls `Raw` or `General`. `Try` is `Raw` without
/// effects, and gives up instead of calling `General`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Mode {
    General,
    Raw,
    Enter,
    Try,
}

/// A compiled version of a definition.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Variant {
    name: Name,
    /// Borrowed parameters that it frees all the same.
    mask: i32,
    /// It stores its result at an address instead of returning it, so that `x :: f(xs)` is a loop: the list exists
    /// before the call fills in its tail.
    into: bool,
    mode: Mode,
    /// It returns a `BigInt` as a plain number and true, or as a value and false.
    split: bool,
}

impl Variant {
    fn result(&self) -> &'static str {
        match (self.into, self.split) {
            (true, _) => "void",
            (_, true) => "{ i64, i1 }",
            _ => "i64",
        }
    }
}

const K_CTOR: u32 = 1;
const K_TEXT: u32 = 2;
const K_BIG: u32 = 3;
const K_CLO: u32 = 4;
const K_RC: u32 = 5;
const STATIC: u32 = 1;
const STACK: u32 = 2;

/// The first word of a block.
fn head(kind: u32, flags: u32, tag: i64, n: usize) -> i64 {
    kind as i64 | (flags as i64) << 8 | tag << 16 | (n as i64) << 32
}
/// Blocks with the same class are interchangeable. Large blocks have class 0.
fn size_class(bytes: usize) -> u32 {
    if bytes <= 504 { bytes.div_ceil(8) as u32 } else { 0 }
}
/// The bit of an argument.
fn bit(i: usize) -> i32 {
    1i32.wrapping_shl(i as u32)
}
fn escaped(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 3);
    for b in bytes {
        let _ = write!(out, "\\{b:02X}");
    }
    out
}

struct Emitter<'a> {
    p: &'a Program,
    m: &'a Module,
    names: &'a Names,
    lib: Rc<Library<'a>>,
    /// What a place holds after its value was moved out.
    moved: i64,
    debug: Option<Debug<'a>>,
    paths: Paths,
    globals: String,
    functions: String,
    literals: HashMap<String, Val>,
    texts: Fast<Name, Val>,
    counter: u32,
    applies: BTreeSet<usize>,
    variants: Vec<Variant>,
    symbols: HashMap<Variant, Rc<str>>,
    values: Vec<Name>,
    pure: Pure<'a>,
    raw_callee: Fast<Name, bool>,
    /// The functions that a fold of the runtime calls. It lends them the elements, and they copy what they keep.
    steps: Fast<u32, ()>,
    last: Vec<bool>,
    last_done: Fast<Name, ()>,
    foreign: Foreign,
    /// The first reason why there is no output. The rest of the work still ends, but its result does not count.
    failed: Option<String>,
}

impl<'a> Emitter<'a> {
    fn fail(&mut self, message: impl Into<String>) {
        self.failed.get_or_insert(message.into());
    }
    /// The code is not what the ownership check makes.
    fn broken(&mut self, message: &str) {
        self.fail(format!("Internal error: {message}"));
    }

    fn quoted(&self, prefix: &str, name: Name, suffix: &str) -> String {
        let mut out = format!("@\"{prefix}");
        for c in self.names.get(name).chars() {
            if c.is_ascii_alphanumeric() || c == '_' || c == '.' {
                out.push(c);
            } else {
                for unit in c.encode_utf16(&mut [0; 2]) {
                    let _ = write!(out, "${unit:x}$");
                }
            }
        }
        out + suffix + "\""
    }
    fn global(&mut self, kind: char, content: String) -> Val {
        if let Some(v) = self.literals.get(&content) {
            return *v;
        }
        self.counter += 1;
        let _ = writeln!(self.globals, "@{kind}{} = internal constant {content}, align 8", self.counter);
        let v = Val::Global(kind, self.counter);
        self.literals.insert(content, v);
        v
    }
    fn text(&mut self, s: Name) -> Val {
        if let Some(v) = self.texts.get(&s) {
            return *v;
        }
        let bytes = self.names.get(s).as_bytes();
        let n = bytes.len();
        let mut body = String::with_capacity(n);
        for b in bytes {
            if (32..127).contains(b) && *b != b'"' && *b != b'\\' {
                body.push(*b as char);
            } else {
                let _ = write!(body, "\\{b:02X}");
            }
        }
        let head = head(K_TEXT, STATIC, bytes.is_ascii() as i64, 0);
        let v = self.global('s', format!("{{ i64, i64, [{n} x i8] }} {{ i64 {head}, i64 {n}, [{n} x i8] c\"{body}\" }}"));
        self.texts.insert(s, v);
        v
    }
    fn integer(&mut self, v: i64) -> Val {
        if (-(1 << 62)..1 << 62).contains(&v) { Val::Num(v * 2 + 1) } else { self.big(&v.into()) }
    }
    fn big(&mut self, v: &BigInt) -> Val {
        let (sign, limbs) = v.to_u32_digits();
        let n = limbs.len();
        let head = head(K_BIG, STATIC, (sign == num_bigint::Sign::Minus) as i64, n);
        let limbs: Vec<String> = limbs.iter().map(|l| format!("i32 {}", *l as i32)).collect();
        self.global('z', format!("{{ i64, [{n} x i32] }} {{ i64 {head}, [{n} x i32] [{}] }}", limbs.join(", ")))
    }
    fn literal(&mut self, e: Expr) -> Val {
        let node = self.m.get(e);
        match node {
            Node::Int(n) => self.integer(n),
            Node::BigInt(_) => self.big(&self.m.number(node).expect("a number")),
            Node::Text(s) => self.text(s),
            _ => Val::Num(1),
        }
    }
    fn static_function(&mut self, code: &str, arity: usize, lent: i32) -> Val {
        self.check_arity(arity);
        let head = head(K_CLO, STATIC, 0, 0);
        self.global('f', format!("{{ i64, ptr, i32, i16, i16 }} {{ i64 {head}, ptr {code}, i32 {lent}, i16 {arity}, i16 0 }}"))
    }
    fn check_arity(&mut self, n: usize) {
        if n > 8 {
            self.fail("Functions passed as values can have at most 8 arguments");
        }
    }
    fn is(&self, name: Name, text: &str) -> bool {
        self.names.get(name) == text
    }
    fn tag(&self, ind: &str, ctor: &str) -> i64 {
        let find = |s| self.names.find(s);
        find(ind).zip(find(ctor)).map_or(-1, |(ind, ctor)| self.lib.tag(ind, ctor))
    }
    /// A constructor of `Bool` as a value.
    fn truth(&self, value: bool) -> Val {
        Val::Num(self.tag("Bool", if value { "True" } else { "False" }) * 2 + 1)
    }
    fn foreign_call(&mut self, ind: Name, ctor: Name, args: &[Arg]) {
        if !(self.is(ind, "CCall") || self.is(ind, "HostOp") && self.is(ctor, "CallC")) {
            return;
        }
        for a in args {
            if let Code::Literal(e) = self.p.get(a.code)
                && let Node::Text(s) = self.m.get(e)
            {
                self.foreign.add(self.names.get(s));
            }
        }
    }

    fn program(&mut self, options: Options) -> String {
        let (p, m) = (self.p, self.m);
        if self.debug.is_none() {
            for d in &p.defs {
                self.find_steps(d.body);
            }
        }
        let main = self.names.find("main").and_then(|n| self.lib.find(n)).filter(|d| d.params.is_empty());
        if let Some(d) = main {
            if matches!(m.types.get(d.result), Type::Data(n, _) if self.is(n, "IO")) {
                self.fail("Standalone compilation cannot drive IO. Use tautic run.");
            }
            self.called(d.name, 0, false, false);
        }
        let (mut done, mut made) = (0, 0);
        while self.failed.is_none() && (done < self.variants.len() || made < self.values.len()) {
            if done < self.variants.len() {
                done += 1;
                self.definition(self.variants[done - 1]);
            } else {
                made += 1;
                self.as_value(self.values[made - 1]);
            }
        }
        if self.failed.is_some() {
            return String::new();
        }
        let (start, effects) = entry(m, self.names);
        let kind = main.map_or(-1, |d| match m.types.get(d.result) {
            Type::Int => 1,
            Type::String => 2,
            Type::Unit => 5,
            Type::Data(n, _) if self.is(n, "Bool") => 3,
            Type::Data(n, args) if self.is(n, "Unit") && args.is_empty() && self.lib.is_word(d.result) => 5,
            _ => match start {
                Entry::Parallel => 7,
                Entry::Launch => 8,
                _ if effects.is_some() => 6,
                _ => 0,
            },
        });
        let mut out = format!("; Generated by Tautic (module: {})\n", m.name) + &prelude(options);
        let effects = effects.map_or("AppIO", |n| self.names.get(n));
        let tags = NAMED_TAGS.iter().map(|(n, ind, ctor)| ("", *n, *ind, *ctor));
        let more = TAGS.iter().flat_map(|(prefix, ind, ctors)| ctors.iter().map(move |c| (*prefix, *c, *ind, *c)));
        for (prefix, name, ind, ctor) in tags.chain(more) {
            let tag = self.tag(if ind == "IO" { effects } else { ind }, ctor);
            let _ = writeln!(out, "@taut_tag_{prefix}{name} = constant i32 {tag}");
        }
        let _ = writeln!(out, "@taut_main_kind = constant i32 {kind}");
        self.applies.iter().for_each(|n| apply_helper(&mut out, *n));
        let _ = write!(out, "\n{}\n{}\ndefine i64 @taut_program() {{\n", self.globals, self.functions);
        match main {
            Some(d) => {
                let _ = writeln!(out, "  %r = call i64 {}()", self.called(d.name, 0, false, false));
                out.push_str(self.boxed(d));
            }
            None => out.push_str("  ret i64 1\n"),
        }
        out.push_str(
            "}\ndeclare i32 @taut_main_entry(i32, ptr)\ndefine i32 @main(i32 %argc, ptr %argv) {\n  \
             %r = call i32 @taut_main_entry(i32 %argc, ptr %argv)\n  ret i32 %r\n}\n",
        );
        if let Some(d) = &mut self.debug {
            let mut types = d.types().into_bytes();
            types.push(0);
            let (table, footer) = (d.table, d.footer());
            let _ = write!(
                out,
                "@taut_debug_types = constant [{} x i8] c\"{}\", !dbg !{}\n@taut_moved = internal constant i64 {}\n\
                 declare void @llvm.dbg.declare(metadata, metadata, metadata)\n{}",
                types.len(),
                escaped(&types),
                table,
                self.moved,
                footer
            );
        }
        let foreign = self.foreign.emit(&out);
        out + &foreign
    }

    fn find_steps(&mut self, c: Id) {
        let p = self.p;
        if let Code::Call(name, args) = p.get(c)
            && let about = self.lib.about(name)
            && about.special == Some(Special::Fold)
            && about.version.is_some()
        {
            for a in p.args.get(args) {
                if a.index == 2 && matches!(p.get(a.code), Code::Closure(_)) {
                    self.steps.insert(a.code.0, ());
                }
            }
        }
        match p.get(c) {
            Code::Closure(f) => self.find_steps(f.body),
            _ => p.each(c, |a| self.find_steps(a)),
        }
    }

    /// Whether a definition takes and returns `Float64` as the bits of a `double`, which have no owner. The runtime,
    /// closures and data use ordinary values.
    fn plain_floats(&self, name: Name) -> bool {
        self.lib.floats() && self.lib.version(name).is_none()
    }
    /// The version of a definition in the runtime.
    fn version(&mut self, name: Name) -> Option<&'static str> {
        let about = *self.lib.about(name);
        if about.unexpected {
            self.broken(&format!("'{}' passes its arguments in an unexpected way", self.names.get(name)));
        }
        about.version.map(|v| v.function)
    }
    /// The version in the runtime that takes or returns plain numbers.
    fn raw_version(&self, name: Name) -> Option<&'static str> {
        if self.debug.is_some() { None } else { self.lib.version(name).and_then(|v| v.raw) }
    }
    /// Whether there is a version that takes its integers as plain numbers.
    fn takes_raw(&mut self, name: Name) -> bool {
        if let Some(known) = self.raw_callee.get(&name) {
            return *known;
        }
        let r = self.debug.is_none()
            && if self.version(name).is_some() { self.raw_version(name).is_some() } else { self.pure.computes(self.lib.def(name).body) };
        self.raw_callee.insert(name, r);
        r
    }
    fn integer_params(&self, name: Name) -> Vec<usize> {
        let d = self.lib.def(name);
        (0..d.params.len()).filter(|i| self.lib.ty(d.params[*i].0) == Ty::INT).collect()
    }
    fn lent_integers(&self, name: Name) -> i32 {
        let d = self.lib.def(name);
        self.integer_params(name).into_iter().filter(|i| !d.params[*i].1).fold(0, |all, i| all.wrapping_add(bit(i)))
    }

    /// Asks for a version of a definition, and gives its symbol.
    fn request(&mut self, v: Variant) -> Rc<str> {
        if let Some(s) = self.symbols.get(&v) {
            return s.clone();
        }
        let mut suffix = String::new();
        if v.mask != 0 {
            let _ = write!(suffix, ".{}", v.mask);
        }
        suffix.push_str(if v.into { ".into" } else { "" });
        suffix.push_str(if v.split { ".split" } else { "" });
        suffix.push_str(match v.mode {
            Mode::General => if self.usual(v.name) == Mode::General { "" } else { ".general" },
            Mode::Raw => ".raw",
            Mode::Enter => "",
            Mode::Try => ".try",
        });
        let symbol: Rc<str> = self.quoted("d_", v.name, &suffix).into();
        self.variants.push(v);
        self.symbols.insert(v, symbol.clone());
        symbol
    }
    /// The version for arguments that are ordinary values.
    fn called(&mut self, name: Name, mask: i32, into: bool, split: bool) -> Rc<str> {
        let mode = self.usual(name);
        self.request(Variant { name, mask, into, mode, split })
    }
    fn splits(&self, name: Name) -> bool {
        self.debug.is_none() && self.lib.def(name).result == Ty::INT && self.lib.version(name).is_none()
    }
    fn usual(&mut self, name: Name) -> Mode {
        if !self.takes_raw(name) || self.lib.version(name).is_some() {
            Mode::General
        } else if self.integer_params(name).is_empty() {
            Mode::Raw
        } else {
            Mode::Enter
        }
    }

    fn definition(&mut self, v: Variant) {
        let version = self.version(v.name);
        match v.mode {
            Mode::Enter => self.enter(v),
            Mode::Try => self.attempted(v),
            Mode::Raw if version.is_some() => {
                let function = self.raw_version(v.name).unwrap_or_default();
                self.forward(v, function);
            }
            Mode::General if version.is_some() => self.forward(v, version.unwrap_or_default()),
            Mode::Raw | Mode::General => self.compiled(v),
        }
    }
    /// The parameters `%a0` and so on, with the address of the result.
    fn params(&self, v: Variant) -> List {
        List::params(self.lib.def(v.name).params.len()).dest(v.into)
    }
    /// Calls the runtime and frees the arguments that it only read, if the caller gave them away.
    fn forward(&mut self, v: Variant, function: &str) {
        let (symbol, all) = (self.request(v), self.params(v));
        let count = self.lib.def(v.name).params.len();
        let out = &mut self.functions;
        let kind = if v.into { "void" } else { "i64" };
        let _ = writeln!(out, "define internal {kind} {symbol}({all}) {{");
        let _ = writeln!(out, "  %r = call i64 @taut_{function}({})", List::params(count));
        for i in (0..count).filter(|i| v.mask & bit(*i) != 0) {
            let _ = writeln!(out, "  call void @drop(i64 %a{i})");
        }
        out.push_str(if v.into { "  store i64 %r, ptr %dest\n  ret void\n}\n" } else { "  ret i64 %r\n}\n" });
    }
    /// Chooses the version for the arguments of this call.
    fn enter(&mut self, v: Variant) {
        let ints = self.integer_params(v.name);
        let (symbol, all, result) = (self.request(v), self.params(v), v.result());
        let mut out = format!("define internal {result} {symbol}({all}) {{\n");
        for (n, i) in ints.iter().enumerate() {
            let _ = match n {
                0 => writeln!(out, "  %w1 = and i64 1, %a{i}"),
                n => writeln!(out, "  %w{} = and i64 %w{n}, %a{i}", n + 1),
            };
        }
        let _ = writeln!(
            out,
            "  %words = trunc i64 %w{} to i1\n  br i1 %words, label %plain, label %general, !prof !1000000\nplain:",
            ints.len()
        );
        for i in &ints {
            let _ = writeln!(out, "  %n{i} = ashr i64 %a{i}, 1");
        }
        let call = |out: &mut String, r: &str, callee: &str, args: List| {
            let _ = if v.into {
                writeln!(out, "  tail call void {callee}({args})\n  ret void")
            } else {
                writeln!(out, "  {r} = tail call {result} {callee}({args})\n  ret {result} {r}")
            };
        };
        let raw = self.request(Variant { mask: v.mask & !self.lent_integers(v.name), mode: Mode::Raw, ..v });
        let count = self.lib.def(v.name).params.len();
        let plain = List((0..count).map(|i| if ints.contains(&i) { Val::Plain(i as u32) } else { Val::Param(i as u32) }).collect(), v.into);
        call(&mut out, "%r1", &raw, plain);
        out.push_str("general:\n");
        let general = self.request(Variant { mode: Mode::General, ..v });
        call(&mut out, "%r2", &general, all);
        self.functions.push_str(&out);
        self.functions.push_str("}\n");
    }
    /// A version for definitions without effects. It returns the result, and whether there is one.
    fn attempted(&mut self, v: Variant) {
        let d = self.lib.def(v.name);
        let mut f = Fn::new(self, None, v.name);
        f.raw = Some(v);
        f.split = true;
        f.floats = true;
        f.start_body();
        for (i, (p, _)) in d.params.iter().enumerate() {
            f.parameter(*p, Val::Param(i as u32), false, i, false);
        }
        f.result(d.body, d.result == Ty::INT);
        let text = f.finish();
        let (symbol, params) = (self.request(v), List::params(d.params.len()));
        let _ = write!(self.functions, "define internal {{ i64, i1 }} {symbol}({params}) inlinehint{text}");
    }
    fn compiled(&mut self, v: Variant) {
        let d = self.lib.def(v.name);
        let symbol = self.request(v);
        let site = self.debug.as_mut().and_then(|g| {
            let (name, at) = g.definition(v.name)?;
            Some(Site { scope: g.function(&name, at), name, at })
        });
        let last = self.debug.is_none();
        if last && self.last_done.insert(v.name, ()).is_none() {
            last_use::mark(self.p, d.body, &mut self.last);
        }
        let real = self.lib.is_float(d.result);
        let mut f = Fn::new(self, site, v.name);
        f.into = v.into;
        f.last_use = last;
        f.raw = (v.mode == Mode::Raw).then_some(v);
        f.split = v.split;
        f.floats = true;
        f.real_result = real;
        f.start_body();
        for (i, (p, own)) in d.params.iter().enumerate() {
            f.parameter(*p, Val::Param(i as u32), *own || v.mask & bit(i) != 0, i, false);
        }
        f.begin();
        f.tail(d.body);
        let text = f.finish();
        let rare = if v.mode == Mode::General && self.takes_raw(v.name) { " noinline" } else { "" };
        let params = self.params(v);
        let _ = write!(self.functions, "define internal {} {symbol}({params}){rare}{text}", v.result());
    }

    /// Returns the result `%r` of a definition as a value.
    fn boxed(&self, d: &OwnedDef) -> &'static str {
        if self.plain_floats(d.name) && self.lib.is_float(d.result) {
            "  %f = bitcast i64 %r to double\n  %v = call i64 @float_box(double %f)\n  ret i64 %v\n"
        } else {
            "  ret i64 %r\n"
        }
    }
    /// A definition as a function value.
    fn as_value(&mut self, name: Name) {
        let d = self.lib.def(name);
        let plain = self.plain_floats(name);
        let is_float = |i: usize| plain && self.lib.is_float(self.lib.ty(d.params[i].0));
        let params = List::params(d.params.len());
        let mut out = format!("define internal i64 {}(ptr %self, {params}) {{\n", self.quoted("v_", name, ""));
        for (i, (_, own)) in d.params.iter().enumerate().filter(|p| is_float(p.0)) {
            let _ = writeln!(out, "  %d{i} = call double @float_value(i64 %a{i})\n  %b{i} = bitcast double %d{i} to i64");
            if *own {
                let _ = writeln!(out, "  call void @drop(i64 %a{i})");
            }
        }
        let args = List((0..d.params.len()).map(|i| if is_float(i) { Val::Bits(i as u32) } else { Val::Param(i as u32) }).collect(), false);
        let _ = writeln!(out, "  %r = tail call i64 {}({args})", self.called(name, 0, false, false));
        out.push_str(self.boxed(d));
        out.push_str("}\n");
        self.functions.push_str(&out);
    }
    fn opaque(&mut self, ind: Name) {
        let ind = self.names.get(ind);
        let file = if ind == "Float64" { "Float" } else { ind };
        self.fail(format!("Compiled code cannot use the constructor or the fields of {ind}. Use the functions of stdlib/{file}.taut."));
    }
}

fn apply_helper(out: &mut String, n: usize) {
    let params = List::params(n);
    let _ = write!(
        out,
        "define internal i64 @apply{n}(i64 %f, {params}, i32 %owned) alwaysinline {{
  %args = alloca [{n} x i64]
  %c = inttoptr i64 %f to ptr
  %ap = getelementptr i8, ptr %c, i64 20
  %arity = load i16, ptr %ap
  %lp = getelementptr i8, ptr %c, i64 16
  %lent = load i32, ptr %lp
  %same = icmp eq i16 %arity, {n}
  %both = and i32 %lent, %owned
  %none = icmp eq i32 %both, 0
  %fast = and i1 %same, %none
  br i1 %fast, label %direct, label %general
direct:
  %cp = getelementptr i8, ptr %c, i64 8
  %code = load ptr, ptr %cp
  %r = tail call i64 %code(ptr %c, {params})
  ret i64 %r
general:
"
    );
    for i in 0..n {
        let _ = writeln!(out, "  %p{i} = getelementptr i64, ptr %args, i64 {i}\n  store i64 %a{i}, ptr %p{i}");
    }
    let _ = writeln!(out, "  %s = call i64 @taut_apply(i64 %f, i32 {n}, ptr %args, i32 %owned)\n  ret i64 %s\n}}");
}
