//! Runs checked programs without compiling them.

mod virtual_world;
mod web;
mod world;

pub use virtual_world::VirtualWorld;
pub use web::WebApp;
pub use world::{Live, Stopped, World};

use num_bigint::{BigInt, Sign};
use std::sync::Mutex;
use std::sync::atomic::{AtomicI32, Ordering};
use tautic_elab::context::EMPTY;
use tautic_elab::{Elab, Name};
use tautic_kernel::Kernel;
use tautic_kernel::eval::{Cell, V, Val};
use tautic_kernel::program::{Native, Program};
use tautic_runtime::{Data, HASHES, Reply, Scan};

/// How the message about a `Fail` that nothing handles begins.
pub const UNHANDLED: &str = "Unhandled Fail effect: ";
const NO_MAIN: &str =
    "No `main` definition found. Define `def main: AppIO[Unit] = { ... }` (or any pure `def main = { ... }`).";

/// A program that was checked, and what its `main` can be.
pub struct Runnable {
    program: Program,
    /// Those of `Eff` and `AppIO` that are types of effects here, and not something else with the name.
    effects: Vec<&'static str>,
    launches: bool,
}

impl Runnable {
    pub fn of(e: &mut Elab) -> Result<Runnable, String> {
        let main = e.k.names.find("main").filter(|n| e.def(*n).is_some()).ok_or(NO_MAIN)?;
        Ok(Runnable::new(e, main))
    }

    /// The program that starts with the definition `main`.
    pub fn new(e: &mut Elab, main: Name) -> Runnable {
        let has = |e: &Elab, ty: &str, ctor: &str| {
            let name = |s| e.k.names.find(s);
            name(ty).and_then(|t| e.inductive(t)).is_some_and(|d| d.ctors.iter().any(|c| Some(c.name) == name(ctor)))
        };
        let effects = ["Eff", "AppIO"].into_iter().filter(|io| has(e, io, "Pure")).collect();
        let launches = has(e, "Launch", "WithArgs") && has(e, "Parallel", "Jobs");
        let hash = e.k.names.find("Hash").filter(|h| e.from_library(*h));
        let natives = HASHES.iter().filter_map(|h| {
            let name = e.k.names.find(h).filter(|_| hash.is_some())?;
            e.def(name).is_some_and(|d| d.ground_only && d.transparent).then_some(Native { name, compute: computed_hash })
        });
        let natives = natives.collect();
        let main = e.constant(main);
        let (root, defs) = e.program(main);
        let program = Program { names: e.k.names.clone(), terms: e.k.terms.clone(), defs, root, natives };
        Runnable { program, effects, launches }
    }

    /// Runs the program. `steps` limits the main program, and each parallel job separately.
    pub fn run(&self, world: &dyn World, steps: u64) -> Result<(), String> {
        tautic_kernel::on_stack(|| {
            let mut m = Machine::new(self, world, steps, None);
            m.main().map_err(|e| m.told(e))
        })
    }
}

/// The bytes in a list of integers.
fn bytes_of(k: &mut Kernel, mut list: Cell) -> tautic_kernel::Res<Option<Vec<u8>>> {
    let mut bytes = vec![];
    while list.tag == V::Ctor && list.len == 3 {
        let (_, byte) = k.force(k.heap.arg(list, 1))?;
        let Some(n) = k.as_int(byte) else { return Ok(None) };
        // The lowest eight bits, as an integer of any size has them.
        let low = n.magnitude().iter_u32_digits().next().unwrap_or(0) as u8;
        bytes.push(if n.sign() == Sign::Minus { low.wrapping_neg() } else { low });
        list = k.force(k.heap.arg(list, 2))?.1;
    }
    Ok(Some(bytes))
}

fn list_value(k: &mut Kernel, ty: Val, items: Vec<Val>) -> Val {
    let [list, nil, cons] = ["List", "Nil", "Cons"].map(|s| k.names.id(s));
    let end = k.heap.ctor(list, nil, &[ty]);
    items.into_iter().rev().fold(end, |tail, head| k.heap.ctor(list, cons, &[ty, head, tail]))
}

fn byte_list(k: &mut Kernel, bytes: &[u8]) -> Val {
    let ty = k.heap.atom(V::IntType);
    let items = bytes.iter().map(|b| k.int_value(&(*b).into())).collect();
    list_value(k, ty, items)
}

fn computed_hash(k: &mut Kernel, name: Name, args: &[Val]) -> tautic_kernel::Res<Option<Val>> {
    let (mut lists, mut rounds) = (vec![], "0".into());
    for &arg in args {
        let (_, c) = k.force(arg)?;
        if let Some(n) = k.as_int(c) {
            rounds = n.to_string();
        } else if let Some(bytes) = bytes_of(k, c)? {
            lists.push(bytes);
        }
    }
    let digest = tautic_runtime::hash(k.names.get(name), &lists, &rounds);
    Ok(digest.map(|d| byte_list(k, &d)))
}

/// Why a program ends early.
enum End {
    /// `Fail` with this message.
    Raised(String),
    /// Another part of the group failed.
    Cancelled,
    Broken(String),
    /// The computation took too long or was too deep.
    Limit(tautic_kernel::Error),
}

impl From<tautic_kernel::Error> for End {
    fn from(e: tautic_kernel::Error) -> End {
        End::Limit(e)
    }
}

impl From<Stopped> for End {
    fn from(e: Stopped) -> End {
        End::Broken(e.0)
    }
}

fn broken<T>(why: &str) -> Result<T, End> {
    Err(End::Broken(why.into()))
}

type Step<T> = Result<T, End>;

/// A program that runs.
struct Machine<'a> {
    e: Elab,
    root: tautic_kernel::term::Term,
    program: &'a Runnable,
    world: &'a dyn World,
    /// How many steps of evaluation are left.
    steps: u64,
    /// How many values make it worth to look for those without use.
    many: usize,
    /// Set for a parallel job. It is not 0 when the group ends.
    stop: Option<&'a AtomicI32>,
}

/// The constructor of a value, with its arguments. Those for the parameters of the type come first.
struct Made {
    ty: String,
    name: String,
    args: Vec<Val>,
}

impl Made {
    /// The last `N` arguments.
    fn last<const N: usize>(&self) -> Step<[Val; N]> {
        let from = self.args.len().checked_sub(N);
        match from.and_then(|from| self.args[from..].try_into().ok()) {
            Some(last) => Ok(last),
            None => broken(&format!("{}.{} has not enough arguments", self.ty, self.name)),
        }
    }
}

impl<'a> Machine<'a> {
    /// Only for a thread with the stack of [`tautic_kernel::on_stack`].
    fn new(program: &'a Runnable, world: &'a dyn World, steps: u64, stop: Option<&'a AtomicI32>) -> Machine<'a> {
        let mut e = Elab::on_stack();
        let (k, root) = Kernel::running(program.program.clone());
        e.k = k;
        Machine { e, root, program, world, steps, many: 0, stop }
    }

    fn told(&self, end: End) -> String {
        match end {
            End::Raised(message) => format!("{UNHANDLED}{message}"),
            End::Cancelled => "cancel".into(),
            End::Limit(_) if self.e.k.heap.too_deep => "Runtime execution error: The recursion depth limit was exceeded".into(),
            End::Limit(e) => format!("Runtime execution error: {}", e.message),
            End::Broken(why) => format!("Runtime execution error: {why}"),
        }
    }

    // ---- Values ----

    /// Evaluates with the steps that are left.
    fn compute<T>(&mut self, f: impl FnOnce(&mut Kernel) -> tautic_kernel::Res<T>) -> Step<T> {
        let given = self.steps.min(u32::MAX.into()) as u32;
        self.e.k.heap.steps = given.max(1);
        let result = f(&mut self.e.k);
        self.steps -= u64::from(given.saturating_sub(self.e.k.heap.steps)).min(self.steps);
        Ok(result?)
    }

    fn force(&mut self, v: Val) -> Step<Cell> {
        Ok(self.compute(|k| k.force(v))?.1)
    }

    fn apply(&mut self, f: Val, args: &[Val]) -> Step<Val> {
        self.compute(|k| k.apply(f, args))
    }

    fn made(&mut self, v: Val) -> Step<Option<Made>> {
        let c = self.force(v)?;
        if c.tag != V::Ctor {
            return Ok(None);
        }
        let args = self.e.k.heap.args(c).collect();
        Ok(Some(Made { ty: self.e.text(c.a).into(), name: self.e.text(c.b).into(), args }))
    }

    fn ctor(&mut self, ty: &str, name: &str, args: &[Val]) -> Val {
        let [ty, name] = [ty, name].map(|s| self.e.k.names.id(s));
        self.e.k.heap.ctor(ty, name, args)
    }

    fn unit(&mut self) -> Val {
        self.ctor("Unit", "Mk", &[])
    }

    fn string_type(&mut self) -> Val {
        self.e.k.heap.atom(V::StrType)
    }

    fn type_named(&mut self, name: &str, args: &[Val]) -> Val {
        let name = self.e.k.names.id(name);
        self.e.k.heap.ind(name, args)
    }

    fn string(&mut self, v: Val) -> Step<String> {
        let c = self.force(v)?;
        if c.tag == V::Str { Ok(self.e.k.names.get(c.a).into()) } else { self.show(v) }
    }

    fn integer(&mut self, v: Val) -> Step<Option<BigInt>> {
        let c = self.force(v)?;
        Ok(self.e.k.as_int(c))
    }

    /// An integer that fits, or 0.
    fn small(&mut self, v: Val) -> Step<i32> {
        Ok(self.integer(v)?.and_then(|n| n.try_into().ok()).unwrap_or(0))
    }

    fn items(&mut self, list: Val) -> Step<Vec<Val>> {
        let (mut items, mut rest) = (vec![], list);
        loop {
            match self.made(rest)? {
                Some(m) if m.ty == "List" && m.name == "Nil" => return Ok(items),
                Some(m) if m.ty == "List" && m.name == "Cons" => {
                    let [head, tail] = m.last()?;
                    items.push(head);
                    rest = tail;
                }
                _ => return broken("invalid list"),
            }
        }
    }

    fn strings(&mut self, list: Val) -> Step<Vec<String>> {
        self.items(list)?.into_iter().map(|v| self.string(v)).collect()
    }

    fn bytes(&mut self, list: Val) -> Step<Vec<u8>> {
        let c = self.force(list)?;
        self.compute(|k| bytes_of(k, c))?.map_or_else(|| broken("invalid byte"), Ok)
    }

    fn string_list(&mut self, items: &[String]) -> Val {
        let ty = self.string_type();
        let items = items.iter().map(|s| self.e.k.text_value(s)).collect();
        list_value(&mut self.e.k, ty, items)
    }

    fn option(&mut self, ty: Val, v: Option<Val>) -> Val {
        match v {
            Some(v) => self.ctor("Option", "Some", &[ty, v]),
            None => self.ctor("Option", "None", &[ty]),
        }
    }

    fn text_option(&mut self, text: Option<String>) -> Val {
        let ty = self.string_type();
        let v = text.map(|s| self.e.k.text_value(&s));
        self.option(ty, v)
    }

    fn number(&mut self, n: &BigInt) -> Val {
        let zero = BigInt::ZERO;
        let field = self.e.k.int_value(n.max(&zero));
        self.ctor("BigUInt", if *n > zero { "Succ" } else { "Zero" }, &[field])
    }

    /// The value as text, for people.
    fn show(&mut self, v: Val) -> Step<String> {
        let c = self.force(v)?;
        if c.tag == V::Str {
            return Ok(self.e.k.names.get(c.a).into());
        }
        if let Some(n) = self.e.k.as_int(c) {
            return Ok(n.to_string());
        }
        if c.tag == V::Ctor && self.e.text(c.a) == "Unit" {
            return Ok("()".into());
        }
        let t = self.compute(|k| k.quote(0, v))?;
        Ok(self.e.show(t, EMPTY))
    }

    fn tidy(&mut self, roots: &mut [Val]) {
        self.e.k.tidy(roots, &mut self.many);
    }

    // ---- Effects ----

    /// The value of `main`, with the arguments if it wants them.
    fn start(&mut self) -> Step<Val> {
        let root = self.root;
        let v = self.compute(|k| k.eval(0, root))?;
        if self.program.launches
            && let Some(m) = self.made(v)?
            && (m.ty == "Launch" && m.name == "WithArgs")
        {
            let [build] = m.last()?;
            let args = self.string_list(self.world.args());
            return self.apply(build, &[args]);
        }
        Ok(v)
    }

    fn main(&mut self) -> Step<()> {
        let v = self.start()?;
        match self.made(v)? {
            Some(m) if m.ty == "Parallel" && m.name == "Jobs" => {
                if self.world.simulated() {
                    return broken("Scenario tests do not support Parallel programs");
                }
                let [width, children, finish, limits] = m.last()?;
                let reply = self.jobs(width, children, limits)?;
                let parent = self.apply(finish, &[reply])?;
                self.effects("Eff", parent)?;
            }
            Some(m) if self.program.effects.contains(&&*m.ty) => {
                self.effects(&m.ty, v)?;
            }
            Some(m) if m.ty == "IO" => self.number_effects(v)?,
            _ => {
                let text = self.show(v)?;
                self.world.print(&text, true)?;
            }
        }
        Ok(())
    }

    /// Performs effects until the program has a result.
    fn effects(&mut self, io: &str, mut v: Val) -> Step<Val> {
        loop {
            if self.stop.is_some_and(|s| s.load(Ordering::Relaxed) != 0) {
                return Err(End::Cancelled);
            }
            let mut root = [v];
            self.tidy(&mut root);
            [v] = root;
            let m = match self.made(v)? {
                Some(m) if m.ty == io => m,
                _ => {
                    let shown = self.show(v)?;
                    return Err(End::Broken(format!("Unexpected {io} runtime node: {shown}")));
                }
            };
            let world = self.world;
            let (next, reply) = match &*m.name {
                "Pure" => return Ok(m.last::<1>()?[0]),
                "Raise" => {
                    let [message] = m.last()?;
                    return Err(End::Raised(self.string(message)?));
                }
                "Print" | "PrintLine" => {
                    let [text, next] = m.last()?;
                    world.print(&self.string(text)?, m.name == "PrintLine")?;
                    (next, self.unit())
                }
                "ReadLine" => {
                    let line = world.read_line().unwrap_or_default();
                    (m.last::<1>()?[0], self.e.k.text_value(&line))
                }
                "ReadFile" => {
                    let [path, next] = m.last()?;
                    let text = world.read_file(&self.string(path)?);
                    (next, self.text_option(text))
                }
                "WriteFile" | "ReplaceFile" => {
                    let [path, text, next] = m.last()?;
                    let (path, text) = (self.string(path)?, self.string(text)?);
                    let ok = if m.name == "WriteFile" { world.write_file(&path, &text) } else { world.replace_file(&path, &text) };
                    (next, self.e.k.bool_value(ok))
                }
                "CompareReplace" => {
                    let [path, expected, text, next] = m.last()?;
                    let done = world.compare_replace(&self.string(path)?, &self.string(expected)?, &self.string(text)?);
                    let (ty, done) = (self.type_named("Bool", &[]), done.map(|b| self.e.k.bool_value(b)));
                    (next, self.option(ty, done))
                }
                "ReadBoth" => {
                    let [a, b, next] = m.last()?;
                    let both = world.read_both(&self.string(a)?, &self.string(b)?);
                    let ty = self.string_type();
                    let both = both.map(|(a, b)| {
                        let [a, b] = [a, b].map(|s| self.e.k.text_value(&s));
                        self.ctor("Pair", "Mk", &[ty, ty, a, b])
                    });
                    let pair = self.type_named("Pair", &[ty, ty]);
                    (next, self.option(pair, both))
                }
                "FoldLines" => {
                    let [path, seed, step, next] = m.last()?;
                    let (path, seed) = (self.string(path)?, self.string(seed)?);
                    let mut keep = [step, next];
                    let folded = self.fold(&path, false, seed, &mut keep)?;
                    (keep[1], self.text_option(folded.ok()))
                }
                "StreamGroup" => {
                    let [files, width, seed, step, next] = m.last()?;
                    let (files, width, seed) = (self.strings(files)?, self.small(width)?, self.string(seed)?);
                    let mut keep = [step, next];
                    let mut state = if (1..=64).contains(&width) { Ok(seed) } else { Err("width".to_owned()) };
                    for path in &files {
                        let Ok(seed) = state else { break };
                        state = self.fold(path, true, seed, &mut keep)?.map_err(|scan| {
                            let what = match scan {
                                Scan::Stopped => "stop",
                                Scan::TooLong => "line",
                                _ => "read",
                            };
                            format!("{what}:{path}")
                        });
                    }
                    (keep[1], self.either(state))
                }
                "Local" => {
                    let [initial, code, next] = m.last()?;
                    let mut keep = [code, next];
                    let done = self.local(initial, &mut keep)?;
                    let ty = self.string_type();
                    (keep[1], self.option(ty, done))
                }
                "Host" => {
                    let next = m.last::<1>()?[0];
                    let mut op = None;
                    for &arg in m.args.iter().rev().skip(1) {
                        op = op.or(self.made(arg)?.filter(|o| o.ty == "HostOp"));
                    }
                    let Some(op) = op else { return broken("invalid host request") };
                    let reply = self.request(op)?;
                    (next, self.reply(reply))
                }
                "GetArgs" => (m.last::<1>()?[0], self.string_list(world.args())),
                _ => {
                    let shown = self.show(v)?;
                    return Err(End::Broken(format!("Unexpected {io} runtime node: {shown}")));
                }
            };
            v = self.apply(next, &[reply])?;
        }
    }

    fn either(&mut self, result: Result<String, String>) -> Val {
        let ty = self.string_type();
        let (side, text) = match result {
            Ok(text) => ("Right", text),
            Err(text) => ("Left", text),
        };
        let text = self.e.k.text_value(&text);
        self.ctor("Either", side, &[ty, ty, text])
    }

    /// Folds the lines of a file with the function `keep[0]`. A failure says how far the file was read.
    fn fold(&mut self, path: &str, in_group: bool, seed: String, keep: &mut [Val; 2]) -> Step<Result<String, Scan>> {
        let (mut state, mut error) = (seed, None);
        let world = self.world;
        let scan = world.lines(path, in_group, &mut |line| {
            match self.fold_line(&state, line, keep) {
                Ok(Some(new)) => state = new,
                Ok(None) => return false,
                Err(e) => {
                    error = Some(e);
                    return false;
                }
            }
            true
        });
        match error {
            Some(e) => Err(e),
            None => Ok(if scan == Scan::Done { Ok(state) } else { Err(scan) }),
        }
    }

    fn fold_line(&mut self, state: &str, line: &str, keep: &mut [Val; 2]) -> Step<Option<String>> {
        self.tidy(keep);
        let args = [state, line].map(|s| self.e.k.text_value(s));
        let new = self.apply(keep[0], &args)?;
        match self.made(new)? {
            Some(m) if m.ty == "Option" && m.name == "Some" => {
                let [text] = m.last()?;
                Ok(Some(self.string(text)?))
            }
            Some(m) if m.ty == "Option" && m.name == "None" => Ok(None),
            _ => broken("invalid stream result"),
        }
    }

    /// Runs the operation `keep[0]` over private cells. An index outside of them ends it without a result.
    fn local(&mut self, initial: Val, keep: &mut [Val; 2]) -> Step<Option<Val>> {
        let mut cells = self.strings(initial)?;
        loop {
            if self.stop.is_some_and(|s| s.load(Ordering::Relaxed) != 0) {
                return Err(End::Cancelled);
            }
            self.tidy(keep);
            let Some(m) = self.made(keep[0])?.filter(|m| m.ty == "Region") else { return broken("invalid region operation") };
            match (&*m.name, &m.args[..]) {
                ("Done", &[result]) => {
                    let result = self.string(result)?;
                    return Ok(Some(self.e.k.text_value(&result)));
                }
                ("Read", &[i, next]) => {
                    let i = self.integer(i)?.and_then(|i| usize::try_from(i).ok());
                    let Some(text) = i.and_then(|i| cells.get(i)) else { return Ok(None) };
                    let text = self.e.k.text_value(text);
                    keep[0] = self.apply(next, &[text])?;
                }
                ("Write", &[i, text, next]) => {
                    let i = self.integer(i)?.and_then(|i| usize::try_from(i).ok());
                    let Some(i) = i.filter(|i| *i < cells.len()) else { return Ok(None) };
                    cells[i] = self.string(text)?;
                    keep[0] = next;
                }
                _ => return broken("invalid region operation"),
            }
        }
    }

    fn request(&mut self, op: Made) -> Step<Reply> {
        if op.name == "ReadInput" {
            let line = self.world.read_line();
            return Ok(line.map_or(Reply::failed("failed"), |l| Reply::Texts(vec![l])));
        }
        let mut args = vec![];
        for arg in op.args {
            args.push(self.data(arg)?);
        }
        Ok(self.world.request(&op.name, &args)?)
    }

    fn data(&mut self, v: Val) -> Step<Data> {
        if let Some(n) = self.integer(v)? {
            return Ok(Data::Number(n.to_string()));
        }
        Ok(match self.made(v)? {
            None => Data::Text(self.string(v)?),
            Some(m) => match (&*m.ty, &*m.name) {
                ("Bool", b) => Data::Bool(b == "True"),
                ("Bytes", _) => Data::Bytes(self.bytes(m.last::<1>()?[0])?),
                ("CValue", "Null") => Data::Null,
                ("CValue", _) => Data::Some(Box::new(self.data(m.last::<1>()?[0])?)),
                ("List", _) => {
                    let items = self.items(v)?;
                    Data::List(items.into_iter().map(|i| self.data(i)).collect::<Step<_>>()?)
                }
                _ => return broken("invalid argument"),
            },
        })
    }

    fn byte_value(&mut self, bytes: &[u8]) -> Val {
        let list = byte_list(&mut self.e.k, bytes);
        self.ctor("Bytes", "Mk", &[list])
    }

    fn reply(&mut self, reply: Reply) -> Val {
        let (name, field) = match reply {
            Reply::Failed(reason) => ("Failed", self.e.k.text_value(&reason)),
            Reply::Texts(texts) => ("Texts", self.string_list(&texts)),
            Reply::Data(bytes) => ("Data", self.byte_value(&bytes)),
            Reply::Values(values) => {
                let mut items = vec![];
                for v in values {
                    let (name, field) = match v {
                        Data::Number(n) => {
                            let n: BigInt = n.parse().unwrap_or_default();
                            ("Number", self.e.k.int_value(&n))
                        }
                        Data::Text(s) => ("Text", self.e.k.text_value(&s)),
                        Data::Bytes(b) => ("Data", self.byte_value(&b)),
                        _ => {
                            items.push(self.ctor("CValue", "Null", &[]));
                            continue;
                        }
                    };
                    items.push(self.ctor("CValue", name, &[field]));
                }
                let ty = self.type_named("CValue", &[]);
                ("Values", list_value(&mut self.e.k, ty, items))
            }
        };
        self.ctor("HostReply", name, &[field])
    }

    /// Runs a program of the older type `IO`, whose only data are natural numbers.
    fn number_effects(&mut self, mut v: Val) -> Step<()> {
        let mut store = BigInt::ZERO;
        loop {
            let mut root = [v];
            self.tidy(&mut root);
            [v] = root;
            let m = self.made(v)?.filter(|m| m.ty == "IO");
            let (next, reply) = match m.as_ref().map(|m| (&*m.name, m)) {
                Some(("Pure", _)) => return Ok(()),
                Some(("PrintInt", m)) => {
                    let [n, next] = m.last()?;
                    let n = self.natural(n)?;
                    self.world.print(&n.to_string(), true)?;
                    (next, self.unit())
                }
                Some(("ReadInt", m)) => {
                    let line = self.world.read_line().unwrap_or_default();
                    let digits = line.trim();
                    let plain = digits.strip_prefix(['+', '-']).unwrap_or(digits);
                    let valid = !plain.is_empty() && plain.bytes().all(|b| b.is_ascii_digit());
                    let n = if valid { digits.parse().unwrap_or_default() } else { BigInt::ZERO };
                    (m.last::<1>()?[0], self.number(&n))
                }
                Some(("GetState", m)) => (m.last::<1>()?[0], self.number(&store)),
                Some(("PutState", m)) => {
                    let [n, next] = m.last()?;
                    store = self.natural(n)?;
                    (next, self.unit())
                }
                _ => {
                    let shown = self.show(v)?;
                    return Err(End::Broken(format!("Unexpected IO runtime node: {shown}")));
                }
            };
            v = self.apply(next, &[reply])?;
        }
    }

    fn natural(&mut self, v: Val) -> Step<BigInt> {
        let Some(m) = self.made(v)?.filter(|m| m.ty == "BigUInt" && m.args.len() == 1) else { return Ok(BigInt::ZERO) };
        Ok(self.integer(m.args[0])?.unwrap_or_default())
    }

    // ---- Parallel jobs ----

    /// Runs the jobs of a `Parallel` and gives what its last part gets.
    fn jobs(&mut self, width: Val, children: Val, limits: Val) -> Step<Val> {
        let (width, total) = (self.small(width)?, self.items(children)?.len());
        let mut chunks = vec![];
        let (mut valid, mut offset, mut capacity) = ((1..=64).contains(&width), 0, 0);
        for limit in self.items(limits)? {
            let Some(pair) = self.made(limit)?.filter(|m| m.ty == "Pair") else { return broken("invalid pool limit") };
            let [size, most] = pair.last()?;
            let (size, most) = (self.small(size)?.max(0) as usize, self.small(most)?.max(0) as usize);
            valid &= size >= 1 && size <= total - offset && (1..=64).contains(&most);
            if !valid {
                break;
            }
            chunks.push(Chunk { next: offset, end: offset + size, limit: most, active: 0 });
            capacity += size.min(most);
            offset += size;
        }
        valid &= chunks.is_empty() || offset == total;
        let width = width.max(1) as usize;
        let ends = if !valid {
            Err("width".to_owned())
        } else if chunks.is_empty() {
            // Waves of `width` jobs. After one with a failure, no other starts.
            let mut done = Ok(vec![]);
            for at in (0..total).step_by(width) {
                let count = width.min(total - at);
                let wave = self.dispatch(vec![Chunk { next: at, end: at + count, limit: count, active: 0 }], at, count, count);
                done = done.and_then(|mut all: Vec<String>| wave.map(|w| {
                    all.extend(w);
                    all
                }));
                if done.is_err() {
                    break;
                }
            }
            done
        } else {
            self.dispatch(chunks, 0, total, capacity.min(width))
        };
        let ty = self.string_type();
        let types = self.type_named("List", &[ty]);
        Ok(match ends {
            Ok(texts) => {
                let texts = self.string_list(&texts);
                self.ctor("Either", "Right", &[ty, types, texts])
            }
            Err(why) => {
                let why = self.e.k.text_value(&why);
                self.ctor("Either", "Left", &[ty, types, why])
            }
        })
    }

    /// Runs `count` jobs from `first` on with `threads` threads. A failure names the first job that failed.
    fn dispatch(&self, chunks: Vec<Chunk>, first: usize, count: usize, threads: usize) -> Result<Vec<String>, String> {
        let stop = AtomicI32::new(0);
        let pool = Mutex::new(Pool { chunks, cursor: 0, ends: vec![None; count] });
        let (program, world, steps) = (self.program, self.world, self.steps);
        std::thread::scope(|s| {
            for _ in 0..threads {
                s.spawn(|| {
                    let work = || tautic_kernel::on_stack(|| tautic_runtime::in_group(&stop, || work(program, world, steps, &stop, &pool, first)));
                    if std::panic::catch_unwind(std::panic::AssertUnwindSafe(work)).is_err() {
                        stop.store(1, Ordering::Relaxed);
                    }
                });
            }
        });
        let ends = pool.into_inner().unwrap_or_else(|e| e.into_inner()).ends;
        let mut texts = vec![];
        let mut missing = false;
        for (i, end) in ends.into_iter().enumerate() {
            match end {
                Some(Ok(text)) => texts.push(text),
                Some(Err(why)) => return Err(format!("child:{}:{why}", first + i)),
                None => missing = true,
            }
        }
        if missing { Err("worker".into()) } else { Ok(texts) }
    }
}

/// Consecutive jobs, of which `limit` can run at a time.
struct Chunk {
    next: usize,
    end: usize,
    limit: usize,
    active: usize,
}

struct Pool {
    chunks: Vec<Chunk>,
    cursor: usize,
    ends: Vec<Option<Result<String, String>>>,
}

impl Pool {
    /// The next job and its chunk.
    fn take(&mut self) -> Option<(usize, usize)> {
        let count = self.chunks.len();
        let at = (0..count).map(|i| (self.cursor + i) % count).find(|&i| {
            let c = &self.chunks[i];
            c.next < c.end && c.active < c.limit
        })?;
        self.cursor = (at + 1) % count;
        let c = &mut self.chunks[at];
        c.active += 1;
        c.next += 1;
        Some((c.next - 1, at))
    }
}

/// A thread of a pool. Values belong to one thread, so each computes the list of jobs itself.
fn work(program: &Runnable, world: &dyn World, steps: u64, stop: &AtomicI32, pool: &Mutex<Pool>, first: usize) {
    let lock = || pool.lock().unwrap_or_else(|e| e.into_inner());
    let mut m = Machine::new(program, world, steps, Some(stop));
    while stop.load(Ordering::Relaxed) == 0 {
        let Some((job, chunk)) = lock().take() else { return };
        m.steps = steps;
        let end = m.job(job);
        let mut pool = lock();
        pool.chunks[chunk].active -= 1;
        pool.ends[job - first] = match end {
            Err(End::Cancelled) => None,
            Ok(text) => Some(Ok(text)),
            Err(end) => {
                stop.store(1, Ordering::Relaxed);
                Some(Err(match end {
                    End::Raised(message) => message,
                    End::Broken(why) => why,
                    limit => m.told(limit).replace("Runtime execution error: ", ""),
                }))
            }
        };
    }
}

impl Machine<'_> {
    fn job(&mut self, job: usize) -> Step<String> {
        // Nothing of an earlier job is in use any more.
        self.tidy(&mut []);
        let v = self.start()?;
        let Some(m) = self.made(v)? else { return broken("invalid list") };
        let [_, children, _, _] = m.last()?;
        let task = self.items(children)?[job];
        let unit = self.unit();
        let action = self.apply(task, &[unit])?;
        let result = self.effects("Eff", action)?;
        self.string(result)
    }
}
