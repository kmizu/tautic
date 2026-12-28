//! The body of one LLVM function.

use super::value::{Label, List, Val};
use super::*;
use crate::code::How;
use crate::library::{FloatConstant, FloatOp};
use crate::paths::HERE;
use std::cell::RefCell;
use tautic_extracted::{At, IntOp, Seq, TextOp};

/// The number of a stack slot, which is also in its name.
type Slot = u32;
/// Stands for the frame of this function among the slots.
const FRAME: Slot = u32::MAX;
/// A slot, or a field somewhere in the value there.
type Place = (Slot, u32);

/// Slots in order.
#[derive(Clone, Default, PartialEq)]
struct Slots(Rc<Vec<Slot>>);

impl Slots {
    fn one(slot: Slot) -> Slots {
        Slots(Rc::new(vec![slot]))
    }
    fn has(&self, slot: Slot) -> bool {
        self.0.binary_search(&slot).is_ok()
    }
    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    fn and(&self, other: &Slots) -> Slots {
        if other.0.iter().all(|s| self.has(*s)) {
            return self.clone();
        }
        let mut all = [&self.0[..], &other.0].concat();
        all.sort_unstable();
        all.dedup();
        Slots(Rc::new(all))
    }
    fn apart(&self, other: &Slots) -> bool {
        !self.0.iter().any(|s| other.has(*s))
    }
}

/// What a variable stands for.
#[derive(Clone)]
enum Loc {
    Word(Val),
    /// A plain 64-bit number, for a variable of type `BigInt`.
    Raw(Val),
    /// A plain `double`, for a variable of type `Float64`.
    Real(Val),
    Cell(Cell),
}

#[derive(Clone)]
struct Cell {
    address: Val,
    roots: Slots,
    movable: bool,
    place: Option<Place>,
    /// An element of a collection, or a part of it. Whoever needs to own it takes a copy.
    lent: bool,
}

/// A value that is only read.
#[derive(Clone)]
struct Ref {
    value: Val,
    address: Option<Val>,
    /// The slots that must stay alive while it is used.
    roots: Slots,
    /// This function owns the whole path to it.
    movable: bool,
    place: Option<Place>,
    lent: bool,
    /// `value` is the address of an element, or null: an `Option` that was never built.
    found: bool,
}

impl Ref {
    fn of(value: Val) -> Ref {
        Ref { value, address: None, roots: Slots::default(), movable: false, place: None, lent: false, found: false }
    }
}

/// A number if `plain` is true at run time, and otherwise an owned value.
#[derive(Clone, Copy)]
struct Split {
    value: Val,
    plain: Val,
}

impl Split {
    fn number(value: Val) -> Split {
        Split { value, plain: Val::Bool(true) }
    }
    fn owned(value: Val) -> Split {
        Split { value, plain: Val::Bool(false) }
    }
    fn is_number(&self) -> bool {
        self.plain == Val::Bool(true)
    }
}

/// The integer arguments that were computed before the others.
type Numbers = Vec<(u32, Val)>;
fn find(numbers: &Numbers, i: u32) -> Option<Val> {
    numbers.iter().find(|n| n.0 == i).map(|n| n.1)
}

/// The arguments of the last call of a function.
struct Last {
    /// The parameters that the callee frees.
    mask: i32,
    args: Vec<(u32, Split)>,
    /// How to call.
    call: &'static str,
}

fn in_order<T>(mut args: Vec<(u32, T)>) -> Vec<(u32, T)> {
    args.sort_by_key(|a| a.0);
    args
}
fn values(args: Vec<(u32, Val)>) -> Vec<Val> {
    in_order(args).into_iter().map(|a| a.1).collect()
}

#[derive(Clone)]
struct State<'a> {
    live: Vec<Slot>,
    opened: Opened<'a>,
    cleared: Rc<Vec<Place>>,
    clean: bool,
}
type Fields<'a> = &'a [(Name, Ty)];
type Opened<'a> = Rc<Vec<(Place, Val, Fields<'a>)>>;

/// The function in the source that a piece of code belongs to.
#[derive(Clone)]
pub struct Site {
    pub name: String,
    pub scope: u32,
    pub at: At,
}

pub struct Fn<'e, 'a> {
    e: &'e mut Emitter<'a>,
    p: &'a Program,
    lib: Rc<Library<'a>>,
    site: Option<Site>,
    /// The definition, if this is not a closure.
    name: Option<Name>,
    pub into: bool,
    /// Whether borrows may become moves where a value is used for the last time.
    pub last_use: bool,
    pub raw: Option<Variant>,
    pub split: bool,
    /// The parameters of type `Float64` are plain.
    pub floats: bool,
    /// So is the result.
    pub real_result: bool,

    allocas: String,
    out: String,
    next: u32,
    label: Label,
    locals: Fast<Var, Loc>,
    /// Slots whose blocks can only be integers.
    integers: Fast<Slot, ()>,
    scopes: Vec<Vec<Slot>>,
    live: Vec<Slot>,
    /// Places whose constructor is known here, with the block and its fields.
    opened: Opened<'a>,
    /// Places that hold no value on every path to this point.
    cleared: Rc<Vec<Place>>,
    /// Whether this path has changed nothing that the caller can see, so that it can start over.
    clean: bool,
    /// Whether this path continues after a number that did not fit.
    general: bool,
    /// Where to go if a number does not fit. Set while an expression without effects is evaluated.
    exit: Option<Label>,
    exits: Fast<Label, ()>,
    /// How often the rest of the body may still be repeated as general code.
    repeats: u32,

    at: At,
    scope: u32,
    /// Where the debugger finds the fields that variables stand for. They are redirected when the value around them goes
    /// away.
    views: Vec<(Place, Val)>,
}

macro_rules! line {
    ($s:ident, $($text:tt)*) => {{
        let text = format!($($text)*);
        $s.line(&text);
    }};
}
/// Writes an instruction with a result. The arguments are computed first.
macro_rules! set {
    ($s:ident, $($text:tt)*) => {{
        let text = format!($($text)*);
        $s.set(&text)
    }};
}

impl<'e, 'a> Fn<'e, 'a> {
    pub fn new(e: &'e mut Emitter<'a>, site: Option<Site>, name: impl Into<Option<Name>>) -> Fn<'e, 'a> {
        let (at, scope) = site.as_ref().map_or((At::default(), 0), |s| (s.at, s.scope));
        Fn {
            p: e.p,
            lib: e.lib.clone(),
            e,
            site,
            name: name.into(),
            into: false,
            last_use: false,
            raw: None,
            split: false,
            floats: false,
            real_result: false,
            allocas: String::new(),
            out: String::new(),
            next: 0,
            label: Label::START,
            locals: Fast::default(),
            integers: Fast::default(),
            scopes: vec![vec![]],
            live: vec![],
            opened: Rc::default(),
            cleared: Rc::default(),
            clean: false,
            general: true,
            exit: None,
            exits: Fast::default(),
            repeats: 6,
            at,
            scope,
            views: vec![],
        }
    }
    /// After the public fields are set.
    pub fn start_body(&mut self) {
        self.clean = self.raw.is_some();
        self.general = self.raw.is_none();
    }
    /// After the parameters, which do not count as changes.
    pub fn begin(&mut self) {
        self.clean = self.raw.is_some();
    }
    /// Everything after the signature.
    pub fn finish(mut self) -> String {
        if let Some(v) = self.raw
            && self.exits.contains_key(&Label::BAIL)
        {
            let _ = writeln!(self.out, "{}:", Label::BAIL);
            self.restart(v);
        }
        let site = self.site.map_or(String::new(), |s| format!(" !dbg !{}", s.scope));
        format!("{site} {{\nentry:\n{}  br label %start\nstart:\n{}}}\n", self.allocas, self.out)
    }
    /// Runs the general version with the arguments of this one.
    fn restart(&mut self, v: Variant) {
        if v.mode == Mode::Try {
            return self.line("ret { i64, i1 } zeroinitializer");
        }
        let params = &self.lib.def(v.name).params;
        let args = params.iter().enumerate().map(|(i, (p, _))| {
            let i = i as u32;
            if self.lib.ty(*p) == Ty::INT { set!(self, "call i64 @box(i64 %a{i})") } else { Val::Param(i) }
        });
        let args = List(args.collect(), self.into);
        let mask = v.mask | self.e.lent_integers(v.name);
        let callee = self.e.request(Variant { mask, mode: Mode::General, ..v });
        if self.into {
            line!(self, "tail call void {callee}({args})");
            self.line("ret void");
        } else {
            let result = v.result();
            line!(self, "ret {result} {}", set!(self, "tail call {result} {callee}({args})"));
        }
    }
    /// The body of a definition without effects.
    pub fn result(&mut self, c: Id, integer: bool) {
        self.begin();
        let r = self.within(Label::BAIL, |s| if integer { s.number(c) } else { s.read(c).value });
        let r = self.pack(Split::number(r));
        line!(self, "ret {{ i64, i1 }} {r}");
    }

    // Text.

    fn line(&mut self, text: &str) {
        self.out.push_str("  ");
        self.out.push_str(text);
        if self.site.is_some()
            && let Some(d) = &mut self.e.debug
        {
            let _ = write!(self.out, ", !dbg !{}", d.location(self.scope, self.at));
        }
        self.out.push('\n');
    }
    fn set(&mut self, text: &str) -> Val {
        self.next += 1;
        let t = Val::Tmp(self.next);
        line!(self, "{t} = {text}");
        t
    }
    fn new_label(&mut self) -> Label {
        self.next += 1;
        Label(self.next)
    }
    fn start(&mut self, l: Label) {
        let _ = writeln!(self.out, "{l}:");
        self.label = l;
    }
    fn jump(&mut self, l: Label) {
        line!(self, "br label %{l}");
    }
    fn field(&mut self, p: Val, offset: usize) -> Val {
        set!(self, "getelementptr i8, ptr {p}, i64 {offset}")
    }
    fn load(&mut self, address: Val) -> Val {
        set!(self, "load i64, ptr {address}")
    }
    fn phi(&mut self, ty: &str, from: &[(Val, Label)]) -> Val {
        if let [(v, _)] = from {
            return *v;
        }
        let from: Vec<String> = from.iter().map(|(v, l)| format!("[ {v}, %{l} ]")).collect();
        set!(self, "phi {ty} {}", from.join(", "))
    }
    fn array(&mut self, vs: &[Val]) -> Val {
        self.next += 1;
        let a = Val::Array(self.next);
        let _ = writeln!(self.allocas, "  {a} = alloca [{} x i64]", vs.len());
        for (i, v) in vs.iter().enumerate() {
            line!(self, "store i64 {v}, ptr {}", self.field(a, 8 * i));
        }
        a
    }
    fn panic(&mut self, reason: &str) {
        let bytes = [reason.as_bytes(), &[0]].concat();
        if let Val::Global(kind, n) = self.e.global('m', format!("[{} x i8] c\"{}\"", bytes.len(), escaped(&bytes))) {
            line!(self, "call void @taut_panic(ptr @{kind}{n})");
        }
        self.line("unreachable");
    }
    fn fail(&mut self, reason: Name) -> Val {
        self.panic(self.e.names.get(reason));
        let l = self.new_label();
        self.start(l);
        Val::Num(1)
    }
    fn truth(&mut self, condition: Val) -> Val {
        let (yes, no) = (self.e.truth(true), self.e.truth(false));
        set!(self, "select i1 {condition}, i64 {yes}, i64 {no}")
    }

    // Places in the source.

    fn at<T>(&mut self, c: Id, body: impl FnOnce(&mut Self) -> T) -> T {
        if self.site.is_none() {
            return body(self);
        }
        let outer = self.at;
        self.at = self.p.at(c).or(outer);
        let r = body(self);
        self.at = outer;
        r
    }
    /// Variables declared in `body` are not visible after it.
    fn block<T>(&mut self, body: impl FnOnce(&mut Self) -> T) -> T {
        let outer = (self.scope, self.views.len());
        let r = body(self);
        self.scope = outer.0;
        self.views.truncate(outer.1);
        r
    }
    /// `argument` counts from 1 and is 0 for other variables.
    fn put(&mut self, v: Var, loc: Loc, argument: usize) {
        self.locals.insert(v, loc.clone());
        if self.site.is_none() {
            return;
        }
        let Some(d) = &mut self.e.debug else { return };
        if argument == 0 {
            self.scope = d.block(self.scope, self.at);
        }
        let variable = self.p.var(v);
        let variable = d.variable(variable.name, variable.ty, self.scope, self.at, argument);
        let declare = |s: &mut Self, address: Val, expression: &str| {
            line!(s, "call void @llvm.dbg.declare(metadata ptr {address}, metadata !{variable}, metadata !DIExpression({expression}))")
        };
        match loc {
            Loc::Word(w) => {
                let address = self.spill(w);
                declare(self, address, "");
            }
            Loc::Raw(_) | Loc::Real(_) => self.e.broken("Debug builds have no plain numbers"),
            Loc::Cell(c) if matches!(c.address, Val::Slot(_)) => declare(self, c.address, ""),
            Loc::Cell(c) => {
                self.next += 1;
                let pointer = Val::View(self.next);
                let _ = writeln!(self.allocas, "  {pointer} = alloca ptr\n  store ptr @taut_moved, ptr {pointer}");
                line!(self, "store ptr {}, ptr {pointer}", c.address);
                declare(self, pointer, "DW_OP_deref");
                if let Some(place) = c.place {
                    self.views.push((place, pointer));
                }
            }
        }
    }
    fn gone(&mut self, (slot, path): Place) {
        for i in (0..self.views.len()).rev() {
            let ((s, p), pointer) = self.views[i];
            if s == slot && self.e.paths.starts_with(p, path) {
                line!(self, "store ptr @taut_moved, ptr {pointer}");
            }
        }
    }

    // What is known on a path.

    fn state(&self) -> State<'a> {
        State { live: self.live.clone(), opened: self.opened.clone(), cleared: self.cleared.clone(), clean: self.clean }
    }
    fn restore(&mut self, s: &State<'a>) {
        self.live.clone_from(&s.live);
        self.opened = s.opened.clone();
        self.cleared = s.cleared.clone();
        self.clean = s.clean;
    }
    /// Joins the state after two paths that began with `before`. This one ended last.
    fn merge(&mut self, before: &State<'a>, other: &State<'a>) {
        self.revive(&other.live);
        let has = |all: &Opened, o: &(Place, Val, Fields)| all.iter().any(|x| x.0 == o.0 && x.1 == o.1);
        Rc::make_mut(&mut self.opened).retain(|o| other.opened.iter().any(|x| x.0 == o.0) && has(&before.opened, o));
        Rc::make_mut(&mut self.cleared).retain(|p| other.cleared.binary_search(p).is_ok());
        self.clean = false;
    }
    fn revive(&mut self, slots: &[Slot]) {
        for s in slots {
            if let Err(i) = self.live.binary_search(s) {
                self.live.insert(i, *s);
            }
        }
    }
    fn within<T>(&mut self, target: Label, body: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.exit.replace(target);
        let r = body(self);
        self.exit = outer;
        r
    }
    fn generally<T>(&mut self, body: impl FnOnce(&mut Self) -> T) -> T {
        self.general = true;
        let r = body(self);
        self.general = false;
        r
    }
    /// Leaves the expression if `bad` holds.
    fn leave_if(&mut self, bad: Val) {
        let ok = self.new_label();
        let Some(target) = self.exit else { return self.e.broken("There is no place to go to") };
        self.exits.insert(target, ());
        line!(self, "br i1 {bad}, label %{target}, label %{ok}, !prof !1000001");
        self.start(ok);
    }
    /// `fast` gets the place to go to if a number does not fit. If this path cannot start over, `slow` computes the same
    /// there, and `join` gets both results.
    fn either<T>(
        &mut self,
        fast: impl FnOnce(&mut Self, Label) -> T,
        slow: impl FnOnce(&mut Self) -> T,
        join: impl FnOnce(&mut Self, (T, Label), (T, Label)) -> T,
    ) -> T {
        if self.clean {
            return fast(self, Label::BAIL);
        }
        let other = self.new_label();
        let before = self.state();
        let a = fast(self, other);
        if !self.exits.contains_key(&other) {
            return a;
        }
        let (from, after, end) = (self.label, self.state(), self.new_label());
        self.jump(end);
        self.start(other);
        self.restore(&before);
        let b = self.generally(slow);
        let to = self.label;
        self.jump(end);
        self.start(end);
        self.merge(&before, &after);
        join(self, (a, from), (b, to))
    }
    fn attempt(&mut self, ty: &str, fast: impl FnOnce(&mut Self, Label) -> Val, slow: impl FnOnce(&mut Self) -> Val) -> Val {
        self.either(fast, slow, |s, a, b| s.phi(ty, &[a, b]))
    }
    /// The same for the rest of the function. Returns false if it would be repeated too often.
    fn speculate<T>(&mut self, c: Id, numbers: impl FnOnce(&mut Self) -> T, rest: impl FnOnce(&mut Self, T)) -> bool {
        if self.clean {
            let r = self.within(Label::BAIL, numbers);
            rest(self, r);
            return true;
        }
        if self.repeats == 0 {
            return false;
        }
        let other = self.new_label();
        let before = self.state();
        let r = self.within(other, numbers);
        let repeated = self.exits.contains_key(&other);
        self.repeats -= repeated as u32;
        rest(self, r);
        if repeated {
            self.start(other);
            self.restore(&before);
            self.generally(|s| s.tail(c));
        }
        true
    }

    // Slots.

    fn cell(&mut self) -> (Slot, Val) {
        self.next += 1;
        let s = Val::Slot(self.next);
        let _ = writeln!(self.allocas, "  {s} = alloca i64\n  store i64 {}, ptr {s}", self.e.moved);
        (self.next, s)
    }
    /// Stores an owned value until the end of the current scope.
    fn keep(&mut self, value: Val, ty: Ty) -> Cell {
        self.clean = false;
        let (slot, address) = self.cell();
        if ty == Ty::INT {
            self.integers.insert(slot, ());
        }
        line!(self, "store i64 {value}, ptr {address}");
        self.revive(&[slot]);
        self.scopes.last_mut().expect("a scope").push(slot);
        Cell { address, roots: Slots::one(slot), movable: true, place: Some((slot, HERE)), lent: false }
    }
    fn spill(&mut self, value: Val) -> Val {
        let (_, address) = self.cell();
        line!(self, "store i64 {value}, ptr {address}");
        address
    }
    fn drop(&mut self, slot: Slot) {
        if let Ok(i) = self.live.binary_search(&slot) {
            self.clean = false;
            self.gone((slot, HERE));
            self.drop_place((slot, HERE), Val::Slot(slot), self.integers.contains_key(&slot));
            self.live.remove(i);
            self.forget((slot, HERE));
        }
    }
    fn drop_all(&mut self, needed: impl std::ops::Fn(Slot) -> bool) {
        for slot in self.live.clone() {
            if !needed(slot) {
                self.drop(slot);
            }
        }
    }
    /// Frees the value at `address`. If its constructor is known, only the fields that are still there need work.
    fn drop_place(&mut self, place: Place, address: Val, integer: bool) {
        let Some((_, p, fields)) = self.opened.iter().find(|o| o.0 == place).copied() else {
            let value = self.load(address);
            return line!(self, "call void @{}(i64 {value})", if integer { "drop_integer" } else { "drop" });
        };
        for (i, (_, t)) in fields.iter().enumerate() {
            if self.lib.is_word(*t) {
                continue;
            }
            let part = (place.0, self.e.paths.field(place.1, 0, i as u32));
            if self.cleared.binary_search(&part).is_err() {
                let address = self.field(p, 8 + 8 * i);
                self.drop_place(part, address, *t == Ty::INT);
            }
        }
        line!(self, "call void @taut_give(ptr {p}, i32 {})", size_class(8 + 8 * fields.len()));
    }
    fn forget(&mut self, (slot, path): Place) {
        let paths = &self.e.paths;
        let gone = |p: Place| p.0 == slot && paths.starts_with(p.1, path);
        if self.opened.iter().any(|o| gone(o.0)) {
            Rc::make_mut(&mut self.opened).retain(|o| !gone(o.0));
        }
    }
    fn scoped<T>(&mut self, body: impl FnOnce(&mut Self) -> T) -> T {
        self.scopes.push(vec![]);
        let r = body(self);
        for slot in self.scopes.last().cloned().unwrap_or_default().into_iter().rev() {
            self.drop(slot);
        }
        self.scopes.pop();
        r
    }
    /// The value at `address` was moved out.
    fn empty(&mut self, address: Val, place: Option<Place>) {
        self.clean = false;
        line!(self, "store i64 {}, ptr {address}", self.e.moved);
        let Some(place) = place else { return };
        self.gone(place);
        self.forget(place);
        if let Err(i) = self.cleared.binary_search(&place) {
            Rc::make_mut(&mut self.cleared).insert(i, place);
        }
        if place.1 == HERE
            && let Ok(i) = self.live.binary_search(&place.0)
        {
            self.live.remove(i);
        }
    }

    // Variables.

    /// `lent` is for the step of a fold, which gets elements that stay in the collection.
    pub fn parameter(&mut self, v: Var, value: Val, owned: bool, index: usize, lent: bool) {
        let ty = self.lib.ty(v);
        let loc = if self.lib.is_word(ty) {
            Loc::Word(value)
        } else if self.floats && self.lib.is_float(ty) {
            let d = self.from_bits(value);
            if self.e.debug.is_none() {
                Loc::Real(d)
            } else {
                let value = self.box_real(d);
                Loc::Cell(self.keep(value, ty))
            }
        } else if self.raw.is_some() && ty == Ty::INT {
            Loc::Raw(value)
        } else if owned {
            Loc::Cell(self.keep(value, ty))
        } else {
            Loc::Cell(Cell { address: self.spill(value), roots: Slots::default(), movable: false, place: None, lent })
        };
        self.put(v, loc, index + 1);
    }
    fn capture(&mut self, v: Var, i: usize) {
        let address = self.field(Val::Itself, 24 + 8 * i);
        let loc = if self.lib.is_word(self.lib.ty(v)) {
            Loc::Word(self.load(address))
        } else {
            Loc::Cell(Cell { address, roots: Slots::default(), movable: false, place: None, lent: false })
        };
        self.put(v, loc, 0);
    }
    fn location(&mut self, v: Var) -> Loc {
        if let Some(l) = self.locals.get(&v) {
            return l.clone();
        }
        self.e.broken(&format!("Unbound variable '{}'", self.e.names.get(self.p.var(v).name)));
        Loc::Word(Val::Num(1))
    }
    fn ref_cell(&mut self, c: Cell) -> Ref {
        let value = self.load(c.address);
        Ref { value, address: Some(c.address), roots: c.roots, movable: c.movable, place: c.place, lent: c.lent, found: false }
    }
    fn ref_of(&mut self, l: Loc) -> Ref {
        let kept = match l {
            Loc::Word(v) => return Ref::of(v),
            Loc::Raw(Val::Num(n)) => return Ref::of(self.e.integer(n)),
            Loc::Real(d) => {
                let v = self.box_real(d);
                self.keep(v, Ty::ANY)
            }
            Loc::Raw(n) => {
                let v = self.boxed(n);
                self.keep(v, Ty::INT)
            }
            Loc::Cell(c) => c,
        };
        self.ref_cell(kept)
    }
    fn dup(&mut self, v: Val, ty: Ty) -> Val {
        self.clean = false;
        set!(self, "call i64 @{}(i64 {v})", if ty == Ty::INT { "dup_integer" } else { "dup" })
    }
    fn copy(&mut self, v: Var) -> Val {
        match self.location(v) {
            Loc::Word(w) => w,
            Loc::Raw(n) => self.boxed(n),
            Loc::Real(d) => self.box_real(d),
            l => {
                let r = self.ref_of(l);
                self.dup(r.value, self.lib.ty(v))
            }
        }
    }
    fn take(&mut self, v: Var) -> Val {
        match self.location(v) {
            Loc::Cell(c) if !c.lent => {
                let r = self.load(c.address);
                self.empty(c.address, c.place);
                r
            }
            _ => self.copy(v),
        }
    }
    /// Moves a variable that is only borrowed here but never used again.
    fn reuse(&mut self, c: Id) -> Option<Val> {
        let Code::Use(v, How::Borrow | How::Copy) = self.p.get(c) else { return None };
        if !(self.last_use && self.e.last[c.0 as usize]) {
            return None;
        }
        match self.location(v) {
            Loc::Cell(Cell { address, movable: true, place: place @ Some(_), .. }) => {
                let r = self.load(address);
                self.empty(address, place);
                Some(r)
            }
            _ => None,
        }
    }
    /// Where the value that `r` reads is.
    fn cell_of(&mut self, r: Ref) -> Cell {
        let address = r.address.unwrap_or_else(|| self.spill(r.value));
        Cell { address, roots: r.roots, movable: r.movable, place: r.place, lent: r.lent }
    }
    fn bind(&mut self, v: Var, value: Id, alias: bool) {
        let ty = self.lib.ty(v);
        let loc = if self.e.debug.is_none() && self.lib.is_float(ty) {
            Loc::Real(self.real(value))
        } else if !self.general && ty == Ty::INT && self.e.pure.number(value) && (self.exit.is_some() || self.clean) {
            Loc::Raw(self.within(self.exit.unwrap_or(Label::BAIL), |s| s.number(value)))
        } else if alias {
            let r = self.read(value);
            if self.lib.is_word(ty) { Loc::Word(r.value) } else { Loc::Cell(self.cell_of(r)) }
        } else {
            let r = self.own(value);
            if self.lib.is_word(ty) { Loc::Word(r) } else { Loc::Cell(self.keep(r, ty)) }
        };
        self.put(v, loc, 0);
    }

    // Numbers.

    fn args(&self, args: Seq<Arg>) -> &'a [Arg] {
        self.p.args.get(args)
    }
    /// The type of a parameter.
    fn param(&self, name: Name, i: u32) -> Ty {
        self.lib.ty(self.lib.def(name).params[i as usize].0)
    }
    fn numbers(&mut self, args: Seq<Arg>) -> Vec<Val> {
        values(self.args(args).iter().map(|a| (a.index, self.number(a.code))).collect())
    }
    /// The value of a `BigInt` expression without effects as a plain number.
    fn number(&mut self, c: Id) -> Val {
        match self.p.get(c) {
            Code::Literal(_) => Val::Num(self.lib.small_literal(c).unwrap_or_default()),
            Code::Use(v, _) => match self.location(v) {
                Loc::Raw(n) => n,
                Loc::Word(w) => self.unbox(w),
                Loc::Cell(c) => {
                    let v = self.load(c.address);
                    self.unbox(v)
                }
                Loc::Real(d) => {
                    self.e.broken("A Float64 is not an integer");
                    d
                }
            },
            Code::Int(op, args) => {
                let mut vs = self.numbers(args);
                if op == IntOp::Neg {
                    vs.insert(0, Val::Num(0));
                }
                self.partial(&format!("call {{ i64, i1 }} @raw_{}(i64 {}, i64 {})", operation(op), vs[0], vs[1]), false)
            }
            Code::Let { var, value, alias, body } => {
                self.bind(var, value, alias);
                self.number(body)
            }
            Code::Match { ind, value, cases } => {
                let s = self.scrutinee(value);
                let rs = self.matching(ind, s, cases, true, false, |s, c| s.number(c));
                self.phi("i64", &rs)
            }
            Code::Call(name, args) => {
                if self.e.version(name).is_none() {
                    return self.tried(name, args);
                }
                if self.lib.about(name).special == Some(Special::NumberToInt)
                    && let [a] = self.args(args)
                {
                    return set!(self, "lshr i64 {}, 1", self.read(a.code).value);
                }
                let v = self.own(c);
                self.unbox(v)
            }
            // Sizes, which the runtime returns as words.
            _ => {
                let v = self.own(c);
                self.unbox(v)
            }
        }
    }
    /// The result of an operation that says whether it failed or succeeded.
    fn partial(&mut self, operation: &str, good: bool) -> Val {
        let p = self.set(operation);
        let flag = set!(self, "extractvalue {{ i64, i1 }} {p}, 1");
        let bad = if good { set!(self, "xor i1 {flag}, true") } else { flag };
        self.leave_if(bad);
        set!(self, "extractvalue {{ i64, i1 }} {p}, 0")
    }
    fn unbox(&mut self, v: Val) -> Val {
        let large = set!(self, "call i1 @too_large(i64 {v})");
        self.leave_if(large);
        set!(self, "ashr i64 {v}, 1")
    }
    fn boxed(&mut self, n: Val) -> Val {
        if let Val::Num(n) = n {
            return self.e.integer(n);
        }
        self.clean = false;
        set!(self, "call i64 @box(i64 {n})")
    }
    fn pack(&mut self, s: Split) -> Val {
        let p = set!(self, "insertvalue {{ i64, i1 }} poison, i64 {}, 0", s.value);
        set!(self, "insertvalue {{ i64, i1 }} {p}, i1 {}, 1", s.plain)
    }
    fn unpack(&mut self, p: Val) -> Split {
        let value = set!(self, "extractvalue {{ i64, i1 }} {p}, 0");
        Split { value, plain: set!(self, "extractvalue {{ i64, i1 }} {p}, 1") }
    }
    fn joined(&mut self, a: (Split, Label), b: (Split, Label)) -> Split {
        let value = self.phi("i64", &[(a.0.value, a.1), (b.0.value, b.1)]);
        Split { value, plain: self.phi("i1", &[(a.0.plain, a.1), (b.0.plain, b.1)]) }
    }
    fn whole(&mut self, s: Split) -> Val {
        if s.is_number() {
            return self.boxed(s.value);
        }
        self.clean = false;
        set!(self, "call i64 @whole(i64 {}, i1 {})", s.value, s.plain)
    }
    fn split_up(&mut self, v: Val) -> Split {
        let large = set!(self, "call i1 @too_large(i64 {v})");
        let plain = set!(self, "xor i1 {large}, true");
        let n = set!(self, "ashr i64 {v}, 1");
        Split { value: set!(self, "select i1 {plain}, i64 {n}, i64 {v}"), plain }
    }
    /// Evaluates a `BigInt` that this function owns.
    fn own_split(&mut self, c: Id) -> Split {
        self.at(c, |s| s.own_split_here(c))
    }
    fn own_split_here(&mut self, c: Id) -> Split {
        let general = |s: &mut Self| Split::owned(s.own(c));
        if !self.general && self.exit.is_none() && self.e.pure.number(c) {
            return self.either(|s, l| Split::number(s.within(l, |s| s.number(c))), general, Self::joined);
        }
        match self.p.get(c) {
            Code::Int(op, args) if !self.general && !op.returns_bool() => {
                let vs = self.args(args).iter().map(|a| (a.index, self.own_split(a.code))).collect();
                let mut vs: Vec<Split> = in_order(vs).into_iter().map(|v| v.1).collect();
                if op == IntOp::Neg {
                    vs.insert(0, Split::number(Val::Num(0)));
                }
                let (a, b, name) = (vs[0], vs[1], operation(op));
                let (plain, other, join) = (self.new_label(), self.new_label(), self.new_label());
                let both = set!(self, "and i1 {}, {}", a.plain, b.plain);
                line!(self, "br i1 {both}, label %{plain}, label %{other}, !prof !1000000");
                self.start(plain);
                let r = set!(self, "call {{ i64, i1 }} @raw_{name}(i64 {}, i64 {})", a.value, b.value);
                let s = self.unpack(r);
                line!(self, "br i1 {}, label %{other}, label %{join}, !prof !1000001", s.plain);
                self.start(other);
                let (x, y) = (self.whole(a), self.whole(b));
                let r = set!(self, "call i64 @{name}(i64 {x}, i64 {y})");
                line!(self, "call void @drop_integer(i64 {x})");
                line!(self, "call void @drop_integer(i64 {y})");
                let end = self.label;
                self.jump(join);
                self.start(join);
                self.joined((Split::number(s.value), plain), (Split::owned(r), end))
            }
            Code::Call(name, args) if !self.general && self.e.takes_raw(name) && self.e.splits(name) => {
                let fast = |s: &mut Self, l| {
                    let numbers = s.within(l, |s| s.early(name, args));
                    let r = s.scoped(|s| s.direct(name, args, &numbers, true));
                    s.unpack(r)
                };
                self.either(fast, general, Self::joined)
            }
            _ => {
                let v = self.own_plain(c);
                self.split_up(v)
            }
        }
    }

    // Floating point numbers.

    fn box_real(&mut self, d: Val) -> Val {
        self.clean = false;
        set!(self, "call i64 @float_box(double {d})")
    }
    fn from_bits(&mut self, v: Val) -> Val {
        set!(self, "bitcast i64 {v} to double")
    }
    fn load_real(&mut self, v: Val) -> Val {
        set!(self, "call double @float_value(i64 {v})")
    }
    /// The number in a value that is not needed any more.
    fn unbox_real(&mut self, v: Val) -> Val {
        let d = self.load_real(v);
        line!(self, "call void @drop(i64 {v})");
        d
    }
    /// The value of a literal such as `1.5`.
    fn constant(&self, name: Name, args: Seq<Arg>) -> Option<f64> {
        let kind = self.lib.about(name).constant?;
        let mut args = self.args(args).to_vec();
        args.sort_by_key(|a| a.index);
        match (kind, &args[..]) {
            (FloatConstant::NaN, []) => Some(f64::NAN),
            (FloatConstant::Infinity, []) => Some(f64::INFINITY),
            (FloatConstant::Decimal, [n, p]) => {
                let literal = |a: &Arg| if let Code::Literal(e) = self.p.get(a.code) { self.e.m.number(self.e.m.get(e)) } else { None };
                let (n, p) = (literal(n)?, i64::try_from(literal(p)?).ok()?);
                if p.abs() < 10000 { format!("{n}e{p}").parse().ok() } else { None }
            }
            _ => None,
        }
    }
    fn reals(&mut self, args: Seq<Arg>) -> Vec<Val> {
        values(self.args(args).iter().map(|a| (a.index, self.real(a.code))).collect())
    }
    /// The value of a `Float64` expression as a plain `double`.
    fn real(&mut self, c: Id) -> Val {
        self.at(c, |s| s.real_here(c))
    }
    fn real_here(&mut self, c: Id) -> Val {
        match self.p.get(c) {
            Code::Call(name, args) => {
                if let Some(d) = self.constant(name, args) {
                    return Val::Real(d.to_bits());
                }
                match self.lib.about(name).float_op {
                    Some(FloatOp::Of) => {
                        let s = self.own_split(self.args(args)[0].code);
                        if s.is_number() {
                            return set!(self, "sitofp i64 {} to double", s.value);
                        }
                        let v = self.whole(s);
                        let d = set!(self, "call double @float_of(i64 {v})");
                        line!(self, "call void @drop_integer(i64 {v})");
                        d
                    }
                    Some(FloatOp::Call(function)) => {
                        let vs: Vec<String> = self.reals(args).iter().map(|d| format!("double {d}")).collect();
                        set!(self, "call double @{function}({})", vs.join(", "))
                    }
                    _ if self.e.plain_floats(name) => {
                        let v = if !self.general && self.e.takes_raw(name) { self.word_call(name, args) } else { self.plain_call(name, args) };
                        self.from_bits(v)
                    }
                    _ => {
                        let v = self.own(c);
                        self.unbox_real(v)
                    }
                }
            }
            Code::Use(v, _) if matches!(self.locals.get(&v), Some(Loc::Real(_))) => {
                if let Loc::Real(d) = self.location(v) { d } else { Val::Num(1) }
            }
            Code::Let { var, value, alias, body } => self.scoped(|s| {
                s.block(|s| {
                    s.bind(var, value, alias);
                    s.real(body)
                })
            }),
            Code::Match { ind, value, cases } => self.scoped(|s| {
                let r = s.scrutinee(value);
                let rs = s.matching(ind, r, cases, true, false, |s, c| s.scoped(|s| s.real(c)));
                s.phi("double", &rs)
            }),
            Code::Apply(..) => {
                let v = self.own(c);
                self.unbox_real(v)
            }
            _ => {
                let v = self.read(c).value;
                self.load_real(v)
            }
        }
    }

    // Calls.

    fn returns_float(&self, name: Name) -> bool {
        self.e.plain_floats(name) && self.lib.is_float(self.lib.def(name).result)
    }
    /// An argument of a call that is not an integer.
    fn argument(&mut self, name: Name, a: &Arg) -> Val {
        if self.e.plain_floats(name) && self.lib.is_float(self.param(name, a.index)) {
            let d = self.real(a.code);
            set!(self, "bitcast double {d} to i64")
        } else if a.flag {
            self.own(a.code)
        } else {
            self.read(a.code).value
        }
    }
    /// The result of a call as a value.
    fn returned(&mut self, name: Name, r: Val) -> Val {
        if !self.returns_float(name) {
            return r;
        }
        let d = self.from_bits(r);
        self.box_real(d)
    }
    /// The integer arguments of a call that can be computed before all others.
    fn early(&mut self, name: Name, args: Seq<Arg>) -> Numbers {
        let mut all = vec![];
        for a in self.args(args) {
            if self.param(name, a.index) == Ty::INT && self.e.pure.number(a.code) {
                all.push((a.index, self.number(a.code)));
            }
        }
        all
    }
    /// Calls the version for plain numbers and continues with the result.
    fn direct(&mut self, name: Name, args: Seq<Arg>, numbers: &Numbers, split: bool) -> Val {
        let mut vs = vec![];
        for a in self.args(args) {
            let v = match find(numbers, a.index) {
                Some(n) => Split::number(n),
                None if self.param(name, a.index) == Ty::INT => self.own_split(a.code),
                None => Split::owned(self.argument(name, a)),
            };
            vs.push((a.index, v));
        }
        let join = self.new_label();
        let mut results = vec![];
        self.invoke(name, 0, &in_order(vs), None, "call", split, |s, r| {
            results.push((r, s.label));
            s.jump(join);
        });
        self.start(join);
        self.phi(if split { "{ i64, i1 }" } else { "i64" }, &results)
    }
    /// Calls a definition without effects.
    fn tried(&mut self, name: Name, args: Seq<Arg>) -> Val {
        let d = self.lib.def(name);
        if self.e.pure.small(name) {
            let mut places = vec![];
            for a in self.args(args) {
                let v = d.params[a.index as usize].0;
                let ty = self.lib.ty(v);
                let loc = if ty == Ty::INT {
                    Loc::Raw(self.number(a.code))
                } else {
                    let r = self.read(a.code);
                    if self.lib.is_word(ty) {
                        Loc::Word(r.value)
                    } else {
                        Loc::Cell(self.cell_of(Ref { movable: false, place: None, ..r }))
                    }
                };
                places.push((v, loc));
            }
            self.locals.extend(places);
            return if d.result == Ty::INT { self.number(d.body) } else { self.read(d.body).value };
        }
        let vs = self.plain_args(name, args);
        let callee = self.e.request(Variant { name, mask: 0, into: false, mode: Mode::Try, split: false });
        self.partial(&format!("call {{ i64, i1 }} {callee}({vs})"), true)
    }
    /// Arguments without effects.
    fn plain_args(&mut self, name: Name, args: Seq<Arg>) -> List {
        let mut vs = vec![];
        for a in self.args(args) {
            let v = if self.param(name, a.index) == Ty::INT { self.number(a.code) } else { self.read(a.code).value };
            vs.push((a.index, v));
        }
        List(values(vs), false)
    }
    /// Whether `c` is computed with plain numbers here.
    fn numeric(&mut self, c: Id) -> bool {
        let pure = &mut self.e.pure;
        !self.general && self.exit.is_none() && pure.computes(c) && (pure.number(c) || pure.word(c))
    }
    /// Calls the version for plain numbers. The integers belong to this call. If one is large, the general version takes
    /// all of them.
    #[allow(clippy::too_many_arguments)]
    fn invoke(
        &mut self,
        name: Name,
        mask: i32,
        args: &[(u32, Split)],
        dest: Option<Val>,
        kind: &str,
        split: bool,
        mut done: impl FnMut(&mut Self, Val),
    ) {
        let integer = |s: &Self, i: u32| s.param(name, i) == Ty::INT;
        let unsure: Vec<Val> = args.iter().filter(|(i, s)| integer(self, *i) && !s.is_number()).map(|a| a.1.plain).collect();
        let mut call = |s: &mut Self, mode, mask, vs: Vec<Val>| {
            let v = Variant { name, mask, into: dest.is_some(), mode, split };
            let (result, callee, vs) = (v.result(), s.e.request(v), List(vs, false));
            let r = match dest {
                Some(d) => {
                    line!(s, "{kind} {result} {callee}({vs}{}ptr {d})", if vs.0.is_empty() { "" } else { ", " });
                    Val::Num(1)
                }
                None => set!(s, "{kind} {result} {callee}({vs})"),
            };
            done(s, r);
        };
        self.clean = false;
        let raw = args.iter().map(|a| a.1.value).collect();
        let Some(all) = unsure.into_iter().reduce(|a, b| set!(self, "and i1 {a}, {b}")) else {
            return call(self, Mode::Raw, mask, raw);
        };
        let (plain, other) = (self.new_label(), self.new_label());
        line!(self, "br i1 {all}, label %{plain}, label %{other}, !prof !1000000");
        let before = self.state();
        self.start(plain);
        call(self, Mode::Raw, mask, raw);
        self.start(other);
        self.restore(&before);
        let mask = mask | self.e.lent_integers(name);
        let vs = args.iter().map(|(i, s)| if integer(self, *i) { self.whole(*s) } else { s.value }).collect();
        call(self, Mode::General, mask, vs);
    }
    /// Whether `arrayFill` makes an array of a type like `Bool`, whose elements fit into bytes. Inside a generic function
    /// the type is not known, and the array has elements of eight bytes. The debugger expects that too.
    fn fills_bytes(&mut self, name: Name, args: Seq<Arg>) -> bool {
        if self.lib.about(name).special != Some(Special::ArrayFill) || self.e.debug.is_some() || self.e.version(name).is_none() {
            return false;
        }
        let small = |ind| {
            self.lib.data(ind).is_some_and(|d| d.constructors.len() <= 256 && d.constructors.iter().all(|c| c.fields.is_empty()))
        };
        self.args(args).iter().filter(|a| a.index == 1).any(|a| {
            let ty = match self.p.get(a.code) {
                Code::Construct { ind, args, .. } if args.is_empty() => return small(ind),
                Code::Use(v, _) => self.lib.ty(v),
                _ => self.produced(a.code),
            };
            matches!(self.e.m.types.get(ty), Type::Data(ind, _) if small(ind))
        })
    }
    fn word_call(&mut self, name: Name, args: Seq<Arg>) -> Val {
        let fast = |s: &mut Self, l| {
            s.scoped(|s| {
                let numbers = s.within(l, |s| s.early(name, args));
                s.direct(name, args, &numbers, false)
            })
        };
        self.attempt("i64", fast, |s| s.plain_call(name, args))
    }
    fn plain_call(&mut self, name: Name, args: Seq<Arg>) -> Val {
        self.scoped(|s| {
            let vs = List(values(s.args(args).iter().map(|a| (a.index, s.argument(name, a))).collect()), false);
            s.clean = false;
            let split = s.e.splits(name);
            let callee = s.e.called(name, 0, false, split);
            if !split {
                return set!(s, "call i64 {callee}({vs})");
            }
            let r = set!(s, "call {{ i64, i1 }} {callee}({vs})");
            let r = s.unpack(r);
            s.whole(r)
        })
    }
    /// `free` runs before the call with the slots that the call needs.
    fn application(&mut self, f: Id, args: Seq<Arg>, free: impl FnOnce(&mut Self, &Slots)) -> Val {
        let f = self.read(f);
        let mut vs = vec![];
        for a in self.args(args) {
            let r = if a.flag { self.read(a.code) } else { Ref::of(self.own(a.code)) };
            vs.push((a.index, (r, a.flag)));
        }
        let vs = in_order(vs);
        self.clean = false;
        free(self, &vs.iter().fold(f.roots, |all, v| all.and(&v.1.0.roots)));
        let owned = vs.iter().filter(|v| !v.1.1).fold(0i32, |all, v| all.wrapping_add(bit(v.0 as usize)));
        let n = vs.len();
        self.e.check_arity(n);
        self.e.applies.insert(n);
        let vs = List(vs.iter().map(|v| v.1.0.value).collect(), false);
        set!(self, "call i64 @apply{n}(i64 {}, {vs}, i32 {owned})", f.value)
    }

    // Values.

    /// Evaluates `c` without taking ownership. New values live until the end of the scope.
    fn read(&mut self, c: Id) -> Ref {
        self.at(c, |s| {
            if !matches!(s.p.get(c), Code::Literal(_) | Code::Use(_, How::Borrow | How::Copy)) && s.numeric(c) {
                let v = s.own(c);
                if !s.e.pure.number(c) {
                    return Ref::of(v);
                }
                let kept = s.keep(v, Ty::INT);
                return s.ref_cell(kept);
            }
            s.read_plain(c)
        })
    }
    fn read_plain(&mut self, c: Id) -> Ref {
        match self.p.get(c) {
            Code::Literal(e) => Ref::of(self.e.literal(e)),
            Code::Fail(reason) => Ref::of(self.fail(reason)),
            Code::Use(v, How::Borrow | How::Copy) => {
                let l = self.location(v);
                self.ref_of(l)
            }
            Code::Let { var, value, alias, body } => self.block(|s| {
                s.bind(var, value, alias);
                s.read(body)
            }),
            Code::Match { ind, value, cases } => {
                let s = self.scrutinee(value);
                let mut refs = vec![];
                let values = self.matching(ind, s, cases, true, true, |s, c| {
                    let r = s.read(c);
                    // The address is needed if the value is moved later.
                    let address = r.address.unwrap_or_else(|| s.spill(r.value));
                    refs.push(Ref { address: Some(address), ..r.clone() });
                    r.value
                });
                if let [r] = &refs[..] {
                    return r.clone();
                }
                let value = self.phi("i64", &values);
                let addresses: Vec<_> = refs.iter().zip(&values).filter_map(|(r, v)| Some((r.address?, v.1))).collect();
                Ref {
                    address: Some(self.phi("ptr", &addresses)),
                    roots: refs.iter().fold(Slots::default(), |all, r| all.and(&r.roots)),
                    movable: refs.iter().all(|r| r.movable),
                    lent: refs.iter().any(|r| r.lent),
                    ..Ref::of(value)
                }
            }
            Code::Closure(f) if f.captures.is_empty() => Ref::of(self.own(c)),
            Code::Closure(f) if !f.escapes => self.stack_closure(c, &f),
            _ => {
                let value = self.own(c);
                if self.produces_word(c) {
                    return Ref::of(value);
                }
                let k = self.keep(value, self.produced(c));
                Ref { address: Some(k.address), roots: k.roots, movable: k.movable, place: k.place, ..Ref::of(value) }
            }
        }
    }
    fn produced(&self, c: Id) -> Ty {
        match self.p.get(c) {
            Code::Int(..) => Ty::INT,
            Code::Call(n, _) => self.lib.def(n).result,
            _ => Ty::ANY,
        }
    }
    fn produces_word(&self, c: Id) -> bool {
        use TextOp::*;
        match self.p.get(c) {
            Code::Int(op, _) => op.returns_bool(),
            Code::Text(op, _) => matches!(op, Eq | Contains | IsInt | StartsWith | Len | IndexOf | CodeAt),
            Code::Construct { args, .. } => args.is_empty(),
            Code::Call(n, _) => self.lib.is_word(self.lib.def(n).result),
            _ => false,
        }
    }
    /// The left operand of `++`, if its text can be extended in place.
    fn extensible(&mut self, c: Id) -> Option<Val> {
        match self.p.get(c) {
            Code::Text(..) | Code::Call(..) | Code::Apply(..) | Code::Clone(_) => Some(self.own(c)),
            _ => self.reuse(c),
        }
    }

    /// Evaluates `c` to a value that the caller has to free or move.
    fn own(&mut self, c: Id) -> Val {
        self.at(c, |s| {
            if matches!(s.p.get(c), Code::Literal(_) | Code::Use(..)) || !s.numeric(c) {
                return s.own_plain(c);
            }
            if s.e.pure.number(c) {
                let fast = |s: &mut Self, l| {
                    let n = s.within(l, |s| s.number(c));
                    s.boxed(n)
                };
                s.attempt("i64", fast, |s| s.own(c))
            } else {
                s.attempt("i64", |s, l| s.within(l, |s| s.read(c).value), |s| s.own(c))
            }
        })
    }
    fn own_all(&mut self, args: &[Arg]) -> Vec<(u32, Val)> {
        args.iter().map(|a| (a.index, self.own(a.code))).collect()
    }
    fn read_all(&mut self, args: Seq<Arg>) -> List {
        List(values(self.args(args).iter().map(|a| (a.index, self.read(a.code).value)).collect()), false)
    }
    fn own_plain(&mut self, c: Id) -> Val {
        match self.p.get(c) {
            Code::Literal(e) => self.e.literal(e),
            Code::Fail(reason) => self.fail(reason),
            Code::Use(v, How::Copy) => match self.reuse(c) {
                Some(r) => r,
                None => self.copy(v),
            },
            Code::Use(v, How::Move) => self.take(v),
            Code::Use(v, How::Borrow) => {
                self.e.broken(&format!("'{}' is borrowed where an owner is needed", self.e.names.get(self.p.var(v).name)));
                Val::Num(1)
            }
            Code::Construct { ind, ctor, args } => {
                if args.is_empty() {
                    return Val::Num(self.lib.tag(ind, ctor) * 2 + 1);
                }
                self.e.foreign_call(ind, ctor, self.args(args));
                let vs = self.own_all(self.args(args));
                let p = self.construct(ind, ctor, &vs);
                set!(self, "ptrtoint ptr {p} to i64")
            }
            Code::Int(op, args) if self.exit.is_some() => {
                let vs = self.numbers(args);
                let test = match op {
                    IntOp::Eq => "eq",
                    IntOp::Lt => "slt",
                    IntOp::Le => "sle",
                    _ => {
                        self.e.broken("A number is not a condition");
                        return Val::Num(1);
                    }
                };
                let r = set!(self, "icmp {test} i64 {}, {}", vs[0], vs[1]);
                self.truth(r)
            }
            Code::Int(op, _) if !self.general && !op.returns_bool() => {
                let s = self.own_split(c);
                self.whole(s)
            }
            Code::Int(op, args) => self.scoped(|s| {
                let vs = s.read_all(args);
                if op.returns_bool() {
                    let r = set!(s, "call i1 @{}({vs})", operation(op));
                    return s.truth(r);
                }
                s.clean = false;
                set!(s, "call i64 @{}({}{vs})", operation(op), if op == IntOp::Neg { "i64 1, " } else { "" })
            }),
            Code::Text(TextOp::Concat, args) => self.scoped(|s| {
                let (mut extend, mut vs) = (false, vec![]);
                for a in s.args(args) {
                    let owned = if a.index == 0 { s.extensible(a.code) } else { None };
                    extend |= owned.is_some();
                    let v = match owned {
                        Some(v) => v,
                        None => s.read(a.code).value,
                    };
                    vs.push((a.index, v));
                }
                s.clean = false;
                set!(s, "call i64 @taut_str_{}({})", if extend { "append" } else { "concat" }, List(values(vs), false))
            }),
            Code::Text(op, args) => self.scoped(|s| {
                let vs = s.read_all(args);
                if s.exit.is_none() {
                    s.clean = false;
                }
                let (function, test) = match op {
                    TextOp::Concat => ("concat", false),
                    TextOp::Len => ("len", false),
                    TextOp::Slice => ("slice", false),
                    TextOp::FromInt => ("from_z", false),
                    TextOp::ToInt => ("to_z", false),
                    TextOp::IndexOf => ("index_of", false),
                    TextOp::Replace => ("replace", false),
                    TextOp::Trim => ("trim", false),
                    TextOp::CodeAt => ("code_at", false),
                    TextOp::FromCode => ("from_code", false),
                    TextOp::Eq => ("eq", true),
                    TextOp::Contains => ("contains", true),
                    TextOp::IsInt => ("is_z", true),
                    TextOp::StartsWith => ("starts_with", true),
                };
                if !test {
                    return set!(s, "call i64 @taut_str_{function}({vs})");
                }
                let r = set!(s, "call i32 @taut_str_{function}({vs})");
                let r = set!(s, "icmp ne i32 {r}, 0");
                s.truth(r)
            }),
            Code::Let { var, value, alias, body } => self.scoped(|s| {
                s.block(|s| {
                    s.bind(var, value, alias);
                    s.own(body)
                })
            }),
            Code::Match { ind, value, cases } => self.scoped(|s| {
                let r = s.scrutinee(value);
                let rs = s.matching(ind, r, cases, true, false, |s, c| s.scoped(|s| s.own(c)));
                s.phi("i64", &rs)
            }),
            Code::Clone(value) => match self.reuse(value) {
                Some(r) => r,
                None => self.scoped(|s| {
                    let v = s.read(value).value;
                    s.dup(v, Ty::ANY)
                }),
            },
            Code::Closure(f) => self.heap_closure(c, &f),
            Code::Partial(name, args) => {
                if !self.e.values.contains(&name) {
                    self.e.values.push(name);
                }
                self.clean = false;
                let d = self.lib.def(name);
                let lent = d.params.iter().enumerate().filter(|(_, p)| !p.1 && !self.lib.is_word(self.lib.ty(p.0)));
                let lent = lent.fold(0i32, |all, (i, _)| all.wrapping_add(bit(i)));
                let symbol = self.e.quoted("v_", name, "");
                let whole = self.e.static_function(&symbol, d.params.len(), lent);
                if args.is_empty() {
                    return whole;
                }
                // The missing arguments arrive later. The runtime keeps the ones given.
                let vs = values(self.own_all(self.args(args)));
                let array = self.array(&vs);
                set!(self, "call i64 @taut_apply(i64 {whole}, i32 {}, ptr {array}, i32 {})", vs.len(), bit(vs.len()).wrapping_sub(1))
            }
            Code::Call(name, args) => self.own_call(c, name, args),
            Code::Apply(f, args) => self.scoped(|s| s.application(f, args, |_, _| ())),
        }
    }
    fn own_call(&mut self, c: Id, name: Name, args: Seq<Arg>) -> Val {
        match self.lib.about(name).float_op {
            Some(FloatOp::Test(condition)) => {
                return self.scoped(|s| {
                    let vs = s.reals(args);
                    let r = set!(s, "fcmp {condition} double {}, {}", vs[0], vs[vs.len() - 1]);
                    s.truth(r)
                });
            }
            Some(_) => {
                return self.scoped(|s| {
                    let d = s.real(c);
                    s.box_real(d)
                });
            }
            None => (),
        }
        if self.constant(name, args).is_some() {
            let d = self.real(c);
            return self.box_real(d);
        }
        if self.fills_bytes(name, args) {
            let vs = self.read_all(args);
            if self.exit.is_none() {
                self.clean = false;
            }
            return set!(self, "call i64 @taut_array_fill_bytes({vs})");
        }
        if self.exit.is_some() {
            if self.e.version(name).is_none() {
                return self.tried(name, args);
            }
            let callee = match self.e.raw_version(name) {
                Some(function) => format!("@taut_{function}").into(),
                None => self.e.called(name, 0, false, false),
            };
            let vs = self.plain_args(name, args);
            return set!(self, "call i64 {callee}({vs})");
        }
        if !self.general && self.e.takes_raw(name) {
            if self.e.splits(name) {
                let s = self.own_split(c);
                return self.whole(s);
            }
            let r = self.word_call(name, args);
            return self.returned(name, r);
        }
        let r = self.plain_call(name, args);
        self.returned(name, r)
    }
    /// Allocates a constructor with the given fields and returns the block.
    fn construct(&mut self, ind: Name, ctor: Name, fields: &[(u32, Val)]) -> Val {
        if self.lib.is_built_in(ind) {
            self.e.opaque(ind);
        }
        self.clean = false;
        let bytes = 8 + 8 * fields.len();
        let p = set!(self, "call ptr @taut_alloc(i64 {bytes})");
        let flags = size_class(bytes) << 2;
        let head = if Some(ind) == self.lib.rc {
            head(K_RC, flags, 0, 0)
        } else {
            head(K_CTOR, flags, self.lib.tag(ind, ctor), fields.len())
        };
        line!(self, "store i64 {head}, ptr {p}");
        for (i, v) in fields {
            line!(self, "store i64 {v}, ptr {}", self.field(p, 8 + 8 * *i as usize));
        }
        p
    }

    // The end of the function.

    /// Evaluates `c`, frees everything and returns.
    pub fn tail(&mut self, c: Id) {
        self.at(c, |s| s.tail_here(c));
    }
    fn tail_here(&mut self, c: Id) {
        match self.p.get(c) {
            Code::Call(name, args) => {
                if self.lib.about(name).float_op.is_some() || self.constant(name, args).is_some() || self.fills_bytes(name, args) {
                    return self.leave_value(c);
                }
                if !self.general && self.e.takes_raw(name) {
                    let done = self.speculate(c, |s| s.early(name, args), |s, numbers| s.last_raw(name, args, &numbers));
                    if !done {
                        self.last_raw(name, args, &vec![]);
                    }
                    return;
                }
                let last = self.last_call(name, args, None);
                let call = last.call;
                let vs = List(last.args.iter().map(|a| a.1.value).collect(), false);
                if self.split && self.e.splits(name) {
                    let callee = self.e.called(name, last.mask, false, true);
                    let r = set!(self, "{call} {{ i64, i1 }} {callee}({vs})");
                    self.leave_split(r);
                } else if self.into {
                    let callee = self.e.called(name, last.mask, true, false);
                    line!(self, "{call} void {callee}({vs}, ptr %dest)");
                    self.leave_stored();
                } else {
                    let callee = self.e.called(name, last.mask, false, false);
                    let r = set!(self, "{call} i64 {callee}({vs})");
                    self.leave_call(name, r);
                }
            }
            Code::Let { var, value, alias, body } => {
                if !self.general && self.lib.ty(var) == Ty::INT && self.e.pure.number(value) {
                    let rest = |s: &mut Self, n| {
                        s.block(|s| {
                            s.put(var, Loc::Raw(n), 0);
                            s.tail(body);
                        })
                    };
                    if self.speculate(c, |s| s.number(value), rest) {
                        return;
                    }
                }
                self.block(|s| {
                    s.bind(var, value, alias);
                    s.tail(body);
                });
            }
            Code::Match { ind, value, cases } => {
                let r = self.scrutinee(value);
                self.matching(ind, r, cases, false, false, |s, c| {
                    s.tail(c);
                    Val::Num(1)
                });
            }
            Code::Construct { ind, ctor, args } if !args.is_empty() => {
                let all = self.args(args);
                self.e.foreign_call(ind, ctor, all);
                if let Some(at) = self.hole(ind, all) {
                    let Code::Call(name, inner) = self.p.get(all[at].code) else { return };
                    if self.general || !self.e.takes_raw(name) {
                        return self.fill_later(ind, ctor, all, at, None);
                    }
                    let rest = |s: &mut Self, numbers: Numbers| s.fill_later(ind, ctor, all, at, Some(&numbers));
                    if !self.speculate(c, |s| s.early(name, inner), rest) {
                        self.fill_later(ind, ctor, all, at, Some(&vec![]));
                    }
                    return;
                }
                let vs = self.own_all(all);
                // The blocks freed here are the first that the allocation reuses.
                self.drop_all(|_| false);
                let p = self.construct(ind, ctor, &vs);
                let v = set!(self, "ptrtoint ptr {p} to i64");
                self.leave(v);
            }
            Code::Apply(f, args) => {
                let r = self.application(f, args, |s, needed| s.drop_all(|slot| needed.has(slot)));
                if self.real_result {
                    let d = self.unbox_real(r);
                    self.leave_real(d);
                } else {
                    self.leave(r);
                }
            }
            code if self.split && !self.general && (self.e.pure.number(c) || matches!(code, Code::Int(..))) => {
                let s = self.own_split(c);
                let r = self.pack(s);
                self.leave_split(r);
            }
            _ => self.leave_value(c),
        }
    }
    fn last_raw(&mut self, name: Name, args: Seq<Arg>, numbers: &Numbers) {
        let last = self.last_call(name, args, Some(numbers));
        let same = self.split && self.e.splits(name);
        let dest = self.into.then_some(Val::Dest);
        self.invoke(name, last.mask, &last.args, dest, last.call, same, |s, r| {
            if s.into {
                s.leave_stored()
            } else if same {
                s.leave_split(r)
            } else {
                s.leave_call(name, r)
            }
        });
    }
    /// Builds a constructor before the call that computes its argument number `at`.
    fn fill_later(&mut self, ind: Name, ctor: Name, args: &[Arg], at: usize, numbers: Option<&Numbers>) {
        let Code::Call(name, inner) = self.p.get(args[at].code) else { return };
        let mut vs = vec![(args[at].index, Val::Num(1))];
        vs.extend(self.own_all(&args[..at]));
        for a in &args[at + 1..] {
            // A variable here may occur in the call too, so it is copied, not moved.
            let v = if let Code::Use(v, How::Copy) = self.p.get(a.code) { self.copy(v) } else { self.own(a.code) };
            vs.push((a.index, v));
        }
        let last = self.last_call(name, inner, numbers);
        let call = if self.into { last.call } else { "call" };
        let p = self.construct(ind, ctor, &vs);
        let target = self.field(p, 8 + 8 * args[at].index as usize);
        let value = set!(self, "ptrtoint ptr {p} to i64");
        if self.into {
            line!(self, "store i64 {value}, ptr %dest");
        }
        let done = |s: &mut Self| if s.into { s.leave_stored() } else { s.leave(value) };
        if numbers.is_some() {
            return self.invoke(name, last.mask, &last.args, Some(target), call, false, |s, _| done(s));
        }
        let callee = self.e.called(name, last.mask, true, false);
        let vs = List(last.args.iter().map(|a| a.1.value).collect(), false);
        line!(self, "{call} void {callee}({vs}, ptr {target})");
        done(self);
    }
    fn leave_value(&mut self, c: Id) {
        if self.real_result {
            let d = self.real(c);
            self.leave_real(d);
        } else {
            let v = self.own(c);
            self.leave(v);
        }
    }
    fn leave_real(&mut self, d: Val) {
        self.drop_all(|_| false);
        if self.into {
            let v = self.box_real(d);
            self.leave(v);
        } else {
            line!(self, "ret i64 {}", set!(self, "bitcast double {d} to i64"));
        }
    }
    /// Returns the result of a call, which may be plain when this function returns a value, or the other way round.
    fn leave_call(&mut self, name: Name, r: Val) {
        let plain = self.returns_float(name);
        if plain && !self.real_result {
            let d = self.from_bits(r);
            let v = self.box_real(d);
            self.leave(v);
        } else if self.real_result && !plain {
            let d = self.unbox_real(r);
            self.leave_real(d);
        } else {
            self.leave(r);
        }
    }
    fn leave_split(&mut self, p: Val) {
        self.drop_all(|_| false);
        line!(self, "ret {{ i64, i1 }} {p}");
    }
    fn leave(&mut self, value: Val) {
        self.drop_all(|_| false);
        if self.split {
            let s = self.split_up(value);
            line!(self, "ret {{ i64, i1 }} {}", self.pack(s));
        } else if self.into {
            line!(self, "store i64 {value}, ptr %dest");
            self.line("ret void");
        } else {
            line!(self, "ret i64 {value}");
        }
    }
    fn leave_stored(&mut self) {
        self.drop_all(|_| false);
        self.line("ret void");
    }

    /// Evaluates the arguments of the last call of this function and frees what the call does not need. With `numbers`,
    /// which are the integers known already, the other integers are owned.
    fn last_call(&mut self, name: Name, args: Seq<Arg>, numbers: Option<&Numbers>) -> Last {
        struct Given {
            index: u32,
            r: Ref,
            own: bool,
            plain: Val,
        }
        let mut copied = 0;
        let mut vs = vec![];
        for a in self.args(args) {
            let (i, ty) = (a.index, self.param(name, a.index));
            if let Some(numbers) = numbers
                && ty == Ty::INT
            {
                let s = match find(numbers, i) {
                    Some(n) => Split::number(n),
                    None => self.own_split(a.code),
                };
                vs.push(Given { index: i, r: Ref::of(s.value), own: true, plain: s.plain });
                continue;
            }
            let plain = self.e.plain_floats(name) && self.lib.is_float(ty);
            let mut r = if plain || a.flag { Ref::of(self.argument(name, a)) } else { self.read(a.code) };
            // In `f(if (c) n else n + 1)` only one branch makes a new value. A cheap copy of the other lets the callee
            // free both, so that a loop needs no stack.
            if !a.flag && !r.movable && !r.roots.is_empty() && i < 31 && (r.lent || ty == Ty::INT || ty == Ty::STRING) {
                copied |= bit(i as usize);
                r = Ref::of(self.dup(r.value, ty));
            }
            vs.push(Given { index: i, r, own: a.flag, plain: Val::Bool(false) });
        }
        vs.sort_by_key(|v| v.index);
        let is_borrowed = |v: &&Given| !v.own && !self.lib.is_word(self.param(name, v.index)) && !v.r.roots.is_empty();
        let borrowed: Vec<&Given> = vs.iter().filter(is_borrowed).collect();
        // Nothing here needs a lent argument after the call, so the callee can own it.
        let apart = |a: &Ref, b: &Ref| {
            a.roots.apart(&b.roots) || a.place.zip(b.place).is_some_and(|(p, q)| self.separate(p, q))
        };
        let is_handed = |v: &Given| {
            v.r.movable && v.r.address.is_some() && v.index < 31 && borrowed.iter().all(|o| v.index == o.index || apart(&v.r, &o.r))
        };
        let (handed, kept): (Vec<&Given>, Vec<&Given>) = borrowed.iter().partition(|v| is_handed(v));
        for v in &handed {
            if let Some(address) = v.r.address {
                self.empty(address, v.r.place);
            }
        }
        self.drop_all(|slot| kept.iter().any(|v| v.r.roots.has(slot)));
        Last {
            mask: handed.iter().fold(copied, |all, v| all | bit(v.index as usize)),
            call: if vs.iter().any(|v| v.r.roots.has(FRAME)) { "call" } else { "tail call" },
            args: vs.iter().map(|v| (v.index, Split { value: v.r.value, plain: v.plain })).collect(),
        }
    }
    fn separate(&self, a: Place, b: Place) -> bool {
        a.0 != b.0 || !self.e.paths.overlap(a.1, b.1)
    }

    /// The argument of a constructor that a call can fill in later: a recursive call, or any call if this function stores
    /// its own result that way. The arguments after it only name variables, which are then read before the call instead of
    /// after it.
    fn hole(&mut self, ind: Name, args: &[Arg]) -> Option<usize> {
        let at = args.iter().rposition(|a| matches!(self.p.get(a.code), Code::Call(..)))?;
        let Code::Call(name, inner) = self.p.get(args[at].code) else { return None };
        if self.e.debug.is_some() || Some(ind) == self.lib.rc || !(self.into || Some(name) == self.name) {
            return None;
        }
        let used = |s: &Self, place: Place| {
            let inside = s.args(inner).iter().flat_map(|a| last_use::variables(s.p, a.code));
            inside.into_iter().filter_map(|v| s.locals.get(&v)).any(|l| match l {
                Loc::Cell(Cell { place: Some(other), .. }) => !s.separate(place, *other),
                Loc::Cell(c) => c.roots.has(place.0),
                _ => false,
            })
        };
        let free = args[at + 1..].iter().all(|a| match self.p.get(a.code) {
            Code::Literal(_) | Code::Use(_, How::Copy) => true,
            Code::Construct { args, .. } => args.is_empty(),
            Code::Use(v, How::Move) => match self.location(v) {
                Loc::Cell(c) => c.place.is_some_and(|place| !used(self, place)),
                _ => true,
            },
            _ => false,
        });
        free.then_some(at)
    }

    // Branches.

    /// Looks an element up without building the `Option` around a copy of it.
    fn scrutinee(&mut self, c: Id) -> Ref {
        let Code::Call(name, args) = self.p.get(c) else { return self.read(c) };
        let about = *self.lib.about(name);
        if !about.lookup {
            return self.read(c);
        }
        let all = self.args(args);
        let of = |i| all.iter().find(|a| a.index == i).map(|a| a.code);
        if !self.general
            && about.special != Some(Special::DictGet)
            && let (Some(collection), Some(index)) = (of(0), of(1))
            && self.e.pure.number(index)
        {
            let roots = RefCell::new(Slots::default());
            let more = |r: &Slots| {
                let all = roots.borrow().and(r);
                roots.replace(all);
            };
            let function = if about.special == Some(Special::ArrayGet) { "array_at" } else { "int_dict_find_at" };
            let find = |s: &mut Self, l| {
                let index = s.within(l, |s| s.number(index));
                let collection = s.read(collection);
                more(&collection.roots);
                set!(s, "call ptr @taut_{function}(i64 {}, i64 {index})", collection.value)
            };
            let value = match self.exit {
                Some(target) => find(self, target),
                None => self.attempt("ptr", find, |s| {
                    let r = s.scrutinee(c);
                    more(&r.roots);
                    r.value
                }),
            };
            return Ref { roots: roots.into_inner(), found: true, ..Ref::of(value) };
        }
        if self.e.debug.is_some() {
            return self.read(c);
        }
        let refs = in_order(all.iter().map(|a| (a.index, self.read(a.code))).collect());
        let function = match about.special {
            Some(Special::ArrayGet) => "array_find",
            Some(Special::IntDictGet) => "int_dict_find",
            _ => "dict_find",
        };
        let vs = List(refs.iter().map(|r| r.1.value).collect(), false);
        let value = set!(self, "call ptr @taut_{function}({vs})");
        Ref { roots: refs[0].1.roots.clone(), found: true, ..Ref::of(value) }
    }
    /// Whether the element that a lookup found can stay in its collection while a branch uses it. Nothing in the branch may
    /// give away the collection, which has the slots `roots`, or a value around it.
    fn stays_put(&self, roots: &Slots, cases: &[Case]) -> bool {
        let last = self.last_use.then_some(&self.e.last[..]);
        cases.iter().all(|b| {
            last_use::given_away(self.p, b.body, last).iter().filter_map(|v| self.locals.get(v)).all(|l| match l {
                // Without slots, both can be parts of what a function value captured.
                Loc::Cell(c) => if roots.is_empty() { !c.roots.is_empty() } else { c.roots.apart(roots) },
                _ => true,
            })
        })
    }
    /// Goes to the label of a constructor. `first` is the number of the first one, and each step adds `step`.
    fn select(&mut self, ctors: &[(usize, Label)], missing: Label, ty: &str, id: fn(usize) -> usize, value: impl FnOnce(&mut Self) -> Val) {
        let Some(((_, last), others)) = ctors.split_last() else { return self.jump(missing) };
        if others.iter().all(|c| c.1 == *last) {
            return self.jump(*last);
        }
        let value = value(self);
        let targets: Vec<String> = others.iter().map(|(i, l)| format!("{ty} {}, label %{l}", id(*i))).collect();
        line!(self, "switch {ty} {value}, label %{last} [ {} ]", targets.join(" "));
    }

    /// Runs `body` for each branch. Returns the results with the blocks that they come from.
    fn matching(
        &mut self,
        ind: Name,
        s: Ref,
        cases: Seq<Case>,
        joins: bool,
        borrows: bool,
        mut body: impl FnMut(&mut Self, Id) -> Val,
    ) -> Vec<(Val, Label)> {
        let cases = self.p.cases.get(cases);
        if self.lib.is_built_in(ind) {
            self.e.opaque(ind);
            return vec![];
        }
        let before = self.state();
        let labels: Vec<Label> = cases.iter().map(|_| self.new_label()).collect();
        let missing = self.new_label();
        let target = |ctor: Option<Name>| cases.iter().rposition(|b| Some(b.ctor) == ctor).map(|i| labels[i]);
        let is_word = |s: &Self, v: Var| s.lib.is_word(s.lib.ty(v));
        let lends = |s: &Self, b: &Case| last_use::lends(s.p, b.body, &|v| is_word(s, v));
        let stays = s.found
            && self.e.debug.is_none()
            && !(borrows && cases.iter().any(|b| lends(self, b)))
            && self.stays_put(&s.roots, cases);
        self.next += 1;
        let data = self.lib.data(ind);
        let partial;
        if s.found {
            let (none, some) = (target(self.e.names.find("None")), target(self.e.names.find("Some")));
            partial = none.is_none() || some.is_none();
            let null = set!(self, "icmp eq ptr {}, null", s.value);
            line!(self, "br i1 {null}, label %{}, label %{}", none.unwrap_or(missing), some.unwrap_or(missing));
        } else {
            let (mut words, mut boxes) = (vec![], vec![]);
            let ctors = data.map_or(&[][..], |d| &d.constructors);
            for (i, c) in ctors.iter().enumerate() {
                let to = target(Some(c.name)).unwrap_or(missing);
                if c.fields.is_empty() { &mut words } else { &mut boxes }.push((i, to));
            }
            partial = ctors.iter().any(|c| target(Some(c.name)).is_none());
            let header = |f: &mut Self| {
                let p = set!(f, "inttoptr i64 {} to ptr", s.value);
                let a = f.field(p, 2);
                set!(f, "load i16, ptr {a}")
            };
            let word = |i| 2 * i + 1;
            if boxes.is_empty() {
                self.select(&words, missing, "i64", word, |_| s.value);
            } else if words.is_empty() {
                self.select(&boxes, missing, "i16", |i| i, header);
            } else {
                let (w, b) = (self.new_label(), self.new_label());
                let is_word = set!(self, "trunc i64 {} to i1", s.value);
                line!(self, "br i1 {is_word}, label %{w}, label %{b}");
                self.start(w);
                self.select(&words, missing, "i64", word, |_| s.value);
                self.start(b);
                self.select(&boxes, missing, "i16", |i| i, header);
            }
        }
        let join = self.new_label();
        let mut ends = vec![];
        let mut results = vec![];
        for case in cases {
            self.block(|f| {
                f.start(target(Some(case.ctor)).unwrap_or(missing));
                f.restore(&before);
                f.fields(ind, &s, case, cases.len() == 1, stays);
                let r = body(f, case.body);
                results.push((r, f.label));
                if joins {
                    f.jump(join);
                    ends.push(f.state());
                }
            });
        }
        if partial {
            self.start(missing);
            self.panic("Non-exhaustive match");
        }
        if joins {
            self.start(join);
            self.live.clear();
            ends.iter().for_each(|e| self.revive(&e.live));
            let known = |e: &State, place: Place| e.opened.iter().any(|x| x.0 == place);
            self.opened = before.opened.clone();
            if !self.opened.iter().all(|o| ends.iter().all(|e| known(e, o.0))) {
                Rc::make_mut(&mut self.opened).retain(|o| ends.iter().all(|e| known(e, o.0)));
            }
            self.cleared = ends.first().unwrap_or(&before).cleared.clone();
            if !ends.iter().all(|e| Rc::ptr_eq(&e.cleared, &self.cleared)) {
                Rc::make_mut(&mut self.cleared).retain(|p| ends.iter().all(|e| e.cleared.binary_search(p).is_ok()));
            }
            self.clean = ends.iter().all(|e| e.clean);
            if results.is_empty() {
                self.line("unreachable");
            }
        }
        results
    }
    /// Binds the variables of a branch.
    fn fields(&mut self, ind: Name, s: &Ref, case: &Case, only: bool, stays: bool) {
        let fields = self.p.fields.get(case.fields);
        if fields.iter().all(|f| f.is_none()) {
            return;
        }
        // `p.x` is also a match, whose variable has no name in the source.
        let projection = only && matches!(self.p.get(case.body), Code::Use(v, _) if fields.contains(&Some(v)));
        let rc = Some(ind) == self.lib.rc;
        let mut block = Val::Num(1);
        if !s.found {
            block = set!(self, "inttoptr i64 {} to ptr", s.value);
            if let Some(place) = s.place
                && s.movable
                && !rc
                && let Some(c) = self.lib.data(ind).and_then(|d| d.constructors.iter().find(|c| c.name == case.ctor))
            {
                let opened = Rc::make_mut(&mut self.opened);
                opened.retain(|o| o.0 != place);
                opened.push((place, block, &c.fields));
            }
        }
        for (i, v) in fields.iter().enumerate() {
            let Some(v) = *v else { continue };
            let ty = self.lib.ty(v);
            let detached = s.found || self.p.var(v).detached;
            let address = if s.found { s.value } else { self.field(block, 8 + 8 * i) };
            let plain = ty == Ty::INT && !self.general && (self.exit.is_some() || self.clean);
            let loc = if self.lib.is_word(ty) {
                Loc::Word(self.load(address))
            } else if !detached {
                let place = s.place.filter(|_| !rc).map(|(slot, path)| (slot, self.e.paths.field(path, 0, i as u32)));
                Loc::Cell(Cell { address, roots: s.roots.clone(), movable: s.movable && !rc, place, lent: s.lent })
            } else {
                let value = self.load(address);
                if self.e.debug.is_none() && self.lib.is_float(ty) {
                    Loc::Real(self.load_real(value))
                } else if plain {
                    Loc::Raw(self.within(self.exit.unwrap_or(Label::BAIL), |f| f.unbox(value)))
                } else if s.found && stays {
                    Loc::Cell(Cell { address, roots: s.roots.clone(), movable: false, place: None, lent: true })
                } else {
                    let copy = self.dup(value, ty);
                    Loc::Cell(self.keep(copy, ty))
                }
            };
            if projection {
                self.locals.insert(v, loc);
            } else {
                self.put(v, loc, 0);
            }
        }
    }

    // Functions as values.

    /// Emits the code of a closure. Returns its name, the captures, those that belong to someone else first, how many of
    /// these there are, and the parameters that it only reads.
    fn closure(&mut self, c: Id, f: &Closure) -> (String, Vec<(Var, How)>, usize, i32) {
        let params = self.p.params.get(f.params);
        self.e.check_arity(params.len());
        self.e.counter += 1;
        let name = format!("@c_{}", self.e.counter);
        let is_borrowed = |c: &(Var, How)| c.1 == How::Borrow || self.lib.is_word(self.lib.ty(c.0));
        let (borrowed, owned): (Vec<_>, Vec<_>) = self.p.captures.get(f.captures).iter().copied().partition(is_borrowed);
        let lends = borrowed.len();
        let captures = [borrowed, owned].concat();
        let mut site = self.site.clone();
        if let (Some(s), Some(d)) = (&mut site, &mut self.e.debug) {
            s.at = self.p.at(c).or(self.at);
            s.name.push_str(".fn");
            s.scope = d.function(&s.name, s.at);
        }
        let step = self.e.steps.contains_key(&c.0);
        let mut inner = Fn::new(self.e, site, None);
        inner.last_use = self.last_use;
        for (i, (v, _)) in captures.iter().enumerate() {
            inner.capture(*v, i);
        }
        let mut lent = 0i32;
        for (i, (v, is_lent)) in params.iter().enumerate() {
            let element = i > 0 && step;
            if !inner.lib.is_word(inner.lib.ty(*v)) && (*is_lent || element) {
                lent = lent.wrapping_add(bit(i));
            }
            inner.parameter(*v, Val::Param(i as u32), !is_lent && !element, i, element);
        }
        inner.tail(f.body);
        let text = inner.finish();
        let _ = write!(self.e.functions, "define internal i64 {name}(ptr %self, {}){text}", List::params(params.len()));
        (name, captures, lends, lent)
    }
    /// Writes a closure to its block. Returns the slots that it refers to.
    fn fill(&mut self, p: Val, code: &str, captures: &[(Var, How)], numbers: [usize; 2], lent: i32, flags: u32) -> Slots {
        let mut refs = vec![];
        for (v, how) in captures {
            refs.push(match how {
                How::Borrow => {
                    let l = self.location(*v);
                    self.ref_of(l)
                }
                How::Copy => Ref::of(self.copy(*v)),
                How::Move => Ref::of(self.take(*v)),
            });
        }
        let [borrowed, arity] = numbers;
        line!(self, "store i64 {}, ptr {p}", head(K_CLO, flags, 0, captures.len()));
        line!(self, "store ptr {code}, ptr {}", self.field(p, 8));
        let numbers = lent as i64 | (arity as i64) << 32 | (borrowed as i64) << 48;
        line!(self, "store i64 {numbers}, ptr {}", self.field(p, 16));
        for (i, r) in refs.iter().enumerate() {
            line!(self, "store i64 {}, ptr {}", r.value, self.field(p, 24 + 8 * i));
        }
        refs.iter().fold(Slots::default(), |all, r| all.and(&r.roots))
    }
    fn heap_closure(&mut self, c: Id, f: &Closure) -> Val {
        let (code, captures, _, lent) = self.closure(c, f);
        let arity = f.params.len();
        if captures.is_empty() {
            return self.e.static_function(&code, arity, lent);
        }
        self.clean = false;
        if captures.iter().any(|(v, how)| *how == How::Borrow && !self.lib.is_word(self.lib.ty(*v))) {
            self.e.broken("A function that escapes borrows a value");
        }
        let bytes = 24 + 8 * captures.len();
        let p = set!(self, "call ptr @taut_alloc(i64 {bytes})");
        self.fill(p, &code, &captures, [0, arity], lent, size_class(bytes) << 2);
        set!(self, "ptrtoint ptr {p} to i64")
    }
    fn stack_closure(&mut self, c: Id, f: &Closure) -> Ref {
        let (code, captures, borrowed, lent) = self.closure(c, f);
        self.next += 1;
        let p = Val::Block(self.next);
        let _ = writeln!(self.allocas, "  {p} = alloca [{} x i64], align 8", 3 + captures.len());
        let roots = self.fill(p, &code, &captures, [borrowed, f.params.len()], lent, STACK).and(&Slots::one(FRAME));
        let value = set!(self, "ptrtoint ptr {p} to i64");
        if borrowed == captures.len() {
            return Ref { roots, ..Ref::of(value) };
        }
        let kept = self.keep(value, Ty::ANY);
        Ref { address: Some(kept.address), roots: roots.and(&kept.roots), ..Ref::of(value) }
    }
}

/// The name of an operation in the prelude.
fn operation(op: IntOp) -> &'static str {
    match op {
        IntOp::Neg | IntOp::Sub => "sub",
        IntOp::Add => "add",
        IntOp::Mul => "mul",
        IntOp::Div => "div",
        IntOp::Rem => "rem",
        IntOp::Mod => "mod",
        IntOp::Eq => "eq",
        IntOp::Le => "sle",
        IntOp::Lt => "slt",
    }
}
