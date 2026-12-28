//! What is known besides the declarations in the kernel, and errors.

use crate::image::{Both, Fields, Form, List, Named, Nothing, Number, Unpacker};
use crate::methods::Method;
use crate::terms::TypeNames;
use tautic_kernel::pack::Writer;
use crate::{Elab, Fast, FileId, Name, Span, Term};
use tautic_syntax::source::{NO_FILE, Problem};
use tautic_syntax::tree::Passing;

/// An error, with the types that did not fit where that helps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diag {
    pub problem: Problem,
    pub expected: Option<String>,
    pub found: Option<String>,
    /// By how many universes the expected type is too small for the one that was found.
    pub too_high: u32,
    pub conflict: Option<crate::tasks::Conflict>,
    /// More for programs that read the error, such as a counterexample.
    pub ai: Option<crate::json::Json>,
}

pub type Fail = Box<Diag>;
pub type Res<T> = Result<T, Fail>;

/// The code of a resource limit of the kernel. It ends the whole declaration, not only one attempt.
pub const LIMIT: &str = "K099";

impl Diag {
    pub fn new(code: &'static str, message: impl Into<String>, at: Place) -> Fail {
        let problem = Problem { code, message: message.into(), file: at.file, span: at.span, hint: None, warning: false };
        Box::new(Diag { problem, expected: None, found: None, too_high: 0, conflict: None, ai: None })
    }

    pub fn hint(mut self: Box<Self>, hint: impl Into<String>) -> Fail {
        self.problem.hint = Some(hint.into());
        self
    }

    pub fn is_limit(&self) -> bool {
        self.problem.code == LIMIT
    }
}

impl From<tautic_kernel::Error> for Fail {
    /// For a limit, and where the place is added later.
    fn from(e: tautic_kernel::Error) -> Fail {
        Diag::new(e.code, e.message, Place::NONE)
    }
}

/// A span with its file.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Place {
    pub file: FileId,
    pub span: Span,
}

impl Place {
    pub const NONE: Place = Place { file: NO_FILE, span: Span { start: 0, end: 0 } };
}

/// How a declaration was written.
pub struct Written {
    pub at: Place,
    /// The value parameters of a definition that is no property.
    pub params: Option<Vec<WrittenParam>>,
}

#[derive(Clone, Copy)]
pub struct WrittenParam {
    pub name: Name,
    pub passing: Option<Passing>,
    pub span: Span,
}

/// The answer of an attempt that may fail. A limit is passed on, since no other attempt can succeed after it.
pub fn attempt<T, E: Into<Fail>>(result: Result<T, E>) -> Res<Result<T, Fail>> {
    match result {
        Ok(x) => Ok(Ok(x)),
        Err(e) => {
            let e: Fail = e.into();
            if e.is_limit() { Err(e) } else { Ok(Err(e)) }
        }
    }
}

/// A map whose changes can be taken back.
pub struct Table<V, K = Name> {
    map: Fast<K, V>,
    changes: Vec<(K, Option<V>)>,
}

impl<V, K> Default for Table<V, K> {
    fn default() -> Self {
        Table { map: Default::default(), changes: vec![] }
    }
}

impl<V, K: Copy + Eq + std::hash::Hash> Table<V, K> {
    pub fn get(&self, name: K) -> Option<&V> {
        self.map.get(&name)
    }
    pub fn has(&self, name: K) -> bool {
        self.map.contains_key(&name)
    }
    pub fn set(&mut self, name: K, value: V) {
        let old = self.map.insert(name, value);
        self.changes.push((name, old));
    }
    pub fn iter(&self) -> impl Iterator<Item = (K, &V)> {
        self.map.iter().map(|(n, v)| (*n, v))
    }
    /// The values in the order in which their keys were added.
    pub fn in_order(&self) -> impl Iterator<Item = &V> {
        self.changes.iter().filter(|c| c.1.is_none()).map(|c| &self.map[&c.0])
    }
    /// The keys since `mark`, in the order of their first changes.
    pub(crate) fn since(&self, mark: usize) -> Vec<K> {
        let mut seen = Fast::default();
        let new = self.changes[mark..].iter().map(|c| c.0);
        new.filter(|k| self.has(*k) && seen.insert(*k, ()).is_none()).collect()
    }
    fn undo(&mut self, mark: usize) {
        while self.changes.len() > mark {
            match self.changes.pop().unwrap() {
                (name, Some(old)) => self.map.insert(name, old),
                (name, None) => self.map.remove(&name),
            };
        }
    }
}

fn pack_table<V: Form, K: Form>(e: &mut Elab, w: &mut Writer, table: &Table<V::Value, K::Value>, mark: usize)
where
    K::Value: Copy + Eq + std::hash::Hash,
{
    let new = table.since(mark);
    w.word(new.len() as u32);
    for key in new {
        K::pack(e, w, &key);
        V::pack(e, w, &table.map[&key]);
    }
}

fn unpack_table<V: Form, K: Form>(e: &mut Elab, r: &mut Unpacker, table: impl Fn(&mut Elab) -> &mut Table<V::Value, K::Value>)
where
    K::Value: Copy + Eq + std::hash::Hash,
{
    for _ in 0..r.word() {
        let (key, value) = (K::unpack(e, r), V::unpack(e, r));
        let table = table(e);
        let value = V::after(value, table.get(key));
        table.set(key, value);
    }
}

macro_rules! known {
    (@key) => { Named };
    (@key $form:ty) => { $form };
    (
        tables { $($(#[$tdoc:meta])* $t:ident: $tt:ty as $tform:ty $(, by $tk:ty as $kform:ty)?;)* }
        lists { $($(#[$ldoc:meta])* $l:ident,)* }
        // An image of a module does not have these.
        apart { $($(#[$adoc:meta])* $a:ident: $at:ty;)* }
        findings { $($(#[$fdoc:meta])* $f:ident: $ft:ty,)* }
    ) => {
        /// Facts about declarations, besides what the kernel keeps.
        #[derive(Default)]
        pub struct Known {
            $($(#[$tdoc])* pub $t: Table<$tt $(, $tk)?>,)*
            $($(#[$adoc])* pub $a: Table<$at>,)*
            $($(#[$ldoc])* pub $l: Vec<Name>,)*
            $($(#[$fdoc])* pub $f: Vec<$ft>,)*
        }

        /// A state of the environment to which it can return.
        #[derive(Clone, Copy)]
        pub struct Mark { pub(crate) kernel: usize, $(pub(crate) $t: usize,)* $(pub(crate) $a: usize,)* $($l: usize,)* $($f: usize,)* }

        impl Known {
            /// Whether there is anything new to tell the person since `mark`.
            pub(crate) fn has_findings(&self, mark: Mark) -> bool {
                false $(|| self.$f.len() > mark.$f)*
            }
        }

        impl Elab {
            pub fn mark(&self) -> Mark {
                Mark {
                    kernel: self.k.env.mark(),
                    $($t: self.env.$t.changes.len(),)*
                    $($a: self.env.$a.changes.len(),)*
                    $($l: self.env.$l.len(),)*
                    $($f: self.env.$f.len(),)*
                }
            }

            /// Forget everything that was declared since `mark`.
            pub fn undo(&mut self, mark: Mark) {
                self.k.env.undo(mark.kernel);
                $(self.env.$t.undo(mark.$t);)*
                $(self.env.$a.undo(mark.$a);)*
                $(self.env.$l.truncate(mark.$l);)*
                $(self.env.$f.truncate(mark.$f);)*
            }

            /// Write what was found out about declarations since `mark`.
            pub(crate) fn pack_known(&mut self, w: &mut Writer, mark: Mark) {
                let mut env = std::mem::take(&mut self.env);
                $(pack_table::<$tform, known!(@key $($kform)?)>(self, w, &env.$t, mark.$t);)*
                $(List::<Named>::pack(self, w, &env.$l.split_off(mark.$l));)*
                self.env = env;
            }

            /// Read what [`Elab::pack_known`] has written, except about the declarations in `skipped`.
            pub(crate) fn unpack_known(&mut self, r: &mut Unpacker, skipped: &[Name]) {
                $(unpack_table::<$tform, known!(@key $($kform)?)>(self, r, |e| &mut e.env.$t);)*
                $({
                    let new = List::<Named>::unpack(self, r);
                    self.env.$l.extend(new.into_iter().filter(|n| !skipped.contains(n)));
                })*
            }
        }
    };
}

known! {
    tables {
        /// How many type arguments a use may leave out.
        implicit: u32 as Number;
        /// For a constructor name the types that have it, the latest last.
        short_ctors: Vec<Name> as List<Named>;
        /// The names in the declaration of a type.
        types: TypeNames as Fields;
        /// The fields of a case class.
        records: Vec<Name> as List<Named>;
        traits: () as Nothing;
        /// Definitions that no program may contain.
        no_extract: () as Nothing;
        /// How many `requires` clauses a function has.
        preconditions: u32 as Number;
        /// The properties for the `ensures` clauses of a function.
        postconditions: Vec<Name> as List<Named>;
        /// The method of a type, by the names of both.
        methods: Method as Method, by (Name, Name) as Both<Named, Named>;
        /// The short names of all methods.
        method_names: () as Nothing;
        /// The names of all fields.
        field_names: () as Nothing;
        /// For a type or function in a larger universe, the original and how much larger it is.
        copies: (Name, u32) as Both<Named, Number>;
        /// The place of a declaration.
        places: Place as Place;
        /// How a definition or type was written, which the output needs to know.
        written: Written as Written;
    }
    lists {
        /// Declarations in their order.
        order,
        simp,
        hints,
        givens,
        /// Rules for proofs that a measure gets smaller.
        wf,
    }
    apart {
        /// The modules that are loaded, with their files.
        modules: crate::FileId;
    }
    findings {
        warnings: Diag,
        holes: Hole,
        reports: Report,
    }
}

impl Elab {
    /// Forget the declarations since `mark`, but not what was found out about the program. Copies for larger universes and
    /// `sorry` are made again.
    pub(crate) fn undo_declarations(&mut self, mark: Mark) -> Res<()> {
        let (holes, warnings) = (self.env.holes.split_off(mark.holes), self.env.warnings.split_off(mark.warnings));
        let copies: Vec<(Name, u32)> =
            self.env.copies.changes[mark.copies..].iter().filter_map(|(n, _)| self.env.copies.get(*n).copied()).collect();
        let sorry = self.declared(crate::sym::SORRY);
        self.undo(mark);
        self.env.holes.extend(holes);
        self.env.warnings.extend(warnings);
        if sorry {
            self.declare_sorry()?;
        }
        for (name, by) in copies {
            // One that needs what was forgotten fails again where it is used.
            let _ = self.copy(name, by)?;
        }
        Ok(())
    }
}

/// An open place `?name` in a program.
#[derive(Clone, Debug)]
pub struct Hole {
    pub name: Option<Name>,
    pub at: Place,
    pub ctx: crate::Ctx,
    pub ty: Term,
    /// How many declarations came before the one with the hole.
    pub known: usize,
}

/// What a directive such as `#eval` answers.
#[derive(Clone, Debug)]
pub struct Report {
    pub directive: String,
    pub output: String,
    pub at: Place,
    /// The same for programs that read it, if there is more to say.
    pub data: Option<crate::json::Json>,
}

impl Known {
    pub(crate) fn forget_written(&mut self, mark: Mark) {
        self.written.undo(mark.written);
    }
}
