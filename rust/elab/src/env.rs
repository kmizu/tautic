//! What is known besides the declarations in the kernel, and errors.

use crate::terms::TypeNames;
use crate::{Elab, Fast, FileId, Name, Span, Term};
use tautic_syntax::source::{NO_FILE, Problem};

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
    fn undo(&mut self, mark: usize) {
        while self.changes.len() > mark {
            match self.changes.pop().unwrap() {
                (name, Some(old)) => self.map.insert(name, old),
                (name, None) => self.map.remove(&name),
            };
        }
    }
}

macro_rules! known {
    (tables { $($(#[$tdoc:meta])* $t:ident: $tt:ty $(, by $tk:ty)?;)* } lists { $($(#[$ldoc:meta])* $l:ident: $lt:ty,)* }) => {
        /// Facts about declarations, besides what the kernel keeps.
        #[derive(Default)]
        pub struct Known {
            $($(#[$tdoc])* pub $t: Table<$tt $(, $tk)?>,)*
            $($(#[$ldoc])* pub $l: Vec<$lt>,)*
        }

        /// A state of the environment to which it can return.
        #[derive(Clone, Copy)]
        pub struct Mark { kernel: usize, $($t: usize,)* $($l: usize,)* }

        impl Elab {
            pub fn mark(&self) -> Mark {
                Mark { kernel: self.k.env.mark(), $($t: self.env.$t.changes.len(),)* $($l: self.env.$l.len(),)* }
            }

            /// Forget everything that was declared since `mark`.
            pub fn undo(&mut self, mark: Mark) {
                self.k.env.undo(mark.kernel);
                $(self.env.$t.undo(mark.$t);)*
                $(self.env.$l.truncate(mark.$l);)*
            }
        }
    };
}

known! {
    tables {
        /// How many type arguments a use may leave out.
        implicit: u32;
        /// For a constructor name the types that have it, the latest last.
        short_ctors: Vec<Name>;
        /// The names in the declaration of a type.
        types: TypeNames;
        /// The fields of a case class.
        records: Vec<Name>;
        traits: ();
        /// Definitions that no program may contain.
        no_extract: ();
        /// How many `requires` clauses a function has.
        preconditions: u32;
        /// The properties for the `ensures` clauses of a function.
        postconditions: Vec<Name>;
        /// The modules that are loaded, with their files.
        modules: crate::FileId;
        /// The method of a type, by the names of both.
        methods: crate::methods::Method, by (Name, Name);
        /// The short names of all methods.
        method_names: ();
        /// The names of all fields.
        field_names: ();
        /// For a type or function in a larger universe, the original and how much larger it is.
        copies: (Name, u32);
        /// The place of a declaration.
        places: Place;
    }
    lists {
        /// Declarations in their order.
        order: Name,
        simp: Name,
        hints: Name,
        givens: Name,
        /// Rules for proofs that a measure gets smaller.
        wf: Name,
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
