//! From syntax trees to the declarations that the kernel checks: omitted arguments, patterns, contracts and proofs.
//!
//! The rules are those of `src/main/scala/tautic/elab` and `tactic`. Nothing here is trusted: every
//! declaration ends as a term that the kernel checks from the start.
//!
//! There is one environment, which changes in place. What an attempt has added is taken back with [`Elab::undo`].

pub mod attempts;
pub mod calls;
pub mod check;
pub mod context;
pub mod defs;
pub mod diagnose;
pub mod env;
pub mod errors;
pub mod expr;
pub mod facts;
pub mod foreign;
pub mod forms;
pub mod goals;
pub mod graph;
pub mod image;
pub mod instances;
pub mod json;
pub mod library;
pub mod machine;
pub mod matches;
pub mod metas;
pub mod mistakes;
pub mod model;
pub mod methods;
pub mod numbers;
pub mod pretty;
pub mod records;
pub mod refute;
pub mod rewrite;
pub mod search;
pub mod splits;
pub mod steps;
pub mod suggest;
pub mod tactic;
pub mod tasks;
pub mod trace;
pub mod arith;
pub mod closure;
pub mod integers;
pub mod omega;
pub mod ring;
pub mod to_integers;
pub mod terms;
pub mod unify;
pub mod places;
pub mod universes;
pub mod verify;

pub use context::{Ctx, Entry};
pub use env::{Diag, Fail, Mark, Res};
pub use tautic_kernel::term::{Fast, Level, Name, Names, Tag, Term};
pub use tautic_syntax::{FileId, Span, sym};

use tautic_kernel::Kernel;
use tautic_syntax::Session;
use tautic_syntax::source::Source;
use tautic_syntax::names::Scope;
use tautic_syntax::tree::{ExprId, Tree};

/// Everything that is known while files are checked.
pub struct Elab {
    pub k: Kernel,
    pub contexts: context::Contexts,
    pub metas: metas::Metas,
    pub goals: goals::Goals,
    pub env: env::Known,
    pub sources: Vec<Source>,
    /// The file that is being checked.
    pub file: FileId,
    /// Its syntax. Forms that stand for others add nodes.
    pub tree: Tree,
    pub files: check::Files,
    pub log: check::Log,
    /// What only holds for the file or declaration that is being checked.
    pub now: Now,
    /// What the library declares, for advice.
    pub index: Option<library::Index>,
    /// Whether the text of errors is not needed, because whoever asked will try something else.
    pub quiet: bool,
    pub places: places::Places,
    /// The checked standard library, if it may be used.
    pub library: Option<image::Library>,
    /// The levels of the names in the declaration, if it needs any.
    pub universes: Option<universes::Universes>,
    /// What tactics and holes in the source did, if an editor wants to know.
    pub trace: Option<trace::Trace>,
    /// What the declared properties state, with their types, for searches.
    pub facts: Fast<Name, (Term, std::rc::Rc<Vec<std::rc::Rc<facts::Fact>>>)>,
}

#[derive(Default)]
pub struct Now {
    /// The names that the file can see.
    pub scope: Scope,
    /// The modules behind its imports.
    pub targets: check::Targets,
    /// Functions whose bodies are being read. They are local variables there.
    pub recursive: Vec<Name>,
    /// Whether a hole counts as `sorry`, so that everything after it is checked too.
    pub holes_are_sorry: bool,
    /// The environment before the first declaration that is no import.
    pub base: Option<Mark>,
    /// Whether to leave out `#model_check`, because a command asks its own question about the machine.
    pub skip_model_checks: bool,
    /// Expressions that are read already, with their types. They stand in calls that are made from them.
    pub read: Fast<ExprId, (Term, Term)>,
    /// The types of operands that were only looked at.
    pub looked: Fast<(ExprId, u32), Option<Term>>,
    /// The function with `termination_by` whose body is being read.
    pub measured: Option<calls::Measured>,
}

impl Elab {
    /// Run `f` with an empty environment, on a stack that is large enough for deep terms.
    pub fn run<T: Send>(f: impl FnOnce(&mut Elab) -> T + Send) -> T {
        tautic_kernel::on_stack(|| f(&mut Elab::on_stack()))
    }

    /// An empty environment. It must stay inside the call of `tautic_kernel::on_stack` in which it is made.
    pub fn on_stack() -> Elab {
        let Session { names, sources } = Session::default();
        Elab {
            k: Kernel::on_stack(names),
            contexts: Default::default(),
            metas: Default::default(),
            goals: Default::default(),
            env: Default::default(),
            sources,
            files: Default::default(),
            log: Default::default(),
            index: None,
            file: 0,
            tree: Tree::default(),
            now: Now::default(),
            universes: None,
            trace: None,
            quiet: false,
            places: Default::default(),
            library: None,
            facts: Default::default(),
        }
    }

    /// Read files with the names and sources of this environment.
    pub fn reading<T>(&mut self, f: impl FnOnce(&mut Session) -> T) -> T {
        let (names, sources) = (std::mem::take(&mut self.k.names), std::mem::take(&mut self.sources));
        let mut session = Session { names, sources };
        let result = f(&mut session);
        (self.k.names, self.sources) = (session.names, session.sources);
        result
    }

    /// `span` in the file that is being checked.
    pub fn at(&self, span: Span) -> env::Place {
        env::Place { file: self.file, span }
    }
}
