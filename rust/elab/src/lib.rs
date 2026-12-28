//! From syntax trees to the declarations that the kernel checks: omitted arguments, patterns, contracts and proofs.
//!
//! The rules are those of `src/main/scala/tautic/elab` and `tactic`. Nothing here is trusted: every
//! declaration ends as a term that the kernel checks from the start.
//!
//! There is one environment, which changes in place. What an attempt has added is taken back with [`Elab::undo`].

pub mod context;
pub mod env;
pub mod expr;
pub mod goals;
pub mod metas;
pub mod pretty;
pub mod tactic;
pub mod terms;
pub mod unify;

pub use context::{Ctx, Entry};
pub use env::{Diag, Fail, Mark, Res};
pub use tautic_kernel::term::{Fast, Level, Name, Names, Tag, Term};
pub use tautic_syntax::{FileId, Span, sym};

use tautic_kernel::Kernel;
use tautic_syntax::Session;
use tautic_syntax::source::Source;
use tautic_syntax::tree::Tree;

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
}

impl Elab {
    /// Run `f` with an empty environment, on a stack that is large enough for deep terms.
    pub fn run<T: Send>(f: impl FnOnce(&mut Elab) -> T + Send) -> T {
        tautic_kernel::on_stack(|| {
            let Session { names, sources } = Session::default();
            f(&mut Elab {
                k: Kernel::on_stack(names),
                contexts: Default::default(),
                metas: Default::default(),
                goals: Default::default(),
                env: Default::default(),
                sources,
                file: 0,
                tree: Tree::default(),
            })
        })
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
