//! What the parts before this one know about a program, besides its code.

use crate::At;
use tautic_kernel::term::{Fast, Name};

/// How a function receives an argument.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Passing {
    Copy,
    Borrow,
    Own,
    /// A function that is called at most once.
    Once,
    /// A function that is kept, and then called at most once.
    OwnOnce,
}

impl Passing {
    pub fn word(self) -> &'static str {
        match self {
            Passing::Copy => "copy",
            Passing::Borrow => "borrow",
            Passing::Own => "own",
            Passing::Once => "once",
            Passing::OwnOnce => "own once",
        }
    }
}

/// A parameter in the source, with the way of passing that is written there.
#[derive(Clone, Copy, Debug)]
pub struct Param {
    pub def: Name,
    pub name: Name,
    pub passing: Option<Passing>,
    pub at: At,
}

pub type Set = Fast<Name, ()>;

#[derive(Clone, Default)]
pub struct Facts {
    /// Types that were declared as a `trait`.
    pub traits: Set,
    /// Where each definition and type is.
    pub sites: Fast<Name, At>,
    /// The parameters of all definitions that are not properties, in the order of the sources.
    pub params: Vec<Param>,
    /// Definitions that other files cannot name.
    pub unexported: Set,
    /// Definitions that a backend may replace, although their meaning is that of the source.
    pub fast: Set,
    /// Whether `BigUInt` is the one of the library, so that it can be an integer.
    pub numbers: bool,
    /// The same for the divisions of WellFounded.taut.
    pub divisions: bool,
}

impl Facts {
    /// The elaborator puts the body of a definition with `termination_by` into a helper, whose name ends in `_wf`.
    pub fn site(&self, names: &tautic_kernel::term::Names, def: Name) -> At {
        let at = |n: Name| self.sites.get(&n).copied();
        at(def).or_else(|| at(names.find(names.get(def).strip_suffix("_wf")?)?)).unwrap_or_default()
    }
}
