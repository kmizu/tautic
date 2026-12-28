//! What the text of an instruction refers to.

use std::fmt::{Display, Formatter, Result};

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Val {
    /// The result of an instruction.
    Tmp(u32),
    /// The address of a stack slot.
    Slot(u32),
    /// The address of an array of arguments.
    Array(u32),
    /// The address of a closure on the stack.
    Block(u32),
    /// The address of a pointer for the debugger.
    View(u32),
    Param(u32),
    /// A parameter as a plain number.
    Plain(u32),
    /// A parameter as the bits of a `double`.
    Bits(u32),
    Num(i64),
    Bool(bool),
    /// The bits of a `double`.
    Real(u64),
    /// A constant: the kind and the number in its name.
    Global(char, u32),
    /// The block of the closure whose code this is.
    Itself,
    /// Where the result belongs.
    Dest,
}

impl Display for Val {
    fn fmt(&self, f: &mut Formatter) -> Result {
        match *self {
            Val::Tmp(n) => write!(f, "%t{n}"),
            Val::Slot(n) => write!(f, "%s{n}"),
            Val::Array(n) => write!(f, "%r{n}"),
            Val::Block(n) => write!(f, "%k{n}"),
            Val::View(n) => write!(f, "%v{n}"),
            Val::Param(n) => write!(f, "%a{n}"),
            Val::Plain(n) => write!(f, "%n{n}"),
            Val::Bits(n) => write!(f, "%b{n}"),
            Val::Num(n) => write!(f, "{n}"),
            Val::Bool(b) => write!(f, "{b}"),
            Val::Real(bits) => write!(f, "0x{bits:016X}"),
            Val::Global(kind, n) => write!(f, "ptrtoint (ptr @{kind}{n} to i64)"),
            Val::Itself => f.write_str("%self"),
            Val::Dest => f.write_str("%dest"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Label(pub u32);

impl Label {
    pub const START: Label = Label(u32::MAX);
    /// The block that starts over in the general version.
    pub const BAIL: Label = Label(u32::MAX - 1);
}

impl Display for Label {
    fn fmt(&self, f: &mut Formatter) -> Result {
        match *self {
            Label::START => f.write_str("start"),
            Label::BAIL => f.write_str("bail"),
            Label(n) => write!(f, "l{n}"),
        }
    }
}

/// Arguments of a call, all of them words. With the flag, the address of the result follows.
pub struct List(pub Vec<Val>, pub bool);

impl List {
    pub fn params(n: usize) -> List {
        List((0..n as u32).map(Val::Param).collect(), false)
    }
    pub fn dest(self, dest: bool) -> List {
        List(self.0, dest)
    }
}

impl Display for List {
    fn fmt(&self, f: &mut Formatter) -> Result {
        for (i, v) in self.0.iter().enumerate() {
            write!(f, "{}i64 {v}", if i > 0 { ", " } else { "" })?;
        }
        if self.1 {
            f.write_str(if self.0.is_empty() { "ptr %dest" } else { ", ptr %dest" })?;
        }
        Ok(())
    }
}
