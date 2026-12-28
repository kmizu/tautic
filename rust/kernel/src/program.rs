//! Running a program that was checked before. Nothing here has a part in checking.

use crate::env::{Decl, Def};
use crate::eval::{Cell, NONE, Scope, V, Val};
use crate::term::{Name, Names, Term, Terms};
use crate::{Kernel, Res};
use num_bigint::BigInt;
use std::rc::Rc;

/// Everything that a program needs to run, also on another thread.
#[derive(Clone)]
pub struct Program {
    pub names: Names,
    pub terms: Terms,
    pub defs: Vec<(Name, Def)>,
    pub root: Term,
    pub natives: Vec<Native>,
}

/// Computes a definition in another way. The definition takes over if there is no answer.
#[derive(Clone, Copy)]
pub struct Native {
    pub name: Name,
    pub compute: fn(&mut Kernel, Name, &[Val]) -> Res<Option<Val>>,
}

/// How many values there can be before those without use are dropped.
const FEW: usize = 1 << 21;

impl Kernel {
    /// A kernel that only runs `program`. It must be made in the call of [`crate::on_stack`] in which it is used.
    pub fn running(program: Program) -> (Kernel, Term) {
        let mut k = Kernel::on_stack(program.names);
        k.terms = program.terms;
        k.natives = program.natives;
        for (name, d) in program.defs {
            k.env.insert(name, (Rc::new(Decl::Def(d)), Rc::new(vec![])));
        }
        k.heap.reset();
        (k, program.root)
    }

    /// What a native computes for the first `arity` values from position `base` of the stack.
    pub(crate) fn native(&mut self, name: Name, base: usize, arity: usize) -> Res<Option<Val>> {
        let Some(native) = self.natives.iter().find(|n| n.name == name).copied() else { return Ok(None) };
        let args = self.heap.stack[base..base + arity].to_vec();
        (native.compute)(self, name, &args)
    }

    pub fn text_value(&mut self, s: &str) -> Val {
        self.string(s)
    }

    pub fn int_value(&mut self, n: &BigInt) -> Val {
        self.int(n)
    }

    pub fn bool_value(&mut self, b: bool) -> Val {
        self.bool(b)
    }

    /// The integer in a cell that holds one.
    pub fn as_int(&self, c: Cell) -> Option<BigInt> {
        matches!(c.tag, V::Int | V::BigInt).then(|| self.big(c))
    }

    /// Drops the values that `roots` do not need, once there are many.
    pub fn tidy(&mut self, roots: &mut [Val], limit: &mut usize) {
        if self.heap.cells.len() < FEW.max(*limit) {
            return;
        }
        let mut new = Moved {
            cells: Vec::new(),
            args: Vec::new(),
            scopes: vec![self.heap.scopes[0]],
            cell_at: vec![NONE; self.heap.cells.len()],
            scope_at: vec![NONE; self.heap.scopes.len()],
        };
        new.scope_at[0] = 0;
        for v in roots {
            *v = new.value(self, *v);
        }
        // What was moved still refers to the old places, until its turn comes.
        let (mut cell, mut scope) = (0, 1);
        while cell < new.cells.len() || scope < new.scopes.len() {
            if cell < new.cells.len() {
                let moved = new.parts(self, new.cells[cell]);
                new.cells[cell] = moved;
                cell += 1;
            } else {
                let (value, ty, outer) = new.scopes[scope];
                let moved = (new.value(self, value), new.value(self, ty), new.scope(self, outer));
                new.scopes[scope] = moved;
                scope += 1;
            }
        }
        (self.heap.cells, self.heap.args, self.heap.scopes) = (new.cells, new.args, new.scopes);
        self.heap.stack.clear();
        // The tables of closed terms are about values that may be gone.
        self.heap.question += 1;
        *limit = 2 * self.heap.cells.len();
    }
}

struct Moved {
    cells: Vec<Cell>,
    args: Vec<u32>,
    scopes: Vec<(Val, Val, Scope)>,
    /// The new places of what was moved.
    cell_at: Vec<u32>,
    scope_at: Vec<u32>,
}

impl Moved {
    fn value(&mut self, k: &Kernel, v: Val) -> Val {
        if v.0 == NONE {
            return v;
        }
        let v = k.follow(v);
        let at = &mut self.cell_at[v.0 as usize];
        if *at == NONE {
            *at = self.cells.len() as u32;
            self.cells.push(k.heap.cell(v));
        }
        Val(*at)
    }

    fn scope(&mut self, k: &Kernel, s: Scope) -> Scope {
        let at = &mut self.scope_at[s as usize];
        if *at == NONE {
            *at = self.scopes.len() as u32;
            self.scopes.push(k.heap.scopes[s as usize]);
        }
        *at
    }

    fn list(&mut self, k: &Kernel, start: u32, len: usize) -> u32 {
        let new = self.args.len() as u32;
        for i in 0..len {
            let v = self.value(k, Val(k.heap.args[start as usize + i]));
            self.args.push(v.0);
        }
        new
    }

    fn parts(&mut self, k: &Kernel, mut c: Cell) -> Cell {
        match c.tag {
            V::Pi | V::Lam => {
                c.a = self.value(k, Val(c.a)).0;
                c.b = self.scope(k, c.b);
                // `c` is a term.
                return c;
            }
            V::Fix | V::Mutual | V::Farkas | V::Match | V::Delayed => c.b = self.scope(k, c.b),
            V::Op => c.a = self.list(k, c.a, (c.b >> 8) as usize),
            V::Done => unreachable!("`value` follows it"),
            V::Sort | V::Ind | V::Ctor | V::IntType | V::Int | V::BigInt | V::StrType | V::Str | V::Var | V::Const => {}
        }
        if c.len > 0 {
            c.c = self.list(k, c.c, c.len as usize);
        }
        c
    }
}
