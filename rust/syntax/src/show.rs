//! A text form of syntax trees. The Scala side of `trace` writes the same.

use crate::tree::*;
use crate::{FileId, Name, Session, Span};
use std::fmt::Write;

pub struct Shown<'a> {
    pub session: &'a Session,
    pub file: FileId,
    pub tree: &'a Tree,
    pub text: String,
    /// The place of the node that is opened next.
    pub(crate) span: Option<Span>,
    /// The depth of a string with escapes around this. The Scala parser shifts the places in it.
    hidden: Option<u32>,
    depth: u32,
}

pub(crate) trait Part {
    fn show(&self, out: &mut Shown);
    fn walk(&self, _: &Tree, _: &mut dyn FnMut(ExprId) -> bool) -> bool {
        false
    }
    /// Calls `f` for this, if it is a node, or else for the nodes directly inside.
    fn each(&self, tree: &Tree, f: &mut dyn FnMut(Node)) {
        self.inside(tree, f);
    }
    fn inside(&self, _: &Tree, _: &mut dyn FnMut(Node)) {}
}

pub fn declaration(session: &Session, file: FileId, tree: &Tree, decl: DeclId) -> String {
    let mut out = Shown { session, file, tree, text: String::new(), span: None, hidden: None, depth: 0 };
    decl.show(&mut out);
    out.text
}

impl Shown<'_> {
    pub(crate) fn open(&mut self, name: &str) {
        self.text.push_str(name);
        self.depth += 1;
        if let Some(span) = self.span.take() {
            self.place(span);
            let text = &self.session.sources[self.file as usize].text;
            if name == "InterpStr" && self.hidden.is_none() && text[span.start as usize..span.end as usize].contains('\\') {
                self.hidden = Some(self.depth);
            }
        }
        self.text.push('(');
    }

    fn place(&mut self, span: Span) {
        if self.hidden.is_some() {
            self.text.push('@');
        } else {
            let source = &self.session.sources[self.file as usize];
            let _ = write!(self.text, "@{}-{}", source.offset(span.start), source.offset(span.end));
        }
    }

    pub(crate) fn part(&mut self, p: &(impl Part + ?Sized)) {
        p.show(self);
        self.text.push(' ');
    }

    pub(crate) fn close(&mut self) {
        self.text.push(')');
        if self.hidden == Some(self.depth) {
            self.hidden = None;
        }
        self.depth -= 1;
    }

    fn quoted(&mut self, s: &str) {
        let _ = write!(self.text, "\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n"));
    }
}

macro_rules! plain {
    ($($t:ty)*) => { $(impl Part for $t {
        fn show(&self, out: &mut Shown) {
            let _ = write!(out.text, "{self}");
        }
    })* };
}
plain!(bool i32);

impl Part for Name {
    fn show(&self, out: &mut Shown) {
        out.quoted(out.session.names.get(*self));
    }
}
impl Part for Span {
    fn show(&self, out: &mut Shown) {
        out.place(*self);
    }
}
impl Part for BigId {
    fn show(&self, out: &mut Shown) {
        let _ = write!(out.text, "{}", out.tree.bigs[self.0 as usize]);
    }
}
impl Part for Op {
    fn show(&self, out: &mut Shown) {
        out.quoted(self.text());
    }
}
impl Part for Passing {
    fn show(&self, out: &mut Shown) {
        out.quoted(match self {
            Passing::Own => "own",
            Passing::Borrow => "borrow",
            Passing::Once => "once",
            Passing::OwnOnce => "own once",
        });
    }
}
impl Part for Selector {
    fn show(&self, out: &mut Shown) {
        match self {
            Selector::Wildcard => out.text.push('*'),
            Selector::Single(n) => n.show(out),
            Selector::Multiple(ns) => ns.show(out),
        }
    }
}
impl Part for Update {
    fn show(&self, out: &mut Shown) {
        out.text.push('(');
        out.part(&self.field);
        out.part(&self.value);
        out.text.push(')');
    }
    fn walk(&self, tree: &Tree, f: &mut dyn FnMut(ExprId) -> bool) -> bool {
        self.value.walk(tree, f)
    }
    fn inside(&self, tree: &Tree, f: &mut dyn FnMut(Node)) {
        self.value.each(tree, f);
    }
}
impl Part for Piece {
    fn show(&self, out: &mut Shown) {
        match self {
            Piece::Text(n) => n.show(out),
            Piece::Value(e) => e.show(out),
        }
    }
    fn walk(&self, tree: &Tree, f: &mut dyn FnMut(ExprId) -> bool) -> bool {
        matches!(self, Piece::Value(e) if e.walk(tree, f))
    }
    fn inside(&self, tree: &Tree, f: &mut dyn FnMut(Node)) {
        if let Piece::Value(e) = self {
            e.each(tree, f);
        }
    }
}
impl<T: Part> Part for Option<T> {
    fn show(&self, out: &mut Shown) {
        match self {
            None => out.text.push('~'),
            Some(x) => x.show(out),
        }
    }
    fn walk(&self, tree: &Tree, f: &mut dyn FnMut(ExprId) -> bool) -> bool {
        self.as_ref().is_some_and(|x| x.walk(tree, f))
    }
    fn inside(&self, tree: &Tree, f: &mut dyn FnMut(Node)) {
        if let Some(x) = self {
            x.each(tree, f);
        }
    }
}
impl<T: Part + Stored> Part for Range<T> {
    fn show(&self, out: &mut Shown) {
        out.text.push('[');
        for x in out.tree.get(*self) {
            out.part(x);
        }
        out.text.push(']');
    }
    fn walk(&self, tree: &Tree, f: &mut dyn FnMut(ExprId) -> bool) -> bool {
        tree.get(*self).iter().any(|x| x.walk(tree, f))
    }
    fn inside(&self, tree: &Tree, f: &mut dyn FnMut(Node)) {
        tree.get(*self).iter().for_each(|x| x.each(tree, f));
    }
}
