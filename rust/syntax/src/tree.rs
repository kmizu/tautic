//! Syntax trees. A node names its parts by their numbers in the arrays of [`Tree`].

use crate::show::{Part, Shown};
use crate::{Name, Span};
use num_bigint::BigInt;
use std::marker::PhantomData;

/// A list, stored as neighbours in the array of its type.
pub struct Range<T> {
    pub start: u32,
    pub len: u32,
    of: PhantomData<fn() -> T>,
}

impl<T> Clone for Range<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for Range<T> {}
impl<T> Default for Range<T> {
    fn default() -> Self {
        Range { start: 0, len: 0, of: PhantomData }
    }
}
impl<T> Range<T> {
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

pub trait Stored: Copy {
    fn pool(tree: &Tree) -> &Vec<Self>;
    fn pool_mut(tree: &mut Tree) -> &mut Vec<Self>;
}

macro_rules! tree {
    (ids { $($id:ident $node:ident $nodes:ident $spans:ident)* } lists { $($item:ty = $items:ident)* }) => {
        #[derive(Default)]
        pub struct Tree {
            $(pub $nodes: Vec<$node>, pub $spans: Vec<Span>,)*
            $(pub $items: Vec<$item>,)*
            /// Large numbers.
            pub bigs: Vec<BigInt>,
            /// The declarations of the file, in order.
            pub top: Range<DeclId>,
        }
        $(
            #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
            pub struct $id(pub u32);
            impl std::ops::Index<$id> for Tree {
                type Output = $node;
                fn index(&self, id: $id) -> &$node { &self.$nodes[id.0 as usize] }
            }
            impl Spanned for $id {
                fn span(self, tree: &Tree) -> Span { tree.$spans[self.0 as usize] }
            }
            impl Part for $id {
                fn show(&self, out: &mut Shown) {
                    let tree = out.tree;
                    out.span = Some(self.span(tree));
                    tree[*self].show(out);
                }
                fn walk(&self, tree: &Tree, f: &mut dyn FnMut(ExprId) -> bool) -> bool { $id::visit(*self, tree, f) }
                fn each(&self, _: &Tree, f: &mut dyn FnMut(Node)) { f(Node::$node(*self)) }
                fn inside(&self, tree: &Tree, f: &mut dyn FnMut(Node)) { tree[*self].inside(tree, f) }
            }
        )*
        $(impl Stored for $item {
            fn pool(tree: &Tree) -> &Vec<Self> { &tree.$items }
            fn pool_mut(tree: &mut Tree) -> &mut Vec<Self> { &mut tree.$items }
        })*
    };
}

pub trait Spanned {
    fn span(self, tree: &Tree) -> Span;
}

tree! {
    ids {
        ExprId Expr exprs expr_spans
        PatId Pattern patterns pattern_spans
        TacId Tactic tactics tactic_spans
        DeclId Decl decls decl_spans
    }
    lists {
        ExprId = expr_ids
        PatId = pattern_ids
        TacId = tactic_ids
        DeclId = decl_ids
        Name = names
        ParamBinder = binders
        MatchCase = cases
        CalcStep = steps
        Stmt = stmts
        TacticCaseBranch = branches
        Piece = pieces
        Update = updates
        Range<TacId> = alternatives
        Mark = annotations
        EnumCaseDecl = enum_cases
        EnsuresClause = ensures
        MachineFieldDecl = machine_fields
        MachineActionDecl = machine_actions
    }
}

/// A part of a declaration, for walks that care about what binds names.
#[derive(Clone, Copy)]
pub enum Node {
    Expr(ExprId),
    Pattern(PatId),
    Tactic(TacId),
    Decl(DeclId),
    Binder(ParamBinder),
    Case(MatchCase),
    Stmt(Stmt),
}

impl Node {
    /// Calls `f` for the parts directly inside, in source order.
    pub fn parts(self, tree: &Tree, f: &mut dyn FnMut(Node)) {
        match self {
            Node::Expr(x) => x.inside(tree, f),
            Node::Pattern(x) => x.inside(tree, f),
            Node::Tactic(x) => x.inside(tree, f),
            Node::Decl(x) => x.inside(tree, f),
            Node::Binder(x) => x.inside(tree, f),
            Node::Case(x) => x.inside(tree, f),
            Node::Stmt(x) => x.inside(tree, f),
        }
    }
}

/// The node for a record that is one.
macro_rules! own_node {
    (ParamBinder $x:expr) => { Some(Node::Binder(*$x)) };
    (MatchCase $x:expr) => { Some(Node::Case(*$x)) };
    (Stmt $x:expr) => { Some(Node::Stmt(*$x)) };
    ($other:ident $x:expr) => { None::<Node> };
}

impl ExprId {
    /// Calls `f` for the expression and, as long as it returns false, for those inside, in source order.
    fn visit(self, tree: &Tree, f: &mut dyn FnMut(ExprId) -> bool) -> bool {
        f(self) || tree[self].walk(tree, f)
    }
}
impl PatId {
    fn visit(self, _: &Tree, _: &mut dyn FnMut(ExprId) -> bool) -> bool {
        false
    }
}
impl TacId {
    fn visit(self, tree: &Tree, f: &mut dyn FnMut(ExprId) -> bool) -> bool {
        tree[self].walk(tree, f)
    }
}
impl DeclId {
    fn visit(self, tree: &Tree, f: &mut dyn FnMut(ExprId) -> bool) -> bool {
        tree[self].walk(tree, f)
    }
}

impl Tree {
    pub fn get<T: Stored>(&self, list: Range<T>) -> &[T] {
        &T::pool(self)[list.start as usize..(list.start + list.len) as usize]
    }

    pub fn list<T: Stored>(&mut self, items: &[T]) -> Range<T> {
        let pool = T::pool_mut(self);
        let start = pool.len() as u32;
        pool.extend_from_slice(items);
        Range { start, len: items.len() as u32, of: PhantomData }
    }

    pub fn expr(&mut self, e: Expr, span: Span) -> ExprId {
        self.exprs.push(e);
        self.expr_spans.push(span);
        ExprId(self.exprs.len() as u32 - 1)
    }
    pub fn pattern(&mut self, p: Pattern, span: Span) -> PatId {
        self.patterns.push(p);
        self.pattern_spans.push(span);
        PatId(self.patterns.len() as u32 - 1)
    }
    pub fn tactic(&mut self, t: Tactic, span: Span) -> TacId {
        self.tactics.push(t);
        self.tactic_spans.push(span);
        TacId(self.tactics.len() as u32 - 1)
    }
    pub fn big(&mut self, n: BigInt) -> BigId {
        self.bigs.push(n);
        BigId(self.bigs.len() as u32 - 1)
    }
    pub fn decl(&mut self, d: Decl, span: Span) -> DeclId {
        self.decls.push(d);
        self.decl_spans.push(span);
        DeclId(self.decls.len() as u32 - 1)
    }

    /// Whether `f` holds for an expression in `e`. The first one in source order ends the search.
    pub fn any(&self, e: ExprId, mut f: impl FnMut(ExprId) -> bool) -> bool {
        e.visit(self, &mut f)
    }
}

/// Records and enumerations, with a text form and a walk through the expressions in them.
macro_rules! nodes {
    () => {};
    ($(#[$doc:meta])* enum $E:ident { $($(#[$vdoc:meta])* $V:ident $({ $($f:ident: $t:ty),* })?)* } $($rest:tt)*) => {
        $(#[$doc])*
        #[derive(Clone, Copy)]
        pub enum $E { $($(#[$vdoc])* $V $({ $($f: $t),* })?),* }
        impl $E {
            /// The name of the variant.
            pub fn kind(&self) -> &'static str {
                match self { $($E::$V $({ $($f: _),* })? => stringify!($V)),* }
            }
        }
        impl Part for $E {
            fn show(&self, out: &mut Shown) {
                match self { $($E::$V $({ $($f),* })? => {
                    out.open(stringify!($V));
                    $($(out.part($f);)*)?
                })* }
                out.close();
            }
            #[allow(unused_variables)]
            fn walk(&self, tree: &Tree, f: &mut dyn FnMut(ExprId) -> bool) -> bool {
                match self { $($E::$V $({ $($f: nodes!(@name $f)),* })? => { nodes!(@walk self tree f $E $V $({ $($f)* })?) })* }
            }
            fn each(&self, tree: &Tree, f: &mut dyn FnMut(Node)) {
                match own_node!($E self) {
                    Some(node) => f(node),
                    None => self.inside(tree, f),
                }
            }
            #[allow(unused_variables)]
            fn inside(&self, tree: &Tree, f: &mut dyn FnMut(Node)) {
                match self { $($E::$V $({ $($f),* })? => { $($($f.each(tree, f);)*)? })* }
            }
        }
        nodes! { $($rest)* }
    };
    (@name $f:ident) => { _ };
    (@walk $self:ident $tree:ident $f:ident $E:ident $V:ident) => { false };
    (@walk $self:ident $tree:ident $f:ident $E:ident $V:ident { $($x:ident)* }) => {
        if let $E::$V { $($x),* } = $self { false $(|| $x.walk($tree, $f))* } else { false }
    };
    ($(#[$doc:meta])* struct $S:ident { $($(#[$fdoc:meta])* $f:ident: $t:ty),* $(,)? } $($rest:tt)*) => {
        $(#[$doc])*
        #[derive(Clone, Copy)]
        pub struct $S { $($(#[$fdoc])* pub $f: $t,)* pub span: Span }
        impl Part for $S {
            fn show(&self, out: &mut Shown) {
                out.span = Some(self.span);
                out.open(stringify!($S));
                $(out.part(&self.$f);)*
                out.close();
            }
            fn walk(&self, tree: &Tree, f: &mut dyn FnMut(ExprId) -> bool) -> bool {
                false $(|| self.$f.walk(tree, f))*
            }
            fn each(&self, tree: &Tree, f: &mut dyn FnMut(Node)) {
                match own_node!($S self) {
                    Some(node) => f(node),
                    None => self.inside(tree, f),
                }
            }
            fn inside(&self, tree: &Tree, f: &mut dyn FnMut(Node)) {
                $(self.$f.each(tree, f);)*
            }
        }
        nodes! { $($rest)* }
    };
}

/// How a parameter is passed at run time, as written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Passing {
    Own,
    Borrow,
    Once,
    OwnOnce,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    Or, And, OrElse, AndAlso, Same, Differ, Equal, Unequal, Less, LessEq, More, MoreEq, Cons, Append,
    Add, Sub, Mul, Div, Mod, Not, Complement,
}

impl Op {
    pub fn text(self) -> &'static str {
        use Op::*;
        match self {
            Or => "\\/",
            And => "/\\",
            OrElse => "||",
            AndAlso => "&&",
            Same => "===",
            Differ => "!==",
            Equal => "==",
            Unequal => "!=",
            Less => "<",
            LessEq => "<=",
            More => ">",
            MoreEq => ">=",
            Cons => "::",
            Append => "++",
            Add => "+",
            Sub => "-",
            Mul => "*",
            Div => "/",
            Mod => "%",
            Not => "!",
            Complement => "~",
        }
    }
}

/// A place in `Tree::bigs`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BigId(pub u32);

/// A part of `s"..."`.
#[derive(Clone, Copy)]
pub enum Piece {
    Text(Name),
    Value(ExprId),
}

/// `field = value` in `.copy(...)`.
#[derive(Clone, Copy)]
pub struct Update {
    pub field: Name,
    pub value: ExprId,
}

#[derive(Clone, Copy)]
pub enum Selector {
    Wildcard,
    Single(Name),
    Multiple(Range<Name>),
}

nodes! {
    enum Expr {
        Sort { prop: bool, level: i32 }
        Var { name: Name }
        IntLit { value: i32 }
        ZLit { value: BigId }
        /// Without a suffix, and too large for `IntLit`. It is a `BigInt`, unless a `BigUInt` is expected.
        LargeLit { value: BigId }
        StrLit { value: Name }
        InterpStr { parts: Range<Piece> }
        RecordCopy { receiver: ExprId, updates: Range<Update> }
        BoolLit { value: bool }
        ListLit { elements: Range<ExprId> }
        Calc { first: ExprId, steps: Range<CalcStep> }
        Hole { name: Option<Name> }
        Sorry
        Select { receiver: ExprId, member: Name }
        TypeApp { callee: ExprId, args: Range<ExprId> }
        /// `f(using a, b)`
        Using { callee: ExprId, values: Range<ExprId> }
        Call { callee: ExprId, args: Range<ExprId> }
        UnaryOp { op: Op, operand: ExprId }
        BinaryOp { op: Op, left: ExprId, right: ExprId }
        /// `(x: A) => b`. It is a function type where a type is expected, or always if `pi`.
        Arrow { params: Range<ParamBinder>, body: ExprId, pi: bool }
        Exists { params: Range<ParamBinder>, body: ExprId }
        Refinement { binder: Name, base: ExprId, predicate: ExprId }
        EffectType { result: ExprId, effects: Range<ExprId> }
        Block { stmts: Range<Stmt>, result: ExprId }
        If { condition: ExprId, yes: ExprId, no: ExprId }
        Match { scrutinee: ExprId, motive: Option<ExprId>, cases: Range<MatchCase> }
        TacticBlock { tactics: Range<TacId> }
        Ascribe { expr: ExprId, ty: ExprId }
    }

    enum Pattern {
        Wildcard
        Var { name: Name }
        Ctor { qualifier: Option<Name>, name: Name, args: Range<PatId> }
        BigUIntLit { value: i32 }
        ZLit { value: BigId }
        StrLit { value: Name }
        BoolLit { value: bool }
        Cons { head: PatId, tail: PatId }
        ListLit { elements: Range<PatId> }
    }

    enum Tactic {
        Intro { names: Range<Name> }
        Exact { term: ExprId }
        Apply { term: ExprId }
        /// Solve the goal with a term whose holes become goals.
        Refine { term: ExprId }
        Refl
        Symmetry
        Trans { middle: ExprId }
        /// The target is `*` for all hypotheses.
        Rewrite { rules: Range<ExprId>, reverse: bool, target: Option<Name> }
        Congr
        Induction { target: ExprId, cases: Range<TacticCaseBranch> }
        Cases { target: ExprId, eq: Option<Name>, cases: Range<TacticCaseBranch> }
        ByCases { cond: ExprId, eq: Option<Name>, cases: Range<TacticCaseBranch> }
        Obtain { binders: Range<Name>, source: ExprId }
        Revert { names: Range<Name> }
        Rename { from: Name, to: Name }
        Exfalso
        Subst { hypothesis: ExprId }
        Specialize { hypothesis: Name, args: Range<ExprId> }
        Split
        LeftBranch
        RightBranch
        ExistsWitness { witness: ExprId }
        Contradiction
        Discriminate { hypothesis: Option<ExprId> }
        Injection { hypothesis: ExprId, names: Range<Name> }
        Have { name: Name, ty: ExprId, proof: Range<TacId> }
        Unfold { name: Name }
        Simp { rules: Range<ExprId>, hypotheses: bool, target: Option<Name> }
        Arith
        /// `written` is false where the elaborator runs the tactic by itself.
        Omega { written: bool }
        CongruenceClosure
        Tauto
        Trivial
        Auto { depth: Option<i32> }
        AutoCases { depth: Option<i32> }
        AutoVerify { lemmas: Range<ExprId>, depth: Option<i32> }
        SmartInduction { target: ExprId }
        Decide
        Assumption
        Try { body: Range<TacId> }
        Repeat { body: Range<TacId>, steps: Option<i32> }
        AllGoals { body: Range<TacId> }
        First { branches: Range<Range<TacId>> }
        SeqAll { first: TacId, after: TacId }
        Block { stmts: Range<TacId> }
        Sorry
        Hole { name: Option<Name> }
    }

    enum Decl {
        ModuleDecl { name: Name, declarations: Range<DeclId> }
        ImportDecl { module: Name, selector: Selector, alias: Option<Name> }
        EnumDecl {
            annotations: Range<Mark>, name: Name, type_params: Range<ParamBinder>, index_params: Range<ParamBinder>,
            sort: Option<ExprId>, cases: Range<EnumCaseDecl>
        }
        CaseClassDecl {
            annotations: Range<Mark>, name: Name, type_params: Range<ParamBinder>, fields: Range<ParamBinder>,
            sort: Option<ExprId>
        }
        DefDecl { def: Def }
        MutualDecl { declarations: Range<DeclId> }
        /// Types that refer to each other.
        MutualTypes { declarations: Range<DeclId> }
        ValDecl { annotations: Range<Mark>, name: Name, ty: Option<ExprId>, value: ExprId }
        AxiomDecl {
            annotations: Range<Mark>, name: Name, type_params: Range<ParamBinder>, value_params: Range<ParamBinder>,
            ty: ExprId
        }
        MachineDecl {
            annotations: Range<Mark>, name: Name, fields: Range<MachineFieldDecl>, invariants: Range<ExprId>,
            actions: Range<MachineActionDecl>
        }
        DirectiveDecl { name: Name, target: ExprId }
    }

    struct Def {
        annotations: Range<Mark>,
        name: Name,
        type_params: Range<ParamBinder>,
        value_params: Range<ParamBinder>,
        result: Option<ExprId>,
        body: ExprId,
        property: bool,
        partial: bool,
        termination_by: Option<ExprId>,
        decreasing_by: Option<Range<TacId>>,
        requires: Range<ExprId>,
        ensures: Range<EnsuresClause>,
        anonymous: bool,
    }

    /// `@name(args)`
    struct Mark { name: Name, args: Range<ExprId> }
    struct ParamBinder { name: Name, ty: Option<ExprId>, bare: bool, passing: Option<Passing> }
    struct EnumCaseDecl { name: Name, fields: Range<ParamBinder>, result: Option<ExprId> }
    struct MachineFieldDecl { name: Name, ty: ExprId, init: ExprId }
    struct MachineActionDecl { name: Name, params: Range<ParamBinder>, body: ExprId }
    struct EnsuresClause { result: Name, predicate: ExprId, proof: Option<ExprId> }
    struct MatchCase { pattern: PatId, body: ExprId, guard: Option<ExprId> }
    struct CalcStep { rhs: ExprId, proof: ExprId }
    struct TacticCaseBranch { ctor: Name, binders: Range<Name>, body: Range<TacId> }

    enum Stmt {
        LocalVal { name: Name, ty: Option<ExprId>, value: ExprId, span: Span }
        AssertStmt { prop: ExprId, proof: Option<ExprId>, span: Span }
        ExprStmt { expr: ExprId }
    }
}

impl ParamBinder {
    pub fn new(name: Name, ty: Option<ExprId>, span: Span) -> ParamBinder {
        ParamBinder { name, ty, bare: false, passing: None, span }
    }
}
