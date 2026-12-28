//! Operators, equations and the other forms with a meaning of their own.

use crate::metas::Store;
use crate::methods::of_operator;
use crate::records::Head;
use crate::terms::View;
use crate::{Ctx, Diag, Elab, Name, Res, Span, Term, sym};
use tautic_kernel::term::op;
use tautic_syntax::tree::{CalcStep, Expr, ExprId, Op, Piece, Update};

/// An operator on numbers: the functions for `BigUInt` and `Float64`, and the operation for `BigInt`.
struct Numeric {
    big_uint: Name,
    float: Name,
    int: u32,
    /// Whether the sides change places.
    flip: bool,
    /// Whether the answer is negated.
    invert: bool,
}

fn numeric(o: Op) -> Option<Numeric> {
    let of = |big_uint, float, int, flip, invert| Some(Numeric { big_uint, float, int, flip, invert });
    match o {
        Op::Add => of(sym::ADD, sym::FLOAT_ADD, op::ADD, false, false),
        Op::Sub => of(sym::SUB, sym::FLOAT_SUB, op::SUB, false, false),
        Op::Mul => of(sym::MUL, sym::FLOAT_MUL, op::MUL, false, false),
        Op::Equal => of(sym::BEQ, sym::FLOAT_EQUALS, op::EQ, false, false),
        Op::Unequal => of(sym::BEQ, sym::FLOAT_EQUALS, op::EQ, false, true),
        Op::LessEq => of(sym::BLE, sym::FLOAT_AT_MOST, op::LE, false, false),
        Op::Less => of(sym::BLT, sym::FLOAT_LESS, op::LT, false, false),
        Op::MoreEq => of(sym::BLE, sym::FLOAT_AT_MOST, op::LE, true, false),
        Op::More => of(sym::BLT, sym::FLOAT_LESS, op::LT, true, false),
        _ => None,
    }
}

impl Elab {
    pub(crate) fn unary(&mut self, s: &mut Store, ctx: Ctx, o: Op, operand: ExprId, span: Span) -> Res<(Term, Term)> {
        let int = self.k.terms.int_type();
        let node = self.tree[operand];
        match o {
            Op::Not => self.call_function(s, ctx, sym::NOT_BOOL, &[operand], span),
            Op::Complement => {
                let t = self.elaborate_type(s, ctx, operand)?;
                Ok((self.negation(t, span)?, self.sort(0)))
            }
            _ => match node {
                Expr::IntLit { value } => Ok((self.int(&-num_bigint::BigInt::from(value)), int)),
                Expr::ZLit { value } | Expr::LargeLit { value } => {
                    let value = -&self.tree.bigs[value.0 as usize];
                    Ok((self.int(&value), int))
                }
                _ if self.is_float(ctx, operand)? => self.call_function(s, ctx, sym::FLOAT_NEGATE, &[operand], span),
                _ => {
                    let t = self.check_expr(s, ctx, operand, int)?;
                    Ok((self.k.terms.op(op::NEG, &[t]), int))
                }
            },
        }
    }

    fn call_function(&mut self, s: &mut Store, ctx: Ctx, name: Name, args: &[ExprId], span: Span) -> Res<(Term, Term)> {
        let function = self.var_expr(name, span);
        self.call(s, ctx, function, args, span, None, None)
    }

    pub(crate) fn binary(&mut self, s: &mut Store, ctx: Ctx, o: Op, left: ExprId, right: ExprId, span: Span) -> Res<(Term, Term)> {
        if let Some(name) = of_operator(o)
            && self.env.method_names.has(name)
            && let Some(ty) = self.operand_type(ctx, left)?
            && self.env.methods.has((ty, name))
        {
            let method = self.select_expr(left, name, span);
            let call = self.call_expr(method, &[right], span);
            return self.infer_expr(s, ctx, call);
        }
        let (int, text) = (self.k.terms.int_type(), self.k.terms.str_type());
        match o {
            Op::Same => Ok((self.equation(s, ctx, left, right, span)?, self.sort(0))),
            Op::Differ => {
                let t = self.equation(s, ctx, left, right, span)?;
                Ok((self.negation(t, span)?, self.sort(0)))
            }
            Op::And | Op::Or => Ok((self.connective(s, ctx, o, left, right, span)?, self.sort(0))),
            Op::AndAlso => self.call_function(s, ctx, sym::AND_BOOL, &[left, right], span),
            Op::OrElse => self.call_function(s, ctx, sym::OR_BOOL, &[left, right], span),
            Op::Cons => {
                let cons = self.ctor_expr(sym::LIST, sym::CONS, span);
                self.call(s, ctx, cons, &[left, right], span, None, None)
            }
            Op::Add if self.is_text(ctx, left)? => {
                let joined = self.tree.expr(Expr::BinaryOp { op: Op::Append, left, right }, span);
                self.infer_expr(s, ctx, joined)
            }
            Op::Append => {
                if self.is_text(ctx, left)? || self.is_text(ctx, right)? {
                    let args = [self.check_expr(s, ctx, left, text)?, self.check_expr(s, ctx, right, text)?];
                    return Ok((self.k.terms.op(op::CONCAT, &args), text));
                }
                self.call_function(s, ctx, sym::APPEND, &[left, right], span)
            }
            Op::Div if self.is_float(ctx, left)? || self.is_float(ctx, right)? => {
                self.call_function(s, ctx, sym::FLOAT_DIV, &[left, right], span)
            }
            Op::Div | Op::Mod => {
                let args = [self.check_expr(s, ctx, left, int)?, self.check_expr(s, ctx, right, int)?];
                Ok((self.k.terms.op(if o == Op::Div { op::DIV } else { op::REM }, &args), int))
            }
            Op::Equal | Op::Unequal if self.is_text(ctx, left)? || self.is_text(ctx, right)? => {
                self.require(sym::BOOL, span)?;
                if o == Op::Unequal {
                    self.require(sym::NOT_BOOL, span)?;
                }
                let args = [self.check_expr(s, ctx, left, text)?, self.check_expr(s, ctx, right, text)?];
                let answer = self.k.terms.op(op::STR_EQ, &args);
                Ok(self.answer(answer, o == Op::Unequal))
            }
            _ => self.numeric(s, ctx, numeric(o).expect("an operator on numbers"), left, right, span),
        }
    }

    /// A value of type `Bool`, or its opposite.
    fn answer(&mut self, t: Term, invert: bool) -> (Term, Term) {
        let t = if invert { self.const_apps(sym::NOT_BOOL, &[t]) } else { t };
        (t, self.ind(sym::BOOL))
    }

    fn numeric(&mut self, s: &mut Store, ctx: Ctx, o: Numeric, left: ExprId, right: ExprId, span: Span) -> Res<(Term, Term)> {
        let sides = if o.flip { [right, left] } else { [left, right] };
        let float = self.is_float(ctx, left)? || self.is_float(ctx, right)?;
        let bare = self.is_bare_number(left) && self.is_bare_number(right);
        if !float && (bare || self.is_int(ctx, left)? || self.is_int(ctx, right)?) {
            let int = self.k.terms.int_type();
            let args = [self.check_expr(s, ctx, sides[0], int)?, self.check_expr(s, ctx, sides[1], int)?];
            if o.invert {
                self.require(sym::NOT_BOOL, span)?;
            }
            let t = self.k.terms.op(o.int, &args);
            return Ok(if op::signature(o.int).unwrap().1 == op::Ty::Bool { self.answer(t, o.invert) } else { (t, int) });
        }
        let function = if float { o.float } else { o.big_uint };
        if o.invert {
            let inner = self.call_name(function, &sides, span, span);
            return self.call_function(s, ctx, sym::NOT_BOOL, &[inner], span);
        }
        self.call_function(s, ctx, function, &sides, span)
    }

    // What the operands are. The answers are kept, since each operator around an operand asks again.

    fn operand_head(&mut self, ctx: Ctx, e: ExprId) -> Res<Head> {
        match self.look(ctx, e)? {
            Some(ty) => self.head(ctx, ty),
            None => Ok(Head::Other),
        }
    }

    /// The name of the type of an operand. The left side of a nested operator decides.
    fn operand_type(&mut self, ctx: Ctx, e: ExprId) -> Res<Option<Name>> {
        match self.tree[e] {
            Expr::IntLit { .. } | Expr::LargeLit { .. } | Expr::ZLit { .. } | Expr::StrLit { .. } => Ok(None),
            Expr::BinaryOp { op, left, .. } => {
                let Some(name) = of_operator(op) else { return Ok(None) };
                Ok(self.operand_type(ctx, left)?.and_then(|ty| self.method_result(ty, name)))
            }
            _ => match self.look(ctx, e)? {
                Some(ty) => self.type_name(ctx, ty),
                None => Ok(None),
            },
        }
    }

    pub(crate) fn is_text(&mut self, ctx: Ctx, e: ExprId) -> Res<bool> {
        match self.tree[e] {
            Expr::StrLit { .. } | Expr::InterpStr { .. } => Ok(true),
            Expr::IntLit { .. } | Expr::LargeLit { .. } | Expr::ZLit { .. } => Ok(false),
            Expr::BinaryOp { op: Op::Add, left, .. } => self.is_text(ctx, left),
            _ => Ok(self.operand_head(ctx, e)? == Head::Str),
        }
    }

    fn is_int(&mut self, ctx: Ctx, e: ExprId) -> Res<bool> {
        match self.tree[e] {
            Expr::ZLit { .. } | Expr::UnaryOp { op: Op::Sub, .. } => Ok(true),
            // The other side decides.
            Expr::IntLit { .. } | Expr::LargeLit { .. } => Ok(false),
            Expr::BinaryOp { op: Op::Add | Op::Sub | Op::Mul, left, right } => Ok(self.is_int(ctx, left)? || self.is_int(ctx, right)?),
            _ => Ok(self.operand_head(ctx, e)? == Head::Int),
        }
    }

    /// Whether `e` is a `Float64` of the module `Float`. This costs nothing in files that do not import it.
    fn is_float(&mut self, ctx: Ctx, e: ExprId) -> Res<bool> {
        let functions =
            [sym::FLOAT_ADD, sym::FLOAT_SUB, sym::FLOAT_MUL, sym::FLOAT_EQUALS, sym::FLOAT_AT_MOST, sym::FLOAT_LESS];
        if !functions.iter().all(|&f| self.declared(f)) {
            return Ok(false);
        }
        match self.tree[e] {
            Expr::Call { callee, .. } if matches!(self.tree[callee], Expr::Var { name: sym::FLOAT_DECIMAL }) => Ok(true),
            Expr::IntLit { .. } | Expr::LargeLit { .. } | Expr::ZLit { .. } | Expr::StrLit { .. } => Ok(false),
            // Both sides have the same type, so one that is easy to see saves the work for the other.
            Expr::BinaryOp { op: Op::Add | Op::Sub | Op::Mul | Op::Div, left, right } => {
                Ok(self.is_float(ctx, left)? || self.is_float(ctx, right)?)
            }
            Expr::BinaryOp { .. } => Ok(false),
            Expr::UnaryOp { op: Op::Sub, operand } => self.is_float(ctx, operand),
            _ => Ok(self.operand_head(ctx, e)? == Head::Ind(sym::FLOAT64)),
        }
    }

    // Conditions as facts.

    /// `if` where the branches need what the condition says. Each gets the proof `_if_eq_n`.
    pub(crate) fn if_with_facts(&mut self, s: &mut Store, ctx: Ctx, condition: ExprId, yes: ExprId, no: ExprId, expected: Term) -> Res<Term> {
        let depth = self.depth(ctx);
        let bool = self.ind(sym::BOOL);
        let condition = self.check_expr(s, ctx, condition, bool)?;
        let condition = self.zonk(condition, depth);
        let fact = self.name(&format!("_if_eq_{depth}"));
        let wanted = self.shift(expected, 1);
        let mut branches = vec![];
        for (value, body) in [(sym::TRUE, yes), (sym::FALSE, no)] {
            let answer = self.ctor(sym::BOOL, value);
            let known = self.ind_apps(sym::EQ, &[bool, condition, answer]);
            let inner = self.push(ctx, fact, known);
            let body = self.check_expr(s, inner, body, wanted)?;
            branches.push((value, vec![], self.lam(fact, known, body)));
        }
        let args = [bool, self.shift(condition, 1), self.var(0)];
        let (domain, result) = (self.ind_apps(sym::EQ, &args), self.shift(expected, 2));
        let [bound, scrut] = ["_ifEq", "_ifScrut"].map(|n| self.name(n));
        let body = self.pi(bound, domain, result);
        let motive = self.lam(scrut, bool, body);
        let term = self.match_(sym::BOOL, &[], motive, condition, &branches);
        let refl = self.ctor_apps(sym::EQ, sym::REFL_CTOR, &[bool, condition]);
        Ok(self.app(term, refl))
    }

    // Equations.

    /// From `proof: from === to` in `ty` and a proof of `goal(from)`, one of `goal(to)`. `goal` is a term under the variable
    /// for the right side.
    pub(crate) fn transport(&mut self, eq: Name, ty: Term, from: Term, goal: Term, proof: Term, at_from: Term) -> Term {
        let args = [self.shift(ty, 1), self.shift(from, 1), self.var(0)];
        let domain = self.ind_apps(eq, &args);
        let goal = self.shift(goal, 1);
        let [y, q] = ["_y", "_q"].map(|n| self.name(n));
        let inner = self.lam(q, domain, goal);
        let motive = self.lam(y, ty, inner);
        self.match_(eq, &[ty, from], motive, proof, &[(sym::REFL_CTOR, vec![], at_from)])
    }

    /// The proof of `x === z` from those of `x === y` and `y === z`.
    pub(crate) fn chain(&mut self, eq: Name, ty: Term, [x, y]: [Term; 2], first: Term, second: Term) -> Term {
        let args = [self.shift(ty, 1), self.shift(x, 1), self.var(0)];
        let goal = self.ind_apps(eq, &args);
        self.transport(eq, ty, y, goal, second, first)
    }

    /// `calc { a === b by … === c by … }`
    pub(crate) fn calc(&mut self, s: &mut Store, ctx: Ctx, first: ExprId, steps: &[CalcStep], span: Span) -> Res<(Term, Term)> {
        self.require(sym::EQ, span)?;
        let (start, ty) = self.infer_expr(s, ctx, first)?;
        let ty = self.zonk(ty, self.depth(ctx));
        let head = self.type_operator(ctx, sym::EQ, span, ty);
        let View::Ind(eq) = self.view(head) else { unreachable!("an equality is a type") };
        let (mut current, mut proof) = (start, None);
        for step in steps {
            let next = self.check_expr(s, ctx, step.rhs, ty)?;
            let goal = self.apps(head, &[ty, current, next]);
            let own = self.check_expr(s, ctx, step.proof, goal)?;
            proof = Some(match proof {
                None => own,
                Some(before) => self.chain(eq, ty, [start, current], before, own),
            });
            current = next;
        }
        Ok((proof.expect("the parser wants a step"), self.apps(head, &[ty, start, current])))
    }

    fn read_equation(&mut self, s: &mut Store, ctx: Ctx, e: ExprId, helper: &str) -> Res<(Term, Name, [Term; 3])> {
        let (term, found) = self.infer_expr(s, ctx, e)?;
        let found = self.zonk(found, self.depth(ctx));
        match self.as_equation(ctx, found)? {
            Some((eq, parts)) => Ok((term, eq, parts)),
            None => {
                let message = format!("'{helper}' expects an equality proof ('a === b'), found '{}'", self.show(found, ctx));
                self.fail("E059", message, self.span(e))
            }
        }
    }

    pub(crate) fn symmetry(&mut self, s: &mut Store, ctx: Ctx, equation: ExprId, span: Span) -> Res<(Term, Term)> {
        self.require(sym::EQ, span)?;
        let (proof, eq, [ty, left, right]) = self.read_equation(s, ctx, equation, "sym")?;
        let args = [self.shift(ty, 1), self.var(0), self.shift(left, 1)];
        let goal = self.ind_apps(eq, &args);
        let refl = self.ctor_apps(eq, sym::REFL_CTOR, &[ty, left]);
        Ok((self.transport(eq, ty, left, goal, proof, refl), self.ind_apps(eq, &[ty, right, left])))
    }

    pub(crate) fn transitivity(&mut self, s: &mut Store, ctx: Ctx, first: ExprId, second: ExprId, span: Span) -> Res<(Term, Term)> {
        self.require(sym::EQ, span)?;
        let (first, eq, [ty, x, y]) = self.read_equation(s, ctx, first, "trans")?;
        let (second, _, [ty2, y2, z]) = self.read_equation(s, ctx, second, "trans")?;
        for (what, a, b) in [("type", ty, ty2), ("middle-term", y, y2)] {
            if let Err(why) = self.unify(s, ctx, a, b, false)? {
                return self.fail("E059", format!("'trans' {what} mismatch: {}", self.why(&why)), span);
            }
        }
        let [ty, x, y, z] = [ty, x, y, z].map(|t| self.zonk(t, self.depth(ctx)));
        Ok((self.chain(eq, ty, [x, y], first, second), self.ind_apps(eq, &[ty, x, z])))
    }

    pub(crate) fn congruence(&mut self, s: &mut Store, ctx: Ctx, function: ExprId, equation: ExprId, span: Span) -> Res<(Term, Term)> {
        self.require(sym::EQ, span)?;
        let depth = self.depth(ctx);
        let (proof, eq, [ty, left, right]) = self.read_equation(s, ctx, equation, "cong")?;
        let result = self.fresh_type(s, depth, "congCodomain");
        let (inner, x) = (self.shift(result, 1), self.name("_x"));
        let wanted = self.pi(x, ty, inner);
        let function = self.check_expr(s, ctx, function, wanted)?;
        let (function, result) = (self.zonk(function, depth), self.zonk(result, depth));
        let own = self.equality(ctx, result)?;
        let (at_left, at_right) = (self.app(function, left), self.app(function, right));
        let (f, v) = (self.shift(function, 1), self.var(0));
        let args = [self.shift(result, 1), self.shift(at_left, 1), self.app(f, v)];
        let goal = self.ind_apps(own, &args);
        let refl = self.ctor_apps(own, sym::REFL_CTOR, &[result, at_left]);
        Ok((self.transport(eq, ty, left, goal, proof, refl), self.ind_apps(own, &[result, at_left, at_right])))
    }

    // Text and records.

    /// `s"…$x…"`
    pub(crate) fn interpolation(&mut self, s: &mut Store, ctx: Ctx, pieces: &[Piece]) -> Res<(Term, Term)> {
        let text = self.k.terms.str_type();
        let mut whole = None;
        for &piece in pieces {
            let part = match piece {
                Piece::Text(t) => self.k.terms.str(t),
                Piece::Value(e) => {
                    let (value, ty) = self.infer_expr(s, ctx, e)?;
                    let ty = self.zonk(ty, self.depth(ctx));
                    self.as_text(ctx, value, ty, self.span(e))?
                }
            };
            whole = Some(match whole {
                None => part,
                Some(before) => self.k.terms.op(op::CONCAT, &[before, part]),
            });
        }
        Ok((whole.unwrap_or_else(|| self.k.terms.str(sym::EMPTY)), text))
    }

    fn as_text(&mut self, ctx: Ctx, value: Term, ty: Term, at: Span) -> Res<Term> {
        let head = self.head(ctx, ty)?;
        let number = match head {
            Head::Str => return Ok(value),
            Head::Int => value,
            Head::Ind(sym::BIG_UINT) if self.def(sym::BIG_UINT_TO_BIG_INT).is_some() => {
                self.const_apps(sym::BIG_UINT_TO_BIG_INT, &[value])
            }
            Head::Ind(sym::BOOL) => {
                let (bool, text, name) = (self.ind(sym::BOOL), self.k.terms.str_type(), self.name("_b"));
                let motive = self.lam(name, bool, text);
                let branches = [(sym::TRUE, "true"), (sym::FALSE, "false")].map(|(c, t)| {
                    let t = self.name(t);
                    (c, vec![], self.k.terms.str(t))
                });
                return Ok(self.match_(sym::BOOL, &[], motive, value, &branches));
            }
            Head::Ind(ind @ (sym::INT32 | sym::INT64 | sym::UINT32 | sym::UINT64)) if self.env.records.has(ind) => {
                let fields = self.env.records.get(ind).unwrap().clone();
                let (own, int, name) = (self.ind(ind), self.k.terms.int_type(), self.name("_m"));
                let motive = self.lam(name, own, int);
                let ctor = self.data(ind).ctors[0].name;
                let first = self.var(fields.len() as u32 - 1);
                self.match_(ind, &[], motive, value, &[(ctor, fields, first)])
            }
            _ => {
                let message = format!(
                    "Cannot interpolate expression of type '{}' in s\"...\" (supported: String, BigInt, BigUInt, Bool, \
                     Int32/Int64/UInt32/UInt64)",
                    self.show(ty, ctx)
                );
                let mut error = Diag::new("E074", message, self.at(at));
                if head == Head::Ind(sym::BIG_UINT) {
                    error = error.hint("Add 'import BigUInt.*' to turn a BigUInt into text");
                }
                return Err(error);
            }
        };
        Ok(self.k.terms.op(op::FROM_INT, &[number]))
    }

    /// `receiver.copy(field = value)`
    pub(crate) fn record_copy(&mut self, s: &mut Store, ctx: Ctx, receiver: ExprId, updates: &[Update], span: Span) -> Res<(Term, Term)> {
        let (_, ty) = self.infer_expr(s, ctx, receiver)?;
        let ty = self.zonk(ty, self.depth(ctx));
        let record = match self.head(ctx, ty)? {
            Head::Ind(name) if self.env.records.has(name) => name,
            _ => {
                let normal = self.normalize(ctx, ty)?;
                let message = format!("'.copy(...)' requires a case class record type, found '{}'", self.show(normal, ctx));
                return self.fail("E073", message, span);
            }
        };
        let fields = self.env.records.get(record).unwrap().clone();
        let list = |names: Vec<Name>| names.into_iter().map(|n| self.text(n)).collect::<Vec<_>>().join(", ");
        let unknown: Vec<Name> = updates.iter().map(|u| u.field).filter(|f| !fields.contains(f)).collect();
        if !unknown.is_empty() {
            let (name, unknown, all) = (self.text(record), list(unknown), list(fields));
            return self.fail("E073", format!("Unknown field(s) in '{name}.copy(...)': {unknown} (available: {all})"), span);
        }
        let mut args = vec![];
        for f in fields {
            let update = updates.iter().rev().find(|u| u.field == f);
            args.push(update.map_or_else(|| self.select_expr(receiver, f, span), |u| u.value));
        }
        let mut params = self.args_of(ctx, ty)?;
        params.truncate(self.data(record).params.len());
        let (ctor, ty) = self.ctor_with(record, 0, &params);
        self.apply_args(s, ctx, ctor, ty, &args, None)
    }
}
