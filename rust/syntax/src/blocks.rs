//! Blocks and the forms that are read into calls of library functions: `do`, jobs, parallel tasks and regions.

use crate::lexer::Kind::*;
use crate::parser::{Bound, Parser};
use crate::source::Span;
use crate::tree::*;
use crate::{Name, Res, sym};

/// A statement that a later one can use.
#[derive(Clone, Copy)]
enum Item {
    Stmt(Stmt, Span),
    Pair { pattern: PatId, value: ExprId, span: Span },
    Expr(ExprId),
}

enum DoStep {
    Bind { name: Name, ty: Option<ExprId>, action: ExprId, span: Span },
    Let { name: Name, ty: Option<ExprId>, value: ExprId, span: Span },
    Pair { pattern: PatId, value: ExprId, span: Span },
    Early { condition: Option<ExprId>, result: ExprId, span: Span },
    Action { action: ExprId, span: Span },
}

/// `yield value`, or `if (condition) yield value` for the rest of the block.
struct Exit {
    condition: Option<ExprId>,
    value: ExprId,
    at: Span,
}

enum JobStep {
    Early { condition: ExprId, value: ExprId, at: Span },
    Let { name: Name, value: ExprId, at: Span },
    Operation { binding: Option<Name>, name: Name, args: Vec<ExprId>, at: Span },
}

enum RegionStep {
    Read { index: ExprId, param: ParamBinder, at: Span },
    Write { index: ExprId, value: ExprId, at: Span },
    Swap { from: ExprId, to: ExprId, at: Span },
    Let { stmt: Stmt, at: Span },
}

/// One of the tasks that run in parallel. `each` makes one for every element of a list.
struct Child {
    label: ExprId,
    job: ExprId,
    each: Option<(ParamBinder, ExprId)>,
}

/// `limit = 2, dir = "out", onComplete = f`
struct Options {
    limit: ExprId,
    dir: Option<ExprId>,
    on_complete: Option<ExprId>,
}

impl Parser<'_> {
    /// `val (a, b)`, after `val`, as a pattern that spans `at`.
    fn pair_names(&mut self) -> Res<[PatId; 2]> {
        self.expect(LParen, "'(' in pair destructuring")?;
        let slot = |p: &mut Self, label| {
            let (name, at) = p.ident(label)?;
            Ok::<_, Box<crate::Problem>>(p.tree.pattern(if name == sym::WILD { Pattern::Wildcard } else { Pattern::Var { name } }, at))
        };
        let first = slot(self, "first variable in pair destructuring")?;
        self.expect(Comma, "',' in pair destructuring 'val (a, b) = ...'")?;
        let second = slot(self, "second variable in pair destructuring")?;
        self.expect(RParen, "')' in pair destructuring")?;
        Ok([first, second])
    }

    fn pair_pattern(&mut self, names: [PatId; 2], at: Span) -> PatId {
        let args = self.tree.list(&names);
        self.tree.pattern(Pattern::Ctor { qualifier: Some(sym::PAIR), name: sym::MK, args }, at)
    }

    /// `value match { case Pair.Mk(a, b) => rest }`
    fn match_pair(&mut self, pattern: PatId, value: ExprId, rest: ExprId, span: Span) -> ExprId {
        let span = span.to(self.at(rest));
        let cases = self.tree.list(&[MatchCase { pattern, body: rest, guard: None, span }]);
        self.tree.expr(Expr::Match { scrutinee: value, motive: None, cases }, span)
    }

    fn let_(&mut self, name: Name, ty: Option<ExprId>, value: ExprId, span: Span, rest: ExprId) -> ExprId {
        let stmts = self.tree.list(&[Stmt::LocalVal { name, ty, value, span }]);
        let at = span.to(self.at(rest));
        self.tree.expr(Expr::Block { stmts, result: rest }, at)
    }

    /// Whether `{ x: T | P }` is next, a type and not a block.
    fn at_refinement(&self) -> bool {
        if self.kind() != Ident || self.ahead(1).kind != Colon {
            return false;
        }
        let mut depth = 0;
        for i in 2.. {
            match self.ahead(i).kind {
                LParen | LBracket | LBrace => depth += 1,
                RParen | RBracket => depth -= 1,
                RBrace if depth == 0 => return false,
                RBrace => depth -= 1,
                Pipe if depth == 0 => return true,
                Eof => return false,
                _ => (),
            }
        }
        false
    }

    pub(crate) fn block(&mut self) -> Res<ExprId> {
        let start = self.expect(LBrace, "'{'")?;
        if !self.at_refinement() {
            return self.block_contents(start);
        }
        let (binder, _) = self.ident("refinement binder name")?;
        self.expect(Colon, "':' in refinement type")?;
        let base = self.expr()?;
        self.expect(Pipe, "'|' in refinement type")?;
        let predicate = self.expr()?;
        let end = self.expect(RBrace, "'}' to close refinement type")?;
        Ok(self.tree.expr(Expr::Refinement { binder, base, predicate }, start.to(end)))
    }

    /// The rest of a block after its brace, or after the parameters of `{ x => ... }`.
    pub(crate) fn block_contents(&mut self, start: Span) -> Res<ExprId> {
        let mut items = Vec::new();
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            items.push(self.block_item()?);
            self.skip_semis();
        }
        let span = start.to(self.expect(RBrace, "'}'")?);
        let (what, at) = match items.pop() {
            None => return self.fail("P013", "Empty block expression '{}' is not allowed", span),
            Some(Item::Expr(e)) => return Ok(self.nest(&items, e, span)),
            Some(Item::Stmt(Stmt::AssertStmt { .. }, at)) => ("an 'assert' statement", at),
            Some(Item::Stmt(_, at)) => ("a 'val' binding", at),
            Some(Item::Pair { span, .. }) => ("a 'val' destructuring", span),
        };
        self.fail("P014", format!("Block must end with a result expression, not {what}"), at)
    }

    /// The items around the result, from the last to the first. A pair begins a block of its own.
    fn nest(&mut self, items: &[Item], mut result: ExprId, span: Span) -> ExprId {
        let mut end = items.len();
        while end > 0 {
            if let Item::Pair { pattern, value, span } = items[end - 1] {
                result = self.match_pair(pattern, value, result, span);
                end -= 1;
                continue;
            }
            let start = items[..end].iter().rposition(|i| matches!(i, Item::Pair { .. })).map_or(0, |i| i + 1);
            let stmts: Vec<_> = items[start..end]
                .iter()
                .map(|i| match *i {
                    Item::Stmt(s, _) => s,
                    Item::Expr(expr) => Stmt::ExprStmt { expr },
                    Item::Pair { .. } => unreachable!("between two pairs"),
                })
                .collect();
            let stmts = self.tree.list(&stmts);
            result = self.tree.expr(Expr::Block { stmts, result }, span);
            end = start;
        }
        result
    }

    fn block_item(&mut self) -> Res<Item> {
        let start = self.span();
        if self.eat(KwVal) {
            if self.kind() == LParen {
                let names = self.pair_names()?;
                self.expect(Eq, "'=' after pair destructuring")?;
                let value = self.expr()?;
                let span = start.to(self.at(value));
                return Ok(Item::Pair { pattern: self.pair_pattern(names, span), value, span });
            }
            let (name, _) = self.ident("local val name")?;
            let ty = self.optional_type()?;
            self.expect(Eq, "'=' in local val")?;
            let value = self.expr()?;
            let span = start.to(self.at(value));
            return Ok(Item::Stmt(Stmt::LocalVal { name, ty, value, span }, span));
        }
        if self.is(sym::ASSERT) && self.ahead(1).kind == LParen {
            self.advance();
            self.advance();
            let prop = self.expr()?;
            let close = self.expect(RParen, "')' after assert condition")?;
            let proof = self.optional_proof()?;
            let span = start.to(proof.map_or(close, |p| self.at(p)));
            return Ok(Item::Stmt(Stmt::AssertStmt { prop, proof, span }, span));
        }
        self.expr().map(Item::Expr)
    }

    // `do { x <- a; b }` becomes `bind(a, x => b)`.

    pub(crate) fn do_block(&mut self) -> Res<ExprId> {
        self.do_depth += 1;
        let e = self.do_body();
        self.do_depth -= 1;
        e
    }

    fn pure(&mut self, value: ExprId, at: Span) -> ExprId {
        let whole = at.to(self.at(value));
        self.call_name(sym::PURE, at, &[value], whole)
    }

    fn do_body(&mut self) -> Res<ExprId> {
        let start = self.advance().span;
        self.expect(LBrace, "'{' after 'do'")?;
        let mut steps = Vec::new();
        let mut final_yield = false;
        let mut fallback = None;
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            let at = self.span();
            if self.kind() == Ident && self.ahead(1).kind == LeftArrow {
                let name = self.advance().global;
                self.advance();
                let action = self.expr()?;
                steps.push(DoStep::Bind { name, ty: None, action, span: at.to(self.at(action)) });
            } else if self.eat(KwVal) {
                steps.push(self.do_val(at)?);
            } else {
                match self.exit(false)? {
                    Some(Exit { condition: Some(condition), value, at }) => {
                        let result = self.pure(value, at);
                        steps.push(DoStep::Early { condition: Some(condition), result, span: at.to(self.at(value)) });
                    }
                    Some(Exit { condition: None, value, at }) => {
                        let span = at.to(self.at(value));
                        self.skip_semis();
                        if self.kind() == RBrace {
                            final_yield = true;
                            let action = self.pure(value, at);
                            steps.push(DoStep::Action { action, span });
                        } else {
                            // The steps after it are checked but never run.
                            let name = self.numbered("$yield", at);
                            let kept = self.var(name, at);
                            steps.push(DoStep::Let { name, ty: None, value, span });
                            let result = self.pure(kept, at);
                            steps.push(DoStep::Early { condition: None, result, span: at });
                            fallback = Some(kept);
                        }
                    }
                    None => {
                        let action = self.expr()?;
                        steps.push(DoStep::Action { action, span: self.at(action) });
                    }
                }
            }
            self.skip_semis();
        }
        let end = self.expect(RBrace, "'}' closing 'do' block")?;
        if self.at_yield() && (!final_yield || self.do_depth == 1) {
            if final_yield {
                return self.fail("P077", "A block ending in yield already has a result", self.span());
            }
            let at = self.advance().span;
            let value = self.expr()?;
            let action = self.pure(value, at);
            steps.push(DoStep::Action { action, span: at.to(self.at(value)) });
        } else if let Some(kept) = fallback.filter(|_| !final_yield) {
            let action = self.pure(kept, self.at(kept));
            steps.push(DoStep::Action { action, span: end });
        }
        let mut result = match steps.pop() {
            None => return self.fail("P020", "'do' block cannot be empty", start.to(end)),
            Some(DoStep::Action { action, .. }) => action,
            Some(DoStep::Early { span, .. }) => return self.fail("P077", "Add a result for the path where the yield condition is false", span),
            Some(DoStep::Bind { span, .. } | DoStep::Let { span, .. } | DoStep::Pair { span, .. }) => {
                return self.fail("P021", "Last statement in 'do' block must be an expression (not a 'val' binding)", span);
            }
        };
        for (i, step) in steps.iter().enumerate().rev() {
            result = self.do_step(i, step, result);
        }
        Ok(result)
    }

    /// The rest of `val x <- a`, `val x = a` or `val (x, y) = a`.
    fn do_val(&mut self, start: Span) -> Res<DoStep> {
        if self.kind() == LParen {
            let names = self.pair_names()?;
            self.expect(Eq, "'=' after pair destructuring in 'do' block")?;
            let value = self.expr()?;
            let span = start.to(self.at(value));
            return Ok(DoStep::Pair { pattern: self.pair_pattern(names, span), value, span });
        }
        let (name, _) = self.ident("variable name in 'do' block")?;
        let ty = self.optional_type()?;
        if self.eat(LeftArrow) {
            let action = self.expr()?;
            return Ok(DoStep::Bind { name, ty, action, span: start.to(self.at(action)) });
        }
        self.expect(Eq, "'<-' or '=' after 'val' in 'do' block")?;
        let value = self.expr()?;
        Ok(DoStep::Let { name, ty, value, span: start.to(self.at(value)) })
    }

    /// Step number `i` of a `do` block, with the expression for the steps after it.
    fn do_step(&mut self, i: usize, step: &DoStep, rest: ExprId) -> ExprId {
        let bind = |p: &mut Self, name, ty, action, span: Span| {
            let whole = span.to(p.at(rest));
            let next = p.lambda(ParamBinder::new(name, ty, span), rest, whole);
            p.call_name(sym::BIND, span, &[action, next], whole)
        };
        match *step {
            DoStep::Bind { name, ty, action, span } => {
                let name = if name == sym::WILD { self.names.id(&format!("_doBind{i}")) } else { name };
                bind(self, name, ty, action, span)
            }
            DoStep::Action { action, span } => {
                let name = self.names.id(&format!("_doIgnored{i}"));
                bind(self, name, None, action, span)
            }
            DoStep::Let { name, ty, value, span } => {
                let name = if name == sym::WILD { self.names.id(&format!("_doLet{i}")) } else { name };
                self.let_(name, ty, value, span, rest)
            }
            DoStep::Pair { pattern, value, span } => self.match_pair(pattern, value, rest, span),
            DoStep::Early { condition: Some(condition), result, span } => {
                self.tree.expr(Expr::If { condition, yes: result, no: rest }, span.to(self.at(rest)))
            }
            // `if (true)` would put the impossible `true === false` into the scope of the unreachable steps.
            DoStep::Early { condition: None, result, span } => {
                let scrutinee = self.tree.expr(Expr::BoolLit { value: true }, span);
                let cases = [(true, result), (false, rest)].map(|(value, body)| {
                    let pattern = self.tree.pattern(Pattern::BoolLit { value }, span);
                    MatchCase { pattern, body, guard: None, span: self.at(body) }
                });
                let cases = self.tree.list(&cases);
                self.tree.expr(Expr::Match { scrutinee, motive: None, cases }, span.to(self.at(rest)))
            }
        }
    }

    fn at_yield(&self) -> bool {
        let next = self.ahead(1);
        self.is(sym::YIELD)
            && !matches!(next.kind, RBrace | Semi | LeftArrow)
            && (next.kind != LParen || self.span().end < next.span.start)
    }

    /// `yield a`, `if (c) yield a` or `if (c) yield a else yield b`. Other uses of `if` are left alone.
    fn exit(&mut self, job: bool) -> Res<Option<Exit>> {
        let saved = self.position;
        let at = self.span();
        if self.at_yield() || (job && self.is(sym::YIELD)) {
            return Ok(Some(Exit { condition: None, value: self.exit_branch()?, at }));
        }
        if !self.eat(KwIf) {
            return Ok(None);
        }
        self.expect(LParen, "'(' after 'if'")?;
        let condition = self.expr()?;
        self.expect(RParen, "')' after if condition")?;
        if !self.at_yield() && !(self.kind() == LBrace && self.ahead(1).is(sym::YIELD)) {
            self.position = saved;
            return Ok(None);
        }
        let yes = self.exit_branch()?;
        if !self.eat(KwElse) {
            return Ok(Some(Exit { condition: Some(condition), value: yes, at }));
        }
        let no = self.exit_branch()?;
        let value = self.tree.expr(Expr::If { condition, yes, no }, at.to(self.at(no)));
        Ok(Some(Exit { condition: None, value, at }))
    }

    fn exit_branch(&mut self) -> Res<ExprId> {
        let braces = self.eat(LBrace);
        if braces {
            self.skip_semis();
        }
        self.expect_word(sym::YIELD, "'yield' in an exit branch")?;
        let value = self.expr()?;
        if braces {
            self.skip_semis();
            self.expect(RBrace, "'}' after yield")?;
        }
        Ok(value)
    }

    // Jobs, whose types tell which files they read and write.

    pub(crate) fn job(&mut self, start: Span) -> Res<ExprId> {
        self.expect(LBrace, "'{' before task steps")?;
        let mut steps = Vec::new();
        let (mut bound, mut fixed) = (Bound::default(), Bound::default());
        let mut started = false;
        let mut result = None;
        let mut fallback = None;
        let mut failing = false;
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            if self.is(sym::FAIL) {
                self.advance();
                result = Some(self.expr()?);
                failing = true;
                self.skip_semis();
                if self.kind() != RBrace {
                    return self.fail("P071", "fail must end the job", self.span());
                }
                continue;
            }
            match self.exit(true)? {
                Some(Exit { condition: Some(condition), value, at }) => steps.push(JobStep::Early { condition, value, at }),
                Some(Exit { condition: None, value, at }) => {
                    self.skip_semis();
                    if self.kind() == RBrace {
                        result = Some(value);
                    } else {
                        let name = self.numbered("$yield", at);
                        let kept = self.var(name, at);
                        let condition = self.tree.expr(Expr::BoolLit { value: true }, at);
                        steps.push(JobStep::Let { name, value, at });
                        steps.push(JobStep::Early { condition, value: kept, at });
                        fallback = Some(kept);
                    }
                }
                None => {
                    let at = self.span();
                    let mut binding = None;
                    if self.kind() == KwVal || self.ahead(1).kind == LeftArrow {
                        self.eat(KwVal);
                        let (name, at) = self.ident("task binding")?;
                        if name == sym::WILD || bound.contains_key(&name) {
                            return self.fail("P072", "Choose a fresh task binding name", at);
                        }
                        binding = Some(name);
                    }
                    if let Some(name) = binding.filter(|_| self.kind() == Eq) {
                        self.advance();
                        let value = self.expr()?;
                        steps.push(JobStep::Let { name, value, at });
                        if !started {
                            fixed.insert(name, ());
                        }
                    } else {
                        steps.push(self.operation(binding, |n| bound.contains_key(&n) && !fixed.contains_key(&n))?);
                        started = true;
                    }
                    bound.extend(binding.map(|n| (n, ())));
                }
            }
            self.skip_semis();
        }
        let close = self.expect(RBrace, "'}' after job steps")?;
        let mut end = close;
        // The result may also come after the block.
        if result.is_none() && (self.is(sym::YIELD) || self.is(sym::FAIL)) {
            failing = self.advance().is(sym::FAIL);
            let value = self.expr()?;
            result = Some(value);
            end = self.at(value);
        }
        let Some(value) = result.or(fallback) else {
            return self.fail("P071", "A job needs a final yield or fail on every path", close);
        };
        Ok(self.lower_job(&steps, failing, value, start.to(end)))
    }

    /// `x <- load(key)` after the arrow's name. `late` tells which names have no value before the task starts.
    fn operation(&mut self, binding: Option<Name>, late: impl Fn(Name) -> bool) -> Res<JobStep> {
        if binding.is_some() {
            self.expect(LeftArrow, "'<-' before a task operation")?;
        }
        let (name, at) = self.ident("task operation")?;
        let op = self.names.get(name).to_owned();
        let (arity, binds) = match name {
            sym::LOAD => (1, true),
            sym::SAVE => (2, false),
            sym::RECEIVE | sym::ARGUMENTS => (0, true),
            sym::SEND => (1, false),
            sym::LINES => (3, true),
            _ => {
                let message = format!("Unknown task operation '{op}'. Use load, lines, save, receive, send or arguments");
                return self.fail("P073", message, at);
            }
        };
        if binding.is_some() != binds {
            let message = if binds { format!("Use 'value <- {op}(...)'") } else { format!("Use '{op}(...)' without a binding") };
            return self.fail("P074", message, at);
        }
        let mut args = self.paren_exprs()?;
        if name == sym::LINES && self.kind() == LBrace && self.at_lambda_block() {
            args.push(self.lambda_block()?);
        }
        if args.len() != arity {
            return self.fail("P075", format!("{op} expects {arity} arguments, got {}", args.len()), at);
        }
        if matches!(name, sym::LOAD | sym::SAVE | sym::LINES)
            && self.tree.any(args[0], |e| matches!(self.tree[e], Expr::Var { name } if late(name)))
        {
            let message = "A resource key must be known before the task starts. Pass it to the job as a parameter";
            return self.fail("P076", message, self.at(args[0]));
        }
        Ok(JobStep::Operation { binding, name, args, at })
    }

    /// Builds a job from its last step to the first. The steps after an operation determine its type,
    /// so nobody has to write the list of files.
    fn lower_job(&mut self, steps: &[JobStep], failing: bool, result: ExprId, span: Span) -> ExprId {
        let at = self.at(result);
        let end = self.select(sym::JOB_TYPE, if failing { sym::STOP } else { sym::DONE }, at);
        let mut body = self.call(end, &[result], at);
        // From the last to the first.
        let mut claims: Vec<ExprId> = Vec::new();
        for step in steps.iter().rev() {
            let list = |p: &mut Self, at| {
                let items: Vec<_> = claims.iter().rev().copied().collect();
                let elements = p.tree.list(&items);
                p.tree.expr(Expr::ListLit { elements }, at)
            };
            match *step {
                JobStep::Early { condition, value, at } => {
                    // Both branches need the same type. The claims that are left are given up without running anything.
                    let rest = list(self, at);
                    let done = self.call_name(sym::YIELD_JOB, at, &[rest, value], at.to(self.at(value)));
                    body = self.tree.expr(Expr::If { condition, yes: done, no: body }, at.to(self.at(body)));
                }
                JobStep::Let { name, value, at } => body = self.let_(name, None, value, at, body),
                JobStep::Operation { binding, name, ref args, at } => {
                    let tail = list(self, at);
                    let whole = at.to(self.at(body));
                    let next = if name == sym::SEND {
                        body
                    } else {
                        let mut ty = self.var(if name == sym::SAVE { sym::UNIT } else { sym::STRING }, at);
                        if name == sym::ARGUMENTS {
                            let callee = self.var(sym::LIST, at);
                            let args = self.tree.list(&[ty]);
                            ty = self.tree.expr(Expr::TypeApp { callee, args }, at);
                        }
                        self.lambda(ParamBinder::new(binding.unwrap_or(sym::TASK_UNIT), Some(ty), at), body, whole)
                    };
                    let callee = match name {
                        sym::LOAD => self.var(sym::TASK_LOAD, at),
                        sym::SAVE => self.var(sym::TASK_SAVE, at),
                        sym::LINES => self.var(sym::TASK_LINES, at),
                        sym::RECEIVE => self.select(sym::JOB_TYPE, sym::RECEIVE_STEP, at),
                        sym::SEND => self.select(sym::JOB_TYPE, sym::SEND_STEP, at),
                        _ => self.select(sym::JOB_TYPE, sym::ARGUMENTS_STEP, at),
                    };
                    let all: Vec<_> = args.iter().copied().chain([tail, next]).collect();
                    body = self.call(callee, &all, whole);
                    match name {
                        sym::ARGUMENTS => (),
                        sym::RECEIVE => claims.push(self.select(sym::CLAIM_TYPE, sym::INPUT, at)),
                        sym::SEND => claims.push(self.select(sym::CLAIM_TYPE, sym::OUTPUT, at)),
                        _ => {
                            let mode = self.select(sym::CLAIM_TYPE, if name == sym::SAVE { sym::OWN_CLAIM } else { sym::READ }, at);
                            claims.push(self.call(mode, &args[..1], at));
                        }
                    }
                }
            }
        }
        self.call_name(sym::TASKS_JOB, span, &[body], span)
    }

    // Tasks that run in parallel.

    /// `parallel.dynamic(limit = 2)(a, b)`, also with `pooled` and `group`.
    pub(crate) fn group_call(&mut self) -> Res<ExprId> {
        let start = self.advance().span;
        self.advance();
        let (op, at) = self.ident("parallel operation")?;
        let row = if self.kind() == LBracket {
            match self.bracket_exprs()?[..] {
                [row] => row,
                _ => return self.fail("P079", "Specify one effect row", at),
            }
        } else {
            self.var(sym::RESOURCE_ROW, at)
        };
        self.expect(LParen, "'(' before parallel options")?;
        let input = if self.kind() == RParen || self.ahead(1).kind == Eq {
            None
        } else {
            let list = self.expr()?;
            self.expect(Comma, "',' before limit")?;
            Some(list)
        };
        let group = op == sym::GROUP;
        let options = self.parallel_options(if group { &[sym::LIMIT, sym::ON_COMPLETE] } else { &[sym::LIMIT] })?;
        let values = match input {
            Some(list) => list,
            None => {
                let open = self.span();
                let jobs = self.paren_exprs()?;
                let elements = self.tree.list(&jobs);
                self.tree.expr(Expr::ListLit { elements }, open.to(self.last()))
            }
        };
        let name = match op {
            sym::DYNAMIC => sym::DYNAMIC_POOL,
            sym::POOLED => sym::POOLED,
            _ => sym::PARALLEL,
        };
        let mut args = vec![options.limit, values];
        if group {
            args.push(options.on_complete.unwrap_or_else(|| self.var(sym::PRINT_RESULTS, at)));
        }
        let callee = self.var(name, at);
        let row = self.tree.list(&[row]);
        let callee = self.tree.expr(Expr::TypeApp { callee, args: row }, at);
        Ok(self.call(callee, &args, start.to(self.last())))
    }

    /// `allowed` is sorted by name, except for `limit`.
    fn parallel_options(&mut self, allowed: &[Name]) -> Res<Options> {
        let mut found: Vec<(Name, ExprId)> = Vec::new();
        while self.kind() != RParen {
            let (name, at) = self.ident("parallel option")?;
            let text = self.names.get(name);
            if !allowed.contains(&name) {
                let mut allowed: Vec<_> = allowed.iter().map(|n| self.names.get(*n)).collect();
                allowed.sort_unstable();
                return self.fail("P079", format!("Unknown parallel option '{text}'. Expected {}", allowed.join(", ")), at);
            }
            if found.iter().any(|f| f.0 == name) {
                return self.fail("P079", format!("Repeated parallel option '{text}'"), at);
            }
            self.expect(Eq, "'=' after option name")?;
            found.push((name, self.expr()?));
            if !self.eat(Comma) && self.kind() != RParen {
                return self.fail("P079", "Separate parallel options with commas", self.span());
            }
        }
        let close = self.advance().span;
        let get = |name| found.iter().find(|f| f.0 == name).map(|f| f.1);
        match get(sym::LIMIT) {
            Some(limit) => Ok(Options { limit, dir: get(sym::DIR), on_complete: get(sym::ON_COMPLETE) }),
            None => self.fail("P079", "Specify limit = 1 to 64", close),
        }
    }

    /// `parallel(limit = 2)(a, b)`, `parallel.checked(...)(...)` or `parallel.map(names, limit = 2) { name => job }`.
    pub(crate) fn parallel_call(&mut self) -> Res<ExprId> {
        let start = self.advance().span;
        let method = if self.eat(Dot) { Some(self.ident("parallel operation")?.0) } else { None };
        let map = method == Some(sym::MAP);
        self.expect(LParen, "'(' before parallel options")?;
        let mut keys = None;
        if map {
            keys = Some(self.expr()?);
            if !self.eat(Comma) {
                return self.fail("P079", "Use parallel.map(names, limit = 2) { name => ... }", self.span());
            }
        }
        let options = self.parallel_options(&[sym::LIMIT, sym::DIR, sym::ON_COMPLETE])?;
        let close = self.last();
        let directory = options.dir.unwrap_or_else(|| self.tree.expr(Expr::StrLit { value: sym::DOT }, start));
        let finish = options.on_complete.unwrap_or_else(|| self.var(sym::PRINT_RESULTS, close));
        let mut children = Vec::new();
        if let Some(keys) = keys {
            children.push(self.mapped(keys, map, 1)?);
        } else {
            self.expect(LParen, "'(' before comma-separated parallel jobs")?;
            while self.kind() != RParen {
                let index = children.len() + 1;
                let job = self.job_expr()?;
                children.push(match self.tree[job] {
                    Expr::Select { receiver, member: sym::MAP } if self.kind() == LBrace => {
                        if method.is_none() {
                            return self.fail("P078", "Use parallel.checked for a mixture of mapped and fixed jobs", self.at(job));
                        }
                        self.mapped(receiver, map, index)?
                    }
                    _ => self.child(job, map, index, None),
                });
                if !self.eat(Comma) && self.kind() != RParen {
                    return self.fail("P080", "Separate parallel jobs with commas", self.span());
                }
            }
            self.advance();
        }
        let prefix = [directory, options.limit, finish];
        Ok(self.parallel_group(start, self.last(), prefix, method.is_some(), &children))
    }

    fn job_expr(&mut self) -> Res<ExprId> {
        if self.is(sym::DO) && self.ahead(1).kind == LBrace {
            let at = self.advance().span;
            return self.job(at);
        }
        let start = self.span().start;
        let saved = std::mem::replace(&mut self.job_start, start);
        let e = self.expr();
        self.job_start = saved;
        e
    }

    pub(crate) fn is_mapped_job(&self, e: ExprId) -> bool {
        matches!(self.tree[e], Expr::Select { member: sym::MAP, .. }) && self.at(e).start == self.job_start
    }

    fn child(&mut self, job: ExprId, map: bool, index: usize, each: Option<(ParamBinder, ExprId)>) -> Child {
        let named = match self.tree[job] {
            Expr::Call { callee, .. } => match self.tree[callee] {
                Expr::Var { name } if name != sym::TASKS_JOB => Some(name),
                _ => None,
            },
            Expr::Var { name } => Some(name),
            _ => None,
        };
        let mut value = named.or(each.map(|e| e.0.name)).unwrap_or(sym::JOB);
        if !map {
            value = self.names.id(&format!("{}#{index}", self.names.get(value)));
        }
        Child { label: self.tree.expr(Expr::StrLit { value }, self.at(job)), job, each }
    }

    /// `{ name => job }` for each of `keys`.
    fn mapped(&mut self, keys: ExprId, map: bool, index: usize) -> Res<Child> {
        self.expect(LBrace, "'{ name => job }' after map")?;
        let (name, at) = self.ident("element name")?;
        self.expect(FatArrow, "'=>' after the element name")?;
        let ty = self.var(sym::STRING, at);
        let job = self.job_expr()?;
        self.skip_semis();
        self.expect(RBrace, "'}' after the mapped job")?;
        Ok(self.child(job, map, index, Some((ParamBinder::new(name, Some(ty), at), keys))))
    }

    /// `parallel in dir limit 2 { task a { ... } }`, an older form.
    pub(crate) fn named_tasks(&mut self) -> Res<ExprId> {
        let start = self.advance().span;
        let dynamic = self.is(sym::CHECKED);
        if dynamic {
            self.advance();
        }
        self.advance();
        let directory = self.expr()?;
        self.expect_word(sym::LIMIT, "'limit' followed by a concurrency bound")?;
        let width = self.expr()?;
        self.expect(LBrace, "'{' before named tasks")?;
        let mut tasks = Vec::new();
        let mut seen = Bound::default();
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            self.expect_word(sym::TASK, "'task name { ... }' or 'task name = expression'")?;
            let (name, at) = self.ident("task name")?;
            if name == sym::WILD || seen.insert(name, ()).is_some() {
                return self.fail("P070", format!("Expected a unique task name, got '{}'", self.names.get(name)), at);
            }
            let mut each = None;
            if self.is(sym::EACH) {
                if !dynamic {
                    return self.fail("P078", "Use parallel.map for a runtime list or parallel.checked for mixed jobs", self.span());
                }
                self.advance();
                let (key, at) = self.ident("loop variable")?;
                self.expect_word(sym::IN, "'in' before a list of strings")?;
                let ty = self.var(sym::STRING, at);
                each = Some((ParamBinder::new(key, Some(ty), at), self.expr()?));
            }
            let job = if self.eat(Eq) { self.expr()? } else { self.job(at)? };
            let label = self.tree.expr(Expr::StrLit { value: name }, at);
            tasks.push(Child { label, job, each });
            self.skip_semis();
        }
        let end = self.expect(RBrace, "'}' after tasks")?;
        let finish = if self.is(sym::THEN) {
            self.advance();
            self.expr()?
        } else {
            self.var(sym::PRINT_RESULTS, end)
        };
        Ok(self.parallel_group(start, self.at(finish), [directory, width, finish], dynamic, &tasks))
    }

    /// The call for all ways to write parallel tasks. A mapped list keeps its place between the other jobs.
    fn parallel_group(&mut self, start: Span, end: Span, prefix: [ExprId; 3], dynamic: bool, children: &[Child]) -> ExprId {
        let span = start.to(end);
        if !dynamic {
            let args: Vec<_> = prefix.into_iter().chain(children.iter().flat_map(|c| [c.label, c.job])).collect();
            return self.call_name(sym::TASKS_PARALLEL, start, &args, span);
        }
        let mut plan = self.select(sym::PLAN, sym::EMPTY_PLAN, end);
        for child in children.iter().rev() {
            let at = self.at(child.label);
            let whole = at.to(self.at(child.job));
            let tail = if child.each.is_some() { self.var(sym::TAIL, at) } else { plan };
            let add = self.call_name(sym::TASKS_ADD, at, &[child.label, child.job, tail], whole);
            plan = match child.each {
                None => add,
                Some((key, keys)) => {
                    let ty = self.var(sym::PLAN, at);
                    let inner = self.lambda(ParamBinder::new(sym::TAIL, Some(ty), at), add, at);
                    let build = self.lambda(key, inner, at);
                    self.call_name(sym::EXPAND_TASKS, at, &[keys, build, plan], whole)
                }
            };
        }
        let [directory, width, finish] = prefix;
        self.call_name(sym::TASKS_CHECKED, start, &[directory, width, finish, plan], span)
    }

    // Regions: `localMemory(n) { cells => ... }`. The name of the array is syntax only.

    pub(crate) fn is_region(&self, e: ExprId) -> bool {
        let name = |e: ExprId| if let Expr::Var { name } = self.tree[e] { name } else { sym::EMPTY };
        match self.tree[e] {
            Expr::Var { name } => name == sym::REGION,
            Expr::Call { callee, args } if args.len == 1 => {
                let callee = if let Expr::TypeApp { callee, .. } = self.tree[callee] { callee } else { callee };
                name(callee) == sym::LOCAL_MEMORY
            }
            _ => false,
        }
    }

    /// `e`, unless it mentions the array.
    fn plain(&self, array: Name, e: ExprId) -> Res<ExprId> {
        let mut found = None;
        self.tree.any(e, |e| {
            let hit = matches!(self.tree[e], Expr::Var { name } if name == array);
            found = found.or(hit.then_some(e));
            hit
        });
        match found {
            Some(at) => {
                let message = format!("Read a cell with val value = {}(index). The array cannot escape", self.names.get(array));
                self.fail("P081", message, self.at(at))
            }
            None => Ok(e),
        }
    }

    /// The index of `array(index)`.
    fn cell(&self, array: Name, e: ExprId) -> Option<ExprId> {
        let Expr::Call { callee, args } = self.tree[e] else { return None };
        let is_array = matches!(self.tree[callee], Expr::Var { name } if name == array);
        if is_array && args.len == 1 { Some(self.tree.get(args)[0]) } else { None }
    }

    /// Takes the reads out of a value, from left to right, so that they happen before it. A read in a function,
    /// a branch or the right side of `&&` stays an error, because it may not happen.
    fn take_reads(&mut self, array: Name, e: ExprId, base: Span, count: &mut u32, steps: &mut Vec<RegionStep>) -> Res<ExprId> {
        let at = self.at(e);
        if let Some(index) = self.cell(array, e) {
            *count += 1;
            let name = self.numbered("$cell", base);
            let name = self.names.id(&format!("{}_{count}", self.names.get(name)));
            steps.push(RegionStep::Read { index, param: ParamBinder::new(name, None, at), at });
            return Ok(self.var(name, at));
        }
        let mut go = |p: &mut Self, e| p.take_reads(array, e, base, count, steps);
        let new = match self.tree[e] {
            Expr::Call { callee, args } => {
                let callee = go(self, callee)?;
                let args = self.tree.get(args).to_vec().into_iter().map(|a| go(self, a)).collect::<Res<Vec<_>>>()?;
                Expr::Call { callee, args: self.tree.list(&args) }
            }
            Expr::Select { receiver, member } => Expr::Select { receiver: go(self, receiver)?, member },
            Expr::BinaryOp { op: op @ (Op::Add | Op::Append | Op::Sub | Op::Mul | Op::Equal | Op::Unequal), left, right } => {
                Expr::BinaryOp { op, left: go(self, left)?, right: go(self, right)? }
            }
            Expr::InterpStr { parts } => {
                let mut parts = self.tree.get(parts).to_vec();
                for part in &mut parts {
                    if let Piece::Value(e) = part {
                        *e = go(self, *e)?;
                    }
                }
                Expr::InterpStr { parts: self.tree.list(&parts) }
            }
            _ => return self.plain(array, e),
        };
        Ok(self.tree.expr(new, at))
    }

    pub(crate) fn region(&mut self, builder: ExprId) -> Res<ExprId> {
        self.advance();
        let (array, _) = self.ident("array name")?;
        self.expect(FatArrow, "'=>' after array name")?;
        let base = self.at(builder);
        let mut count = 0;
        let mut steps = Vec::new();
        let mut result = None;
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            let at = self.span();
            if result.is_some() {
                return self.fail("P081", "The region result must be the last expression", self.span());
            }
            if self.eat(KwVal) {
                let (name, name_at) = self.ident("local value")?;
                if name == array {
                    return self.fail("P081", format!("Cannot shadow array '{}'", self.names.get(array)), name_at);
                }
                let ty = match self.optional_type()? {
                    Some(ty) => Some(self.plain(array, ty)?),
                    None => None,
                };
                self.expect(Eq, "'=' after val")?;
                let value = self.expr()?;
                if let Some(index) = self.cell(array, value) {
                    steps.push(RegionStep::Read { index, param: ParamBinder::new(name, ty, name_at), at });
                } else {
                    let span = at.to(self.at(value));
                    let value = self.take_reads(array, value, base, &mut count, &mut steps)?;
                    steps.push(RegionStep::Let { stmt: Stmt::LocalVal { name, ty, value, span }, at });
                }
            } else {
                let e = self.expr()?;
                if let Some(index) = self.cell(array, e).filter(|_| self.kind() == Eq) {
                    self.advance();
                    let value = self.expr()?;
                    let value = self.take_reads(array, value, base, &mut count, &mut steps)?;
                    steps.push(RegionStep::Write { index, value, at });
                } else if let Some([from, to]) = self.swap(array, e) {
                    steps.push(RegionStep::Swap { from, to, at });
                } else {
                    let value = self.take_reads(array, e, base, &mut count, &mut steps)?;
                    result = Some(self.region_call(sym::DONE, &[value], at));
                }
            }
            self.skip_semis();
        }
        let end = self.expect(RBrace, "'}' after region")?;
        let Some(mut code) = result else {
            return self.fail("P081", "End the region with a String result", end);
        };
        for step in steps.iter().rev() {
            code = match *step {
                RegionStep::Read { index, param, at } => {
                    let index = self.plain(array, index)?;
                    let next = self.lambda(param, code, at.to(self.at(code)));
                    self.region_call(sym::READ, &[index, next], at)
                }
                RegionStep::Write { index, value, at } => {
                    let index = self.plain(array, index)?;
                    self.region_call(sym::WRITE, &[index, value, code], at)
                }
                RegionStep::Swap { from, to, at } => {
                    let args = [self.plain(array, from)?, self.plain(array, to)?, code];
                    self.call_name(sym::SWAP_CELLS, at, &args, at.to(self.at(code)))
                }
                RegionStep::Let { stmt, at } => {
                    let stmts = self.tree.list(&[stmt]);
                    self.tree.expr(Expr::Block { stmts, result: code }, at.to(self.at(code)))
                }
            };
        }
        if let Expr::Call { callee, args } = self.tree[builder] {
            let args: Vec<_> = self.tree.get(args).iter().copied().chain([code]).collect();
            return Ok(self.call(callee, &args, base.to(end)));
        }
        Ok(code)
    }

    /// The arguments of `array.swap(i, j)`.
    fn swap(&self, array: Name, e: ExprId) -> Option<[ExprId; 2]> {
        let Expr::Call { callee, args } = self.tree[e] else { return None };
        let Expr::Select { receiver, member: sym::SWAP } = self.tree[callee] else { return None };
        let is_array = matches!(self.tree[receiver], Expr::Var { name } if name == array);
        self.tree.get(args).try_into().ok().filter(|_| is_array)
    }

    fn region_call(&mut self, step: Name, args: &[ExprId], at: Span) -> ExprId {
        let callee = self.select(sym::REGION, step, at);
        let whole = at.to(self.at(args[args.len() - 1]));
        self.call(callee, args, whole)
    }
}
