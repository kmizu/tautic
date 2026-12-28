//! Proofs: `by { ... }`, `verify { ... }` and `calc { ... }`.

use crate::lexer::Kind::{self, *};
use crate::parser::Parser;
use crate::source::Span;
use crate::tree::*;
use crate::{Name, Res, sym};

impl Parser<'_> {
    pub(crate) fn tactic_block(&mut self) -> Res<ExprId> {
        let start = self.expect(KwBy, "'by'")?;
        self.expect(LBrace, "'{' to open tactic block")?;
        let tactics = self.tactics_until(RBrace)?;
        let end = self.expect(RBrace, "'}' to close tactic block")?;
        let tactics = self.tree.list(&tactics);
        Ok(self.tree.expr(Expr::TacticBlock { tactics }, start.to(end)))
    }

    /// Hints for a proof that is found automatically: `use(lemma)`, `claim(h: P)`, `split_on(b)` and any tactic.
    pub(crate) fn verify_block(&mut self) -> Res<ExprId> {
        let start = self.advance().span;
        self.expect(LBrace, "'{' after 'verify'")?;
        let mut tactics = Vec::new();
        let mut lemmas = Vec::new();
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            let t = self.token();
            let word = if t.kind == Ident && self.ahead(1).kind == LParen { t.value } else { sym::EMPTY };
            let tactic = match word {
                sym::USE => {
                    self.advance();
                    lemmas.extend(self.paren_exprs()?);
                    None
                }
                sym::CLAIM => {
                    self.advance();
                    self.advance();
                    let (name, _) = self.ident("claim hypothesis name")?;
                    self.expect(Colon, "':' in claim(name: Prop)")?;
                    let ty = self.expr()?;
                    let close = self.expect(RParen, "')' for claim")?;
                    let proof = if self.eat(LBrace) {
                        let body = self.tactics_until(RBrace)?;
                        self.expect(RBrace, "'}' closing claim proof block")?;
                        body
                    } else {
                        vec![self.auto_verify(&lemmas, close)]
                    };
                    Some(Tactic::Have { name, ty, proof: self.tree.list(&proof) })
                }
                sym::SPLIT_ON => {
                    self.advance();
                    let target = self.single_paren_expr("split_on")?;
                    Some(Tactic::Cases { target, eq: Some(sym::SPLIT_EQ), cases: Range::default() })
                }
                _ => {
                    tactics.push(self.tactic()?);
                    None
                }
            };
            if let Some(tactic) = tactic {
                tactics.push(self.tree.tactic(tactic, t.span.to(self.last())));
            }
            self.skip_semis();
        }
        let end = self.expect(RBrace, "'}' closing 'verify' block")?;
        let rest = self.auto_verify(&lemmas, end);
        let body = self.tree.list(&[rest]);
        tactics.push(self.tree.tactic(Tactic::AllGoals { body }, end));
        let tactics = self.tree.list(&tactics);
        Ok(self.tree.expr(Expr::TacticBlock { tactics }, start.to(end)))
    }

    fn auto_verify(&mut self, lemmas: &[ExprId], at: Span) -> TacId {
        let lemmas = self.tree.list(lemmas);
        self.tree.tactic(Tactic::AutoVerify { lemmas, depth: None }, at)
    }

    pub(crate) fn calc(&mut self) -> Res<ExprId> {
        let start = self.advance().span;
        self.expect(LBrace, "'{' to open calc block")?;
        self.skip_semis();
        let first = self.comparison()?;
        let mut steps = Vec::new();
        self.skip_semis();
        while self.kind() == EqEqEq {
            let at = self.advance().span;
            let rhs = self.comparison()?;
            let proof = match self.kind() {
                Eq => {
                    self.advance();
                    self.comparison()?
                }
                LBrace => self.block()?,
                EqEqEq | RBrace | Semi => self.var(sym::REFL, at),
                _ => match self.optional_proof()? {
                    Some(proof) => proof,
                    None => {
                        let message = format!(
                            "Expected 'by {{ ... }}', 'using proof', '= proof', or next '===' after calc step, found {}",
                            self.found()
                        );
                        return self.fail("P018", message, self.span());
                    }
                },
            };
            steps.push(CalcStep { rhs, proof, span: at.to(self.at(proof)) });
            self.skip_semis();
        }
        let span = start.to(self.expect(RBrace, "'}' to close calc block")?);
        if steps.is_empty() {
            return self.fail("P019", "'calc' block must contain at least one '=== rhs by { ... }' step", span);
        }
        let steps = self.tree.list(&steps);
        Ok(self.tree.expr(Expr::Calc { first, steps }, span))
    }

    pub(crate) fn tactics_until(&mut self, end: Kind) -> Res<Vec<TacId>> {
        let mut all = Vec::new();
        self.skip_semis();
        while self.kind() != end && self.kind() != Eof {
            all.push(self.tactic()?);
            self.skip_semis();
        }
        Ok(all)
    }

    /// `{ ... }` or one tactic.
    fn tactic_body(&mut self, close: &str) -> Res<Range<TacId>> {
        let body = if self.eat(LBrace) {
            let body = self.tactics_until(RBrace)?;
            self.expect(RBrace, close)?;
            body
        } else {
            vec![self.tactic()?]
        };
        Ok(self.tree.list(&body))
    }

    fn tactic(&mut self) -> Res<TacId> {
        let mut first = self.atomic_tactic()?;
        while self.eat(SeqAll) {
            let after = self.atomic_tactic()?;
            let at = first.span(&self.tree).to(after.span(&self.tree));
            first = self.tree.tactic(Tactic::SeqAll { first, after }, at);
        }
        Ok(first)
    }

    fn atomic_tactic(&mut self) -> Res<TacId> {
        let t = self.token();
        let tactic = match t.kind {
            LBrace => {
                self.advance();
                let stmts = self.tactics_until(RBrace)?;
                self.expect(RBrace, "'}' closing tactic block")?;
                Tactic::Block { stmts: self.tree.list(&stmts) }
            }
            KwSorry => {
                self.advance();
                Tactic::Sorry
            }
            Hole => {
                self.advance();
                Tactic::Hole { name: (t.value != crate::lexer::NONE).then_some(t.value) }
            }
            KwExists => {
                self.advance();
                Tactic::ExistsWitness { witness: self.single_paren_expr("exists")? }
            }
            Ident => {
                self.advance();
                if let Some(plain) = self.plain_tactic(t.value) {
                    // The place is that of the word only.
                    if self.eat(LParen) {
                        self.expect(RParen, "')'")?;
                    }
                    return Ok(self.tree.tactic(plain, t.span));
                }
                self.named_tactic(t.value, t.span)?
            }
            _ => return self.fail("P017", format!("Expected tactic statement, found {}", self.found()), self.span()),
        };
        // The place of `obtain` ends with the expression, without the parentheses around it.
        let end = if let Tactic::Obtain { source, .. } = tactic { self.at(source) } else { self.last() };
        Ok(self.tree.tactic(tactic, t.span.to(end)))
    }

    /// Tactics without arguments. Parentheses after them are allowed.
    fn plain_tactic(&self, word: Name) -> Option<Tactic> {
        Some(match self.names.get(word) {
            "refl" | "reflexivity" => Tactic::Refl,
            "symmetry" | "sym" => Tactic::Symmetry,
            "congr" | "congruence" => Tactic::Congr,
            "exfalso" => Tactic::Exfalso,
            "split" => Tactic::Split,
            "left" => Tactic::LeftBranch,
            "right" => Tactic::RightBranch,
            "contradiction" => Tactic::Contradiction,
            "arith" | "ring" => Tactic::Arith,
            "omega" | "lia" => Tactic::Omega { written: true },
            "cc" | "congruence_closure" => Tactic::CongruenceClosure,
            "tauto" => Tactic::Tauto,
            "trivial" => Tactic::Trivial,
            "decide" => Tactic::Decide,
            "assumption" => Tactic::Assumption,
            _ => return None,
        })
    }

    fn named_tactic(&mut self, word: Name, start: Span) -> Res<Tactic> {
        // The word outlives the changes to the parser below.
        let word = self.names.get(word).to_owned();
        Ok(match word.as_str() {
            "intro" | "intros" => {
                let names = if self.kind() == LParen { self.paren_names()? } else { Range::default() };
                Tactic::Intro { names }
            }
            "exact" => Tactic::Exact { term: self.single_paren_expr("exact")? },
            "apply" => Tactic::Apply { term: self.single_paren_expr("apply")? },
            "refine" => Tactic::Refine { term: self.single_paren_expr("refine")? },
            "trans" | "transitivity" => Tactic::Trans { middle: self.single_paren_expr("trans")? },
            "subst" => Tactic::Subst { hypothesis: self.single_paren_expr("subst")? },
            "induct" => Tactic::SmartInduction { target: self.single_paren_expr("induct")? },
            "exists" | "witness" => Tactic::ExistsWitness { witness: self.single_paren_expr("exists")? },
            "rewrite" | "rewriteRev" | "rewriteBack" => {
                let reverse = word != "rewrite";
                let rules = self.paren_exprs()?;
                if rules.is_empty() {
                    let word = if reverse { "rewriteRev" } else { "rewrite" };
                    return self.fail("P015", format!("'{word}' requires at least one spec argument"), start);
                }
                Tactic::Rewrite { rules: self.tree.list(&rules), reverse, target: self.in_target()? }
            }
            "induction" => {
                let target = self.single_paren_expr("induction")?;
                Tactic::Induction { target, cases: self.tactic_cases()? }
            }
            "cases" | "destruct" => {
                let (target, eq) = self.case_target("cases")?;
                Tactic::Cases { target, eq, cases: self.tactic_cases()? }
            }
            "by_cases" | "byCases" => {
                let (cond, eq) = self.case_target("by_cases")?;
                Tactic::ByCases { cond, eq, cases: self.tactic_cases()? }
            }
            "obtain" => {
                let binders = self.paren_names()?;
                if binders.is_empty() {
                    return self.fail("P015", "'obtain' requires at least one binder name", start);
                }
                self.expect(Eq, "'=' in obtain(x, y) = expr")?;
                let source = self.expr()?;
                Tactic::Obtain { binders, source }
            }
            "revert" | "generalize" => Tactic::Revert { names: self.paren_names()? },
            "rename" => {
                self.expect(LParen, "'(' for rename")?;
                let (from, _) = self.ident("existing hypothesis name")?;
                self.expect(Comma, "',' in rename(oldName, newName)")?;
                let (to, _) = self.ident("new hypothesis name")?;
                self.expect(RParen, "')' for rename")?;
                Tactic::Rename { from, to }
            }
            "specialize" => {
                self.expect(LParen, "'(' for specialize")?;
                let (hypothesis, _) = self.ident("hypothesis name")?;
                let mut args = Vec::new();
                while self.eat(Comma) {
                    args.push(self.expr()?);
                }
                self.expect(RParen, "')' for specialize")?;
                Tactic::Specialize { hypothesis, args: self.tree.list(&args) }
            }
            "discriminate" => {
                let args = if self.kind() == LParen { self.paren_exprs()? } else { vec![] };
                Tactic::Discriminate { hypothesis: args.first().copied() }
            }
            "injection" => {
                self.expect(LParen, "'(' for injection")?;
                let hypothesis = self.expr()?;
                let mut names = Vec::new();
                while self.eat(Comma) {
                    names.push(self.ident("injected hypothesis name")?.0);
                }
                self.expect(RParen, "')' for injection")?;
                Tactic::Injection { hypothesis, names: self.tree.list(&names) }
            }
            "have" => {
                self.expect(LParen, "'(' for have")?;
                let (name, _) = self.ident("have hypothesis name")?;
                self.expect(Colon, "':' in have(name: Type)")?;
                let ty = self.expr()?;
                self.expect(RParen, "')' in have")?;
                self.expect(LBrace, "'{' for have proof block")?;
                let proof = self.tactics_until(RBrace)?;
                self.expect(RBrace, "'}' closing have proof block")?;
                Tactic::Have { name, ty, proof: self.tree.list(&proof) }
            }
            "unfold" => {
                self.expect(LParen, "'(' for unfold")?;
                let (name, _) = self.ident("definition name to unfold")?;
                self.expect(RParen, "')' for unfold")?;
                Tactic::Unfold { name }
            }
            "simp" => {
                let mut rules = Vec::new();
                let mut hypotheses = false;
                if self.eat(LParen) {
                    let mut more = self.kind() != RParen;
                    while more {
                        if self.eat(Star) {
                            hypotheses = true;
                        } else {
                            rules.push(self.expr()?);
                        }
                        more = self.eat(Comma);
                    }
                    self.expect(RParen, "')'")?;
                }
                Tactic::Simp { rules: self.tree.list(&rules), hypotheses, target: self.in_target()? }
            }
            "auto_cases" | "autoCases" => Tactic::AutoCases { depth: self.bound("integer depth bound in auto_cases(...)")? },
            "auto_verify" | "autoVerify" => {
                let lemmas = if self.kind() == LParen { self.paren_exprs()? } else { vec![] };
                Tactic::AutoVerify { lemmas: self.tree.list(&lemmas), depth: None }
            }
            "auto" | "tautic" => {
                if self.kind() == LParen && self.ahead(1).kind == RParen {
                    self.advance();
                    self.advance();
                    Tactic::Auto { depth: None }
                } else {
                    Tactic::Auto { depth: self.bound("optional integer depth in auto(...)")? }
                }
            }
            "try" => Tactic::Try { body: self.tactic_body("'}' closing tactic block")? },
            "repeat" => {
                let steps = self.bound("integer iteration bound in repeat(...)")?;
                Tactic::Repeat { body: self.tactic_body("'}' closing tactic block")?, steps }
            }
            "all" | "all_goals" => Tactic::AllGoals { body: self.tactic_body("'}' closing tactic block")? },
            "first" => {
                self.expect(LBrace, "'{' for first { ... | ... }")?;
                let mut branches = Vec::new();
                self.skip_semis();
                while !matches!(self.kind(), RBrace | Eof) {
                    let mut branch = Vec::new();
                    while !matches!(self.kind(), Pipe | RBrace | Eof) {
                        branch.push(self.tactic()?);
                        self.skip_semis();
                    }
                    if !branch.is_empty() {
                        branches.push(self.tree.list(&branch));
                    }
                    if self.eat(Pipe) {
                        self.skip_semis();
                    }
                }
                self.expect(RBrace, "'}' closing first")?;
                Tactic::First { branches: self.tree.list(&branches) }
            }
            _ => return self.fail("P016", format!("Unknown tactic '{word}'"), start),
        })
    }

    /// `(5)`, if it is there.
    fn bound(&mut self, what: &str) -> Res<Option<i32>> {
        if !self.eat(LParen) {
            return Ok(None);
        }
        let n = self.token();
        if n.kind != IntLit {
            return self.fail("P015", format!("Expected {what}, found {}", self.found()), self.span());
        }
        self.advance();
        self.expect(RParen, "')'")?;
        Ok(Some(n.value as i32))
    }

    /// `in h` or `in *`, if it is there.
    fn in_target(&mut self) -> Res<Option<Name>> {
        if !self.is(sym::IN) {
            return Ok(None);
        }
        self.advance();
        if self.eat(Star) { Ok(Some(sym::STAR)) } else { Ok(Some(self.ident("hypothesis name or '*' after 'in'")?.0)) }
    }

    /// `(e)`, or `(e, h)` with a name for the equation.
    fn case_target(&mut self, word: &str) -> Res<(ExprId, Option<Name>)> {
        self.expect(LParen, &format!("'(' for {word}"))?;
        let target = self.expr()?;
        let eq = if self.eat(Comma) { Some(self.ident("equation hypothesis name")?.0) } else { None };
        self.expect(RParen, &format!("')' for {word}"))?;
        Ok((target, eq))
    }

    pub(crate) fn single_paren_expr(&mut self, tactic: &str) -> Res<ExprId> {
        if self.kind() != LParen {
            self.expect(LParen, &format!("'(' for tactic '{tactic}'"))?;
        }
        self.advance();
        let e = self.expr()?;
        if self.kind() != RParen {
            self.expect(RParen, &format!("')' for tactic '{tactic}'"))?;
        }
        self.advance();
        Ok(e)
    }

    fn paren_names(&mut self) -> Res<Range<Name>> {
        self.expect(LParen, "'('")?;
        let mut names = Vec::new();
        while self.kind() != RParen || !names.is_empty() {
            names.push(self.ident("identifier")?.0);
            if !self.eat(Comma) {
                break;
            }
        }
        self.expect(RParen, "')'")?;
        Ok(self.tree.list(&names))
    }

    /// `{ case Succ(k, ih) => ... }`, if it is there.
    fn tactic_cases(&mut self) -> Res<Range<TacticCaseBranch>> {
        if !self.eat(LBrace) {
            return Ok(Range::default());
        }
        let mut branches = Vec::new();
        self.skip_semis();
        while !matches!(self.kind(), RBrace | Eof) {
            let start = self.expect(KwCase, "'case'")?;
            let (mut ctor, _) = self.member("constructor name in tactic case")?;
            if self.eat(Dot) {
                // `BigUInt.Succ` means the same as `Succ`.
                ctor = self.member("constructor name")?.0;
            }
            let binders = if self.kind() == LParen { self.paren_names()? } else { Range::default() };
            self.expect(FatArrow, "'=>' in tactic case")?;
            let body = self.tactic_body("'}' closing tactic case")?;
            branches.push(TacticCaseBranch { ctor, binders, body, span: start.to(self.last()) });
            self.skip_semis();
        }
        self.expect(RBrace, "'}' closing tactic cases")?;
        Ok(self.tree.list(&branches))
    }
}
