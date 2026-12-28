//! `machine Name { state … invariant … action … }`: a state type, a function for each action, and the proofs that the
//! invariant always holds.

use crate::{Elab, Name, Res, Span, sym};
use tautic_syntax::tree::{
    Decl, DeclId, Def, EnumCaseDecl, Expr, ExprId, MatchCase, Op, ParamBinder, PatId, Pattern, Range, Spanned, Stmt, TacId, Tactic,
    TacticCaseBranch,
};

/// The parts of a function to declare.
struct New<'a> {
    name: Name,
    params: &'a [ParamBinder],
    result: ExprId,
    body: ExprId,
    property: bool,
}

impl Elab {
    fn new_def(&mut self, d: New, at: Span) -> DeclId {
        let def = Def {
            annotations: Range::default(),
            name: d.name,
            type_params: Range::default(),
            value_params: self.tree.list(d.params),
            result: Some(d.result),
            body: d.body,
            property: d.property,
            partial: false,
            termination_by: None,
            decreasing_by: None,
            requires: Range::default(),
            ensures: Range::default(),
            anonymous: false,
            span: at,
        };
        self.tree.decl(Decl::DefDecl { def }, at)
    }

    /// `f(names)`
    fn call_vars(&mut self, f: Name, names: &[Name], at: Span) -> ExprId {
        let args: Vec<ExprId> = names.iter().map(|&n| self.var_expr(n, at)).collect();
        self.call_name(f, &args, at, at)
    }

    fn ctor_case(&mut self, ind: Name, ctor: Name, names: &[(Name, Span)], body: ExprId, at: Span) -> MatchCase {
        let args: Vec<PatId> = names.iter().map(|&(name, at)| self.tree.pattern(Pattern::Var { name }, at)).collect();
        let args = self.tree.list(&args);
        let pattern = self.tree.pattern(Pattern::Ctor { qualifier: Some(ind), name: ctor, args }, at);
        MatchCase { pattern, body, guard: None, span: at }
    }

    fn by(&mut self, tactics: &[TacId], at: Span) -> ExprId {
        let tactics = self.tree.list(tactics);
        self.tree.expr(Expr::TacticBlock { tactics }, at)
    }

    /// The declarations that a machine stands for.
    pub(crate) fn machine(&mut self, d: DeclId) -> Res<Vec<DeclId>> {
        let at = d.span(&self.tree);
        let Decl::MachineDecl { name: machine, fields, invariants, actions, .. } = self.tree[d] else { unreachable!("not a machine") };
        let fields = self.tree.get(fields).to_vec();
        let actions = self.tree.get(actions).to_vec();
        let text = self.text(machine).to_owned();
        if fields.is_empty() {
            return self.fail("E085", format!("Machine '{text}' must declare at least one field in 'state {{ ... }}'"), at);
        }
        let [init, inv, init_valid, action_type, step, step_preserves, run, run_preserves, always_valid] =
            ["init", "Inv", "init_valid", "Action", "step", "step_preserves", "run", "run_preserves", "always_valid"]
                .map(|n| self.name(&format!("{text}_{n}")));
        let [held, act, acts, a, rest, ih, s, hs] = ["_hInv", "act", "acts", "a", "rest", "ih", "s", "hs"].map(|n| self.name(n));
        let state = sym::STATE;
        let mut all = vec![];
        let state_type = self.var_expr(machine, at);
        let state_param = |at| ParamBinder::new(state, Some(state_type), at);

        let params: Vec<ParamBinder> = fields.iter().map(|f| ParamBinder::new(f.name, Some(f.ty), f.span)).collect();
        let none = Range::default();
        let fields_list = self.tree.list(&params);
        let class = Decl::CaseClassDecl { annotations: none, name: machine, type_params: Range::default(), fields: fields_list, sort: None };
        all.push(self.tree.decl(class, at));

        let values: Vec<ExprId> = fields.iter().map(|f| f.init).collect();
        let body = self.call_expr(state_type, &values, at);
        all.push(self.new_def(New { name: init, params: &[], result: state_type, body, property: false }, at));

        let mut clauses = self.exprs(invariants);
        if clauses.len() < 2 {
            clauses.push(self.var_expr(sym::TRUE, at));
        }
        let last = clauses.pop().unwrap();
        let whole = clauses.into_iter().rev().fold(last, |right, left| {
            let at = self.span(left).to(self.span(right));
            self.tree.expr(Expr::BinaryOp { op: Op::And, left, right }, at)
        });
        let names: Vec<(Name, Span)> = fields.iter().map(|f| (f.name, f.span)).collect();
        let case = self.ctor_case(machine, sym::MK, &names, whole, at);
        let value = self.var_expr(state, at);
        let body = self.match_expr(value, &[case], at);
        let prop = self.tree.expr(Expr::Sort { prop: true, level: 0 }, at);
        all.push(self.new_def(New { name: inv, params: &[state_param(at)], result: prop, body, property: false }, at));

        let result = self.call_vars(inv, &[init], at);
        let verify = self.var_expr(sym::VERIFY, at);
        all.push(self.new_def(New { name: init_valid, params: &[], result, body: verify, property: true }, at));

        // For each action the constructor, the function and the proof that it keeps the invariant.
        let mut cases = vec![];
        for action in &actions {
            let at = action.span;
            let own = self.tree.get(action.params).to_vec();
            let name = self.text(action.name).to_owned();
            let function = self.name(&format!("{text}_{name}"));
            let preserves = self.name(&format!("{text}_{name}_preserves"));
            let mut locals = vec![];
            for f in fields.iter().filter(|f| f.name != state && own.iter().all(|p| p.name != f.name)) {
                let value = self.var_expr(state, at);
                let value = self.select_expr(value, f.name, at);
                locals.push(Stmt::LocalVal { name: f.name, ty: None, value, span: f.span });
            }
            let body = self.block_expr(&locals, action.body, at);
            let mut params = vec![state_param(at)];
            params.extend(&own);
            all.push(self.new_def(New { name: function, params: &params, result: state_type, body, property: false }, at));

            let names: Vec<Name> = params.iter().map(|p| p.name).collect();
            let next = self.call_vars(function, &names, at);
            let result = self.call_name(inv, &[next], at, at);
            let known = self.call_vars(inv, &[state], at);
            params.push(ParamBinder::new(held, Some(known), at));
            let verify = self.var_expr(sym::VERIFY, at);
            all.push(self.new_def(New { name: preserves, params: &params, result, body: verify, property: true }, at));

            let mut letters = name.chars();
            let ctor = letters.next().map_or("Act".into(), |c| c.to_uppercase().collect::<String>() + letters.as_str());
            cases.push((self.name(&ctor), own, function, preserves, at, action.params));
        }
        if actions.is_empty() {
            return Ok(all);
        }

        let ctors: Vec<EnumCaseDecl> =
            cases.iter().map(|c| EnumCaseDecl { name: c.0, fields: c.5, result: None, span: c.4 }).collect();
        let ctors = self.tree.list(&ctors);
        let types = Range::default();
        let choice = Decl::EnumDecl { annotations: none, name: action_type, type_params: types, index_params: types, sort: None, cases: ctors };
        all.push(self.tree.decl(choice, at));
        let action = self.var_expr(action_type, at);

        let (mut steps, mut proofs) = (vec![], vec![]);
        for (ctor, own, function, preserves, at, _) in &cases {
            let mut names = vec![state];
            names.extend(own.iter().map(|p| p.name));
            let mut args = vec![self.var_expr(state, *at)];
            args.extend(own.iter().map(|p| self.var_expr(p.name, p.span)));
            let body = self.call_name(*function, &args, *at, *at);
            let fields: Vec<(Name, Span)> = own.iter().map(|p| (p.name, p.span)).collect();
            steps.push(self.ctor_case(action_type, *ctor, &fields, body, *at));
            let binders = self.tree.list(&names[1..]);
            names.push(held);
            let term = self.call_vars(*preserves, &names, *at);
            let exact = self.tree.tactic(Tactic::Exact { term }, *at);
            proofs.push(TacticCaseBranch { ctor: *ctor, binders, body: self.tree.list(&[exact]), span: *at });
        }
        let value = self.var_expr(act, at);
        let body = self.match_expr(value, &steps, at);
        let mut params = vec![state_param(at), ParamBinder::new(act, Some(action), at)];
        all.push(self.new_def(New { name: step, params: &params, result: state_type, body, property: false }, at));

        let known = self.call_vars(inv, &[state], at);
        let known = ParamBinder::new(held, Some(known), at);
        params.push(known);
        let next = self.call_vars(step, &[state, act], at);
        let result = self.call_name(inv, &[next], at, at);
        let branches = self.tree.list(&proofs);
        let split = self.tree.tactic(Tactic::Cases { target: value, eq: None, cases: branches }, at);
        let body = self.by(&[split], at);
        all.push(self.new_def(New { name: step_preserves, params: &params, result, body, property: true }, at));
        if self.inductive(sym::LIST).is_none() {
            return Ok(all);
        }

        let list = self.var_expr(sym::LIST, at);
        let args = self.tree.list(&[action]);
        let many = self.tree.expr(Expr::TypeApp { callee: list, args }, at);
        let many = ParamBinder::new(acts, Some(many), at);
        let same = self.var_expr(state, at);
        let next = self.call_vars(step, &[state, a], at);
        let later = self.var_expr(rest, at);
        let later = self.call_name(run, &[later, next], at, at);
        let branches = [
            self.ctor_case(sym::LIST, sym::NIL, &[], same, at),
            self.ctor_case(sym::LIST, sym::CONS, &[(a, at), (rest, at)], later, at),
        ];
        let list_value = self.var_expr(acts, at);
        let body = self.match_expr(list_value, &branches, at);
        all.push(self.new_def(New { name: run, params: &[many, state_param(at)], result: state_type, body, property: false }, at));

        let end = self.call_vars(run, &[acts, state], at);
        let result = self.call_name(inv, &[end], at, at);
        let names = self.tree.list(&[state]);
        let revert = self.tree.tactic(Tactic::Revert { names }, at);
        let same = self.var_expr(hs, at);
        let next = self.call_vars(step, &[s, a], at);
        let kept = self.call_vars(step_preserves, &[s, a, hs], at);
        let later = self.call_name(ih, &[next, kept], at, at);
        let mut branches = vec![];
        for (ctor, binders, term) in [(sym::NIL, &[][..], same), (sym::CONS, &[a, rest, ih][..], later)] {
            let names = self.tree.list(&[s, hs]);
            let intro = self.tree.tactic(Tactic::Intro { names }, at);
            let exact = self.tree.tactic(Tactic::Exact { term }, at);
            let body = self.tree.list(&[intro, exact]);
            branches.push(TacticCaseBranch { ctor, binders: self.tree.list(binders), body, span: at });
        }
        let branches = self.tree.list(&branches);
        let induction = self.tree.tactic(Tactic::Induction { target: list_value, cases: branches }, at);
        let body = self.by(&[revert, induction], at);
        all.push(self.new_def(New { name: run_preserves, params: &[many, state_param(at), known], result, body, property: true }, at));

        let end = self.call_vars(run, &[acts, init], at);
        let result = self.call_name(inv, &[end], at, at);
        let term = self.call_vars(run_preserves, &[acts, init, init_valid], at);
        let exact = self.tree.tactic(Tactic::Exact { term }, at);
        let body = self.by(&[exact], at);
        all.push(self.new_def(New { name: always_valid, params: &[many], result, body, property: true }, at));
        Ok(all)
    }
}
