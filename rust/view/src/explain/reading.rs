//! Fixed English wording for the statement of a property. `Japanese` has its own. No search and no guess is involved, so a
//! sentence always has the same parts as the statement. Anything without wording stays code.

use std::collections::HashMap;
use tautic_elab::{Name, Names};
use tautic_syntax::names::readable;
use tautic_syntax::tree::{Def, Expr, ExprId, Op, Spanned, Tree};

pub struct Reading<'a> {
    pub tree: &'a Tree,
    pub names: &'a Names,
    pub text: &'a str,
    /// What stands for variables.
    pub values: HashMap<String, String>,
}

/// The parameters that state a condition and not a value.
pub fn premises(tree: &Tree, p: &Def) -> Vec<ExprId> {
    let types = tree.get(p.value_params).iter().filter_map(|b| b.ty);
    types.filter(|t| matches!(tree[*t], Expr::BinaryOp { .. } | Expr::UnaryOp { .. } | Expr::Exists { .. })).collect()
}

/// `a === true` or `a == false`, as `a` and the truth value.
pub fn truth(tree: &Tree, e: ExprId) -> Option<(ExprId, bool)> {
    let Expr::BinaryOp { op: Op::Same | Op::Equal, left, right } = tree[e] else { return None };
    if let Expr::BoolLit { value } = tree[right] { Some((left, value)) } else { None }
}

fn opposite(op: Op) -> &'static str {
    match op {
        Op::Less => "≥",
        Op::LessEq => ">",
        Op::More => "≤",
        _ => "<",
    }
}

impl<'a> Reading<'a> {
    pub fn new(tree: &'a Tree, names: &'a Names, text: &'a str) -> Reading<'a> {
        Reading { tree, names, text, values: HashMap::new() }
    }

    pub fn name(&self, n: Name) -> String {
        readable(self.names.get(n)).into_owned()
    }

    pub fn code(&self, e: ExprId) -> String {
        match self.tree[e] {
            Expr::Var { name } => {
                let name = self.name(name);
                self.values.get(&name).cloned().unwrap_or(name)
            }
            Expr::ZLit { value } | Expr::LargeLit { value } => self.tree.bigs[value.0 as usize].to_string(),
            Expr::IntLit { value } => value.to_string(),
            Expr::BoolLit { value } => value.to_string(),
            Expr::Call { callee, args } => {
                let args: Vec<String> = self.tree.get(args).iter().map(|a| self.code(*a)).collect();
                format!("{}({})", self.code(callee), args.join(", "))
            }
            Expr::Select { receiver, member } => format!("{}.{}", self.atom(receiver), self.name(member)),
            Expr::UnaryOp { op, operand } => format!("{}{}", op.text(), self.atom(operand)),
            Expr::BinaryOp { op, left, right } => {
                let op = match op {
                    Op::LessEq => "≤",
                    Op::MoreEq => "≥",
                    Op::Same | Op::Equal => "=",
                    Op::Unequal => "≠",
                    other => other.text(),
                };
                format!("{} {op} {}", self.atom(left), self.atom(right))
            }
            _ => self.source(e.span(self.tree)),
        }
    }

    /// The source on one line.
    pub fn source(&self, at: tautic_syntax::Span) -> String {
        let text = self.text.get(at.start as usize..at.end as usize).unwrap_or("");
        text.split_ascii_whitespace().collect::<Vec<_>>().join(" ")
    }

    fn atom(&self, e: ExprId) -> String {
        if matches!(self.tree[e], Expr::BinaryOp { .. }) { format!("({})", self.code(e)) } else { self.code(e) }
    }

    pub fn sentence(&self, e: ExprId) -> String {
        if let Some((a, value)) = truth(self.tree, e) {
            return match self.tree[a] {
                _ if value => self.sentence(a),
                Expr::BinaryOp { op: op @ (Op::Less | Op::LessEq | Op::More | Op::MoreEq), left, right } => {
                    format!("{} {} {}", self.code(left), opposite(op), self.code(right))
                }
                Expr::BinaryOp { .. } => format!("not ({})", self.sentence(a)),
                _ => format!("{} is false", self.code(a)),
            };
        }
        match self.tree[e] {
            Expr::BinaryOp { op: Op::OrElse, left, right } => format!("{} or {}", self.part(left), self.part(right)),
            Expr::BinaryOp { op: Op::AndAlso, left, right } => format!("{} and {}", self.part(left), self.part(right)),
            Expr::BinaryOp { op: Op::Same | Op::Equal, left, right } => format!("{} equals {}", self.code(left), self.code(right)),
            Expr::Call { .. } => format!("{} is true", self.code(e)),
            _ => self.code(e),
        }
    }

    fn part(&self, e: ExprId) -> String {
        let is_joined = matches!(self.tree[e], Expr::BinaryOp { op: Op::OrElse | Op::AndAlso, .. });
        if is_joined { format!("({})", self.sentence(e)) } else { self.sentence(e) }
    }

    fn parts_of(&self, p: &Def) -> (String, String) {
        let conditions: Vec<String> = premises(self.tree, p).into_iter().map(|e| self.sentence(e)).collect();
        (conditions.join(", "), p.result.map_or("?".into(), |e| self.sentence(e)))
    }

    pub fn statement(&self, p: &Def) -> String {
        let (conditions, claim) = self.parts_of(p);
        if conditions.is_empty() { format!("Always: {claim}") } else { format!("Whenever {conditions}: {claim}") }
    }

    /// The statement at the values of a counterexample.
    pub fn failure(&self, p: &Def) -> String {
        let (conditions, claim) = self.parts_of(p);
        let conditions = if conditions.is_empty() { conditions } else { conditions + ", but " };
        format!("{conditions}this does not hold: {claim}")
    }
}
