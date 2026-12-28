//! Everyday Japanese for statements, made by fixed rules. The words of the subject come from what the author already wrote:
//! a comment that asks a question above a function that returns Bool, and names such as `aStart` and `aEnd`. Without them the
//! names in the code are used.

use super::reading::{Reading, premises, truth};
use std::collections::{HashMap, HashSet};
use tautic_syntax::tree::{Def, Expr, ExprId, Op};

pub struct Japanese<'a> {
    pub reading: Reading<'a>,
    /// The question that each function answers, by name.
    pub questions: HashMap<String, String>,
    /// The variables in scope.
    pub variables: HashSet<String>,
}

/// One of the two ends of a thing.
struct Point {
    of: String,
    start: bool,
    partner: String,
}

/// `aStart` and `aEnd` are the two ends of A.
fn point(name: &str) -> Option<Point> {
    let (of, start) = match name.strip_suffix("Start") {
        Some(of) => (of, true),
        None => (name.strip_suffix("End")?, false),
    };
    if of.is_empty() || !of.chars().all(|c| c.is_ascii_alphanumeric()) {
        return None;
    }
    let partner = format!("{of}{}", if start { "End" } else { "Start" });
    Some(Point { of: if of.len() == 1 { of.to_ascii_uppercase() } else { of.into() }, start, partner })
}

/// Two ends of the same thing are told as one range.
pub fn listing(values: &[(String, String)]) -> String {
    let mut told = vec![];
    for (name, value) in values {
        let range = point(name).and_then(|p| Some((values.iter().find(|v| v.0 == p.partner)?, p)));
        match range {
            Some((end, p)) if p.start => told.push(format!("{}: {value}〜{}", p.of, end.1)),
            Some(_) => {}
            None => told.push(format!("{name}: {value}")),
        }
    }
    told.join("、")
}

/// A comment of one line that asks something, such as `// A と B が重なるか`.
pub fn question(comment: &str) -> Option<String> {
    let mut c = comment.trim();
    for end in ["。", "?", "？", "どうか"] {
        c = c.strip_suffix(end).unwrap_or(c);
    }
    (c.chars().count() > 1 && c.ends_with('か') && !c.contains('\n')).then(|| c.to_owned())
}

/// The verb of the question, or its negation. はい or いいえ if the form is not certain.
pub fn answer(question: &str, value: bool) -> String {
    let words = question.strip_suffix('か').unwrap_or(question);
    let verb = words.rsplit([' ', '\u{3000}', '、', 'が', 'は', 'を', 'に', 'で', 'と', 'も']).find(|w| !w.is_empty()).unwrap_or("");
    match negated(verb) {
        Some(_) if value => verb.into(),
        Some(no) => no,
        None => if value { "はい" } else { "いいえ" }.into(),
    }
}

/// Verbs of one character before る that do not change it. Every other kanji before る changes る to ら.
const ICHIDAN: &str = "見着出寝似煮得経診観居射鋳";
const UNCLEAR: [&str; 15] =
    ["しゃべる", "すべる", "かえる", "はいる", "しる", "きる", "ける", "へる", "いる", "くる", "ます", "です", "ない", "た", "だ"];

fn negated(verb: &str) -> Option<String> {
    let last = verb.chars().next_back()?;
    let stem = &verb[..verb.len() - last.len_utf8()];
    let before = stem.chars().next_back()?;
    if verb == "ある" {
        return Some("ない".into());
    }
    if let Some(noun) = verb.strip_suffix("する") {
        return Some(format!("{noun}しない"));
    }
    if verb.ends_with("できる") || verb.ends_with("ている") {
        return Some(format!("{stem}ない"));
    }
    if UNCLEAR.contains(&verb) || ["ます", "です", "ない"].iter().any(|end| verb.ends_with(end)) {
        return None;
    }
    if last != 'る' {
        const GODAN: [(char, char); 8] =
            [('う', 'わ'), ('く', 'か'), ('ぐ', 'が'), ('す', 'さ'), ('つ', 'た'), ('ぬ', 'な'), ('ぶ', 'ば'), ('む', 'ま')];
        return GODAN.iter().find(|g| g.0 == last).map(|g| format!("{stem}{}ない", g.1));
    }
    let is_kanji = ('\u{4e00}'..='\u{9fff}').contains(&before);
    if (is_kanji && ICHIDAN.contains(before)) || "いきぎしじちにひびみりえけげせぜてでねへべめれ".contains(before) {
        Some(format!("{stem}ない"))
    } else if is_kanji || "あかがさざただなはばまやらわうくすつぬふむゆるおこごそぞとどのほぼもよろ".contains(before) {
        Some(format!("{stem}らない"))
    } else {
        None
    }
}

fn flipped(op: Op) -> Option<Op> {
    match op {
        Op::Less => Some(Op::MoreEq),
        Op::MoreEq => Some(Op::Less),
        Op::More => Some(Op::LessEq),
        Op::LessEq => Some(Op::More),
        _ => None,
    }
}

impl Japanese<'_> {
    fn point(&self, e: ExprId) -> Option<Point> {
        let Expr::Var { name } = self.reading.tree[e] else { return None };
        point(&self.reading.name(name)).filter(|p| self.variables.contains(&p.partner))
    }

    fn called(&self, e: ExprId) -> Option<String> {
        let Expr::Call { callee, .. } = self.reading.tree[e] else { return None };
        if let Expr::Var { name } = self.reading.tree[callee] { Some(self.reading.name(name)) } else { None }
    }

    /// `f(...) === true`, as the name and the truth value.
    fn asked(&self, e: ExprId) -> Option<(String, bool)> {
        let (call, value) = truth(self.reading.tree, e)?;
        Some((self.called(call)?, value))
    }

    /// A clause that can stand before なら.
    pub fn clause(&self, e: ExprId) -> String {
        let tree = self.reading.tree;
        if let Some((a, value)) = truth(tree, e) {
            if let Some(f) = self.called(a) {
                return self.answered(&f, value);
            }
            return match tree[a] {
                Expr::BinaryOp { op, left, right } if flipped(op).is_some() => {
                    self.compare(if value { op } else { flipped(op).unwrap_or(op) }, left, right)
                }
                _ if value => self.clause(a),
                _ => format!("「{}」ではない", self.clause(a)),
            };
        }
        let quoted = |op, between: &str| {
            let mut all = vec![];
            self.joined(op, e, &mut all);
            all.into_iter().map(|p| format!("「{}」", self.clause(p))).collect::<Vec<_>>().join(between)
        };
        match tree[e] {
            Expr::BinaryOp { op, left, right } if flipped(op).is_some() => self.compare(op, left, right),
            Expr::BinaryOp { op: Op::OrElse, .. } => quoted(Op::OrElse, "か"),
            Expr::BinaryOp { op: Op::AndAlso, .. } => quoted(Op::AndAlso, "と") + "の両方",
            Expr::BinaryOp { op: Op::Same | Op::Equal, left, right } => {
                format!("{} と {} が等しい", self.reading.code(left), self.reading.code(right))
            }
            _ => match self.called(e).filter(|f| self.questions.contains_key(f)) {
                Some(f) => self.answered(&f, true),
                None => self.reading.code(e),
            },
        }
    }

    fn joined(&self, wanted: Op, e: ExprId, all: &mut Vec<ExprId>) {
        match self.reading.tree[e] {
            Expr::BinaryOp { op, left, right } if op == wanted => {
                self.joined(wanted, left, all);
                self.joined(wanted, right, all);
            }
            _ => all.push(e),
        }
    }

    /// The answer of `f` as a word, such as 重なる or 重ならない.
    fn said(&self, f: &str, value: bool) -> String {
        self.questions.get(f).map_or(value.to_string(), |q| answer(q, value))
    }

    fn answered(&self, f: &str, value: bool) -> String {
        if self.questions.contains_key(f) { format!("答えが「{}」", self.said(f, value)) } else { format!("{f} の答えが {value}") }
    }

    fn compare(&self, op: Op, l: ExprId, r: ExprId) -> String {
        let strict = op == Op::Less;
        match op {
            Op::More => return self.compare(Op::Less, r, l),
            Op::MoreEq => return self.compare(Op::LessEq, r, l),
            _ => {}
        }
        match (self.point(l), self.point(r)) {
            (Some(a), Some(b)) if a.of == b.of && a.start && !b.start => {
                format!("{} の始まりが終わりより前{}", a.of, if strict { "" } else { "か同じ" })
            }
            (Some(a), Some(b)) if !a.start && b.start && a.of != b.of => {
                if strict { format!("{} が終わり、間をあけて {} が始まる", a.of, b.of) } else { format!("{} が終わってから {} が始まる", a.of, b.of) }
            }
            (Some(a), Some(b)) if a.start && !b.start => {
                format!("{} が終わる{}に {} が始まる", b.of, if strict { "前" } else { "前か同時" }, a.of)
            }
            _ => format!("{} が {} {}", self.reading.code(l), self.reading.code(r), if strict { "より小さい" } else { "以下" }),
        }
    }

    /// The claim first, then what it takes for granted.
    pub fn statement(&self, p: &Def) -> String {
        let all = premises(self.reading.tree, p);
        let (ranges, others): (Vec<ExprId>, Vec<ExprId>) = all.into_iter().partition(|e| self.is_ordered(*e));
        let claim = p.result.map_or("?".into(), |c| self.whole(c));
        let whens: Vec<String> = others.iter().map(|e| self.when(*e)).collect();
        let whens = whens.join("、しかも");
        let asked = p.result.and_then(|c| self.asked(c));
        let only = if let [one] = others[..] { self.asked(one).filter(|_| asked.is_none()) } else { None };
        let main = match (only, p.result, asked) {
            (Some((f, value)), Some(c), _) => format!("「{}」と答えるのは、{}だけ。", self.said(&f, value), self.when(c)),
            (_, Some(_), _) if others.is_empty() => format!("いつでも、{claim}。"),
            (_, _, Some((f, value))) => format!("{whens}は、必ず「{}」と答える。", self.said(&f, value)),
            _ => format!("{whens}は、必ず{claim}。"),
        };
        main + if ranges.is_empty() { "" } else { "\n（始まりは、終わりより前とします）" }
    }

    /// A clause with とき.
    pub fn when(&self, e: ExprId) -> String {
        let c = self.whole(e);
        let direct = ["始まる", "小さい", "等しい", "ない"].iter().any(|end| c.ends_with(end));
        c + if direct { "とき" } else { "のとき" }
    }

    /// Two conditions that differ only in which of two things comes first are one condition.
    fn whole(&self, e: ExprId) -> String {
        let tree = self.reading.tree;
        if let Some((a, true)) = truth(tree, e)
            && matches!(tree[a], Expr::BinaryOp { .. })
        {
            return self.whole(a);
        }
        if let Expr::BinaryOp { op: Op::OrElse, left, right } = tree[e]
            && let (Some((a, b)), Some((c, d))) = (self.follows(left), self.follows(right))
            && (a, b) == (d, c)
        {
            return "片方が終わってから、もう片方が始まる".into();
        }
        self.clause(e)
    }

    /// `(a, b)` if the condition is that b starts once a is over.
    fn follows(&self, e: ExprId) -> Option<(String, String)> {
        let (l, r) = match self.reading.tree[e] {
            Expr::BinaryOp { op: Op::LessEq, left, right } => (left, right),
            Expr::BinaryOp { op: Op::MoreEq, left, right } => (right, left),
            _ => return None,
        };
        let (a, b) = (self.point(l)?, self.point(r)?);
        (!a.start && b.start && a.of != b.of).then_some((a.of, b.of))
    }

    /// Whether the condition is that the start of a thing comes before its end.
    fn is_ordered(&self, e: ExprId) -> bool {
        let (l, r) = match self.reading.tree[e] {
            Expr::BinaryOp { op: Op::Less, left, right } => (left, right),
            Expr::BinaryOp { op: Op::More, left, right } => (right, left),
            _ => return matches!(truth(self.reading.tree, e), Some((a, true)) if self.is_ordered(a)),
        };
        matches!((self.point(l), self.point(r)), (Some(a), Some(b)) if a.of == b.of && a.start)
    }

    /// What went wrong at a counterexample. The answer that the property asks for is given only if the property is about a
    /// single yes-or-no answer, so that only the other answer is left.
    pub fn failure(&self, p: &Def, values: &[(String, String)]) -> String {
        let premises = premises(self.reading.tree, p);
        let at = if values.is_empty() { String::new() } else { format!("\n  {}", listing(values)) };
        let mut answers: Vec<(String, bool)> = premises.iter().filter_map(|e| self.asked(*e)).collect();
        answers.extend(p.result.and_then(|e| self.asked(e)).map(|(f, value)| (f, !value)));
        let mut calls = 0;
        for e in premises.iter().copied().chain(p.result) {
            self.reading.tree.any(e, |e| {
                calls += matches!(self.reading.tree[e], Expr::Call { .. }) as u32;
                false
            });
        }
        if let ([(f, now)], 1) = (&answers[..], calls) {
            let (now, wanted) = (self.said(f, *now), self.said(f, !now));
            return format!("❌ {f} の答えが property と合いません{at}\n  今の答え: {now}\n  property どおりの答え: {wanted}");
        }
        let claim = p.result.map_or("?".into(), |e| self.whole(e));
        format!("❌ property が成り立ちません{at}\n  成り立たないこと: {claim}")
    }
}

#[cfg(test)]
mod tests {
    use super::{answer, negated};

    #[test]
    fn a_verb_is_negated_only_if_its_form_is_certain() {
        let sure = [
            ("重なる", "重ならない"),
            ("含まれる", "含まれない"),
            ("見る", "見ない"),
            ("入る", "入らない"),
            ("使う", "使わない"),
            ("空いている", "空いていない"),
            ("予約できる", "予約できない"),
            ("一致する", "一致しない"),
            ("足りる", "足りない"),
            ("読む", "読まない"),
        ];
        sure.iter().for_each(|(verb, no)| assert_eq!(negated(verb).as_deref(), Some(*no)));
        ["かえる", "有効", "済んだ", "終わりました", "ない", "いる"].iter().for_each(|v| assert_eq!(negated(v), None, "{v}"));
        assert_eq!(answer("この券は有効か", false), "いいえ");
    }
}
