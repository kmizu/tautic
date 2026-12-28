//! Fixed wording for the steps of a proof.

use super::Words;
use tautic_syntax::tree::{ExprId, Spanned, TacId, Tactic};

/// The text for a proof that holds by itself.
pub fn computed(words: &Words) -> String {
    words.say("すぐに成り立つ", "holds by computation").into()
}

/// The text for a goal without a step.
pub fn open(words: &Words) -> String {
    words.say("まだ証明されていない", "not proved yet").into()
}

fn condition(words: &Words, e: ExprId) -> String {
    match words {
        Words::Japanese(j) => j.clause(e),
        Words::English(r) => r.code(e),
    }
}

/// Nothing for a step that only tidies the goal.
pub fn step(words: &Words, t: TacId) -> Option<String> {
    let reading = words.reading();
    let on = |x: ExprId, ja: &str, en: &str| match words {
        Words::Japanese(_) => format!("{} {ja}", reading.code(x)),
        Words::English(_) => format!("{en} {}", reading.code(x)),
    };
    Some(match reading.tree[t] {
        Tactic::Intro { .. }
        | Tactic::Simp { .. }
        | Tactic::Rewrite { .. }
        | Tactic::Unfold { .. }
        | Tactic::Rename { .. }
        | Tactic::Revert { .. }
        | Tactic::ByCases { .. } => return None,
        Tactic::Cases { target, .. } => on(target, "の形で分けて考える", "split on the shape of"),
        Tactic::Induction { target, .. } => on(target, "についての帰納法", "induction on"),
        Tactic::Have { ty, .. } => match words {
            Words::Japanese(j) => format!("先に「{}」を示す", j.clause(ty)),
            Words::English(r) => format!("first show {}", r.sentence(ty)),
        },
        Tactic::Omega { .. } | Tactic::Arith => words.say("大小を比べると成り立つ", "holds by arithmetic").into(),
        Tactic::Refl | Tactic::Decide | Tactic::Trivial => computed(words),
        Tactic::Assumption => words.say("条件そのもの", "is one of the conditions").into(),
        Tactic::AutoVerify { .. } | Tactic::Auto { .. } => words.say("自動で証明", "proved automatically").into(),
        Tactic::Sorry | Tactic::Hole { .. } => open(words),
        _ => format!("`{}`", reading.source(t.span(reading.tree))),
    })
}

/// Which case a goal is, after a step that splits on a condition.
pub fn branch(words: &Words, parent: Option<TacId>, index: usize) -> String {
    match (parent.map(|t| words.reading().tree[t]), words) {
        (Some(Tactic::ByCases { .. }), _) if index > 0 => words.say("そうでないとき", "otherwise").into(),
        (Some(Tactic::ByCases { cond, .. }), Words::Japanese(j)) => j.when(cond),
        (Some(Tactic::ByCases { cond, .. }), _) => format!("if {}", condition(words, cond)),
        _ => String::new(),
    }
}
