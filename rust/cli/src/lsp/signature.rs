//! The parameters of the call around the cursor.

use super::definitions::{Definitions, Signature};
use super::places::offset;
use tautic_elab::json::Json;
use tautic_elab::obj;
use tautic_syntax::lexer::{Kind, tokenize};
use tautic_syntax::source::{Session, Span};

struct Frame {
    close: Kind,
    index: usize,
    commas: usize,
}

/// `current` has the names of the document if it has no syntax errors. Otherwise `recover` reads its start, completed.
pub fn help(
    text: &str,
    (line, col): (u32, u32),
    current: Option<&Definitions>,
    recover: impl FnOnce(&str) -> Option<Definitions>,
) -> Option<Json> {
    use Kind::*;
    let prefix = &text[..offset(text, line, col)?];
    let mut session = Session::default();
    let file = session.add(String::new(), prefix.into());
    let tokens = tokenize(&mut session.names, &mut vec![], file, prefix, Span::new(0, prefix.len())).ok()?;
    let mut stack: Vec<Frame> = vec![];
    // Where the type arguments begin that end just before a call.
    let mut generic = vec![];
    for (index, t) in tokens.iter().enumerate() {
        let mut open = |close| stack.push(Frame { close, index, commas: 0 });
        match t.kind {
            LParen => open(RParen),
            LBracket => open(RBracket),
            LBrace => open(RBrace),
            Comma => {
                if let Some(f) = stack.last_mut() {
                    f.commas += 1;
                }
            }
            RParen | RBracket | RBrace => match stack.pop() {
                Some(f) if f.close == t.kind => {
                    if f.close == RBracket {
                        generic.push((index, f.index));
                    }
                }
                _ => stack.clear(),
            },
            _ => (),
        }
    }
    let at = stack.iter().rposition(|f| f.close == RParen)?;
    let frame = &stack[at];
    let before = frame.index.checked_sub(1)?;
    let index = generic.iter().find(|g| g.0 == before).map_or(frame.index, |g| g.1).checked_sub(1)?;
    let declared = index > 0 && matches!(tokens[index - 1].kind, KwDef | KwProperty | KwCase | KwClass | KwAxiom);
    if declared || tokens[index].kind != Ident {
        return None;
    }
    let recovered;
    let definitions = match current {
        Some(d) => d,
        None => {
            let close = |f: &Frame| match f.close {
                RParen => ")",
                RBracket => "]",
                _ => "}",
            };
            let suffix: String = stack[..=at].iter().rev().map(close).collect();
            recovered = recover(&format!("{}?{suffix}", &prefix[..tokens[frame.index].span.end as usize]))?;
            &recovered
        }
    };
    let (line, col) = session.sources[file as usize].place(tokens[index].span.start);
    let found: &Signature = definitions.signature(line - 1, col - 1).filter(|s| s.params.len() > frame.commas)?;
    let params: Json = found.params.iter().map(|p| obj! { "label": p }).collect();
    Some(obj! {
        "signatures": Json::Arr(vec![obj! { "label": found.label(), "parameters": params }]),
        "activeSignature": 0,
        "activeParameter": frame.commas,
    })
}
