//! Formats a source file without a parser.
//!
//! Line breaks and comments stay where the author put them. Indentation follows the brackets, two spaces for each line
//! that opens one. A line that the author indented further than the one it belongs to, such as the body of a `case`, gets
//! two more. Spacing changes only where it cannot affect how the tokens are read.

use std::collections::HashMap;
use std::sync::Arc;
use tautic_syntax::lexer::{Kind, Token, tokenize};
use tautic_syntax::source::{NO_FILE, Problem};
use tautic_syntax::{Session, Span};

/// The formatted text, or why the file stays as it is. The error lies in file 1.
pub fn format(text: &str) -> Result<String, Problem> {
    let tokens = tokens(text)?;
    let result = layout(text, &tokens);
    // The rules below should never change a token. Refuse to write the file if one did.
    if self::tokens(&result).is_ok_and(|after| shape(text, &tokens) == shape(&result, &after)) {
        return Ok(result);
    }
    let message = "Formatting would change the meaning of this file. It was left as it is".into();
    Err(Problem { code: "F001", message, file: NO_FILE, span: Span::default(), hint: None, warning: false })
}

fn tokens(text: &str) -> Result<Vec<Token>, Problem> {
    let mut session = Session::default();
    let file = session.add(String::new(), Arc::from(text));
    tokenize(&mut session.names, &mut Vec::new(), file, text, Span::new(0, text.len())).map_err(|e| *e)
}

fn part(text: &str, span: Span) -> &str {
    &text[span.start as usize..span.end as usize]
}

/// What the parser can observe: tokens, line breaks and whether brackets touch a name before them.
fn shape<'a>(text: &'a str, tokens: &[Token]) -> Vec<(Kind, &'a str, bool, bool)> {
    let one = |(i, t): (usize, &Token)| {
        let before = i.checked_sub(1).map(|i| tokens[i]);
        let touches = opens(t.kind)
            && before.is_some_and(|b| matches!(b.kind, Kind::Ident | Kind::RParen | Kind::RBracket) && b.span.end == t.span.start);
        (t.kind, part(text, t.span), t.kind != Kind::Eof && before.is_some() && t.first, touches)
    };
    tokens.iter().enumerate().map(one).collect()
}

fn opens(kind: Kind) -> bool {
    matches!(kind, Kind::LParen | Kind::LBracket | Kind::LBrace)
}

fn closes(kind: Kind) -> bool {
    matches!(kind, Kind::RParen | Kind::RBracket | Kind::RBrace)
}

/// A token or a comment.
#[derive(Clone, Copy)]
struct Item {
    /// `None` for a comment.
    kind: Option<Kind>,
    span: Span,
}

impl Item {
    fn opens(&self) -> bool {
        self.kind.is_some_and(opens)
    }
    fn closes(&self) -> bool {
        self.kind.is_some_and(closes)
    }
}

struct Frame {
    /// The indentation of the closing bracket.
    outer: i32,
    /// The new indentation for each original one inside.
    lines: HashMap<usize, i32>,
    levels: Vec<usize>,
}

impl Frame {
    fn new(outer: i32) -> Frame {
        Frame { outer, lines: HashMap::new(), levels: vec![] }
    }

    fn indent(&mut self, original: usize) -> i32 {
        while self.levels.last().is_some_and(|&l| l >= original) {
            self.levels.pop();
        }
        self.levels.push(original);
        self.outer + 2 * self.levels.len() as i32
    }
}

fn layout(text: &str, tokens: &[Token]) -> String {
    let newline = if text.contains("\r\n") { "\r\n" } else { "\n" };
    let mut out = String::with_capacity(text.len());
    let mut frames = vec![Frame::new(-2)];
    let (mut indent, mut original) = (0, 0);
    let items = items(text, tokens);
    let closings = closing_indents(text, &items);
    let mut previous: Option<Item> = None;
    for (i, item) in items.iter().enumerate() {
        let gap = &text[previous.map_or(0, |p| p.span.end as usize)..item.span.start as usize];
        let breaks = gap.matches('\n').count();
        let closes = item.closes();
        let inside = frames.len() > 1;
        match previous {
            Some(p) if breaks == 0 => out.push_str(&space(p, *item, gap)),
            _ => {
                if previous.is_some() {
                    out.push_str(&newline.repeat(breaks.min(2)));
                }
                let top = frames.len() - 1;
                original = width(text, item.span.start as usize);
                indent = if closes { frames[top].outer.max(0) } else { frames[top].indent(original) };
                // A line such as `} else {` belongs to the statement around the bracket it closes.
                frames[top - (closes && inside) as usize].lines.insert(original, indent);
                out.push_str(&" ".repeat(indent as usize));
            }
        }
        out.push_str(part(text, item.span));
        if item.opens() {
            // A signature may continue on a deeper line than the one its body closes on.
            let outer = closings.get(&i).filter(|c| **c < original).and_then(|c| frames[frames.len() - 1].lines.get(c));
            frames.push(Frame::new(*outer.unwrap_or(&indent)));
        } else if closes && inside {
            frames.pop();
        }
        previous = Some(*item);
    }
    if !out.is_empty() {
        out.push_str(newline);
    }
    out
}

/// How far `offset` is indented. A tab counts as two spaces.
fn width(text: &str, offset: usize) -> usize {
    let line = &text[text[..offset].rfind('\n').map_or(0, |i| i + 1)..offset];
    line.chars().map(|c| if c == '\t' { 2 } else { c.len_utf16() }).sum()
}

/// The original indentation of each closing bracket that starts a line, by its opening bracket.
fn closing_indents(text: &str, items: &[Item]) -> HashMap<usize, usize> {
    let mut open = vec![];
    let mut found = HashMap::new();
    for (i, item) in items.iter().enumerate() {
        if item.opens() {
            open.push(i);
        } else if item.closes() && let Some(start) = open.pop() {
            let from = item.span.start as usize;
            if text[items[i - 1].span.end as usize..from].contains('\n') {
                found.insert(start, width(text, from));
            }
        }
    }
    found
}

fn space(left: Item, right: Item, gap: &str) -> String {
    use Kind::*;
    let some = if gap.is_empty() { "" } else { " " };
    let binary = |k: Kind| {
        matches!(k, FatArrow | ThinArrow | LeftArrow | Eq | EqEqEq | BangEqEq | EqEq | BangEq | AmpAmp | PipePipe | PlusPlus)
    };
    let text = match (left.kind, right.kind) {
        // Authors align trailing comments.
        (_, None) if gap.is_empty() => " ",
        (_, None) => return gap.replace('\t', "  "),
        (None, _) => some,
        (Some(l), Some(r)) => match (l, r) {
            (LParen | LBracket, _) | (_, Comma | Semi | RParen | RBracket) => "",
            (Comma | Semi, _) => " ",
            (LBrace, RBrace) => return gap.chars().take(1).collect(),
            (LBrace, _) | (_, RBrace) => " ",
            _ if binary(l) || binary(r) => " ",
            (Ident | RParen | RBracket, Colon) => "",
            (Colon, _) => " ",
            // `case A   =>` columns are handled above. Elsewhere one space is enough.
            _ => some,
        },
    };
    text.into()
}

/// The white space of Java, which leaves out spaces that do not break.
pub fn is_space(c: char) -> bool {
    ('\u{1c}'..='\u{1f}').contains(&c) || (c.is_whitespace() && !matches!(c, '\u{85}' | '\u{a0}' | '\u{2007}' | '\u{202f}'))
}

/// Tokens and the comments between them, in order.
fn items(text: &str, tokens: &[Token]) -> Vec<Item> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut at = 0;
    for t in tokens {
        comments(text, at, t.span.start as usize, &mut out);
        if t.kind != Kind::Eof {
            out.push(Item { kind: Some(t.kind), span: t.span });
        }
        at = t.span.end as usize;
    }
    out
}

fn comments(text: &str, from: usize, until: usize, out: &mut Vec<Item>) {
    let bytes = &text.as_bytes()[..until];
    let mut i = from;
    while i < until {
        let start = i;
        if bytes[i..].starts_with(b"//") {
            i = text[i..until].find('\n').map_or(until, |n| i + n);
            let end = start + text[start..i].trim_end_matches(is_space).len();
            out.push(Item { kind: None, span: Span::new(start, end) });
        } else if bytes[i..].starts_with(b"/*") {
            let mut depth = 0;
            loop {
                match &bytes[i..] {
                    [b'/', b'*', ..] => (depth, i) = (depth + 1, i + 2),
                    [b'*', b'/', ..] => (depth, i) = (depth - 1, i + 2),
                    _ => i += 1,
                }
                if depth == 0 {
                    break;
                }
            }
            out.push(Item { kind: None, span: Span::new(start, i) });
        } else {
            i += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::files::{Scan, scan};
    use std::path::Path;

    fn check(text: &str, expected: &str) {
        assert_eq!(format(text).unwrap(), expected);
        assert_eq!(format(expected).unwrap(), expected);
    }

    #[test]
    fn indents_by_brackets_keeps_deeper_bodies_and_normalizes_spacing() {
        let text = "
import   Prelude.*



def f[A](x:BigInt,ys :List[A]):BigInt={
      x match {
      case 0z=>1z
      case _   =>
          val y = [x,2z ]
          x+1z   // why
      }
 }
";
        let expected = "import Prelude.*

def f[A](x: BigInt, ys: List[A]): BigInt = {
  x match {
    case 0z => 1z
    case _ =>
      val y = [x, 2z]
      x+1z   // why
  }
}
";
        check(text, expected);
    }

    #[test]
    fn a_body_after_a_wrapped_signature_lines_up_with_the_declaration() {
        let head = "def addSafe(x: BigInt)\n  : BigInt\n  requires (x <= 100z) = {\n";
        let text = format!("{head} x\n}}\ndef g = {{\n  if (a) {{\n  b\n  }} else {{\n  c\n  }}\n}}\n");
        let expected = format!("{head}  x\n}}\ndef g = {{\n  if (a) {{\n    b\n  }} else {{\n    c\n  }}\n}}\n");
        check(&text, &expected);
    }

    #[test]
    fn comments_strings_and_symbol_runs_are_copied_as_they_are() {
        let text = r#"/* outer /* inner */
     kept */
def s = { "a ,b  {" }
def t = { s"${f( 1z )}  x" }  // tail
def u = { a ∧ b → ¬ c }
def v = { -1z }
// last
"#;
        check(text, text);
    }

    #[test]
    fn line_endings_stay_the_same_and_a_broken_file_is_refused() {
        assert_eq!(format("def a = { 1z }  \r\n\r\n\r\ndef b = { 2z }").unwrap(), "def a = { 1z }\r\n\r\ndef b = { 2z }\r\n");
        assert!(format("def a = { \"open }\n").is_err());
        assert_eq!(format("").unwrap(), "");
    }

    #[test]
    fn every_file_in_the_repository_is_formatted_and_stays_the_same() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let files = scan(&["stdlib", "examples", "web"].map(|d| root.join(d)), Scan::default()).unwrap();
        assert!(files.len() > 100);
        for file in files {
            let text = std::fs::read_to_string(&file).unwrap();
            assert!(format(&text).unwrap() == text, "{}", file.display());
        }
    }
}
