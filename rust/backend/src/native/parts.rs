//! Divides LLVM IR so that several processes can optimize it at the same time.
//!
//! A part has some of the functions, and copies of small functions of the other parts, so that a call can still become
//! the code of the function. This reads the text that [`crate::llvm`] and clang write: each function begins with
//! `define` in one line and ends with a line `}`.

use std::collections::HashMap;

/// A function with more lines is not copied.
const SMALL: usize = 60;
/// How many calls deep functions are copied, except those that have to be inlined.
const DEPTH: usize = 3;
/// How much work is worth a process.
const LINES: usize = 4000;

struct Function<'a> {
    name: &'a str,
    /// All lines, from `define` to `}`.
    text: &'a str,
    lines: usize,
    /// The functions that it names, without repetitions.
    uses: Vec<usize>,
}

/// The text of a module.
pub struct Ir<'a> {
    text: &'a str,
    functions: Vec<Function<'a>>,
    /// Everything outside of functions.
    rest: Vec<&'a str>,
}

/// The names after `@`, with the quotes if they have some.
fn names(text: &str) -> impl Iterator<Item = &str> {
    text.match_indices('@').filter_map(|(i, _)| {
        let name = &text[i + 1..];
        let end = match name.strip_prefix('"') {
            Some(rest) => rest.find('"')? + 2,
            None => name.find(|c: char| !(c.is_ascii_alphanumeric() || "_.$-".contains(c))).unwrap_or(name.len()),
        };
        (end > 0).then(|| &name[..end])
    })
}

impl<'a> Ir<'a> {
    pub fn read(text: &'a str) -> Ir<'a> {
        let (mut functions, mut rest) = (vec![], vec![]);
        let mut left = text;
        while !left.is_empty() {
            let line = left.lines().next().unwrap_or("");
            let mut end = line.len();
            if line.starts_with("define ") {
                end = left.find("\n}").map_or(left.len(), |i| i + 2);
                let text = &left[..end];
                let name = names(line).next().expect("a function has a name");
                functions.push(Function { name, text, lines: text.lines().count(), uses: vec![] });
            } else if !line.is_empty() {
                rest.push(line);
            }
            left = left[end..].trim_start_matches(['\r', '\n']);
        }
        let ids: HashMap<&str, usize> = functions.iter().enumerate().map(|(i, f)| (f.name, i)).collect();
        for (i, f) in functions.iter_mut().enumerate() {
            let mut uses: Vec<usize> = names(f.text).filter_map(|n| ids.get(n).copied()).filter(|u| *u != i).collect();
            uses.sort_unstable();
            uses.dedup();
            f.uses = uses;
        }
        Ir { text, functions, rest }
    }

    /// Which functions the program can reach.
    fn reachable(&self) -> Vec<bool> {
        let ids: HashMap<&str, usize> = self.functions.iter().enumerate().map(|(i, f)| (f.name, i)).collect();
        let mut open: Vec<usize> = (0..self.functions.len()).filter(|i| !self.functions[*i].is_internal()).collect();
        open.extend(self.rest.iter().flat_map(|l| names(l)).filter_map(|n| ids.get(n)));
        let mut found = vec![false; self.functions.len()];
        while let Some(i) = open.pop() {
            if !std::mem::replace(&mut found[i], true) {
                open.extend(&self.functions[i].uses);
            }
        }
        found
    }

    /// The program in at most `limit` parts.
    pub fn split(&self, limit: usize) -> Vec<String> {
        let used = self.reachable();
        let all: Vec<usize> = (0..self.functions.len()).filter(|i| used[*i]).collect();
        let total: usize = all.iter().map(|i| self.functions[*i].lines).sum();
        let count = (total / LINES).clamp(1, limit.max(1));
        if count == 1 {
            return vec![self.text.into()];
        }
        let mut parts = vec![vec![]; count];
        let mut sizes = vec![0; count];
        for (size, group) in self.groups(&all, total / count / 2) {
            let least = (0..count).min_by_key(|i| sizes[*i]).expect("a part");
            sizes[least] += size;
            parts[least].extend(group);
        }
        parts.iter().enumerate().map(|(i, own)| self.part(own, i == 0)).collect()
    }

    /// Functions that belong together, the largest groups first. A function with one user is best inlined there.
    fn groups(&self, all: &[usize], limit: usize) -> Vec<(usize, Vec<usize>)> {
        fn find(root: &[usize], mut i: usize) -> usize {
            while root[i] != i {
                i = root[i];
            }
            i
        }
        let mut users: Vec<Vec<usize>> = vec![vec![]; self.functions.len()];
        for &i in all {
            self.functions[i].uses.iter().for_each(|u| users[*u].push(i));
        }
        let mut root: Vec<usize> = (0..self.functions.len()).collect();
        let mut size: Vec<usize> = self.functions.iter().map(|f| f.lines).collect();
        for &i in all {
            if let [user] = users[i][..] {
                let (a, b) = (find(&root, i), find(&root, user));
                if a != b && size[a] + size[b] <= limit {
                    root[a] = b;
                    size[b] += size[a];
                }
            }
        }
        let mut groups: Vec<(usize, Vec<usize>)> = size.into_iter().map(|s| (s, vec![])).collect();
        all.iter().for_each(|i| groups[find(&root, *i)].1.push(*i));
        groups.retain(|g| !g.1.is_empty());
        groups.sort_by_key(|g| std::cmp::Reverse(g.0));
        groups
    }

    /// The module with the functions `own`. The first part also has the constants.
    fn part(&self, own: &[usize], first: bool) -> String {
        #[derive(Clone, Copy, PartialEq)]
        enum Have {
            No,
            Name,
            Copy,
            Own,
        }
        let mut have = vec![Have::No; self.functions.len()];
        own.iter().for_each(|i| have[*i] = Have::Own);
        let mut open: Vec<(usize, usize)> = own.iter().map(|i| (*i, 0)).collect();
        let mut copies = vec![];
        // Breadth first, so that each function is found with the fewest calls.
        let mut at = 0;
        while at < open.len() {
            let (i, depth) = open[at];
            at += 1;
            for &u in &self.functions[i].uses {
                let f = &self.functions[u];
                let copied = f.is_inlined() || depth < DEPTH && f.lines <= SMALL;
                if copied && matches!(have[u], Have::No | Have::Name) {
                    have[u] = Have::Copy;
                    copies.push(u);
                    open.push((u, depth + 1));
                } else if have[u] == Have::No {
                    have[u] = Have::Name;
                }
            }
        }
        let mut out = String::new();
        let mut line = |l: &str| {
            out.push_str(l);
            out.push('\n');
        };
        let ids: HashMap<&str, usize> = self.functions.iter().enumerate().map(|(i, f)| (f.name, i)).collect();
        for l in &self.rest {
            match Global::read(l) {
                None => line(l),
                Some(g) if first => {
                    names(g.value).filter_map(|n| ids.get(n)).for_each(|&i| {
                        if have[i] == Have::No {
                            have[i] = Have::Name;
                        }
                    });
                    line(&g.shared());
                }
                Some(g) => line(&g.elsewhere()),
            }
        }
        for (i, f) in self.functions.iter().enumerate() {
            match have[i] {
                Have::No => (),
                Have::Name => line(&f.declaration()),
                Have::Copy => line(&f.copy()),
                Have::Own => line(&f.shared()),
            }
        }
        out
    }

    /// The module with other names for what only it can name, so that other modules can name it too.
    pub fn shared(&self, prefix: &str) -> String {
        let globals = self.rest.iter().filter_map(|l| Global::read(l)).filter(|g| g.is_internal()).map(|g| g.name);
        let functions = self.functions.iter().filter(|f| f.is_internal()).map(|f| f.name);
        let local: HashMap<&str, String> = globals
            .chain(functions)
            .map(|n| (n, if let Some(rest) = n.strip_prefix('"') { format!("\"{prefix}{rest}") } else { format!("{prefix}{n}") }))
            .collect();
        let mut text = String::new();
        for l in &self.rest {
            text += &Global::read(l).map_or_else(|| l.to_string(), |g| g.shared());
            text.push('\n');
        }
        for f in &self.functions {
            text += &f.shared();
            text.push('\n');
        }
        let mut out = String::with_capacity(text.len());
        let mut done = 0;
        for name in names(&text) {
            if let Some(new) = local.get(name) {
                let start = name.as_ptr() as usize - text.as_ptr() as usize;
                out.push_str(&text[done..start]);
                out.push_str(new);
                done = start + name.len();
            }
        }
        out.push_str(&text[done..]);
        out
    }

    /// Only copies of the small functions, for inlining. The code has to come from the whole module.
    pub fn copies(&self) -> String {
        let mut out = String::new();
        for l in &self.rest {
            out += &Global::read(l).map_or_else(|| l.to_string(), |g| g.elsewhere());
            out.push('\n');
        }
        for f in &self.functions {
            out += &if f.lines <= SMALL || f.is_inlined() { f.copy() } else { f.declaration() };
            out.push('\n');
        }
        out
    }
}

/// A definition that several modules can have, as the headers of Windows make them. The part that has it must keep it for
/// the others, even if it does not use it.
fn kept(definition: &str) -> String {
    let (head, rest) = definition.split_once('\n').unwrap_or((definition, ""));
    let head = head.replacen("linkonce_odr ", "weak_odr ", 1);
    if rest.is_empty() { head } else { format!("{head}\n{rest}") }
}

impl Function<'_> {
    fn head(&self) -> &str {
        self.text.lines().next().unwrap_or("")
    }
    fn is_internal(&self) -> bool {
        self.text.starts_with("define internal ")
    }
    fn is_inlined(&self) -> bool {
        self.head().contains(" alwaysinline")
    }
    /// What follows the words for the linker.
    fn plain(&self) -> &str {
        let mut rest = self.text.strip_prefix("define ").unwrap_or(self.text);
        const WORDS: [&str; 6] = ["internal ", "linkonce_odr ", "weak_odr ", "available_externally ", "hidden ", "dso_local "];
        while let Some(next) = WORDS.iter().find_map(|w| rest.strip_prefix(w)) {
            rest = next;
        }
        rest
    }
    fn shared(&self) -> String {
        if !self.is_internal() {
            return kept(self.text);
        }
        // Its group has the old name. With the new name, no other module has the same function, so it needs no group.
        let (head, body) = self.plain().split_once('\n').unwrap_or((self.plain(), ""));
        format!("define hidden {}\n{body}", head.replacen(" comdat", "", 1))
    }
    fn copy(&self) -> String {
        let visible = if self.is_visible() { "" } else { "hidden " };
        // Only a definition for the linker belongs to a group.
        let (head, body) = self.plain().split_once('\n').unwrap_or((self.plain(), ""));
        format!("define available_externally {visible}{}\n{body}", head.replacen(" comdat", "", 1))
    }
    /// Whether it can have the default visibility of C.
    fn is_visible(&self) -> bool {
        !self.is_internal() && !self.head().contains(" hidden ")
    }
    fn declaration(&self) -> String {
        let head = self.plain().lines().next().unwrap_or("").trim_end_matches(['{', ' ']);
        // What clang writes after the attributes belongs to a definition.
        let head = head.split(" !").next().unwrap_or(head).replacen(" comdat", "", 1);
        format!("declare {}{head}", if self.is_visible() { "" } else { "hidden " })
    }
}

/// `@name = internal global i64 0`
struct Global<'a> {
    name: &'a str,
    /// Such as `internal unnamed_addr`.
    words: &'a str,
    /// `global` or `constant`
    kind: &'a str,
    ty: &'a str,
    value: &'a str,
}

impl Global<'_> {
    fn read(line: &str) -> Option<Global<'_>> {
        let name = line.starts_with('@').then(|| names(line).next())??;
        let rest = line[1 + name.len()..].strip_prefix(" = ")?;
        let (at, kind) = ["global", "constant"]
            .iter()
            .filter_map(|k| Some((if rest.starts_with(&format!("{k} ")) { 0 } else { rest.find(&format!(" {k} "))? + 1 }, *k)))
            .min()?;
        let after = &rest[at + kind.len() + 1..];
        let mut depth = 0;
        let end = after.char_indices().find(|(_, c)| {
            match c {
                '[' | '{' | '<' | '(' => depth += 1,
                ']' | '}' | '>' | ')' => depth -= 1,
                _ => (),
            }
            depth == 0 && matches!(c, ' ' | ',')
        });
        let (ty, value) = after.split_at(end.map_or(after.len(), |e| e.0));
        Some(Global { name, words: rest[..at].trim_end(), kind, ty, value })
    }
    fn is_internal(&self) -> bool {
        self.words.split(' ').any(|w| w == "internal" || w == "private")
    }
    fn is_external(&self) -> bool {
        self.words.split(' ').any(|w| w == "external")
    }
    fn shared(&self) -> String {
        let words = kept(&format!("{} ", self.words)).replacen("internal", "hidden", 1).replacen("private", "hidden", 1);
        let words = words.trim();
        format!("@{} = {words}{}{} {}{}", self.name, if words.is_empty() { "" } else { " " }, self.kind, self.ty, self.value)
    }
    /// The declaration for a module that does not have the value.
    fn elsewhere(&self) -> String {
        let hidden = if self.is_internal() || self.words.contains("hidden") { "hidden " } else { "" };
        let local = self.words.split_inclusive(' ').find(|w| w.starts_with("thread_local")).map_or("", |w| w.trim_end());
        let space = if local.is_empty() { "" } else { " " };
        if self.is_external() {
            return format!("@{} = {} {} {}{}", self.name, self.words, self.kind, self.ty, self.value);
        }
        format!("@{} = external {hidden}{local}{space}{} {}", self.name, self.kind, self.ty)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const IR: &str = "@a = internal unnamed_addr constant [2 x ptr] [ptr @small, ptr null], align 8
@b = thread_local global i32 0
@c = external global i32
declare void @outside()
define internal i64 @small(i64 %x) alwaysinline {
  ret i64 %x
}
define internal void @unused() {
  ret void
}
define i64 @main() {
  %a = call i64 @small(i64 1)
  ret i64 %a
}
";

    #[test]
    fn a_large_module_has_each_used_function_once() {
        let body = "  %x = add i64 1, 1\n".repeat(LINES);
        let main = "  %a = call i64 @f0()\n  %b = call i64 @f1()\n  ret i64 0\n";
        let text = format!("define i64 @main() {{\n{main}}}\n{}", (0..3).map(|i| format!("define internal i64 @f{i}() {{\n{body}  ret i64 %x\n}}\n")).collect::<String>());
        let parts = Ir::read(&text).split(8);
        let count = |what: &str| parts.iter().filter(|p| p.contains(what)).count();
        assert_eq!(parts.len(), 2);
        assert_eq!((count("define i64 @main"), count("define hidden i64 @f0"), count("define hidden i64 @f1")), (1, 1, 1));
        assert_eq!((count("declare hidden i64 @f"), count("@f2")), (1, 0));
        assert_eq!(Ir::read(IR).split(8), [IR]);
    }

    #[test]
    fn a_part_declares_what_the_others_have() {
        let ir = Ir::read(IR);
        let main = ir.functions.iter().position(|f| f.name == "main").unwrap();
        let part = ir.part(&[main], false);
        assert!(part.contains("@a = external hidden constant [2 x ptr]\n"), "{part}");
        assert!(part.contains("@b = external thread_local global i32\n"), "{part}");
        assert!(part.contains("@c = external global i32\n"), "{part}");
        assert!(part.contains("define available_externally hidden i64 @small(i64 %x) alwaysinline {"), "{part}");
    }

    #[test]
    fn definitions_of_headers_stay_for_other_parts() {
        let ir = "$f = comdat any
$c = comdat any
@c = linkonce_odr dso_local unnamed_addr constant i8 0, comdat, align 1
define linkonce_odr dso_local i32 @f() #0 comdat {
  ret i32 0
}
define i32 @main() {
  %a = call i32 @f()
  ret i32 %a
}
";
        let ir = Ir::read(ir);
        let first = ir.part(&[0], true);
        assert!(first.contains("@c = weak_odr dso_local unnamed_addr constant i8 0, comdat, align 1\n"), "{first}");
        assert!(first.contains("define weak_odr dso_local i32 @f() #0 comdat {\n"), "{first}");
        let other = ir.part(&[1], false);
        assert!(other.contains("define available_externally i32 @f() #0 {\n"), "{other}");
        assert_eq!(ir.functions[0].declaration(), "declare i32 @f() #0");
        // The part of a runtime is read again.
        assert_eq!(Ir::read(&first).functions[0].copy(), ir.functions[0].copy());
    }

    #[test]
    fn copies_in_headers_stay_copies() {
        // The headers of macOS have these.
        let ir = "define available_externally i32 @sign(float %x) alwaysinline {
  ret i32 0
}
define i32 @main() {
  %a = call i32 @sign(float 0.0)
  ret i32 %a
}
";
        let ir = Ir::read(ir);
        for part in [ir.part(&[0], true), ir.part(&[1], false), ir.copies()] {
            assert!(part.contains("define available_externally i32 @sign(float %x) alwaysinline {\n"), "{part}");
        }
        assert_eq!(ir.functions[0].declaration(), "declare i32 @sign(float %x) alwaysinline");
    }

    #[test]
    fn local_names_get_a_prefix() {
        let text = Ir::read(IR).shared("taut.");
        assert!(text.contains("@taut.a = hidden unnamed_addr constant [2 x ptr] [ptr @taut.small, ptr null], align 8"), "{text}");
        assert!(text.contains("call i64 @taut.small(i64 1)") && text.contains("define i64 @main"), "{text}");
        let text = Ir::read("$f = comdat any\ndefine internal void @f() #1 comdat {\n  ret void\n}\n").shared("taut.");
        assert!(text.contains("define hidden void @taut.f() #1 {\n  ret void\n}\n"), "{text}");
    }
}
