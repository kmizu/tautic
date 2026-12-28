//! The C functions that a program calls. The runtime finds each one in a table by its name and by the way its values are
//! passed, see `foreign.c`.

use std::fmt::Write;

pub struct Foreign {
    /// The type `long` of C has 32 bits.
    short_long: bool,
    /// Names, and a letter for the result and each argument.
    functions: Vec<(String, String)>,
    libraries: Vec<String>,
}

fn add<T: PartialEq>(all: &mut Vec<T>, new: T) {
    if !all.contains(&new) {
        all.push(new);
    }
}
/// Without the empty parts at the end.
fn split(s: &str, by: char) -> Vec<&str> {
    let mut parts: Vec<&str> = s.split(by).collect();
    while parts.len() > 1 && parts.last() == Some(&"") {
        parts.pop();
    }
    parts
}
fn strip<'a>(s: &'a str, prefix: &str) -> &'a str {
    s.strip_prefix(prefix).unwrap_or(s)
}
fn llvm(c: char) -> &'static str {
    match c {
        'w' => "i32",
        'l' => "i64",
        'd' => "double",
        'v' => "void",
        _ => "ptr",
    }
}

impl Foreign {
    pub fn new(windows: bool) -> Foreign {
        Foreign { short_long: windows, functions: vec![], libraries: vec![] }
    }

    /// What the linker needs. The standard library of C and its mathematics are always there.
    pub fn flags(&self) -> Vec<String> {
        self.libraries.iter().filter(|l| *l != "c" && !(*l == "m" && self.short_long)).map(|l| format!("-l{l}")).collect()
    }

    fn abi(&self, of: &str) -> char {
        match of {
            "i32" | "u32" => 'w',
            "i64" | "u64" | "size" => 'l',
            "long" | "ulong" => if self.short_long { 'w' } else { 'l' },
            "f64" => 'd',
            _ => 'p',
        }
    }

    /// Adds the functions of a signature.
    pub fn add(&mut self, signature: &str) {
        let parts = split(signature, ' ');
        let [library, symbol, result, ref params @ ..] = parts[..] else { return };
        add(&mut self.libraries, library.to_owned());
        let mut passed = String::new();
        for p in params {
            let p = strip(strip(p, "?"), "own:");
            if p.starts_with('>') {
                passed.push('p');
            } else if let Some(rest) = p.strip_prefix('=') {
                passed.push(self.abi(rest.split(':').next().unwrap_or("")));
            } else if p.starts_with("room:") {
                passed.push_str("pp");
            } else if p.starts_with("sized:") {
                passed.push('p');
                passed.push(self.abi(split(p, ':').last().unwrap_or(&"")));
            } else {
                passed.push(self.abi(p));
            }
        }
        let returned = strip(result, "?");
        let kind = if returned == "void" { 'v' } else { self.abi(returned) };
        add(&mut self.functions, (symbol.to_owned(), format!("{kind}{passed}")));
        if let ["sized", _, length, sizer] = split(returned, ':')[..] {
            let length = self.abi(length);
            add(&mut self.functions, (sizer.to_owned(), format!("{length}{passed}")));
        }
        for p in [result].iter().chain(params) {
            let p = strip(p.trim_start_matches(['>', '?']), "own:");
            if let ["ptr", _, closer] = split(p, ':')[..]
                && closer != "-"
            {
                add(&mut self.functions, (closer.to_owned(), "vp".to_owned()));
            }
        }
    }

    /// The table and what it needs. `module` is the rest of the program, which may declare some functions itself.
    pub fn emit(&self, module: &str) -> String {
        let mut out = String::new();
        let mut entries = vec![];
        for (i, (name, passed)) in self.functions.iter().enumerate() {
            let types: Vec<&str> = passed.chars().skip(1).map(llvm).collect();
            let result = llvm(passed.chars().next().unwrap_or('v'));
            let key = format!("{name}:{passed}");
            let first = self.functions.iter().find(|f| f.0 == *name).is_some_and(|f| f.1 == *passed);
            let symbol = format!("@{name}(");
            let known = |module: &str| module.lines().any(|l| (l.starts_with("declare ") || l.starts_with("define ")) && l.contains(&symbol));
            if first && !(module.contains(&symbol) && known(module)) {
                let _ = writeln!(out, "declare {result} @{name}({})", types.join(", "));
            }
            // Java counts UTF-16 units.
            let _ = writeln!(out, "@foreign_name_{i} = internal constant [{} x i8] c\"{key}\\00\"", key.encode_utf16().count() + 1);
            let _ = writeln!(out, "define internal void @foreign_{i}(ptr %s) {{");
            for (k, t) in types.iter().enumerate() {
                let _ = writeln!(out, "  %a{k} = getelementptr i64, ptr %s, i64 {}\n  %v{k} = load {t}, ptr %a{k}, align 8", k + 1);
            }
            let args: Vec<String> = types.iter().enumerate().map(|(k, t)| format!("{t} %v{k}")).collect();
            let call = format!("call {result} @{name}({})", args.join(", "));
            if result == "void" {
                let _ = writeln!(out, "  {call}");
            } else {
                let _ = writeln!(out, "  %r = {call}\n  store {result} %r, ptr %s, align 8");
            }
            out.push_str("  ret void\n}\n");
            entries.push(format!("{{ ptr, ptr }} {{ ptr @foreign_name_{i}, ptr @foreign_{i} }}"));
        }
        let n = entries.len();
        let _ = writeln!(out, "@taut_foreign_table = constant [{n} x {{ ptr, ptr }}] [{}]", entries.join(", "));
        let _ = writeln!(out, "@taut_foreign_count = constant i32 {n}");
        out
    }
}
