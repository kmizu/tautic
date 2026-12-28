//! Debug information for LLVM IR, as DWARF metadata nodes.
//!
//! Every variable is a 64-bit word whose type is a typedef named as in the source. The string `taut_debug_types` in the
//! executable describes the data types, so that a debugger can show the values.

use crate::code::Program;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Write;
use std::path::{Component, Path, PathBuf};
use tautic_extracted::{At, Facts, Module, Ty, Type, Types};
use tautic_kernel::term::{Name, Names};
use tautic_syntax::names::readable;
use tautic_syntax::{FileId, Session};

/// Marks a place whose value was moved out. No constructor or integer has this pattern in a variable of a data type, and
/// the runtime frees it like any other word.
pub const MOVED: i64 = -9223372036854775807;

pub struct Debug<'a> {
    pub program: &'a Program,
    session: &'a Session,
    facts: &'a Facts,
    m: &'a Module,
    source: FileId,
    nodes: String,
    known: HashMap<String, u32>,
    files: HashMap<FileId, u32>,
    count: u32,
    /// The types of variables.
    shown: Vec<Ty>,
    is_shown: HashSet<Ty>,
    unit: u32,
    retained: u32,
    globals: u32,
    signature: u32,
    word: u32,
    flags: [u32; 2],
    /// The variable `taut_debug_types`. On macOS, dsymutil drops types that no variable mentions, so its type mentions
    /// all of them.
    pub table: u32,
}

fn string(s: &str) -> String {
    let mut out = String::from('"');
    for b in s.bytes() {
        if (32..127).contains(&b) && b != b'"' && b != b'\\' {
            out.push(b as char);
        } else {
            let _ = write!(out, "\\{b:02X}");
        }
    }
    out + "\""
}

/// Without `.` and `..`.
fn normal(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in std::path::absolute(path).unwrap_or_else(|_| path.to_owned()).components() {
        match part {
            Component::CurDir => (),
            Component::ParentDir => {
                out.pop();
            }
            part => out.push(part),
        }
    }
    out
}

impl<'a> Debug<'a> {
    pub fn new(program: &'a Program, session: &'a Session, facts: &'a Facts, source: FileId) -> Debug<'a> {
        let mut d = Debug {
            program,
            session,
            facts,
            m: &program.module,
            source,
            nodes: String::new(),
            known: HashMap::new(),
            files: HashMap::new(),
            // The first two are written at the end.
            count: 2,
            shown: vec![],
            is_shown: HashSet::new(),
            unit: 0,
            retained: 0,
            globals: 1,
            signature: 0,
            word: 0,
            flags: [0; 2],
            table: 0,
        };
        let file = d.file(source);
        d.unit = d.add(format!(
            "distinct !DICompileUnit(language: DW_LANG_C11, file: !{file}, producer: \"tautic\", isOptimized: false, runtimeVersion: 0, \
             retainedTypes: !{}, globals: !{}, emissionKind: FullDebug)",
            d.retained, d.globals
        ));
        let none = d.node("!{null}".into());
        d.signature = d.node(format!("!DISubroutineType(types: !{none})"));
        // A structure and not an integer, because debuggers print an integer beside its summary.
        let bits = d.node("!DIBasicType(name: \"word\", size: 64, encoding: DW_ATE_unsigned)".into());
        let member = d.node(format!("!DIDerivedType(tag: DW_TAG_member, name: \"word\", baseType: !{bits}, size: 64)"));
        let members = d.node(format!("!{{!{member}}}"));
        d.word = d.node(format!("!DICompositeType(tag: DW_TAG_structure_type, name: \"value\", size: 64, elements: !{members})"));
        d.flags = [d.node("!{i32 7, !\"Dwarf Version\", i32 4}".into()), d.node("!{i32 2, !\"Debug Info Version\", i32 3}".into())];
        d.table = d.count;
        d.count += 1;
        d
    }

    fn add(&mut self, content: String) -> u32 {
        let _ = writeln!(self.nodes, "!{} = {content}", self.count);
        self.count += 1;
        self.count - 1
    }
    fn node(&mut self, content: String) -> u32 {
        if let Some(id) = self.known.get(&content) {
            return *id;
        }
        let id = self.add(content.clone());
        self.known.insert(content, id);
        id
    }
    fn file(&mut self, file: FileId) -> u32 {
        if let Some(id) = self.files.get(&file) {
            return *id;
        }
        let path = normal(Path::new(&self.session.sources[file as usize].path));
        let text = |p: Option<&Path>| p.map_or(String::new(), |p| p.to_string_lossy().into_owned());
        let name = text(path.file_name().map(Path::new));
        let id = self.node(format!("!DIFile(filename: {}, directory: {})", string(&name), string(&text(path.parent()))));
        self.files.insert(file, id);
        id
    }
    fn names(&self) -> &'a Names {
        &self.session.names
    }

    /// The name in the source and where the definition is.
    pub fn definition(&self, name: Name) -> Option<(String, At)> {
        let at = self.facts.site(self.names(), name);
        let text = self.names().get(name);
        let own = self.facts.sites.contains_key(&name);
        at.is_some().then(|| (readable(if own { text } else { text.strip_suffix("_wf").unwrap_or(text) }).into(), at))
    }
    pub fn function(&mut self, name: &str, at: At) -> u32 {
        let (file, line) = (self.file(at.file), at.start(self.session).0);
        self.add(format!(
            "distinct !DISubprogram(name: {}, scope: !{file}, file: !{file}, line: {line}, type: !{}, scopeLine: {line}, \
             spFlags: DISPFlagLocalToUnit | DISPFlagDefinition, unit: !{})",
            string(name),
            self.signature,
            self.unit
        ))
    }
    pub fn block(&mut self, scope: u32, at: At) -> u32 {
        let (file, (line, column)) = (self.file(at.file), at.start(self.session));
        self.add(format!("distinct !DILexicalBlock(scope: !{scope}, file: !{file}, line: {line}, column: {column})"))
    }
    pub fn location(&mut self, scope: u32, at: At) -> u32 {
        let (line, column) = at.start(self.session);
        self.node(format!("!DILocation(line: {line}, column: {column}, scope: !{scope})"))
    }
    fn typedef(&mut self, types: &Types, t: Ty) -> u32 {
        let name = string(&show(types, self.names(), t));
        self.node(format!("!DIDerivedType(tag: DW_TAG_typedef, name: {name}, baseType: !{})", self.word))
    }
    /// `argument` counts from 1 and is 0 for other variables.
    pub fn variable(&mut self, name: Name, t: Ty, scope: u32, at: At, argument: usize) -> u32 {
        if self.is_shown.insert(t) {
            self.shown.push(t);
        }
        let ty = self.typedef(&self.m.types, t);
        let argument = if argument > 0 { format!("arg: {argument}, ") } else { String::new() };
        let name = self.names().get(name);
        // The elaborator names its own variables with a leading underscore.
        let hidden = if name.starts_with('_') { ", flags: DIFlagArtificial" } else { "" };
        let (file, line) = (self.file(at.file), at.start(self.session).0);
        self.add(format!(
            "!DILocalVariable(name: {}, {argument}scope: !{scope}, file: !{file}, line: {line}, type: !{ty}{hidden})",
            string(&readable(name))
        ))
    }

    /// The types of variables and of everything inside them, so that a debugger can name the type of a field. A type that
    /// grows with every step ends the search.
    fn reachable(&self, types: &mut Types) -> Vec<Ty> {
        let mut found = vec![Ty::ANY];
        found.extend(self.shown.iter().filter(|t| **t != Ty::ANY));
        let mut seen: HashSet<Ty> = found.iter().copied().collect();
        let mut queue: VecDeque<Ty> = self.shown.iter().copied().collect();
        while found.len() < 5000
            && let Some(t) = queue.pop_front()
        {
            let Type::Data(n, args) = types.get(t) else { continue };
            let mut inside = types.args(args).to_vec();
            if let Some(d) = self.m.data.iter().find(|d| d.name == n) {
                let by: Vec<_> = d.params.iter().copied().zip(inside.iter().copied()).collect();
                inside.extend(d.constructors.iter().flat_map(|c| &c.fields).map(|f| types.substitute(f.1, &by)));
            }
            for t in inside {
                if size(types, t) <= 40 && seen.insert(t) {
                    found.push(t);
                    queue.push_back(t);
                }
            }
        }
        found
    }

    /// What a debugger needs to read the values, as JSON.
    pub fn types(&self) -> String {
        let names = self.names();
        let list = |items: Vec<String>| format!("[{}]", items.join(","));
        let types: Vec<String> = self
            .m
            .data
            .iter()
            .map(|d| {
                let own = readable(names.get(d.name));
                let constructors = d.constructors.iter().map(|c| {
                    let name = if names.get(c.name) == "Mk" { &own } else { names.get(c.name) };
                    let fields = c.fields.iter().map(|(n, t)| {
                        format!("{{\"name\":{},\"type\":{}}}", json(names.get(*n)), json(&show(&self.m.types, names, *t)))
                    });
                    format!("{{\"name\":{},\"fields\":{}}}", json(name), list(fields.collect()))
                });
                let params = list(d.params.iter().map(|p| json(names.get(*p))).collect());
                format!("{}:{{\"params\":{params},\"constructors\":{}}}", json(&own), list(constructors.collect()))
            })
            .collect();
        format!("{{\"version\":1,\"types\":{{{}}}}}", types.join(","))
    }

    pub fn footer(&mut self) -> String {
        let mut types = self.m.types.clone();
        let reachable = self.reachable(&mut types);
        let refs: Vec<String> = reachable.into_iter().map(|t| format!("!{}", self.typedef(&types, t))).collect();
        let refs = refs.join(", ");
        let all = self.node(format!("!{{null, {refs}}}"));
        let all = self.node(format!("!DISubroutineType(types: !{all})"));
        let all = self.node(format!("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: !{all}, size: 64)"));
        let file = self.file(self.source);
        let variable = self.add(format!(
            "distinct !DIGlobalVariable(name: \"taut_debug_types\", scope: !{}, file: !{file}, type: !{all}, isLocal: false, isDefinition: true)",
            self.unit
        ));
        let table = self.table;
        format!(
            "!llvm.dbg.cu = !{{!{}}}\n!llvm.module.flags = !{{!{}, !{}}}\n{}\
             !{table} = !DIGlobalVariableExpression(var: !{variable}, expr: !DIExpression())\n!{} = !{{!{table}}}\n!{} = !{{{refs}}}\n",
            self.unit, self.flags[0], self.flags[1], self.nodes, self.globals, self.retained
        )
    }
}

fn json(s: &str) -> String {
    let mut out = String::from('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if c < ' ' => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out + "\""
}

fn size(types: &Types, t: Ty) -> usize {
    match types.get(t) {
        Type::Data(_, args) => 1 + types.args(args).iter().map(|a| size(types, *a)).sum::<usize>(),
        Type::Fun(a, b) => 1 + size(types, a) + size(types, b),
        _ => 1,
    }
}

fn show(types: &Types, names: &Names, t: Ty) -> String {
    match types.get(t) {
        Type::Unit => "Unit".into(),
        Type::Int => "BigInt".into(),
        Type::String => "String".into(),
        Type::Any => "?".into(),
        Type::Var(n) => names.get(n).into(),
        Type::Data(n, args) => {
            let name = readable(names.get(n));
            if args.is_empty() {
                return name.into();
            }
            let args: Vec<String> = types.args(args).iter().map(|a| show(types, names, *a)).collect();
            format!("{name}[{}]", args.join(", "))
        }
        Type::Fun(a, b) => {
            let (from, to) = (show(types, names, a), show(types, names, b));
            if matches!(types.get(a), Type::Fun(..)) { format!("({from}) => {to}") } else { format!("{from} => {to}") }
        }
    }
}
