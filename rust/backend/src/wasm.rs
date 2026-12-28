//! WebAssembly with reference types. All values of the source are `externref`. Only tests of constructors return an
//! `i32`, for the structured branches of WebAssembly.

use std::collections::HashMap;
use tautic_extracted::{Expr, Module, Node, TextOp};
use tautic_kernel::term::{Fast, Name, Names};

const REF: u8 = 0x6f;
const I32: u8 = 0x7f;
const OWN: &str = "$own$";

fn uint(out: &mut Vec<u8>, mut n: usize) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}
fn sized(out: &mut Vec<u8>, bytes: &[u8]) {
    uint(out, bytes.len());
    out.extend_from_slice(bytes);
}
fn section(out: &mut Vec<u8>, id: u8, count: usize, entries: &[u8]) {
    let mut all = vec![];
    uint(&mut all, count);
    all.extend_from_slice(entries);
    out.push(id);
    sized(out, &all);
}

/// Gives the exports the names that the program wrote.
///
/// The compiler tells a project's `length` from the one of the standard library. Where the code contains only one of
/// them, it is called `length`. Otherwise the project's is `length_own`.
fn written(m: &Module, names: &Names) -> Fast<Name, String> {
    let all: Vec<Name> = m.data.iter().map(|d| d.name).chain(m.defs.iter().map(|d| d.name)).collect();
    if !all.iter().any(|n| names.get(*n).contains(OWN)) {
        return Fast::default();
    }
    let mut taken: std::collections::HashSet<String> = all.iter().map(|n| names.get(*n).to_owned()).collect();
    let renamed = all.iter().filter(|n| names.get(**n).contains(OWN)).map(|n| {
        let base = names.get(*n).replace(OWN, "");
        let others = (2..).map(|i| format!("{base}_own{i}"));
        let free = [base.clone(), format!("{base}_own")].into_iter().chain(others).find(|s| taken.insert(s.clone()));
        (*n, free.expect("a free name"))
    });
    renamed.collect()
}

/// The number of arguments, which are references, and the type of the result.
type Signature = (usize, u8);

struct Function {
    label: String,
    params: Vec<Name>,
    body: Expr,
}

#[derive(Default)]
struct Body {
    code: Vec<u8>,
    /// Where the number of a function of this module belongs. It follows those of all imports.
    calls: Vec<(usize, usize)>,
    locals: usize,
}

struct Emitter<'a> {
    m: &'a Module,
    names: &'a Names,
    written: Fast<Name, String>,
    functions: Vec<Function>,
    indices: Fast<Name, usize>,
    imports: Vec<(String, Signature)>,
    import_ids: HashMap<(String, Signature), usize>,
    // The function being compiled.
    body: Body,
    params: usize,
    env: Vec<(Name, usize)>,
}

type Res<T> = Result<T, String>;

pub fn emit(m: &Module, names: &Names) -> Res<Vec<u8>> {
    let written = written(m, names);
    let mut e = Emitter {
        m,
        names,
        written,
        functions: vec![],
        indices: m.defs.iter().enumerate().map(|(i, d)| (d.name, i)).collect(),
        imports: vec![],
        import_ids: HashMap::new(),
        body: Body::default(),
        params: 0,
        env: vec![],
    };
    for d in &m.defs {
        let f = Function { label: e.name(d.name).to_owned(), params: d.params.iter().map(|p| p.0).collect(), body: d.body };
        e.functions.push(f);
    }
    let mut bodies = vec![];
    while bodies.len() < e.functions.len() {
        let f = &e.functions[bodies.len()];
        e.params = f.params.len();
        e.env = f.params.iter().copied().zip(0..).collect();
        e.expr(f.body)?;
        bodies.push(std::mem::take(&mut e.body));
    }
    Ok(e.module(bodies))
}

impl Emitter<'_> {
    fn name(&self, n: Name) -> &str {
        self.written.get(&n).map_or_else(|| self.names.get(n), |s| s)
    }

    fn module(&self, bodies: Vec<Body>) -> Vec<u8> {
        let mut types: Vec<Signature> = vec![];
        let mut ids: HashMap<Signature, usize> = HashMap::new();
        let mut id = |s: Signature| {
            *ids.entry(s).or_insert_with(|| {
                types.push(s);
                types.len() - 1
            })
        };
        let (mut imports, mut functions, mut exports, mut code) = (vec![], vec![], vec![], vec![]);
        for (key, signature) in &self.imports {
            sized(&mut imports, b"tautic");
            sized(&mut imports, key.as_bytes());
            imports.push(0);
            uint(&mut imports, id(*signature));
        }
        for (i, f) in self.functions.iter().enumerate() {
            uint(&mut functions, id((f.params.len(), REF)));
            sized(&mut exports, f.label.as_bytes());
            exports.push(0);
            uint(&mut exports, self.imports.len() + i);
        }
        for b in &bodies {
            let mut all = vec![];
            if b.locals == 0 {
                all.push(0);
            } else {
                all.push(1);
                uint(&mut all, b.locals);
                all.push(REF);
            }
            let mut from = 0;
            for (at, callee) in &b.calls {
                all.extend_from_slice(&b.code[from..*at]);
                uint(&mut all, self.imports.len() + callee);
                from = *at;
            }
            all.extend_from_slice(&b.code[from..]);
            all.push(0x0b);
            sized(&mut code, &all);
        }
        let mut signatures = vec![];
        for (arity, result) in &types {
            signatures.push(0x60);
            uint(&mut signatures, *arity);
            signatures.extend(std::iter::repeat_n(REF, *arity));
            signatures.extend([1, *result]);
        }
        let mut out = vec![0, 97, 115, 109, 1, 0, 0, 0];
        section(&mut out, 1, types.len(), &signatures);
        section(&mut out, 2, self.imports.len(), &imports);
        section(&mut out, 3, self.functions.len(), &functions);
        section(&mut out, 7, self.functions.len(), &exports);
        section(&mut out, 10, bodies.len(), &code);
        out
    }

    fn put(&mut self, op: u8, n: usize) {
        self.body.code.push(op);
        uint(&mut self.body.code, n);
    }
    fn direct(&mut self, function: usize) {
        self.body.code.push(0x10);
        self.body.calls.push((self.body.code.len(), function));
    }
    fn host(&mut self, key: String, arity: usize, result: u8) {
        let next = self.imports.len();
        let key = (key, (arity, result));
        let index = match self.import_ids.get(&key) {
            Some(i) => *i,
            None => {
                self.imports.push(key.clone());
                self.import_ids.insert(key, next);
                next
            }
        };
        self.put(0x10, index);
    }
    fn save(&mut self) -> usize {
        let i = self.params + self.body.locals;
        self.body.locals += 1;
        self.put(0x21, i);
        i
    }
    fn local(&self, n: Name) -> Res<usize> {
        self.env.iter().rev().find(|v| v.0 == n).map(|v| v.1).ok_or_else(|| format!("Unresolved variable: {}", self.names.get(n)))
    }

    /// Evaluates `args` and gives them to the host.
    fn args(&mut self, key: String, args: &[Expr]) -> Res<()> {
        for a in args {
            self.expr(*a)?;
        }
        self.host(key, args.len(), REF);
        Ok(())
    }

    fn expr(&mut self, e: Expr) -> Res<()> {
        let m = self.m;
        let height = self.env.len();
        match m.get(e) {
            Node::Unit => self.body.code.extend([0xd0, REF]),
            node @ (Node::Int(_) | Node::BigInt(_)) => self.host(format!("int:{}", m.number(node).expect("a number")), 0, REF),
            Node::Text(s) => self.host(format!("text:{}", self.names.get(s)), 0, REF),
            Node::IntOp(op, args) => self.args(format!("z:{op:?}"), m.exprs.get(args))?,
            Node::TextOp(op, args) => self.args(format!("s:{}", text_op(op)), m.exprs.get(args))?,
            Node::Unreachable(_) => self.body.code.push(0x00),
            Node::Var(n) => {
                let i = self.local(n)?;
                self.put(0x20, i);
            }
            Node::Ctor { ind, ctor, args, .. } => {
                self.args(format!("ctor:{}:{}", self.name(ind), self.names.get(ctor)), m.exprs.get(args))?
            }
            Node::Let(n, value, body) => {
                self.expr(value)?;
                let i = self.save();
                self.env.push((n, i));
                self.expr(body)?;
            }
            Node::Lam(param, _, body) => {
                let captured = free(m, body, param);
                let places = captured.iter().map(|n| self.local(*n)).collect::<Res<Vec<_>>>()?;
                let label = format!("#lambda{}", self.functions.len());
                let key = format!("closure:{label}");
                self.functions.push(Function { label, params: captured.into_iter().chain([param]).collect(), body });
                for i in &places {
                    self.put(0x20, *i);
                }
                self.host(key, places.len(), REF);
            }
            Node::Const(..) | Node::App(..) => {
                let (mut head, mut args) = (e, vec![]);
                while let Node::App(f, a) = m.get(head) {
                    args.push(a);
                    head = f;
                }
                args.reverse();
                let rest = if let Node::Const(n, _) = m.get(head) {
                    let Some(&i) = self.indices.get(&n) else { return Err(format!("Unresolved Wasm function: {}", self.name(n))) };
                    let count = self.functions[i].params.len();
                    let supplied = count.min(args.len());
                    for a in &args[..supplied] {
                        self.expr(*a)?;
                    }
                    if supplied == count {
                        self.direct(i);
                    } else {
                        self.host(format!("closure:{}", self.name(n)), supplied, REF);
                    }
                    &args[supplied..]
                } else {
                    self.expr(head)?;
                    &args[..]
                };
                for a in rest {
                    self.expr(*a)?;
                    self.host("apply".into(), 2, REF);
                }
            }
            Node::Match(_, value, branches) => {
                self.expr(value)?;
                let value = self.save();
                for b in m.branches.get(branches) {
                    self.put(0x20, value);
                    self.host(format!("is:{}", self.names.get(b.ctor)), 1, I32);
                    self.body.code.extend([0x04, REF]); // if (result externref)
                    for (i, n) in m.names.get(b.fields).iter().enumerate().filter(|f| *f.1 != tautic_syntax::sym::WILD) {
                        self.put(0x20, value);
                        self.host(format!("field:{i}"), 1, REF);
                        let place = self.save();
                        self.env.push((*n, place));
                    }
                    self.expr(b.body)?;
                    self.env.truncate(height);
                    self.body.code.push(0x05); // else
                }
                self.body.code.push(0x00);
                self.body.code.extend(std::iter::repeat_n(0x0b, branches.len()));
            }
        }
        self.env.truncate(height);
        Ok(())
    }
}

/// The names that `wasm.mjs` gives to the operations.
fn text_op(op: TextOp) -> String {
    match op {
        TextOp::FromInt => "FromZ".into(),
        TextOp::IsInt => "IsZ".into(),
        TextOp::ToInt => "ToZ".into(),
        op => format!("{op:?}"),
    }
}

/// The variables of the body of a function that are not its parameter, in the order of their first use.
fn free(m: &Module, body: Expr, param: Name) -> Vec<Name> {
    fn go(m: &Module, e: Expr, bound: &mut Vec<Name>, out: &mut Vec<Name>) {
        let height = bound.len();
        match m.get(e) {
            Node::Var(n) => {
                if !bound.contains(&n) && !out.contains(&n) {
                    out.push(n);
                }
            }
            Node::Lam(n, _, b) => {
                bound.push(n);
                go(m, b, bound, out);
            }
            Node::Let(n, v, b) => {
                go(m, v, bound, out);
                bound.push(n);
                go(m, b, bound, out);
            }
            Node::Match(_, s, bs) => {
                go(m, s, bound, out);
                for b in m.branches.get(bs) {
                    bound.extend(m.names.get(b.fields));
                    go(m, b.body, bound, out);
                    bound.truncate(height);
                }
            }
            _ => m.each(e, |a| go(m, a, bound, out)),
        }
        bound.truncate(height);
    }
    let mut out = vec![];
    go(m, body, &mut vec![param], &mut out);
    out
}
