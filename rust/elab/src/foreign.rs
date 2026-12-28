//! `foreign` declarations. A function becomes an ordinary definition that describes the call with the values of
//! `stdlib/CTypes.taut`, so the kernel learns nothing new about C.
//!
//! The first argument of `HostOp.CallC` tells the runtime how to call: the library, the C name, the type of the result
//! and those of the parameters, separated by spaces.
//!  - `i32 u32 i64 u64 long ulong size f64 str`, and `void` for a result
//!  - `sized:str:N` and `sized:bytes:N` for an address and a length. A result has `:f` with the function for the length
//!  - `ptr:T:f` for a pointer of the type `T` that `f` closes, `-` if nothing does
//!  - `=t:n` for a constant, `>t` for an `out` parameter, `room:N` for memory to fill
//!  - `own:` before a `ptr` that C closes, and `?` before what may be NULL

use crate::terms::View;
use crate::{Diag, Elab, Name, Res, Span, Term, sym};
use num_bigint::BigInt;
use tautic_syntax::names::readable;
use tautic_syntax::tree::{Decl, DeclId, Def, Expr, ExprId, Mark, Op, ParamBinder, Passing, Range, Spanned};

const MOST_PARAMS: u32 = 30;

/// How a value crosses the border.
#[derive(Clone)]
enum Kind {
    Whole(&'static str),
    Real,
    Text,
    Sized { bytes: bool, length: &'static str },
    /// Its type in the program, and the function that closes it.
    Pointer(Name, String),
    Room(&'static str),
    Address,
}

/// A value that comes back, and whether it may be NULL.
type Value = (bool, Kind);

fn is_name(s: &str) -> bool {
    !s.starts_with(|c: char| c.is_ascii_digit()) && !s.is_empty() && s.chars().all(|c| c == '_' || c.is_ascii_alphanumeric())
}

fn is_library(s: &str) -> bool {
    !s.starts_with('-') && !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric() || "_-+.".contains(c))
}

impl Kind {
    fn code(&self, e: &Elab) -> String {
        match self {
            Kind::Whole(c) => (*c).into(),
            Kind::Real => "f64".into(),
            Kind::Text => "str".into(),
            Kind::Sized { bytes, length } => format!("sized:{}:{length}", if *bytes { "bytes" } else { "str" }),
            Kind::Pointer(n, f) => format!("ptr:{}:{f}", readable(e.text(*n))),
            Kind::Room(n) => format!("room:{n}"),
            Kind::Address => "address".into(),
        }
    }
}

/// Builds the definition. All of its parts stand at the place of the annotation.
struct Build<'a> {
    e: &'a mut Elab,
    at: Span,
    library: Name,
}

impl Elab {
    fn foreign_mark(&self, annotations: Range<Mark>) -> Mark {
        *self.tree.get(annotations).iter().find(|a| a.name == sym::FOREIGN).expect("a foreign declaration")
    }

    fn closer_name(&mut self, ty: Name) -> Name {
        let text = format!("{}_closer", self.text(ty));
        self.name(&text)
    }

    /// The definition that remembers how to close the pointers of a type.
    pub(crate) fn foreign_closer(&mut self, d: DeclId) -> Res<Def> {
        let Decl::CaseClassDecl { annotations, name, .. } = self.tree[d] else { unreachable!("not a class") };
        let mark = self.foreign_mark(annotations);
        let args = self.exprs(mark.args);
        let closer = args[1..].iter().find_map(|&a| if let Expr::StrLit { value } = self.tree[a] { Some(value) } else { None });
        let library = self.library_name(args.first().copied(), mark.span)?;
        let how = format!("{} {}", self.text(library), closer.map_or("-", |n| self.text(n)));
        let value = self.name(&how);
        let body = self.tree.expr(Expr::StrLit { value }, mark.span);
        Ok(Def {
            annotations: Range::default(),
            name: self.closer_name(name),
            type_params: Range::default(),
            value_params: Range::default(),
            result: Some(self.var_expr(sym::STRING, mark.span)),
            body,
            property: false,
            partial: false,
            termination_by: None,
            decreasing_by: None,
            requires: Range::default(),
            ensures: Range::default(),
            anonymous: false,
            span: d.span(&self.tree),
        })
    }

    fn library_name(&self, arg: Option<ExprId>, at: Span) -> Res<Name> {
        let Some((value, at)) = arg.and_then(|a| match self.tree[a] {
            Expr::StrLit { value } => Some((value, self.span(a))),
            _ => None,
        }) else {
            return self.fail("E100", "Expected the name of a library", at);
        };
        if is_library(self.text(value)) {
            return Ok(value);
        }
        self.fail("E100", format!("'{}' is not the name of a library. Write \"z\" for libz", self.text(value)), at)
    }

    pub(crate) fn foreign_function(&mut self, d: Def) -> Res<Def> {
        let mark = self.foreign_mark(d.annotations);
        let at = mark.span;
        let c_call = self.name("CCall");
        if !self.declared(c_call) {
            return self.fail("E100", "A foreign function needs 'import Foreign.*'", at);
        }
        let args = self.exprs(mark.args);
        let library = self.library_name(args.first().copied(), at)?;
        let Some(&Expr::StrLit { value: sizer }) = args.get(1).map(|&a| &self.tree[a]) else {
            return self.fail("E100", "Expected the name of a library", at);
        };
        let symbol = match self.tree[d.body] {
            Expr::StrLit { value } if is_name(self.text(value)) => value,
            _ => return self.fail("E100", "Expected the name of a C function", self.span(d.body)),
        };
        Build { e: self, at, library }.function(d, sizer, symbol, &args[2..])
    }
}

impl Build<'_> {
    fn reject<T>(&self, why: impl Into<String>, at: Span) -> Res<T> {
        Err(Diag::new("E100", why, self.e.at(at)))
    }

    fn var(&mut self, name: &str) -> ExprId {
        let name = self.e.name(name);
        self.e.var_expr(name, self.at)
    }

    fn member(&mut self, owner: &str, name: &str) -> ExprId {
        let owner = self.var(owner);
        let name = self.e.name(name);
        self.e.select_expr(owner, name, self.at)
    }

    fn typed(&mut self, callee: ExprId, types: &[ExprId]) -> ExprId {
        let args = self.e.tree.list(types);
        self.e.tree.expr(Expr::TypeApp { callee, args }, self.at)
    }

    fn generic(&mut self, name: &str, types: &[ExprId]) -> ExprId {
        let callee = self.var(name);
        self.typed(callee, types)
    }

    fn call(&mut self, callee: ExprId, args: &[ExprId]) -> ExprId {
        self.e.call_expr(callee, args, self.at)
    }

    fn lambda(&mut self, param: &str, ty: ExprId, body: ExprId) -> ExprId {
        let name = self.e.name(param);
        let params = self.e.tree.list(&[ParamBinder::new(name, Some(ty), self.at)]);
        self.e.tree.expr(Expr::Arrow { params, body, pi: false }, self.at)
    }

    /// The integer type of C that a type of `CTypes` stands for.
    fn whole(&self, t: Term) -> Option<&'static str> {
        let View::Const(n) = self.e.view(t) else { return None };
        Some(match self.e.text(n) {
            "CInt" => "i32",
            "CUInt" => "u32",
            "CInt64" => "i64",
            "CUInt64" => "u64",
            "CLong" => "long",
            "CULong" => "ulong",
            "CSize" => "size",
            _ => return None,
        })
    }

    fn core(&mut self, ty: ExprId) -> Res<Term> {
        let s = &mut self.e.store();
        let t = self.e.elaborate_type(s, crate::context::EMPTY, ty)?;
        Ok(self.e.zonk(t, 0))
    }

    fn length(&self, t: Term, at: Span) -> Res<&'static str> {
        match self.whole(t) {
            Some(code) => Ok(code),
            None => self.reject("The length needs an integer type of C, such as CInt or CSize", at),
        }
    }

    fn kind(&mut self, t: Term, at: Span) -> Res<Value> {
        if let Some(code) = self.whole(t) {
            return Ok((false, Kind::Whole(code)));
        }
        let (head, args) = self.e.split(t);
        let kind = match (self.e.view(head), &args[..]) {
            (View::Ind(sym::OPTION), &[inner]) => {
                return match self.kind(inner, at)? {
                    (false, k @ (Kind::Text | Kind::Sized { .. } | Kind::Pointer(..))) => Ok((true, k)),
                    _ => self.reject("Only an address can be NULL: a text, bytes or a foreign type", at),
                };
            }
            (View::StrType, []) => Kind::Text,
            (View::Ind(sym::FLOAT64), []) => Kind::Real,
            (View::Const(n), args) => match (self.e.text(n), args) {
                ("CPointer", []) => Kind::Address,
                ("Room", &[n]) => Kind::Room(self.length(n, at)?),
                ("Sized", &[of, n]) => {
                    let bytes = match self.e.view(of) {
                        View::StrType => false,
                        View::Ind(b) if self.e.text(b) == "Bytes" => true,
                        _ => return self.reject("'Sized' takes String or Bytes", at),
                    };
                    Kind::Sized { bytes, length: self.length(n, at)? }
                }
                _ => return self.no_type(at),
            },
            (View::IntType | View::Ind(sym::BIG_UINT), []) => {
                return self.reject("Say which integer type of C this is, such as CInt or CSize", at);
            }
            (View::Ind(n), []) => {
                if self.e.text(n) == "Bytes" {
                    let why = "C needs the length of bytes. Write Sized[Bytes, CSize], or another type of the length";
                    return self.reject(why, at);
                }
                let closer = self.e.closer_name(n);
                let how = self.e.def(closer).map(|d| self.e.view(d.body));
                let Some(View::Str(how)) = how else {
                    let (n, library) = (readable(self.e.text(n)), self.e.text(self.library));
                    return self.reject(format!("'{n}' is not a type of C. Declare it with: foreign \"{library}\" type {n}"), at);
                };
                let how = self.e.text(how);
                Kind::Pointer(n, how.split_once(' ').map_or("", |h| h.1).to_owned())
            }
            _ => return self.no_type(at),
        };
        Ok((false, kind))
    }

    fn no_type<T>(&self, at: Span) -> Res<T> {
        self.reject("This type cannot be passed to C. Use CInt, CSize, Float64, String, Sized or a foreign type", at)
    }

    fn plain(&mut self, k: &Kind) -> ExprId {
        match k {
            Kind::Whole(_) | Kind::Address => self.var("BigInt"),
            Kind::Real => self.var("Float64"),
            Kind::Text | Kind::Sized { bytes: false, .. } => self.var("String"),
            Kind::Sized { .. } | Kind::Room(_) => self.var("Bytes"),
            Kind::Pointer(n, _) => self.e.var_expr(*n, self.at),
        }
    }

    fn ty(&mut self, (optional, k): &Value) -> ExprId {
        let plain = self.plain(k);
        if *optional { self.generic("Option", &[plain]) } else { plain }
    }

    /// `x` as an argument of the call.
    fn give(&mut self, k: &Kind, x: ExprId) -> ExprId {
        let (ctor, x) = match k {
            Kind::Text | Kind::Sized { bytes: false, .. } => ("Text", x),
            Kind::Sized { .. } => ("Data", x),
            Kind::Real => {
                let bits = self.var("floatBits");
                ("Number", self.call(bits, &[x]))
            }
            Kind::Pointer(..) => ("Number", self.e.select_expr(x, sym::HANDLE, self.at)),
            _ => ("Number", x),
        };
        let ctor = self.member("CValue", ctor);
        self.call(ctor, &[x])
    }

    /// A function that reads a result.
    fn take(&mut self, (optional, k): &Value) -> ExprId {
        let plain = self.plain(k);
        let (reader, last) = if *optional {
            ("cOptional", self.take(&(false, k.clone())))
        } else {
            let n = self.var("n");
            let made = match k {
                Kind::Text | Kind::Sized { bytes: false, .. } => return self.var("cText"),
                Kind::Sized { .. } | Kind::Room(_) => return self.var("cData"),
                Kind::Real => {
                    let f = self.var("floatFromBits");
                    self.call(f, &[n])
                }
                Kind::Pointer(name, _) => {
                    let f = self.e.var_expr(*name, self.at);
                    self.call(f, &[n])
                }
                _ => n,
            };
            let int = self.var("BigInt");
            ("cNumber", self.lambda("n", int, made))
        };
        let (reader, v, value) = (self.generic(reader, &[plain]), self.var("v"), self.var("CValue"));
        let body = self.call(reader, &[v, last]);
        self.lambda("v", value, body)
    }

    /// The type of several results.
    fn together(&mut self, all: &[Value]) -> ExprId {
        match all {
            [] => self.var("Unit"),
            [one] => self.ty(one),
            [first, rest @ ..] => {
                let types = [self.ty(first), self.together(rest)];
                self.generic("Pair", &types)
            }
        }
    }

    fn reader(&mut self, all: &[Value]) -> ExprId {
        let [first, rest @ ..] = all else { return self.var("cNothing") };
        let (ty, vs, take) = (self.ty(first), self.var("vs"), self.take(first));
        let body = if rest.is_empty() {
            let last = self.generic("cLast", &[ty]);
            self.call(last, &[vs, take])
        } else {
            let types = [ty, self.together(rest)];
            let (and, rest) = (self.generic("cAnd", &types), self.reader(rest));
            self.call(and, &[vs, take, rest])
        };
        let value = self.var("CValue");
        let values = self.generic("List", &[value]);
        self.lambda("vs", values, body)
    }

    fn whole_number(&self, e: ExprId) -> Option<BigInt> {
        match self.e.tree[e] {
            Expr::IntLit { value } => Some(value.into()),
            Expr::ZLit { value } | Expr::LargeLit { value } => Some(self.e.tree.bigs[value.0 as usize].clone()),
            Expr::UnaryOp { op: Op::Sub, operand } if !matches!(self.e.tree[operand], Expr::UnaryOp { .. }) => {
                self.whole_number(operand).map(|n| -n)
            }
            _ => None,
        }
    }

    fn function(mut self, d: Def, sizer: Name, symbol: Name, roles: &[ExprId]) -> Res<Def> {
        let at = self.at;
        let (mut inputs, mut given, mut codes, mut results) = (vec![], vec![], vec![], vec![]);
        let params = self.e.tree.get(d.value_params).to_vec();
        for (p, &role) in params.iter().zip(roles) {
            let written = p.ty.expect("the parser wants a type");
            let place = self.e.span(written);
            let core = self.core(written)?;
            let value = self.kind(core, place)?;
            let (optional, k) = &value;
            let mark = if *optional { "?" } else { "" };
            match self.e.tree[role] {
                Expr::Var { name: sym::OUT } => {
                    match k {
                        Kind::Room(_) => {
                            let int = self.var("BigInt");
                            inputs.push(ParamBinder::new(p.name, Some(int), p.span));
                            let x = self.e.var_expr(p.name, at);
                            given.push(self.give(&Kind::Whole(""), x));
                            codes.push(k.code(self.e));
                        }
                        Kind::Address => return self.reject("Declare the pointer with 'foreign \"library\" type Name'", place),
                        _ => codes.push(format!(">{mark}{}", k.code(self.e))),
                    }
                    results.push(value);
                }
                Expr::Var { name: sym::IN } => {
                    match k {
                        Kind::Address => return self.reject("An address can only be a constant, such as '= 0'", place),
                        Kind::Room(_) => return self.reject("'Room' is for 'out' parameters", place),
                        _ => {}
                    }
                    let owned = matches!(k, Kind::Pointer(..)) && p.passing == Some(Passing::Own);
                    inputs.push(ParamBinder { ty: Some(self.ty(&value)), ..*p });
                    let x = self.e.var_expr(p.name, at);
                    given.push(if *optional {
                        let (plain, c) = (self.plain(k), self.var("CValue"));
                        let (maybe, null, inner) = (self.generic("cMaybe", &[plain, c]), self.member("CValue", "Null"), self.var("x"));
                        let body = self.give(k, inner);
                        let some = self.lambda("x", plain, body);
                        self.call(maybe, &[x, null, some])
                    } else {
                        self.give(k, x)
                    });
                    codes.push(format!("{mark}{}{}", if owned { "own:" } else { "" }, k.code(self.e)));
                }
                _ => {
                    let Some(n) = self.whole_number(role) else {
                        return self.reject("Expected a whole number", self.e.span(role));
                    };
                    match k {
                        Kind::Address => codes.push(format!("=address:{n}")),
                        Kind::Whole(c) => {
                            let bits = if c.ends_with("32") { 32 } else { 64 };
                            let unsigned = *c == "size" || c.starts_with('u');
                            let half: BigInt = BigInt::from(1) << (bits - 1);
                            let fits = if unsigned { n >= 0.into() && n < half * 2 } else { n >= -half.clone() && n < half };
                            if !fits {
                                return self.reject(format!("{n} does not fit the type"), place);
                            }
                            codes.push(format!("={c}:{n}"));
                        }
                        _ => return self.reject("Only an integer or CPointer can be a constant", place),
                    }
                }
            }
        }
        if d.value_params.len > MOST_PARAMS {
            return self.reject(format!("A foreign function can have at most {MOST_PARAMS} parameters"), at);
        }
        let returned = d.result.expect("the parser wants a type");
        let place = self.e.span(returned);
        let sizer = self.e.text(sizer).to_owned();
        let core = self.core(returned)?;
        let code = if sizer.is_empty() && matches!(self.e.view(core), View::Ind(sym::UNIT)) {
            "void".to_owned()
        } else {
            let value = self.kind(core, place)?;
            match &value.1 {
                Kind::Address | Kind::Room(_) => {
                    return self.reject("Declare the pointer with 'foreign \"library\" type Name'", place);
                }
                Kind::Sized { .. } if sizer.is_empty() => {
                    return self.reject("Say which function gives the length: sized by some_function", place);
                }
                Kind::Sized { .. } if !is_name(&sizer) => return self.reject("Expected the name of a C function", at),
                Kind::Sized { .. } => {}
                _ if !sizer.is_empty() => return self.reject("'sized by' needs a result of the type Sized", place),
                _ => {}
            }
            let code = format!("{}{}", if value.0 { "?" } else { "" }, value.1.code(self.e));
            // The result of the function comes first, then those of the `out` parameters.
            results.insert(0, value);
            if sizer.is_empty() { code } else { format!("{code}:{sizer}") }
        };
        let result = self.together(&results);
        let mut signature = format!("{} {} {code}", self.e.text(self.library), self.e.text(symbol));
        for c in codes {
            signature = format!("{signature} {c}");
        }
        let value = self.e.name(&signature);
        let signature = self.e.tree.expr(Expr::StrLit { value }, at);
        let c_value = self.var("CValue");
        let nil = self.member("List", "Nil");
        let mut arguments = self.typed(nil, &[c_value]);
        for x in given.into_iter().rev() {
            let cons = self.member("List", "Cons");
            let cons = self.typed(cons, &[c_value]);
            arguments = self.call(cons, &[x, arguments]);
        }
        let (c_reply, r, reader) = (self.generic("cReply", &[result]), self.var("r"), self.reader(&results));
        let body = self.call(c_reply, &[r, reader]);
        let host = self.var("HostReply");
        let reply = self.lambda("r", host, body);
        let mk = self.member("CCall", "Mk");
        let mk = self.typed(mk, &[result]);
        let marks: Vec<Mark> = self.e.tree.get(d.annotations).iter().filter(|a| a.name != sym::FOREIGN).copied().collect();
        Ok(Def {
            annotations: self.e.tree.list(&marks),
            value_params: self.e.tree.list(&inputs),
            result: Some(self.generic("CCall", &[result])),
            body: self.call(mk, &[signature, arguments, reply]),
            ..d
        })
    }
}
