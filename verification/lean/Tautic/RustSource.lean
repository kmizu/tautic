import Tautic.RustCaller

/- The text of the Rust kernel around the calls of control.rs and policy.rs.
   Whole functions and match arms are here, with the patterns that bind the
   names. The rest of each file is a hole in a source context. RustCheck.lean
   compares this with the files, so a change there has to be made here too.
   The parts that read a scope, a body or a count are rendered from the paths
   of RustCaller.lean. -/
namespace Tautic.Control.Rust.Caller.Source

-- The scope of a cell is read the same way whatever its term is.
def scope (cell : String) : String := (scopeOf (α := Function)).render [cell]

/- Values that wait keep the scope and the term. -/
def closures : String :=
  r#"                Tag::Pi | Tag::Lam => {
                    let domain = self.delay(scope, Term(n.a));
                    let tag = if n.tag == Tag::Pi { V::Pi } else { V::Lam };
                    let scope = self.needed(Term(n.b), 1, scope);
                    self.heap.put(tag, 0, domain.0, scope, t.0)
                }
"#

def letting : String :=
  r#"                Tag::Let => {
                    let value = self.delay(scope, Term(n.b));
                    scope = self.heap.bind(scope, value);
                    t = Term(n.c);
                    continue;
                }
"#

def matching : String :=
  r#"                Tag::Match => {
                    let m = self.terms.match_parts(n);
                    let (_, s) = self.scrutinee(scope, m.scrutinee)?;
                    match self.branch_for(n, scope, s)? {
                        Some(next) => {
                            (scope, t) = next;
                            continue;
                        }
                        None => {
                            let elim = self.heap.put(V::Match, 0, t.0, scope, 0);
                            self.heap.stack.push(elim);
                            let v = self.heap.extend(s, base)?;
                            self.heap.stack.truncate(base);
                            v
                        }
                    }
                }
                Tag::Fix => {
                    let scope = self.needed(t, 0, scope);
                    self.heap.put(V::Fix, 0, t.0, scope, 0)
                }
                Tag::Mutual => {
                    let scope = self.needed(t, 0, scope);
                    self.heap.put(V::Mutual, 0, t.0, scope, 0)
                }
                Tag::Farkas => {"#

def branches : String :=
  r#"    fn branch_for(&mut self, n: Node, scope: Scope, s: Cell) -> Res<Option<(Scope, Term)>> {
        let m = self.terms.match_parts(n);
        if is_neutral(s.tag) {
            return Ok(None);
        }
        if s.tag != V::Ctor || s.a != m.ind {
            return fail("K024", "Cannot match on a value of another type");
        }
        for i in 0..m.num_branches {
            let b = self.terms.branch(m, i);
            if b.ctor == s.b {
                return Ok(Some((self.enter_fields(scope, s, "# ++ dropped.render ["m"] ++ r#"), "# ++ armBody.render ["b"] ++ r#")));
            }
        }
        fail("K026", "No branch for a constructor")
    }
"#

/- The stack holds the new arguments, and `c` the old ones. -/
def application : String :=
  r#"    fn apply_stack(&mut self, mut f: Val, base: usize) -> Res<Val> {
        let mut next = base;
        while next < self.heap.stack.len() {
            self.step()?;
            let c = self.heap.cell(f);
            match c.tag {
                V::Lam => {
                    let scope = self.enter_argument("# ++ scope "c" ++ r#", self.heap.stack[next]);
                    next += 1;
                    f = self.unfold(scope, "# ++ bodyOf.render ["c"] ++ r#", &mut next)?;
                    continue;
                }
                V::Fix | V::Mutual => {
                    let n = self.terms.node(Term(c.a));
                    let (count, decreasing, body) = if c.tag == V::Fix {
                        ("# ++ single.render ["n"] ++ r#", "# ++ decreasingOf.render ["n"] ++ r#", "# ++ codeOf.render ["n"] ++ r#")
                    } else {
                        let (decreasing, _, body) = "# ++ selectedOf.render ["n"] ++ r#";
                        ("# ++ sizeOf.render ["n"] ++ r#", decreasing, body)
                    };
                    // An earlier decreasing argument is not a constructor, or the function would be unfolded already.
                    if self.unfolds(c, decreasing as usize, next)? {
                        let scope = self.enter_selves("# ++ scope "c" ++ r#", c, count);
                        // The arguments so far go in front of those on the stack.
                        let before: Vec<Val> = self.heap.args(c).collect();
                        self.heap.stack.splice(base..next, before);
                        next = base;
                        f = self.unfold(scope, body, &mut next)?;
                        continue;
                    }
                }
                V::Const => {
"#

def unfolding : String :=
  r#"    pub(crate) fn member(&mut self, c: Cell, i: u32) -> Val {
        let t = if c.tag == V::Fix { Term(c.a) } else { self.terms.select(self.terms.node(Term(c.a)), i) };
        self.heap.put(c.tag, 0, t.0, "# ++ scope "c" ++ r#", 0)
    }

    /// Evaluate the body of a function, binding the arguments that wait on the stack to its parameters at once.
    fn unfold(&mut self, mut scope: Scope, mut body: Term, next: &mut usize) -> Res<Val> {
        while *next < self.heap.stack.len() {
            let n = self.terms.node(body);
            if n.tag != Tag::Lam {
                break;
            }
            scope = self.enter_argument(scope, self.heap.stack[*next]);
            body = Term(n.b);
            *next += 1;
        }
        self.eval(scope, body)
    }
"#

/- Values that are written alike, with what their bodies use of the scopes. -/
def identity : String :=
  r#"    fn identical(&mut self, left: Val, right: Val) -> Res<bool> {
        self.step()?;
        if left == right {
            return Ok(true);
        }
        let ((left, l), (right, r)) = (self.force(left)?, self.force(right)?);
        if left == right {
            return Ok(true);
        }
        if l.tag != r.tag || l.len != r.len {
            return Ok(false);
        }
        let heads = match l.tag {
            V::Pi | V::Lam => return Ok(self.terms.same("# ++ bodyOf.render ["l"] ++ r#", "# ++ bodyOf.render ["r"] ++ r#") && self.identical(Val(l.a), Val(r.a))? && self.identical_scope("# ++ bodyOf.render ["l"] ++ r#", 1, l.b, r.b)?),
            V::Fix | V::Mutual | V::Farkas | V::Match => self.terms.same(Term(l.a), Term(r.a)) && self.identical_scope(Term(l.a), 0, l.b, r.b)?,
            V::Op => {
                l.b == r.b && {
                    let mut all = true;
                    for i in 0..l.b >> 8 {
                        let (x, y) = (self.heap.op_arg(l, i), self.heap.op_arg(r, i));
                        all = all && self.identical(x, y)?;
                    }
                    all
                }
            }
            _ => l.a == r.a && l.b == r.b,
        };
        if !heads {
            return Ok(false);
        }
        for i in 0..l.len as usize {
            if !self.identical(self.heap.arg(l, i), self.heap.arg(r, i))? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn identical_scope(&mut self, t: Term, bound: u32, mut left: Scope, mut right: Scope) -> Res<bool> {
        for _ in 0..self.terms.loose(t).saturating_sub(bound) {
            if left == right {
                return Ok(true);
            }
            let (l, r) = (self.heap.scopes[left as usize], self.heap.scopes[right as usize]);
            if !self.identical(l.0, r.0)? {
                return Ok(false);
            }
            (left, right) = (l.2, r.2);
        }
        Ok(true)
    }
"#

def opening : String :=
  r#"    pub fn body(&self, c: Cell) -> Term {
        Term(self.terms.node(Term(c.c)).b)
    }

    /// Whether two functions, or two function types, have the same body in the same scope.
    #[inline]
    fn same_body(&self, l: Cell, r: Cell) -> bool {
        l.b == r.b && self.terms.same(self.body(l), self.body(r))
    }

    /// The codomain or body of `c` for the argument `arg`.
    pub fn open(&mut self, c: Cell, arg: Val) -> Res<Val> {
        let scope = self.enter_argument("# ++ scope "c" ++ r#", arg);
        self.eval(scope, "# ++ bodyOf.render ["c"] ++ r#")
    }

    /// The same as [`Kernel::open`], computed later.
    pub fn open_later(&mut self, c: Cell, arg: Val) -> Val {
        let scope = self.enter_argument("# ++ scope "c" ++ r#", arg);
        self.delay(scope, "# ++ bodyOf.render ["c"] ++ r#")
    }

    fn open_many(&mut self, scope: Scope, t: Term, depth: u32, count: u32) -> Val {
        let scope = self.enter_fresh(scope, depth, count);
        self.delay(scope, t)
    }
"#

def subtypes : String :=
  r#"                (V::Pi, V::Pi) => {
                    if l.a == r.a && self.same_body(l, r) {
                        return Ok(true);
                    }
                    if !self.convertible(depth, Val(l.a), Val(r.a))? {
                        return Ok(false);
                    }
                    let v = self.heap.var(depth);
                    depth += 1;
                    (sub, sup) = (self.open(l, v)?, self.open(r, v)?);
                }
"#

/- Both sides are opened with one variable. -/
def functions : String :=
  r#"                (V::Pi, V::Pi) => {
                    if !self.convertible(depth, Val(l.a), Val(r.a))? {
                        return Ok(false);
                    }
                    if self.same_body(l, r) {
                        return Ok(true);
                    }
                    let v = self.heap.var(depth);
                    (left, right) = (self.open(l, v)?, self.open(r, v)?);
                    depth += 1;
                }
                (V::Lam, V::Lam) => {
                    if self.same_body(l, r) {
                        return Ok(true);
                    }
                    let v = self.heap.var(depth);
                    (left, right) = (self.open(l, v)?, self.open(r, v)?);
                    depth += 1;
                }
                (V::Lam, tag) if can_apply(tag) => {
                    let v = self.heap.var(depth);
                    (left, right) = (self.open(l, v)?, self.apply(right, &[v])?);
                    depth += 1;
                }
                (tag, V::Lam) if can_apply(tag) => {
                    let v = self.heap.var(depth);
                    (left, right) = (self.apply(left, &[v])?, self.open(r, v)?);
                    depth += 1;
                }
                (V::Ind, V::Ind) |"#

def heads : String :=
  r#"                let (m, n) = (self.terms.node(Term(l.a)), self.terms.node(Term(r.a)));
                match l.tag {
                    // Two proofs of one goal.
                    V::Farkas => self.convertible_terms(depth, "# ++ scope "l" ++ r#", self.terms.term_at(m.a as usize), "# ++ scope "r" ++ r#", self.terms.term_at(n.a as usize), 0),
                    V::Fix => Ok(m.a == n.a
                        && self.convertible_terms(depth, "# ++ scope "l" ++ r#", "# ++ typeOf.render ["m"] ++ r#", "# ++ scope "r" ++ r#", "# ++ typeOf.render ["n"] ++ r#", 0)?
                        && self.convertible_terms(depth, "# ++ scope "l" ++ r#", "# ++ codeOf.render ["m"] ++ r#", "# ++ scope "r" ++ r#", "# ++ codeOf.render ["n"] ++ r#", 1)?),
                    _ => {
                        if m.b != n.b || m.c != n.c {
                            return Ok(false);
                        }
                        let count = "# ++ sizeOf.render ["m"] ++ r#";
                        for i in 0..count {
                            let ((d1, ty1, body1), (d2, ty2, body2)) = ("# ++ memberAt.render ["m","i"] ++ r#", "# ++ memberAt.render ["n","i"] ++ r#");
                            if d1 != d2
                                || !self.convertible_terms(depth, "# ++ scope "l" ++ r#", ty1, "# ++ scope "r" ++ r#", ty2, 0)?
                                || !self.convertible_terms(depth, "# ++ scope "l" ++ r#", body1, "# ++ scope "r" ++ r#", body2, count)?
                            {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
"#

def terms : String :=
  r#"    fn convertible_terms(&mut self, depth: u32, left: Scope, l: Term, right: Scope, r: Term, count: u32) -> Res<bool> {
        if count == 0 && self.terms.same(l, r) && self.same_scope(l, left, right) {
            return Ok(true);
        }
        let (l, r) = (self.open_many(left, l, depth, count), self.open_many(right, r, depth, count));
        self.convertible(depth + count, l, r)
    }
"#

def eliminators : String :=
  r#"            (V::Match, V::Match) => {
                if self.terms.same(Term(l.a), Term(r.a)) && self.same_scope(Term(l.a), "# ++ scope "l" ++ r#", r.b) {
                    return Ok(true);
                }
                let (m, n) = (self.terms.node(Term(l.a)), self.terms.node(Term(r.a)));
                let (m, n) = (self.terms.match_parts(m), self.terms.match_parts(n));
                if m.ind != n.ind || m.num_params != n.num_params || m.num_branches != n.num_branches {
                    return Ok(false);
                }
                for i in 0..m.num_params {
                    let (p, q) = (self.terms.term_at(m.params + i), self.terms.term_at(n.params + i));
                    if !self.convertible_terms(depth, "# ++ scope "l" ++ r#", p, "# ++ scope "r" ++ r#", q, 0)? {
                        return Ok(false);
                    }
                }
                if !self.convertible_terms(depth, "# ++ scope "l" ++ r#", m.motive, "# ++ scope "r" ++ r#", n.motive, 0)? {
                    return Ok(false);
                }
                for i in 0..m.num_branches {
                    let (p, q) = (self.terms.branch(m, i), self.terms.branch(n, i));
                    if p.ctor != q.ctor || p.arity != q.arity || !self.convertible_terms(depth, "# ++ scope "l" ++ r#", "# ++ armBody.render ["p"] ++ r#", "# ++ scope "r" ++ r#", "# ++ armBody.render ["q"] ++ r#", "# ++ armSize.render ["p"] ++ r#")? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
"#

def quotedFunction : String :=
  r#"            V::Pi | V::Lam => {
                let domain = self.quote(depth, Val(c.a))?;
                let var = self.heap.var(depth);
                let body = self.open(c, var)?;
                let body = self.quote(depth + 1, body)?;
                let t = if c.tag == V::Pi { self.terms.pi(domain, body) } else { self.terms.lam(domain, body) };
                let label = self.terms.node(Term(c.c)).label;
                return Ok(self.terms.labelled_as(t, label));
            }
"#

def quotedBlocks : String :=
  r#"            V::Fix => {
                let n = self.terms.node(Term(c.a));
                let ty = self.quote_term("# ++ scope "c" ++ r#", "# ++ typeOf.render ["n"] ++ r#", depth, 0)?;
                let body = self.quote_term("# ++ scope "c" ++ r#", "# ++ codeOf.render ["n"] ++ r#", depth, 1)?;
                let t = self.terms.fix(n.a, ty, body);
                self.terms.labelled_as(t, n.label)
            }
            V::Mutual => {
                let n = self.terms.node(Term(c.a));
                let mut functions = vec![];
                for i in 0.."# ++ sizeOf.render ["n"] ++ r#" {
                    let (decreasing, ty, body) = "# ++ memberAt.render ["n","i"] ++ r#";
                    functions.push((decreasing, self.quote_term("# ++ scope "c" ++ r#", ty, depth, 0)?, self.quote_term("# ++ scope "c" ++ r#", body, depth, "# ++ sizeOf.render ["n"] ++ r#")?));
                }
                let t = self.terms.mutual(&functions, n.b);
                self.terms.labelled_as(t, n.label)
            }
            V::Farkas => {
                let n = self.terms.node(Term(c.a));
                let goal = self.quote_term("# ++ scope "c" ++ r#", self.terms.term_at(n.a as usize), depth, 0)?;
                let (mut first, mut second) = self.terms.witnesses(n);
                for w in first.iter_mut().chain(&mut second) {
                    w.0 = self.quote_term("# ++ scope "c" ++ r#", w.0, depth, 0)?;
                }
                self.terms.farkas(goal, &first, &second)
            }
            V::Match | V::Delayed"#

def quotedMatches : String :=
  r#"            let n = self.terms.node(Term(e.a));
            let m = self.terms.match_parts(n);
            let mut params = vec![];
            for i in 0..m.num_params {
                params.push(self.quote_term("# ++ scope "e" ++ r#", self.terms.term_at(m.params + i), depth, 0)?);
            }
            let motive = self.quote_term("# ++ scope "e" ++ r#", m.motive, depth, 0)?;
            let mut branches = vec![];
            for i in 0..m.num_branches {
                let b = self.terms.branch(m, i);
                branches.push((b.ctor, b.arity, self.quote_term("# ++ scope "e" ++ r#", "# ++ armBody.render ["b"] ++ r#", depth, "# ++ armSize.render ["b"] ++ r#")?));
            }
            result = self.terms.match_(m.ind, &params, motive, result, &branches);
            result = self.terms.labelled_as(result, n.label);
        }
        Ok(result)
    }

    fn quote_term(&mut self, scope: Scope, t: Term, depth: u32, count: u32) -> Res<Term> {
        let v = self.open_many(scope, t, depth, count);
        self.quote(depth + count, v)
    }
"#

def evalParts : List String := [closures, letting, matching, branches, application, unfolding, identity, opening, subtypes, functions, heads, terms, eliminators, quotedFunction, quotedBlocks, quotedMatches]

def successor : String :=
  r#"            Tag::Sort if level_ok(n.a) => self.heap.sort(n.a + 1),
"#

def eliminationRule : String :=
  r#"        let target = self.motive_sort(ctx, ind, &params, telescope, m)?;
        // A proof may decide what is computed only if it carries no information.
        if !policy::elimination(ind.sort == PROP, target == PROP, ind.singleton) {
            return fail("K025", format!("Illegal elimination of the proposition '{}' into a type", self.names.get(m.ind)));
        }
"#

/- The fields of a branch are new variables. -/
def expectedBranch : String :=
  r#"        let motive = self.delay(ctx.scope, m.motive);
        for (i, ctor) in ind.ctors.iter().enumerate() {
            let branch = self.terms.branch(m, i);
            if branch.ctor != ctor.name {
                return fail("K027", "The branches of a match are not in the order of the constructors");
            }
            if branch.arity as usize != ctor.fields.len() {
                return fail("K028", format!("Wrong number of fields for constructor '{}'", self.names.get(ctor.name)));
            }
            let (mut inner, mut fields, mut args) = (ctx, telescope, params.clone());
            for &field in &ctor.fields {
                let ty = self.delay(fields, field);
                let v;
                (inner, v) = self.assume(inner, ty);
                fields = self.heap.bind(fields, v);
                args.push(v);
            }
            let mut of: Vec<Val> = ctor.indices.iter().map(|&t| self.delay(fields, t)).collect();
            of.push(self.heap.ctor(ind.name, ctor.name, &args));
            self.new_judgment();
            let expected = self.apply(motive, &of)?;
            self.check(inner, branch.body, expected)?;
        }

        let mut of: Vec<Val> = self.heap.args(ty).skip(params.len()).collect();
        of.push(self.delay(ctx.scope, m.scrutinee));
        self.new_judgment();
        self.apply(motive, &of)
    }
"#

def declaredLevel : String :=
  r#"        if d.sort != PROP && !level_ok(d.sort) {
"#

def singletons : String :=
  r#"    fn is_singleton(&mut self, d: &Inductive) -> bool {
        d.sort == PROP
            && match &d.ctors[..] {
                [] => true,
                [c] => (0..c.fields.len()).all(|i| {
                    let field = self.terms.var((c.fields.len() - 1 - i) as u32);
                    policy::singleton_field(c.proofs[i], c.indices.contains(&field))
                }),
                _ => false,
            }
    }
"#

def checkParts : List String := [successor, eliminationRule, expectedBranch, declaredLevel, singletons]

def primitives : String :=
  r#"    pub(crate) fn primitive_bool(&self) -> bool {
        let Some(Decl::Inductive(d, ..)) = self.env.get(self.known.bool_).map(|d| &**d) else { return false };
        let names: Vec<Name> = d.ctors.iter().map(|c| c.name).collect();
        let k = self.known;
        let plain = d.ctors.iter().all(|c| c.fields.is_empty() && c.indices.is_empty());
        policy::primitive_bool(
            d.sort == PROP + 1,
            d.params.is_empty() && d.indices.is_empty(),
            plain && names == [k.true_, k.false_],
            plain && names == [k.false_, k.true_],
        )
    }

    /// Whether `Eq` is the usual equality, `Eq[A: Type, x: A](y: A)` with only `Refl: Eq[A, x](x)`.
    pub(crate) fn primitive_eq(&mut self) -> bool {
        let (ty, x, y) = (self.terms.sort(PROP + 1), self.terms.var(0), self.terms.var(1));
        let Some(Decl::Inductive(d, ..)) = self.env.get(self.known.eq).map(|d| &**d) else { return false };
        policy::primitive_eq(
            d.sort == PROP,
            d.params == [ty, x],
            d.indices == [y],
            matches!(&d.ctors[..], [c] if c.name == self.known.refl && c.fields.is_empty() && c.indices == [x]),
        )
    }

    /// Whether `And` is"#

def levels : String :=
  r#"pub(crate) fn level_ok(level: Level) -> bool {
    policy::level_ok(false, level >= LAST_LEVEL)
}
"#

def envParts : List String := [primitives, levels]

def implications : String :=
  r#"    fn implies(&self, goal: &Poly) -> bool {
        policy::linear_implication(
            self.terms.is_empty(),
            self.constant.sign() == Sign::Plus,
            self.terms == goal.terms,
            self.constant >= goal.constant,
        )
    }

    fn contradiction(&self) -> bool {
        policy::linear_implication(self.terms.is_empty(), self.constant.sign() == Sign::Plus, false, false)
    }
"#

def farkasParts : List String := [implications]

def children : String :=
  r#"    fn enter_branch(&mut self, n: Node, i: usize) -> Res<usize> {
        let m = self.terms.match_parts(n);
        let branch = self.terms.branch(m, i);
        let before = self.guard.places.len();
        let related = self.guard.group.family.contains(&m.ind) || self.guard.group.containers.contains(&m.ind);
        let mut places = vec![Place::Unrelated; branch.arity as usize];
        let tracked = related && self.place_of(m.scrutinee)? != Place::Unrelated;
        if tracked {
            if let Some(decl) = self.inductive(m.ind) {
                let Decl::Inductive(d, ..) = &*decl else { unreachable!() };
                if let Some(c) = d.ctor(branch.ctor) {
                    let params: Vec<Term> = (0..m.num_params).map(|i| self.terms.term_at(m.params + i)).collect();
                    for (at, place) in places.iter_mut().enumerate().take(d.ctors[c].fields.len()) {
                        if policy::recursive_child(related, tracked, self.is_child(d, &params, &d.ctors[c], at)) {
                            *place = Place::Smaller;
                        }
                    }
                }
            }
        }
        self.guard.places.extend(places);
        Ok(before)
    }
"#

def childTypes : String :=
  r#"    fn is_child(&mut self, d: &Inductive, params: &[Term], c: &Constructor, at: usize) -> bool {
        let ty = c.fields[at];
        if self.guard.group.family.contains(&d.name) {
            let group = &self.guard.group;
            self.returns(ty, &group.family) || self.returns(ty, &group.containers) && self.terms.mentions(ty, &group.family)
        } else if params.len() == d.params.len() {
            let ty = self.terms.instantiate(ty, params, at as u32);
            let group = &self.guard.group;
            (self.returns(ty, &group.family) || self.returns(ty, &group.containers)) && self.terms.mentions(ty, &group.family)
        } else {
            false
        }
    }
"#

def terminationParts : List String := [children, childTypes]

def fill (parts gaps : List String) : String :=
  match parts, gaps with
  | [], [last] => last
  | p::ps, g::gs => g ++ p ++ fill ps gs
  | _, _ => "<invalid source context>"

end Tautic.Control.Rust.Caller.Source
