//! How `main` starts, and which requests it makes.

use tautic_extracted::{Expr, Module, Node, Ty, Type};
use tautic_kernel::term::{Fast, Name, Names};

/// What the runtime does with the result of `main`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Entry {
    /// A value to print, or none.
    Value,
    /// An effect tree.
    Effects,
    /// Jobs that run in parallel.
    Parallel,
    /// The same, made from the arguments of the program.
    Launch,
}

/// Looks at types by name.
struct Look<'a> {
    m: &'a Module,
    names: &'a Names,
}

impl Look<'_> {
    /// The arguments of the data type `name`.
    fn data(&self, t: Ty, name: &str) -> Option<&[Ty]> {
        match self.m.types.get(t) {
            Type::Data(n, args) if self.names.get(n) == name => Some(self.m.types.args(args)),
            _ => None,
        }
    }
    fn is(&self, t: Ty, name: &str) -> bool {
        self.data(t, name).is_some_and(|args| args.is_empty())
    }
    fn one(&self, t: Ty, name: &str) -> Option<Ty> {
        if let Some([a]) = self.data(t, name) { Some(*a) } else { None }
    }
    fn two(&self, t: Ty, name: &str) -> Option<(Ty, Ty)> {
        if let Some([a, b]) = self.data(t, name) { Some((*a, *b)) } else { None }
    }
    fn fun(&self, t: Ty) -> Option<(Ty, Ty)> {
        if let Type::Fun(a, b) = self.m.types.get(t) { Some((a, b)) } else { None }
    }
    /// The parameter and the types of the fields of a type with this one constructor.
    fn only(&self, name: &str, ctor: &str) -> Option<(Name, Vec<Ty>)> {
        self.m.data.iter().find_map(|d| match (&d.params[..], &d.constructors[..]) {
            ([p], [c]) if self.names.get(d.name) == name && self.names.get(c.name) == ctor => {
                Some((*p, c.fields.iter().map(|f| f.1).collect()))
            }
            _ => None,
        })
    }
    fn is_var(&self, t: Ty, name: Name) -> bool {
        self.m.types.get(t) == Type::Var(name)
    }

    /// `WithArgs(List[String] => Parallel[R])`
    fn launch(&self) -> bool {
        let shape = || {
            let (row, fields) = self.only("Launch", "WithArgs")?;
            let [build] = fields[..] else { return None };
            let (args, jobs) = self.fun(build)?;
            Some(self.one(args, "List")? == Ty::STRING && self.is_var(self.one(jobs, "Parallel")?, row))
        };
        shape() == Some(true)
    }
    /// `Jobs(BigInt, List[Unit => Eff[R, String]], Either[String, List[String]] => Eff[R, Unit], List[Pair[BigInt, BigInt]])`.
    /// IO.taut also declares an unrelated `Eff` with three parameters.
    fn parallel(&self) -> bool {
        let shape = || {
            let (row, fields) = self.only("Parallel", "Jobs")?;
            let [limit, tasks, finish, edges] = fields[..] else { return None };
            let (unit, task) = self.fun(self.one(tasks, "List")?)?;
            let (task_row, text) = self.two(task, "Eff")?;
            let (reply, end) = self.fun(finish)?;
            let (failure, texts) = self.two(reply, "Either")?;
            let (end_row, done) = self.two(end, "Eff")?;
            let edge = self.two(self.one(edges, "List")?, "Pair")?;
            Some(
                limit == Ty::INT
                    && self.is(unit, "Unit")
                    && self.is_var(task_row, row)
                    && text == Ty::STRING
                    && failure == Ty::STRING
                    && self.one(texts, "List")? == Ty::STRING
                    && self.is_var(end_row, row)
                    && self.is(done, "Unit")
                    && edge == (Ty::INT, Ty::INT),
            )
        };
        shape() == Some(true)
    }

    /// Whether the constructors are those that the runtime drives.
    fn driven(&self, name: Name) -> bool {
        let Some(d) = self.m.data.iter().find(|d| d.name == name) else { return false };
        let mut all: Vec<(&str, usize)> = d.constructors.iter().map(|c| (self.names.get(c.name), c.fields.len())).collect();
        all.retain(|c| *c != ("Host", 2));
        all.sort_unstable();
        let mut known =
            vec![("Pure", 1), ("PrintLine", 2), ("Print", 2), ("ReadLine", 1), ("ReadFile", 2), ("WriteFile", 3), ("GetArgs", 1)];
        let effects = self.names.get(name) == "Eff";
        if effects {
            known.push(("Raise", 1));
        }
        // Each of these programs can have more than the one before.
        let more: &[&[(&str, usize)]] = if effects {
            &[
                &[],
                &[("ReplaceFile", 3)],
                &[("FoldLines", 4), ("CompareReplace", 4)],
                &[("ReadBoth", 3)],
                &[("StreamGroup", 5)],
                &[("Local", 3)],
            ]
        } else {
            &[&[]]
        };
        more.iter().any(|new| {
            known.extend_from_slice(new);
            known.sort_unstable();
            known == all
        })
    }
}

/// How the program starts, and the type of the effects that the runtime carries out for it.
pub fn entry(m: &Module, names: &Names) -> (Entry, Option<Name>) {
    let look = Look { m, names };
    let none = (Entry::Value, None);
    let Some(main) = m.defs.iter().find(|d| names.get(d.name) == "main") else { return none };
    let Type::Data(raw, args) = m.types.get(main.result) else { return none };
    let eff = names.find("Eff").filter(|n| look.driven(*n));
    let one = args.len() == 1 && main.params.is_empty();
    match names.get(raw) {
        "AppIO" | "Eff" if look.driven(raw) => (Entry::Effects, Some(raw)),
        "Parallel" if one && look.parallel() => (Entry::Parallel, eff),
        "Launch" if one && look.launch() && look.parallel() => (Entry::Launch, eff),
        _ => none,
    }
}

/// Whether `main` can reach a definition that builds a request of `Host.taut`.
pub fn uses_requests(m: &Module, names: &Names) -> bool {
    let bodies: Fast<Name, Expr> = m.defs.iter().map(|d| (d.name, d.body)).collect();
    let request = names.find("HostOp");
    let mut seen: Fast<Name, ()> = Fast::default();
    let mut todo: Vec<Expr> = vec![];
    let mut visit = |n: Name, todo: &mut Vec<Expr>| {
        if seen.insert(n, ()).is_none() {
            todo.extend(bodies.get(&n));
        }
    };
    if let Some(main) = names.find("main") {
        visit(main, &mut todo);
    }
    while let Some(e) = todo.pop() {
        match m.get(e) {
            Node::Ctor { ind, .. } if Some(ind) == request => return true,
            Node::Const(n, _) | Node::Var(n) => visit(n, &mut todo),
            _ => m.each(e, |a| todo.push(a)),
        }
    }
    false
}
