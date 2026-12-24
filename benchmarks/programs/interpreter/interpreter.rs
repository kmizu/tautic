use Expr::*;

enum Expr {
    Num(i64),
    Var(i64),
    Add(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Rem(Box<Expr>, Box<Expr>),
    Less(Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
}

struct List {
    value: i64,
    next: Option<Box<List>>,
}

fn lookup(env: &List, mut i: i64) -> i64 {
    let mut list = Some(env);
    while let Some(l) = list {
        if i == 0 {
            return l.value;
        }
        i -= 1;
        list = l.next.as_deref();
    }
    0
}

fn eval(e: &Expr, env: &List) -> i64 {
    match e {
        Num(n) => *n,
        Var(i) => lookup(env, *i),
        Add(a, b) => eval(a, env) + eval(b, env),
        Mul(a, b) => eval(a, env) * eval(b, env),
        Rem(a, b) => eval(a, env) % eval(b, env),
        Less(a, b) => i64::from(eval(a, env) < eval(b, env)),
        If(c, a, b) => if eval(c, env) == 0 { eval(b, env) } else { eval(a, env) },
    }
}

// if (x % 7 < 3) (acc + x * x) % 1000003 else (acc * 3 + x) % 1000003
fn body() -> Expr {
    let n = |v| Box::new(Num(v));
    let v = |i| Box::new(Var(i));
    If(
        Box::new(Less(Box::new(Rem(v(0), n(7))), n(3))),
        Box::new(Rem(Box::new(Add(v(1), Box::new(Mul(v(0), v(0))))), n(1000003))),
        Box::new(Rem(Box::new(Add(Box::new(Mul(v(1), n(3))), v(0))), n(1000003))),
    )
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let (e, mut acc) = (body(), 1);
    for x in 0..size() {
        let env = List { value: x, next: Some(Box::new(List { value: acc, next: None })) };
        acc = eval(&e, &env);
    }
    println!("{acc}");
}
