struct Node {
    value: i64,
    next: List,
}
type List = Option<Box<Node>>;

fn split(mut xs: List) -> (List, List) {
    let (mut a, mut b) = (None, None);
    while let Some(mut n) = xs {
        xs = n.next.take();
        n.next = b;
        (a, b) = (Some(n), a);
    }
    (a, b)
}

fn merge(mut xs: List, mut ys: List) -> List {
    let mut head = None;
    let mut last = &mut head;
    loop {
        match (xs, ys) {
            (Some(mut x), Some(mut y)) => {
                if x.value <= y.value {
                    (xs, ys) = (x.next.take(), Some(y));
                    last = &mut last.insert(x).next;
                } else {
                    (xs, ys) = (Some(x), y.next.take());
                    last = &mut last.insert(y).next;
                }
            }
            (rest, None) | (None, rest) => {
                *last = rest;
                return head;
            }
        }
    }
}

fn sort(xs: List) -> List {
    if xs.as_ref().is_none_or(|n| n.next.is_none()) {
        return xs;
    }
    let (a, b) = split(xs);
    merge(sort(a), sort(b))
}

fn random(x: i64) -> i64 {
    (x * 1103515245 + 12345) % 2147483648
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let (mut list, mut x) = (None, 42);
    for _ in 0..size() {
        list = Some(Box::new(Node { value: x, next: list }));
        x = random(x);
    }
    let (mut list, mut h) = (sort(list), 0);
    while let Some(n) = list {
        h = (h * 31 + n.value) % 1000000007;
        list = n.next;
    }
    println!("{h}");
}
