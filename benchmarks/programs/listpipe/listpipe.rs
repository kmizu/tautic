struct Node {
    value: i64,
    next: List,
}
type List = Option<Box<Node>>;

fn map(f: impl Fn(i64) -> i64, mut xs: List) -> List {
    let mut head = None;
    let mut last = &mut head;
    while let Some(n) = xs {
        last = &mut last.insert(Box::new(Node { value: f(n.value), next: None })).next;
        xs = n.next;
    }
    head
}

fn filter(keep: impl Fn(i64) -> bool, mut xs: List) -> List {
    let mut head = None;
    let mut last = &mut head;
    while let Some(mut n) = xs {
        xs = n.next.take();
        if keep(n.value) {
            last = &mut last.insert(n).next;
        }
    }
    head
}

fn round(n: i64, k: i64) -> i64 {
    let mut list = None;
    for value in (1..=n).rev() {
        list = Some(Box::new(Node { value, next: list }));
    }
    list = map(|x| x / 3, filter(|x| x % 3 == 0, map(|x| x * x + k, list)));
    let mut sum = 0;
    while let Some(n) = list {
        sum += n.value;
        list = n.next;
    }
    sum
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let n = size();
    println!("{}", (1..=10).map(|k| round(n, k)).sum::<i64>());
}
