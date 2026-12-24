struct Node<T> {
    value: T,
    next: List<T>,
}
type List<T> = Option<Box<Node<T>>>;

fn cons<T>(value: T, next: List<T>) -> List<T> {
    Some(Box::new(Node { value, next }))
}

fn iter<T>(list: &List<T>) -> impl Iterator<Item = &T> {
    std::iter::successors(list.as_deref(), |n| n.next.as_deref()).map(|n| &n.value)
}

fn matrix(n: i64, k: i64) -> List<List<i64>> {
    (0..n).rev().fold(None, |m, i| {
        cons((0..n).rev().fold(None, |row, j| cons((i * k + j) % 100, row)), m)
    })
}

fn transpose(n: i64, mut m: List<List<i64>>) -> List<List<i64>> {
    let mut result = None;
    let mut end = &mut result;
    for _ in 0..n {
        let mut column = None;
        let mut last = &mut column;
        let mut rows = m.as_deref_mut();
        while let Some(r) = rows {
            let first = r.value.take().unwrap();
            last = &mut last.insert(Box::new(Node { value: first.value, next: None })).next;
            r.value = first.next;
            rows = r.next.as_deref_mut();
        }
        end = &mut end.insert(Box::new(Node { value: column, next: None })).next;
    }
    result
}

fn dot(xs: &List<i64>, ys: &List<i64>) -> i64 {
    iter(xs).zip(iter(ys)).map(|(x, y)| x * y).sum()
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let n = size();
    let (a, columns) = (matrix(n, 7), transpose(n, matrix(n, 13)));
    let mut h = 0;
    for row in iter(&a) {
        for column in iter(&columns) {
            h = (h * 31 + dot(row, column)) % 1000000007;
        }
    }
    println!("{h}");
}
