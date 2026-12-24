struct Node<'a> {
    column: i64,
    next: Option<&'a Node<'a>>,
}

fn safe(column: i64, mut placed: Option<&Node>) -> bool {
    let mut distance = 1;
    while let Some(n) = placed {
        if n.column == column || n.column == column + distance || n.column == column - distance {
            return false;
        }
        distance += 1;
        placed = n.next;
    }
    true
}

fn solve(row: i64, n: i64, placed: Option<&Node>) -> i64 {
    if row == n {
        return 1;
    }
    (0..n)
        .filter(|&column| safe(column, placed))
        .map(|column| solve(row + 1, n, Some(&Node { column, next: placed })))
        .sum()
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    println!("{}", solve(0, size(), None));
}
