struct Node {
    left: Option<Box<Node>>,
    right: Option<Box<Node>>,
}

fn build(depth: i64) -> Option<Box<Node>> {
    Some(Box::new(if depth == 0 {
        Node { left: None, right: None }
    } else {
        Node { left: build(depth - 1), right: build(depth - 1) }
    }))
}

fn nodes(t: &Option<Box<Node>>) -> i64 {
    match t {
        None => 0,
        Some(n) => nodes(&n.left) + nodes(&n.right) + 1,
    }
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let max = size();
    let long = build(max);
    let mut total = 0;
    for depth in (4..=max).step_by(4) {
        for _ in 0..1i64 << (max - depth + 4) {
            total += nodes(&build(depth));
        }
    }
    println!("{}", total + nodes(&long));
}
