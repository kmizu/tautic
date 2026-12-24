struct Node {
    left: Tree,
    key: i64,
    right: Tree,
}
type Tree = Option<Box<Node>>;

fn insert(mut t: &mut Tree, x: i64) {
    while let Some(n) = t {
        if x < n.key {
            t = &mut n.left;
        } else if n.key < x {
            t = &mut n.right;
        } else {
            return;
        }
    }
    *t = Some(Box::new(Node { left: None, key: x, right: None }));
}

fn contains(mut t: &Tree, x: i64) -> bool {
    while let Some(n) = t {
        if x < n.key {
            t = &n.left;
        } else if n.key < x {
            t = &n.right;
        } else {
            return true;
        }
    }
    false
}

fn random(x: i64) -> i64 {
    (x * 1103515245 + 12345) % 2147483648
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let (n, mut x, mut tree) = (size(), 42, None);
    for _ in 0..n {
        insert(&mut tree, x / 1024);
        x = random(x);
    }
    println!("{}", (0..=n).filter(|&i| contains(&tree, i)).count());
}
