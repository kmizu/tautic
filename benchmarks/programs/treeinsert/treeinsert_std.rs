use std::collections::HashSet;

fn random(x: i64) -> i64 {
    (x * 1103515245 + 12345) % 2147483648
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let (n, mut x, mut set) = (size(), 42, HashSet::new());
    for _ in 0..n {
        set.insert(x / 1024);
        x = random(x);
    }
    println!("{}", (0..=n).filter(|i| set.contains(i)).count());
}
