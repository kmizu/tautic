fn random(x: i64) -> i64 {
    (x * 1103515245 + 12345) % 2147483648
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let (mut list, mut x) = (Vec::new(), 42);
    for _ in 0..size() {
        list.push(x);
        x = random(x);
    }
    list.sort();
    println!("{}", list.iter().fold(0, |h, x| (h * 31 + x) % 1000000007));
}
