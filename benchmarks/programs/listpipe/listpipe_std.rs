fn round(n: i64, k: i64) -> i64 {
    (1..=n).map(|x| x * x + k).filter(|x| x % 3 == 0).map(|x| x / 3).sum()
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let n = size();
    println!("{}", (1..=10).map(|k| round(n, k)).sum::<i64>());
}
