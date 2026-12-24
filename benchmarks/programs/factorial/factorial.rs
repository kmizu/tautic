use num_bigint::BigInt;

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let mut acc = BigInt::from(1);
    for k in 1..=size() {
        acc *= k;
    }
    let s = acc.to_string();
    let total: i64 = s.bytes().take(200).map(|c| i64::from(c - b'0')).sum();
    println!("{} {}", s.len(), total);
}
