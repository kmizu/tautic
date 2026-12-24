fn steps(mut n: i64) -> i64 {
    let mut count = 0;
    while n != 1 {
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
        count += 1;
    }
    count
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let (mut best, mut most) = (0, 0);
    for n in 1..size() {
        let count = steps(n);
        if count > most {
            (best, most) = (n, count);
        }
    }
    println!("{}", best * 1000 + most);
}
