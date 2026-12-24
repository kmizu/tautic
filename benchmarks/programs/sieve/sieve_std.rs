fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let width = 1usize << size();
    let mut prime = vec![true; width];
    let mut p = 2;
    while p * p < width {
        if prime[p] {
            for i in (p * p..width).step_by(p) {
                prime[i] = false;
            }
        }
        p += 1;
    }
    println!("{}", prime.iter().filter(|&&set| set).count() - 2);
}
