use std::fs::File;
use std::io::{BufRead, BufReader};

fn main() {
    let file = File::open(std::env::args().nth(1).unwrap()).unwrap();
    let total: i64 = BufReader::new(file).lines().map(|line| line.unwrap().parse::<i64>().unwrap()).sum();
    println!("{total}");
}
