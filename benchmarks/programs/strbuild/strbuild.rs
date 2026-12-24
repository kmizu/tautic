fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let mut s = String::new();
    for i in 0..size() {
        s = s + &i.to_string() + ",";
    }
    println!("{} {}", s.len(), s.replace("9,", ";").len());
}
