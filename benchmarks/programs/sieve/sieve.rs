enum Flags {
    Flag(bool),
    Split(Box<Flags>, Box<Flags>),
}
use Flags::*;

fn build(width: i64) -> Flags {
    if width == 1 {
        Flag(true)
    } else {
        Split(Box::new(build(width / 2)), Box::new(build(width / 2)))
    }
}

fn find(mut t: &mut Flags, mut width: i64, mut i: i64) -> &mut bool {
    loop {
        match t {
            Flag(set) => return set,
            Split(low, high) => {
                width /= 2;
                if i < width {
                    t = low;
                } else {
                    t = high;
                    i -= width;
                }
            }
        }
    }
}

fn count(t: &Flags) -> i64 {
    match t {
        Flag(set) => i64::from(*set),
        Split(low, high) => count(low) + count(high),
    }
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let width = 1i64 << size();
    let mut t = build(width);
    let mut p = 2;
    while p * p < width {
        if *find(&mut t, width, p) {
            for i in (p * p..width).step_by(p as usize) {
                *find(&mut t, width, i) = false;
            }
        }
        p += 1;
    }
    println!("{}", count(&t) - 2);
}
