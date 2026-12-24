const ONE: i64 = 1 << 24;

fn escape(cx: i64, cy: i64) -> i64 {
    let (mut x, mut y, mut i) = (0, 0, 0);
    loop {
        let (xx, yy) = (x * x / ONE, y * y / ONE);
        if i == 200 || xx + yy > 4 * ONE {
            return i;
        }
        (x, y) = (xx - yy + cx, 2 * x * y / ONE + cy);
        i += 1;
    }
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let n = size();
    let mut total = 0;
    for py in 0..n {
        for px in 0..n {
            total += escape(px * 3 * ONE / n - 2 * ONE, py * 2 * ONE / n - ONE);
        }
    }
    println!("{total}");
}
