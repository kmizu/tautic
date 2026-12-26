fn cell(i: i64, j: i64) -> f64 {
    1.0 / ((i + j) * (i + j + 1) / 2 + i + 1) as f64
}

fn times(v: &[f64]) -> Vec<f64> {
    (0..v.len() as i64).map(|i| (0..).zip(v).map(|(j, x)| cell(i, j) * x).sum()).collect()
}

fn transposed(v: &[f64]) -> Vec<f64> {
    (0..v.len() as i64).map(|i| (0..).zip(v).map(|(j, x)| cell(j, i) * x).sum()).collect()
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn main() {
    let n = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut u = vec![1.0; n];
    let mut v = transposed(&times(&u));
    for _ in 0..9 {
        u = transposed(&times(&v));
        v = transposed(&times(&u));
    }
    println!("{:.9}", 1.0 / (dot(&u, &v) / dot(&v, &v)).sqrt());
}
