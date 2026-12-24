fn matrix(n: i64, k: i64) -> Vec<Vec<i64>> {
    (0..n).map(|i| (0..n).map(|j| (i * k + j) % 100).collect()).collect()
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let n = size();
    let (a, b) = (matrix(n, 7), matrix(n, 13));
    let mut c = vec![vec![0; n as usize]; n as usize];
    for j in 0..n as usize {
        let column: Vec<i64> = b.iter().map(|row| row[j]).collect();
        for (i, row) in a.iter().enumerate() {
            c[i][j] = row.iter().zip(&column).map(|(x, y)| x * y).sum();
        }
    }
    println!("{}", c.iter().flatten().fold(0, |h, x| (h * 31 + x) % 1000000007));
}
