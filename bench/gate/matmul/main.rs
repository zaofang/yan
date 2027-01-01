//! The product of two square matrices held row by row, filled from the input's seed.
use std::io::Read;

fn fill(n: usize, seed: i64) -> Vec<f64> {
    let mut x = seed;
    let mut out = Vec::new();
    for _ in 0..n * n {
        x = (x * 1103515245 + 12345) % 2147483648;
        out.push((x % 1000) as f64 / 1000.0);
    }
    out
}

fn multiply(a: &[f64], b: &[f64], n: usize) -> Vec<f64> {
    let mut c = vec![0.0; n * n];
    for i in 0..n {
        for k in 0..n {
            let x = a[i * n + k];
            for j in 0..n {
                c[i * n + j] += x * b[k * n + j];
            }
        }
    }
    c
}

fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let mut words = text.split_whitespace();
    let n: usize = words.next().unwrap().parse().unwrap();
    let seed: i64 = words.next().unwrap().parse().unwrap();
    let c = multiply(&fill(n, seed), &fill(n, seed + 1), n);
    let trace: f64 = (0..n).map(|i| c[i * n + i]).sum();
    let total: f64 = c.iter().sum();
    println!("{trace:.6} {total:.6}");
}
