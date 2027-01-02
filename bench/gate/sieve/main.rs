//! Primes up to `n` by the sieve of Eratosthenes: how many, the last one and a rolling hash of all.
use std::io::Read;

fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let n: usize = text.trim().parse().unwrap();
    let mut composite = vec![false; n + 1];
    let mut i = 2;
    while i * i <= n {
        if !composite[i] {
            let mut j = i * i;
            while j <= n {
                composite[j] = true;
                j += i;
            }
        }
        i += 1;
    }
    let (mut count, mut last, mut hash) = (0i64, 0, 0i64);
    for (p, c) in composite.iter().enumerate().skip(2) {
        if !c {
            count += 1;
            last = p;
            hash = (hash * 31 + p as i64) % 1000000007;
        }
    }
    println!("{count} {last} {hash}");
}
