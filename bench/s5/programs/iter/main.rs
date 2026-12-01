// Iterator adapters held in structs: a window iterator borrowing a slice, wrapped by a
// filtering adapter that stores the inner iterator in a field.
const P: i64 = 1_000_000_007;
const N: usize = 400_000;
const K: usize = 16;

struct Windows<'a> {
    xs: &'a [i64],
    pos: usize,
    k: usize,
}

impl<'a> Iterator for Windows<'a> {
    type Item = &'a [i64];
    fn next(&mut self) -> Option<&'a [i64]> {
        if self.pos + self.k > self.xs.len() {
            return None;
        }
        let w = &self.xs[self.pos..self.pos + self.k];
        self.pos += 1;
        Some(w)
    }
}

struct Rising<'a> {
    inner: Windows<'a>,
}

impl<'a> Iterator for Rising<'a> {
    type Item = &'a [i64];
    fn next(&mut self) -> Option<&'a [i64]> {
        loop {
            let w = self.inner.next()?;
            if w[0] < w[w.len() - 1] {
                return Some(w);
            }
        }
    }
}

fn main() {
    let mut xs = Vec::with_capacity(N);
    let mut x: i64 = 12345;
    for _ in 0..N {
        x = (x * 1103515245 + 12345) % 2147483648;
        xs.push(x % 1000);
    }
    let it = Rising { inner: Windows { xs: &xs, pos: 0, k: K } };
    let (mut count, mut h) = (0i64, 0i64);
    for w in it {
        let (mut lo, mut hi, mut s) = (w[0], w[0], 0i64);
        for &v in w {
            lo = lo.min(v);
            hi = hi.max(v);
            s += v;
        }
        count += 1;
        h = (h * 31 + (hi - lo) * 1000 + s % 1000) % P;
    }
    println!("windows {count} hash {h}");
}
