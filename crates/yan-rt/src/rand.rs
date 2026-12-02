//! The `std.rand` generators and derived operations. Each stream is fixed per seed and versioned
//! with the module: changing an output here breaks every seeded program.

pub fn splitmix64(x: &mut u64) -> u64 {
    *x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *x;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn four(seed: u64) -> [u64; 4] {
    let mut s = seed;
    [(); 4].map(|_| splitmix64(&mut s))
}

/// ChaCha with 8 rounds, a 64-bit block counter and stream 0: the words of `rand_chacha` 0.9's
/// `ChaCha8Rng::from_seed(key)`.
#[derive(Clone, Debug, PartialEq)]
pub struct ChaCha8 {
    key: [u32; 8],
    counter: u64,
    block: [u32; 16],
    index: usize,
}

impl ChaCha8 {
    pub fn new(seed: u64) -> Self {
        let mut key = [0; 8];
        for (i, w) in four(seed).into_iter().enumerate() {
            key[2 * i] = w as u32;
            key[2 * i + 1] = (w >> 32) as u32;
        }
        ChaCha8 {
            key,
            counter: 0,
            block: [0; 16],
            index: 16,
        }
    }

    fn refill(&mut self) {
        let mut input = [0u32; 16];
        input[..4].copy_from_slice(&[0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574]);
        input[4..12].copy_from_slice(&self.key);
        input[12] = self.counter as u32;
        input[13] = (self.counter >> 32) as u32;
        let mut x = input;
        fn qr(x: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
            x[a] = x[a].wrapping_add(x[b]);
            x[d] = (x[d] ^ x[a]).rotate_left(16);
            x[c] = x[c].wrapping_add(x[d]);
            x[b] = (x[b] ^ x[c]).rotate_left(12);
            x[a] = x[a].wrapping_add(x[b]);
            x[d] = (x[d] ^ x[a]).rotate_left(8);
            x[c] = x[c].wrapping_add(x[d]);
            x[b] = (x[b] ^ x[c]).rotate_left(7);
        }
        for _ in 0..4 {
            qr(&mut x, 0, 4, 8, 12);
            qr(&mut x, 1, 5, 9, 13);
            qr(&mut x, 2, 6, 10, 14);
            qr(&mut x, 3, 7, 11, 15);
            qr(&mut x, 0, 5, 10, 15);
            qr(&mut x, 1, 6, 11, 12);
            qr(&mut x, 2, 7, 8, 13);
            qr(&mut x, 3, 4, 9, 14);
        }
        for (o, i) in x.iter_mut().zip(input) {
            *o = o.wrapping_add(i);
        }
        self.block = x;
        self.counter = self.counter.wrapping_add(1);
        self.index = 0;
    }

    pub fn next_u64(&mut self) -> u64 {
        if self.index >= 16 {
            self.refill();
        }
        let (lo, hi) = (self.block[self.index], self.block[self.index + 1]);
        self.index += 2;
        u64::from(hi) << 32 | u64::from(lo)
    }
}

/// PCG with a 128-bit LCG, the cheap multiplier and the DXSM output: `rand_pcg` 0.9's
/// `Lcg128CmDxsm64::new(state, stream)`, which is NumPy's `PCG64DXSM`.
#[derive(Clone, Debug, PartialEq)]
pub struct Pcg64Dxsm {
    state: u128,
    increment: u128,
}

const PCG_MUL: u64 = 0xda94_2042_e4dd_58b5;

impl Pcg64Dxsm {
    pub fn new(seed: u64) -> Self {
        let [a, b, c, d] = four(seed);
        let state = u128::from(a) << 64 | u128::from(b);
        let stream = u128::from(c) << 64 | u128::from(d);
        let increment = stream << 1 | 1;
        let mut p = Pcg64Dxsm {
            state: state.wrapping_add(increment),
            increment,
        };
        p.step();
        p
    }

    fn step(&mut self) {
        self.state = self
            .state
            .wrapping_mul(u128::from(PCG_MUL))
            .wrapping_add(self.increment);
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut hi = (self.state >> 64) as u64;
        let lo = self.state as u64 | 1;
        hi ^= hi >> 32;
        hi = hi.wrapping_mul(PCG_MUL);
        hi ^= hi >> 48;
        hi = hi.wrapping_mul(lo);
        self.step();
        hi
    }
}

/// The permutation a shuffle of `n` elements makes with swap indices `js`, one for each `i`
/// from `n - 1` down to 1 (Fisher-Yates, as both backends draw it): element `k` of the result
/// is the original index of the element that ends at position `k`. A trace records a
/// `rand.shuffle` as this list (7.6, R305), the one nondeterministic choice the operation makes.
pub fn permutation(n: usize, js: impl IntoIterator<Item = usize>) -> Vec<usize> {
    let mut p: Vec<usize> = (0..n).collect();
    for (i, j) in (1..n).rev().zip(js) {
        p.swap(i, j);
    }
    p
}

/// A recorded shuffle permutation for a list of `n` elements, checked: each of `0..n` once.
pub fn recorded_permutation(xs: &[i64], n: usize) -> Result<Vec<usize>, String> {
    let mut seen = vec![false; n];
    let p: Option<Vec<usize>> = xs
        .iter()
        .map(|&x| {
            let i = usize::try_from(x).ok().filter(|&i| i < n)?;
            (!std::mem::replace(&mut seen[i], true)).then_some(i)
        })
        .collect();
    match p {
        Some(p) if p.len() == n => Ok(p),
        _ => Err(format!(
            "replay of `rand.shuffle`: the trace holds no permutation of the list's {n} elements"
        )),
    }
}

/// Puts the elements of `data`, `words` slots each, in the order of permutation `p`.
pub fn permute<T: Clone>(data: &mut [T], words: usize, p: &[usize]) {
    let old = data.to_vec();
    for (k, &i) in p.iter().enumerate() {
        data[k * words..(k + 1) * words].clone_from_slice(&old[i * words..(i + 1) * words]);
    }
}

/// `[0, 1)` from the top 53 bits.
pub fn f64_from(x: u64) -> f64 {
    (x >> 11) as f64 * (1.0 / (1u64 << 53) as f64)
}

/// Uniform in `[0, n)` for `n > 0`, by Lemire's nearly divisionless method.
pub fn below(n: u64, mut next: impl FnMut() -> u64) -> u64 {
    let mut m = u128::from(next()) * u128::from(n);
    if (m as u64) < n {
        let t = n.wrapping_neg() % n;
        while (m as u64) < t {
            m = u128::from(next()) * u128::from(n);
        }
    }
    (m >> 64) as u64
}

/// The seed of branch `k` of the split that took split counter `c` of a handler seeded with
/// `parent` (R685, R824): `splitmix64(parent ^ splitmix64((c << 32 | k) + 1))`, with wrapping
/// arithmetic on 64 bits. The first split of a handler (`c = 0`) gives branch `k` the seed of
/// `k + 1` alone.
pub fn split(parent: u64, c: u64, k: u64) -> u64 {
    let mut a = (c << 32 | k).wrapping_add(1);
    let mut b = parent ^ splitmix64(&mut a);
    splitmix64(&mut b)
}

enum Gen {
    ChaCha8(ChaCha8),
    Pcg64Dxsm(Pcg64Dxsm),
}

struct Handler {
    seed: u64,
    /// The split counter `c` (R685, R824): how many splits this handler has made, a `par` or an
    /// explicit `split` each.
    splits: u64,
    state: Gen,
}

/// The `seeded` handlers made so far. A handler value is its index plus one; 0 is the OS
/// generator.
static HANDLERS: std::sync::Mutex<Vec<Handler>> = std::sync::Mutex::new(Vec::new());

fn register(seed: u64, pcg: bool) -> i64 {
    let state = if pcg {
        Gen::Pcg64Dxsm(Pcg64Dxsm::new(seed))
    } else {
        Gen::ChaCha8(ChaCha8::new(seed))
    };
    let mut hs = HANDLERS.lock().expect("the rand handlers");
    hs.push(Handler {
        seed,
        splits: 0,
        state,
    });
    hs.len() as i64
}

/// Whether `h` is a `seeded` handler, made by `seeded` or split from one: not the OS generator
/// (0) and not a `replay` handler (from [`crate::replay::REPLAY_BASE`]).
pub fn is_seeded(h: i64) -> bool {
    h > 0 && h < crate::replay::REPLAY_BASE
}

/// The seed of handler `h`, all 64 bits of it (#2504); none for the OS generator and a `replay`
/// handler.
pub fn seed_of(h: i64) -> Option<u64> {
    if !is_seeded(h) {
        return None;
    }
    let hs = HANDLERS.lock().expect("the rand handlers");
    hs.get(h as usize - 1).map(|e| e.seed)
}

/// A `seeded(seed)` handler (`pcg`: `seeded(seed, Pcg64Dxsm())`).
pub fn seeded(seed: u64, pcg: bool) -> i64 {
    register(seed, pcg)
}

/// The next word under handler `h`.
pub fn next(h: i64) -> u64 {
    if h <= 0 {
        let mut b = [0u8; 8];
        getrandom::fill(&mut b).expect("the OS generator");
        return u64::from_le_bytes(b);
    }
    let mut hs = HANDLERS.lock().expect("the rand handlers");
    match &mut hs[h as usize - 1].state {
        Gen::ChaCha8(g) => g.next_u64(),
        Gen::Pcg64Dxsm(g) => g.next_u64(),
    }
}

/// Takes the next split counter of `h` for a split (R685, R824): its current `c`, which then
/// advances. A `par` takes one before its branches start, so a branch's handler does not depend
/// on the order its arm runs in. The OS generator and a `replay` handler have no counter: 0.
pub fn take_split(h: i64) -> u64 {
    if !is_seeded(h) {
        return 0;
    }
    let mut hs = HANDLERS.lock().expect("the rand handlers");
    let e = &mut hs[h as usize - 1];
    let c = e.splits;
    e.splits = c.wrapping_add(1);
    c
}

/// The handler for branch `k` of the split of `h` that took counter `c`; `None` for a
/// `Pcg64Dxsm` handler, which cannot split. The OS generator and a `replay` handler stand in for
/// every branch: the split is derived, not an operation, so a trace holds no entry for it (7.6,
/// R685, #2495).
pub fn branch(h: i64, c: u64, k: u64) -> Option<i64> {
    if !is_seeded(h) {
        return Some(h);
    }
    let parent = {
        let hs = HANDLERS.lock().expect("the rand handlers");
        let e = &hs[h as usize - 1];
        match e.state {
            Gen::ChaCha8(_) => e.seed,
            Gen::Pcg64Dxsm(_) => return None,
        }
    };
    Some(register(split(parent, c, k), false))
}

/// `rand.split(k)`: a split of its own, which takes the next counter of `h`, so two explicit
/// splits, or one and a `par`, never hand out the same stream (R685, R824).
pub fn split_op(h: i64, k: u64) -> Option<i64> {
    let c = take_split(h);
    branch(h, c, k)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand_core::{RngCore, SeedableRng};

    fn key(seed: u64) -> [u8; 32] {
        let mut k = [0u8; 32];
        for (i, w) in four(seed).into_iter().enumerate() {
            k[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
        }
        k
    }

    #[test]
    fn chacha8_matches_rand_chacha() {
        for seed in [0, 42, u64::MAX] {
            let mut ours = ChaCha8::new(seed);
            let mut theirs = rand_chacha::ChaCha8Rng::from_seed(key(seed));
            for _ in 0..100 {
                assert_eq!(ours.next_u64(), theirs.next_u64());
            }
        }
    }

    #[test]
    fn pcg64dxsm_matches_rand_pcg() {
        for seed in [0, 42, u64::MAX] {
            let [a, b, c, d] = four(seed);
            let mut ours = Pcg64Dxsm::new(seed);
            let mut theirs = rand_pcg::Lcg128CmDxsm64::new(
                u128::from(a) << 64 | u128::from(b),
                u128::from(c) << 64 | u128::from(d),
            );
            for _ in 0..100 {
                assert_eq!(ours.next_u64(), theirs.next_u64());
            }
        }
    }

    #[test]
    fn streams_are_pinned() {
        let mut c = ChaCha8::new(0);
        let mut p = Pcg64Dxsm::new(0);
        assert_eq!(c.next_u64(), 0xbf94_d133_2d8e_e5e8);
        assert_eq!(p.next_u64(), 0xa0b6_259b_0b18_7d87);
    }

    /// R685's split nonce, pinned: the first split of a handler (`c = 0`) gives branch `k` the
    /// seed of `k + 1` alone, and the counter goes in the high word.
    #[test]
    fn the_split_seed_takes_the_counter_in_the_high_word() {
        let old = |parent: u64, k: u64| {
            let mut a = k + 1;
            let mut b = parent ^ splitmix64(&mut a);
            splitmix64(&mut b)
        };
        for (p, k) in [(3, 0), (3, 1), (u64::MAX, 7)] {
            assert_eq!(split(p, 0, k), old(p, k));
        }
        assert_eq!(split(3, 1, 0), old(3, 1 << 32));
        assert_eq!(split(3, 2, 5), old(3, 2 << 32 | 5));
        assert_ne!(split(3, 1, 0), split(3, 0, 0));
    }

    /// Two `par` blocks in a row under one handler take counters 0 and 1, so their branches
    /// draw different streams, and an explicit split takes the next counter too (#2503).
    #[test]
    fn each_split_of_a_handler_takes_the_next_counter() {
        let h = seeded(3, false);
        let first = take_split(h);
        let a = branch(h, first, 0).expect("ChaCha8 splits");
        let b = branch(h, take_split(h), 0).expect("ChaCha8 splits");
        assert_eq!((first, take_split(h)), (0, 2));
        assert_ne!(next(a), next(b));
        let c = split_op(h, 0).expect("ChaCha8 splits");
        assert_eq!(take_split(h), 4);
        let seed = |h: i64| seed_of(h).expect("a seeded handler");
        assert_eq!(
            [seed(a), seed(b), seed(c)],
            [split(3, 0, 0), split(3, 1, 0), split(3, 3, 0)]
        );
        // The parent's stream is unchanged by its splits.
        let p = seeded(3, false);
        assert_eq!(next(h), next(p));
        // The OS generator and a `Pcg64Dxsm` handler have no counter to take.
        assert_eq!((take_split(0), take_split(0)), (0, 0));
        assert_eq!(branch(seeded(3, true), 0, 0), None);
        assert_eq!(seed_of(seeded(u64::MAX, false)), Some(u64::MAX));
    }

    #[test]
    fn below_is_in_range_and_rejects_bias() {
        let mut c = ChaCha8::new(7);
        for n in [1, 2, 3, 10, u64::MAX] {
            for _ in 0..50 {
                assert!(below(n, || c.next_u64()) < n);
            }
        }
        // 2**63 + 1 rejects about half the draws.
        let mut calls = 0;
        let mut c = ChaCha8::new(1);
        for _ in 0..100 {
            below((1 << 63) + 1, || {
                calls += 1;
                c.next_u64()
            });
        }
        assert!(calls > 100);
    }

    #[test]
    fn a_shuffle_permutation_is_recorded_checked_and_applied() {
        // Swaps (2, 0) then (1, 1) over [a, b, c]: [c, b, a].
        let p = permutation(3, [0, 1]);
        assert_eq!(p, vec![2, 1, 0]);
        assert_eq!(recorded_permutation(&[2, 1, 0], 3), Ok(p.clone()));
        assert!(recorded_permutation(&[2, 2, 0], 3).is_err());
        assert!(recorded_permutation(&[2, 1], 3).is_err());
        assert!(recorded_permutation(&[3, 1, 0], 3).is_err());
        assert!(recorded_permutation(&[-1, 1, 0], 3).is_err());
        let mut words = [10, 11, 20, 21, 30, 31];
        permute(&mut words, 2, &p);
        assert_eq!(words, [30, 31, 20, 21, 10, 11]);
        assert_eq!(permutation(0, []), Vec::<usize>::new());
        assert_eq!(permutation(1, []), vec![0]);
    }
}
