//! The `std.rand` generators and derived operations. Each stream is fixed per seed and versioned
//! with the module: changing an output here breaks every seeded program.

#[allow(unused_imports)]
use crate::os::prelude::*;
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

    /// Moves to word `w` of the stream, the `w`-th `next_u64` from the start, in O(1): eight
    /// words to a block of the 64-bit counter (R823).
    pub fn seek(&mut self, w: u64) {
        self.counter = w / 8;
        self.index = 16;
        if !w.is_multiple_of(8) {
            self.refill();
            self.index = (w % 8) as usize * 2;
        }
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

    /// Moves `n` words ahead, as `n` calls of `next_u64` would, by Brown's jump-ahead for an LCG
    /// in O(log n) steps (R823).
    pub fn advance(&mut self, mut n: u64) {
        let (mut mul, mut add) = (1u128, 0u128);
        let (mut cur_mul, mut cur_add) = (u128::from(PCG_MUL), self.increment);
        while n > 0 {
            if n & 1 == 1 {
                mul = mul.wrapping_mul(cur_mul);
                add = add.wrapping_mul(cur_mul).wrapping_add(cur_add);
            }
            cur_add = cur_mul.wrapping_add(1).wrapping_mul(cur_add);
            cur_mul = cur_mul.wrapping_mul(cur_mul);
            n >>= 1;
        }
        self.state = mul.wrapping_mul(self.state).wrapping_add(add);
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
            (!core::mem::replace(&mut seen[i], true)).then_some(i)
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

#[derive(Clone, Debug, PartialEq)]
enum Gen {
    ChaCha8(ChaCha8),
    Pcg64Dxsm(Pcg64Dxsm),
}

/// The version tag that opens a `RandState` (R823): the layout below, versioned with the
/// module (20.5).
pub const STATE_VERSION: u8 = 1;
/// The bytes of a `RandState`.
pub const STATE_LEN: usize = 26;

/// A `seeded` stream (R683, R823): its algorithm and seed, its split counter `c` (R685, R824),
/// how many splits it has made, a `par` or an explicit `split` each, and its position, the bytes
/// of the stream consumed, 8 per `next_u64`. The interpreter and native code both hold their
/// handlers as these, so `state` and `seeded(state)` agree.
#[derive(Clone, Debug, PartialEq)]
pub struct Stream {
    seed: u64,
    splits: u64,
    position: u64,
    state: Gen,
}

impl Stream {
    /// `seeded(seed, algorithm, at)` (`pcg`: `Pcg64Dxsm()`): `at` bytes into the stream, or
    /// `None` when `at` is negative or not a multiple of 8, the `value` panic (R823).
    pub fn new(seed: u64, pcg: bool, at: i64) -> Option<Stream> {
        let at = u64::try_from(at).ok().filter(|a| a.is_multiple_of(8))?;
        Some(Stream::at(seed, pcg, 0, at))
    }

    fn at(seed: u64, pcg: bool, splits: u64, position: u64) -> Stream {
        let state = if pcg {
            let mut g = Pcg64Dxsm::new(seed);
            g.advance(position / 8);
            Gen::Pcg64Dxsm(g)
        } else {
            let mut g = ChaCha8::new(seed);
            g.seek(position / 8);
            Gen::ChaCha8(g)
        };
        Stream {
            seed,
            splits,
            position,
            state,
        }
    }

    pub fn seed(&self) -> u64 {
        self.seed
    }

    pub fn next_u64(&mut self) -> u64 {
        self.position = self.position.wrapping_add(8);
        match &mut self.state {
            Gen::ChaCha8(g) => g.next_u64(),
            Gen::Pcg64Dxsm(g) => g.next_u64(),
        }
    }

    /// Takes the next split counter for a split (R685, R824): the current `c`, which then
    /// advances.
    pub fn take_split(&mut self) -> u64 {
        let c = self.splits;
        self.splits = c.wrapping_add(1);
        c
    }

    /// The stream of branch `k` of the split that took counter `c`: the same algorithm, seeded
    /// with the split seed.
    pub fn branch(&self, c: u64, k: u64) -> Stream {
        let pcg = matches!(self.state, Gen::Pcg64Dxsm(_));
        Stream::at(split(self.seed, c, k), pcg, 0, 0)
    }

    /// `state()` (R823): the version tag, then the algorithm (0 `ChaCha8`, 1 `Pcg64Dxsm`), the
    /// seed, the split counter and the position, each a little-endian `uint64`.
    pub fn state(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(STATE_LEN);
        out.push(STATE_VERSION);
        out.push(u8::from(matches!(self.state, Gen::Pcg64Dxsm(_))));
        for w in [self.seed, self.splits, self.position] {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    /// `seeded(state)` (R823): the stream `state` was taken from, at the same position and with
    /// the same split counter; `None` for bytes no `state()` of this version gives, the `value`
    /// panic.
    pub fn restore(state: &[u8]) -> Option<Stream> {
        let [version, alg, rest @ ..] = state else {
            return None;
        };
        if *version != STATE_VERSION || *alg > 1 || rest.len() != 24 {
            return None;
        }
        let word = |i: usize| u64::from_le_bytes(rest[8 * i..8 * i + 8].try_into().expect("8"));
        let (seed, splits, position) = (word(0), word(1), word(2));
        position
            .is_multiple_of(8)
            .then(|| Stream::at(seed, *alg == 1, splits, position))
    }
}

/// The `seeded` handlers made so far. A handler value is its index plus one; 0 is the OS
/// generator.
static HANDLERS: crate::os::Mutex<Vec<Stream>> = crate::os::Mutex::new(Vec::new());

/// The handler each split branch was split from (RFC 0176 D3).
fn parents() -> &'static crate::os::Mutex<crate::os::HashMap<i64, i64>> {
    static PARENTS: crate::os::OnceLock<crate::os::Mutex<crate::os::HashMap<i64, i64>>> =
        crate::os::OnceLock::new();
    PARENTS.get_or_init(Default::default)
}

/// The handler `h` was split from, if it was.
pub fn parent(h: i64) -> Option<i64> {
    parents().lock().expect("the rand parents").get(&h).copied()
}

fn register(s: Stream) -> i64 {
    let mut hs = HANDLERS.lock().expect("the rand handlers");
    hs.push(s);
    hs.len() as i64
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidHandler(pub i64);

impl core::fmt::Display for InvalidHandler {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "invalid random handler {}", self.0)
    }
}

fn with<T>(h: i64, f: impl FnOnce(&mut Stream) -> T) -> Result<T, InvalidHandler> {
    let i = h
        .checked_sub(1)
        .and_then(|i| usize::try_from(i).ok())
        .ok_or(InvalidHandler(h))?;
    let mut hs = HANDLERS.lock().expect("the rand handlers");
    hs.get_mut(i).map(f).ok_or(InvalidHandler(h))
}

/// Whether `h` is a registered seeded handler.
pub fn is_seeded(h: i64) -> bool {
    is_seeded_id(h) && with(h, |_| ()).is_ok()
}

fn is_seeded_id(h: i64) -> bool {
    h > 0 && h < crate::replay::REPLAY_BASE
}

fn live_or_replay(h: i64) -> Result<(), InvalidHandler> {
    if h == 0 || crate::replay::registered(h) {
        Ok(())
    } else {
        Err(InvalidHandler(h))
    }
}

/// The seed of a registered seeded handler, if any.
pub fn seed_of(h: i64) -> Option<u64> {
    with(h, |s| s.seed).ok()
}

/// A `seeded(seed)` handler (`pcg`: `seeded(seed, Pcg64Dxsm())`).
pub fn seeded(seed: u64, pcg: bool) -> i64 {
    register(Stream::at(seed, pcg, 0, 0))
}

/// A `seeded(seed, algorithm, at)` handler; `None` for an `at` that is negative or not a
/// multiple of 8 (R823).
pub fn seeded_at(seed: u64, pcg: bool, at: i64) -> Option<i64> {
    Stream::new(seed, pcg, at).map(register)
}

/// A `seeded(state)` handler; `None` for bytes that are not a `RandState` (R823).
pub fn restored(state: &[u8]) -> Option<i64> {
    Stream::restore(state).map(register)
}

/// `rand.state()` under handler `h` (R823): the state of a `seeded` handler; none for the OS
/// generator and a `replay` handler.
pub fn state_of(h: i64) -> Result<Option<Vec<u8>>, InvalidHandler> {
    if is_seeded_id(h) {
        return with(h, |s| Some(s.state()));
    }
    live_or_replay(h)?;
    Ok(None)
}

fn os_next() -> u64 {
    u64::from_le_bytes(crate::os::random())
}

/// The next word under handler `h`.
pub fn next(h: i64) -> Result<u64, InvalidHandler> {
    if h == 0 {
        Ok(os_next())
    } else {
        with(h, Stream::next_u64)
    }
}

/// Uniform in `[0, n)` under the given handler.
pub fn below_from(h: i64, n: u64) -> Result<u64, InvalidHandler> {
    if h == 0 {
        Ok(below(n, os_next))
    } else {
        with(h, |s| below(n, || s.next_u64()))
    }
}

/// The next split counter (R685, R824), or zero for the OS generator and replay.
pub fn take_split(h: i64) -> Result<u64, InvalidHandler> {
    if is_seeded_id(h) {
        return with(h, Stream::take_split);
    }
    live_or_replay(h)?;
    Ok(0)
}

/// The handler for branch `k` of the split of `h` that took counter `c` (R685); the OS and
/// replay handlers stand in for each branch.
pub fn branch(h: i64, c: u64, k: u64) -> Result<i64, InvalidHandler> {
    if !is_seeded_id(h) {
        live_or_replay(h)?;
        return Ok(h);
    }
    let b = register(with(h, |s| s.branch(c, k))?);
    parents().lock().expect("the rand parents").insert(b, h);
    Ok(b)
}

/// `rand.split(k)`: a split of its own, taking the next counter of `h`.
pub fn split_op(h: i64, k: u64) -> Result<i64, InvalidHandler> {
    branch(h, take_split(h)?, k)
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

    /// `seeded(seed, at=8 * w)` starts at word `w`, as `rand_chacha`'s `set_word_pos(2 * w)` and
    /// `rand_pcg`'s `advance(w)` do (R823).
    #[test]
    fn a_stream_seeks_to_any_word() {
        for seed in [0, 42, u64::MAX] {
            for w in [0u64, 1, 7, 8, 9, 15, 16, 1000, 1 << 40] {
                let mut c = ChaCha8::new(seed);
                c.seek(w);
                let mut theirs = rand_chacha::ChaCha8Rng::from_seed(key(seed));
                theirs.set_word_pos(u128::from(w) * 2);
                let mut p = Pcg64Dxsm::new(seed);
                p.advance(w);
                let [a, b, cc, d] = four(seed);
                let mut pcg = rand_pcg::Lcg128CmDxsm64::new(
                    u128::from(a) << 64 | u128::from(b),
                    u128::from(cc) << 64 | u128::from(d),
                );
                pcg.advance(u128::from(w));
                for _ in 0..20 {
                    assert_eq!(c.next_u64(), theirs.next_u64(), "seed {seed} word {w}");
                    assert_eq!(p.next_u64(), pcg.next_u64(), "seed {seed} word {w}");
                }
            }
        }
    }

    /// `state()` then `seeded(state)` continues the stream, split counter included, and the
    /// layout is pinned (R823, #2511).
    #[test]
    fn a_state_restores_the_stream_and_its_split_counter() {
        for pcg in [false, true] {
            let mut s = Stream::new(9, pcg, 16).expect("a multiple of 8");
            s.next_u64();
            s.take_split();
            let state = s.state();
            assert_eq!(state.len(), STATE_LEN);
            let mut r = Stream::restore(&state).expect("a state");
            assert_eq!(r, s);
            assert_eq!(r.next_u64(), s.next_u64());
            assert_eq!(r.take_split(), 1);
            let mut fresh = Stream::new(9, pcg, 0).expect("0");
            for _ in 0..4 {
                fresh.next_u64();
            }
            assert_eq!(fresh.next_u64(), r.next_u64());
        }
        let s = Stream::new(0x0102, false, 24).expect("24");
        assert_eq!(
            s.state(),
            [
                [1, 0].as_slice(),
                &0x0102u64.to_le_bytes(),
                &0u64.to_le_bytes(),
                &24u64.to_le_bytes()
            ]
            .concat()
        );
        // A restored handler takes the next counter, so its splits draw new streams.
        let h = seeded(3, false);
        let first = split_op(h, 0).unwrap();
        let again = restored(&state_of(h).unwrap().expect("seeded")).expect("a state");
        let second = split_op(again, 0).unwrap();
        assert_ne!(seed_of(first), seed_of(second));
        assert_eq!(seed_of(second), Some(split(3, 1, 0)));
        assert_eq!(state_of(0), Ok(None));
    }

    #[test]
    fn a_bad_position_or_state_is_refused() {
        assert_eq!(Stream::new(1, false, 4), None);
        assert_eq!(Stream::new(1, true, -8), None);
        let good = Stream::new(1, false, 0).expect("0").state();
        assert!(Stream::restore(&good).is_some());
        for bad in [
            &good[..25],
            &[[2u8].as_slice(), &good[1..]].concat()[..],
            &[[1u8, 2].as_slice(), &good[2..]].concat()[..],
            &[&good[..18], &4u64.to_le_bytes()[..]].concat()[..],
            &[],
        ] {
            assert_eq!(Stream::restore(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn streams_are_pinned() {
        let mut c = ChaCha8::new(0);
        let mut p = Pcg64Dxsm::new(0);
        assert_eq!(c.next_u64(), 0xbf94_d133_2d8e_e5e8);
        assert_eq!(p.next_u64(), 0xa0b6_259b_0b18_7d87);
    }

    /// A `Pcg64Dxsm` handler splits like a `ChaCha8` one: each branch is the same algorithm
    /// seeded with the split seed (R685, #3529).
    #[test]
    fn pcg64dxsm_splits_by_algorithm() {
        for pcg in [false, true] {
            let mut parent = Stream::new(7, pcg, 0).expect("0");
            let c = parent.take_split();
            for k in 0..3 {
                let b = parent.branch(c, k);
                assert_eq!(b, Stream::new(split(7, c, k), pcg, 0).expect("0"));
            }
        }
        let h = seeded(7, true);
        let mut b = Stream::new(split(7, 0, 1), true, 0).expect("0");
        let first = branch(h, take_split(h).unwrap(), 1).unwrap();
        assert_eq!(seed_of(first), Some(split(7, 0, 1)));
        assert_eq!(next(first), Ok(b.next_u64()));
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
        let first = take_split(h).unwrap();
        let a = branch(h, first, 0).unwrap();
        let b = branch(h, take_split(h).unwrap(), 0).unwrap();
        assert_eq!((first, take_split(h).unwrap()), (0, 2));
        assert_ne!(next(a), next(b));
        let c = split_op(h, 0).unwrap();
        assert_eq!(take_split(h), Ok(4));
        let seed = |h: i64| seed_of(h).expect("a seeded handler");
        assert_eq!(
            [seed(a), seed(b), seed(c)],
            [split(3, 0, 0), split(3, 1, 0), split(3, 3, 0)]
        );
        // The parent's stream is unchanged by its splits.
        let p = seeded(3, false);
        assert_eq!(next(h), next(p));
        // The OS generator has no counter to take.
        assert_eq!((take_split(0), take_split(0)), (Ok(0), Ok(0)));
        assert_eq!(seed_of(seeded(u64::MAX, false)), Some(u64::MAX));
    }

    #[test]
    fn invalid_handlers_leave_the_registry_usable() {
        assert_eq!(with(-1, |_| ()), Err(InvalidHandler(-1)));
        assert!(next(i64::MAX).is_err());
        let h = seeded(42, false);
        assert_eq!(next(h), Ok(Stream::new(42, false, 0).unwrap().next_u64()));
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
