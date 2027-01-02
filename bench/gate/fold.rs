//! `HashMap` with a fast keyed hash: the algorithm of foldhash 0.2.0's `fast` hasher (Orson Peters, Zlib licence),
//! written again for the keys that these programs have. `run.py` builds a program with `--cfg fold` to use it, for a
//! second figure beside the one over `std`'s own hash, which decides (RFC 0269 D4).
use std::collections::hash_map::RandomState;
use std::hash::{BuildHasher, Hasher};

pub type HashMap<K, V> = std::collections::HashMap<K, V, State>;

/// The keys, drawn for each map.
pub struct State {
    start: u64,
    fold: u64,
    bytes: u64,
}

impl Default for State {
    fn default() -> State {
        let of = RandomState::new();
        State { start: of.hash_one(0), fold: of.hash_one(1), bytes: of.hash_one(2) }
    }
}

impl BuildHasher for State {
    type Hasher = Fold;

    #[inline(always)]
    fn build_hasher(&self) -> Fold {
        Fold { sum: self.start, sponge: 0, held: 0, fold: self.fold, bytes: self.bytes }
    }
}

pub struct Fold {
    sum: u64,
    sponge: u128,
    /// The bits of `sponge` that hold input.
    held: u32,
    fold: u64,
    bytes: u64,
}

#[inline(always)]
fn folded(x: u64, y: u64) -> u64 {
    let full = u128::from(x) * u128::from(y);
    full as u64 ^ (full >> 64) as u64
}

impl Fold {
    #[inline(always)]
    fn squeezed(&self) -> u64 {
        folded(self.sponge as u64 ^ self.sum, (self.sponge >> 64) as u64 ^ self.fold)
    }

    #[inline(always)]
    fn number(&mut self, x: u64, bits: u32) {
        if self.held + bits > 128 {
            self.sum = self.squeezed();
            (self.sponge, self.held) = (x.into(), bits);
        } else {
            self.sponge |= u128::from(x) << self.held;
            self.held += bits;
        }
    }
}

impl Hasher for Fold {
    #[inline(always)]
    fn write(&mut self, b: &[u8]) {
        let n = b.len();
        let (mut x, mut y) = (self.sum.rotate_right(n as u32), self.bytes);
        if let (Some(first), Some(last)) = (b.first_chunk(), b.last_chunk()) {
            x ^= u64::from_ne_bytes(*first);
            y ^= u64::from_ne_bytes(*last);
            assert!(n <= 16, "no key of these programs is longer");
        } else if let (Some(first), Some(last)) = (b.first_chunk(), b.last_chunk()) {
            x ^= u64::from(u32::from_ne_bytes(*first));
            y ^= u64::from(u32::from_ne_bytes(*last));
        } else if n > 0 {
            x ^= u64::from(b[0]);
            y ^= u64::from(b[n - 1]) << 8 | u64::from(b[n / 2]);
        }
        self.sum = folded(x, y);
    }

    #[inline(always)]
    fn write_u8(&mut self, x: u8) {
        self.number(x.into(), 8);
    }

    #[inline(always)]
    fn write_u64(&mut self, x: u64) {
        self.number(x, 64);
    }

    #[inline(always)]
    fn write_usize(&mut self, x: usize) {
        self.number(x as u64, 64);
    }

    #[inline(always)]
    fn finish(&self) -> u64 {
        if self.held > 0 { self.squeezed() } else { self.sum }
    }
}
