//! The index of a dict or a set (17.3, R387): the place of each entry by the hash of its key, in an
//! open-addressed table with linear probing. The entries themselves stay in their map, in insertion
//! order, so what the hash is can't be seen.
//!
//! The hash is a folded multiply keyed with a secret of the process. A key that finds [`FLOOD`] others
//! in its way was chosen for it, so the index then hashes with SipHash-1-3 for the rest of its life.

#[allow(unused_imports)]
use crate::os::prelude::*;
use core::hash::{BuildHasher, Hasher as _};
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// A map this small is searched entry by entry.
const SMALL: usize = 8;

/// The longest probe of a table of random keys is far below it: at half full, one of `n` entries is
/// about `5 ln n` from its place at worst.
const FLOOD: usize = 512;

/// The low bits of a slot hold the entry's place and one, the high ones the top of its hash.
const PLACE: u64 = (1 << 40) - 1;

type Keyed = crate::os::RandomState;

/// The hash of one key, made from its parts.
pub(crate) enum Hash {
    Fold(u64),
    Sip(<Keyed as BuildHasher>::Hasher),
}

#[inline(always)]
fn fold(a: u64, b: u64) -> u64 {
    let p = u128::from(a) * u128::from(b);
    p as u64 ^ (p >> 64) as u64
}

/// Digits of pi, as foldhash takes them.
const PI: [u64; 3] = [
    0x2437_44E8_1319_8A2E,
    0x082E_FA98_EC4E_6C89,
    0xBE54_66CF_34E9_0C6C,
];

impl Hash {
    #[inline(always)]
    pub(crate) fn word(&mut self, x: u64) {
        match self {
            Hash::Fold(h) => *h = fold(*h ^ x, PI[0]),
            Hash::Sip(h) => h.write_u64(x),
        }
    }

    #[inline]
    pub(crate) fn bytes(&mut self, s: &[u8]) {
        let Hash::Fold(h) = self else {
            let Hash::Sip(h) = self else { return };
            h.write_usize(s.len());
            h.write(s);
            return;
        };
        let word = |at: usize| u64::from_le_bytes(s[at..at + 8].try_into().expect("8 bytes"));
        let half = |at: usize| {
            u64::from(u32::from_le_bytes(
                s[at..at + 4].try_into().expect("4 bytes"),
            ))
        };
        let n = s.len();
        let mut x = *h ^ n as u64;
        let (a, b) = match n {
            0 => (0, 0),
            1..4 => (
                u64::from(s[0]) | u64::from(s[n / 2]) << 8,
                u64::from(s[n - 1]),
            ),
            4..8 => (half(0), half(n - 4)),
            8..=16 => (word(0), word(n - 8)),
            _ => {
                let mut at = 0;
                while at + 16 < n {
                    x = fold(word(at) ^ x, word(at + 8) ^ PI[1]);
                    at += 16;
                }
                (word(n - 16), word(n - 8))
            }
        };
        *h = fold(a ^ x, b ^ PI[2]);
    }

    #[inline(always)]
    fn done(self) -> u64 {
        match self {
            Hash::Fold(h) => fold(h, PI[1]),
            Hash::Sip(h) => h.finish(),
        }
    }
}

/// The secret of the process, never 0.
fn secret() -> u64 {
    static SECRET: AtomicU64 = AtomicU64::new(0);
    match SECRET.load(Relaxed) {
        0 => {
            let new = Keyed::default().hash_one(0u8) | 1;
            match SECRET.compare_exchange(0, new, Relaxed, Relaxed) {
                Ok(_) => new,
                Err(other) => other,
            }
        }
        s => s,
    }
}

/// Where a key that was not found would go: its hash, its slot, and how far that is from its place.
#[derive(Clone, Copy)]
pub(crate) struct Spot {
    hash: u64,
    slot: usize,
    far: usize,
}

#[derive(Clone, Default)]
pub(crate) struct Table {
    /// A power of two of them, or none for a small map.
    slots: Vec<u64>,
    len: usize,
    /// The secret of the process, once there are slots.
    seed: u64,
    /// Set once the keys looked chosen.
    sip: Option<Keyed>,
}

impl Table {
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    fn hash(&self, key: impl Fn(&mut Hash)) -> u64 {
        let mut h = match &self.sip {
            None => Hash::Fold(self.seed),
            Some(k) => Hash::Sip(k.build_hasher()),
        };
        key(&mut h);
        h.done()
    }

    /// The place of the entry `same` holds for, whose key `key` hashes, or where one would go.
    #[inline(always)]
    pub(crate) fn find(
        &self,
        key: impl Fn(&mut Hash),
        same: impl Fn(usize) -> bool,
    ) -> Result<usize, Spot> {
        if self.slots.is_empty() {
            let none = Spot {
                hash: 0,
                slot: 0,
                far: 0,
            };
            return (0..self.len).find(|&i| same(i)).ok_or(none);
        }
        let hash = self.hash(key);
        let mask = self.slots.len() - 1;
        let home = hash as usize & mask;
        let mut slot = home;
        loop {
            let s = self.slots[slot];
            if s == 0 {
                let far = slot.wrapping_sub(home) & mask;
                return Err(Spot { hash, slot, far });
            }
            let i = (s & PLACE) as usize - 1;
            if (s ^ hash) & !PLACE == 0 && same(i) {
                return Ok(i);
            }
            slot = (slot + 1) & mask;
        }
    }

    /// Adds the next entry, whose key belongs at `spot`; `key` hashes that of the entry at a place.
    pub(crate) fn push(&mut self, spot: Spot, key: impl Fn(usize, &mut Hash)) {
        let i = self.len;
        self.len += 1;
        if self.slots.is_empty() && self.len <= SMALL {
            return;
        }
        // At most half full, where a search looks at 1.5 slots on average. At three quarters it is 2.5, and the
        // processor guesses wrong about the second as often as not.
        if 2 * self.len > self.slots.len() {
            return self.build(&key);
        }
        self.slots[spot.slot] = spot.hash & !PLACE | (i as u64 + 1);
        if spot.far > FLOOD && self.sip.is_none() {
            self.sip = Some(Keyed::default());
            self.build(&key);
        }
    }

    /// Fills the table anew, with room for as many entries again.
    fn build(&mut self, key: &impl Fn(usize, &mut Hash)) {
        let room = (self.len * 2 + 1).next_power_of_two().max(4 * SMALL);
        self.slots = vec![0; room];
        self.seed = secret();
        for i in 0..self.len {
            let h = self.hash(|h| key(i, h));
            self.put(h, i);
        }
    }

    /// Puts entry `i` in the first free slot from its place on.
    fn put(&mut self, h: u64, i: usize) {
        let mask = self.slots.len() - 1;
        let mut slot = h as usize & mask;
        while self.slots[slot] != 0 {
            slot = (slot + 1) & mask;
        }
        self.slots[slot] = h & !PLACE | (i as u64 + 1);
    }

    /// Takes out entry `i`; the later ones move up by one. `key` hashes the key of an entry by its place
    /// before that.
    pub(crate) fn remove(&mut self, i: usize, key: impl Fn(usize, &mut Hash)) {
        self.len -= 1;
        if self.slots.is_empty() {
            return;
        }
        let mask = self.slots.len() - 1;
        let home = |t: &Self, i: usize| t.hash(|h| key(i, h)) as usize & mask;
        let place = |s: u64| (s & PLACE) as usize - 1;
        let mut hole = home(self, i);
        while place(self.slots[hole]) != i {
            hole = (hole + 1) & mask;
        }
        // An entry further on moves into the hole unless its own place lies after it.
        let mut at = hole;
        loop {
            at = (at + 1) & mask;
            if self.slots[at] == 0 {
                break;
            }
            let from = home(self, place(self.slots[at]));
            if at.wrapping_sub(from) & mask >= at.wrapping_sub(hole) & mask {
                self.slots[hole] = self.slots[at];
                hole = at;
            }
        }
        self.slots[hole] = 0;
        if i == self.len {
            return;
        }
        for s in &mut self.slots {
            if *s & PLACE > i as u64 + 1 {
                *s -= 1;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(keys: &[u64]) -> impl Fn(usize, &mut Hash) + '_ {
        |i, h| h.word(keys[i])
    }

    fn find(t: &Table, keys: &[u64], x: u64) -> Option<usize> {
        t.find(|h| h.word(x), |i| keys[i] == x).ok()
    }

    #[test]
    fn entries_are_found_as_others_come_and_go() {
        let (mut t, mut keys) = (Table::default(), Vec::new());
        for x in 0..2000u64 {
            let Err(spot) = t.find(|h| h.word(x * 64), |i| keys[i] == x * 64) else {
                panic!("{x} twice")
            };
            keys.push(x * 64);
            t.push(spot, at(&keys));
        }
        for x in (0..2000u64).step_by(3) {
            let i = find(&t, &keys, x * 64).expect("an entry");
            t.remove(i, at(&keys));
            keys.remove(i);
        }
        assert_eq!(t.len(), keys.len());
        for x in 0..2000u64 {
            let want = keys.iter().position(|k| *k == x * 64);
            assert_eq!(find(&t, &keys, x * 64), want, "{x}");
        }
    }

    /// Keys that all start at one slot turn the hash to SipHash, and are still found.
    #[test]
    fn chosen_keys_change_the_hash() {
        let mut t = Table::default();
        // Every key hashes alike under `Fold`, and by itself under `Sip`.
        let key = |i: usize, h: &mut Hash| match h {
            Hash::Fold(_) => {}
            Hash::Sip(..) => h.word(i as u64),
        };
        for x in 0..4000 {
            let Err(spot) = t.find(|h| key(x, h), |_| false) else {
                unreachable!("no entry is the same")
            };
            t.push(spot, key);
        }
        assert!(t.sip.is_some());
        for x in [0, 1, 700, 3999] {
            assert_eq!(t.find(|h| key(x, h), |i| i == x).ok(), Some(x));
        }
    }

    #[test]
    fn texts_of_every_length_hash_apart() {
        let text: Vec<u8> = (0..100).collect();
        let hash = |s: &[u8]| {
            let mut h = Hash::Fold(7);
            h.bytes(s);
            h.done()
        };
        let all: crate::os::HashSet<u64> = (0..=100).map(|n| hash(&text[..n])).collect();
        assert_eq!(all.len(), 101);
        let mut other = text.clone();
        for i in 0..100 {
            other[i] ^= 1;
            assert_ne!(hash(&other), hash(&text), "{i}");
            other[i] ^= 1;
        }
    }
}
