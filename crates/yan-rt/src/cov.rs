//! The edge coverage that guides `yan test --fuzz` (R303), one representation for every engine:
//! a 64 KiB map of saturating 8-bit hit counts and a log of integer compare operands, as AFL's
//! shared map and comparison logging (Zalewski, AFL technical details; Aschermann et al.,
//! "Redqueen", NDSS 2019). The interpreter's VM records into a [`Trace`] at its conditional ops,
//! compares and the operations it runs as Rust; the checked machine records into one at the
//! branches, compares, arithmetic and runtime calls of its MIR; the fuzzer reads only the trace.
//!
//! An edge or feature is hashed into the map by the engine's own key (its code and position), so
//! two engines' maps of one test differ, while the choice sequences that reach new coverage, the
//! corpus, mean the same arguments on both (#4092).

#[allow(unused_imports)]
use crate::os::prelude::*;
/// Map size: 64 KiB of 8-bit hit counters.
pub const MAP: usize = 1 << 16;
/// Compares one case may log; the rest of a long loop's compares add nothing new.
const MAX_CMPS: usize = 1024;

/// The feature domain of a call of an operation the engine runs as Rust, apart from an
/// arithmetic op's.
pub const CALL: u64 = 1 << 62;
/// The feature domain of an arithmetic op.
pub const ARITH: u64 = 1 << 61;
/// The position of the outcome among a call's features; arguments take `0..`.
pub const OUTCOME: u32 = 0xff;
/// The position of a failure value.
pub const FAILED: u32 = 0xfe;

/// What one case covered.
pub struct Trace {
    /// Hit counts by hashed edge, saturating.
    pub hits: Box<[u8; MAP]>,
    /// Integer compare operands as (a, b), each first seen, in order (comparison logging).
    pub cmps: Vec<(i128, i128)>,
}

impl Default for Trace {
    fn default() -> Trace {
        Trace {
            hits: Box::new([0; MAP]),
            cmps: Vec::new(),
        }
    }
}

impl Trace {
    /// Forget what was recorded, for the next case.
    pub fn clear(&mut self) {
        self.hits.fill(0);
        self.cmps.clear();
    }

    /// Conditional `at` of code `unit` went `outcome`.
    pub fn edge(&mut self, unit: u32, at: usize, outcome: bool) {
        self.hit(slot(unit, at, outcome));
    }

    /// Multi-way conditional `at` of code `unit` took arm `arm`: the code and conditional in
    /// separate halves of one word, mixed before the arm joins, so the arms of one conditional
    /// differ before the map's truncation.
    pub fn arm(&mut self, unit: u32, at: u32, arm: u32) {
        self.hit(arm_slot(unit, at, arm));
    }

    /// Feature `class` at position `pos` of operation `at`: a value class an operation run as
    /// Rust saw, hashed into the edge map.
    pub fn feature(&mut self, at: u64, pos: u32, class: u32) {
        let k = at.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29)
            ^ (u64::from(pos) << 32 | u64::from(class));
        self.hit((k.wrapping_mul(0xBF58_476D_1CE4_E5B9) >> 48) as usize);
    }

    /// The operands of an integer compare; equal ones say nothing to solve.
    pub fn cmp(&mut self, a: i128, b: i128) {
        if a != b && self.cmps.len() < MAX_CMPS && !self.cmps.contains(&(a, b)) {
            self.cmps.push((a, b));
        }
    }

    fn hit(&mut self, s: usize) {
        let h = &mut self.hits[s];
        *h = h.saturating_add(1);
    }
}

/// The edge slot of conditional `at` of code `unit` with `outcome`.
pub fn slot(unit: u32, at: usize, outcome: bool) -> usize {
    let k = (u64::from(unit) << 33) | ((at as u64) << 1) | u64::from(outcome);
    (k.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 48) as usize
}

/// The edge slot of arm `arm` of multi-way conditional `at` of code `unit`.
pub fn arm_slot(unit: u32, at: u32, arm: u32) -> usize {
    let k = (u64::from(unit) << 32 | u64::from(at))
        .wrapping_mul(0x9E37_79B9_7F4A_7C15)
        .rotate_left(31)
        ^ u64::from(arm);
    (k.wrapping_mul(0xD6E8_FEB8_6659_FD93) >> 48) as usize
}

/// AFL's hit-count bucket of a counter, as one bit: 1, 2, 3, 4-7, 8-15, 16-31, 32-127, 128+.
pub fn bucket(n: u8) -> u8 {
    match n {
        0 => 0,
        1 => 1,
        2 => 2,
        3 => 4,
        4..=7 => 8,
        8..=15 => 16,
        16..=31 => 32,
        32..=127 => 64,
        _ => 128,
    }
}

/// Value classes (#2597): the part of a value an operation's paths depend on, a kind tag in the
/// high bits and the rest in the low 24. Both engines class the values they share alike.
pub mod class {
    use super::bucket;

    pub const UNIT: u32 = 0;
    pub const BOOL: u32 = 1;
    pub const INT: u32 = 2;
    pub const FLOAT: u32 = 4;
    pub const STR: u32 = 6;
    pub const BYTES: u32 = 8;
    pub const LIST: u32 = 11;
    pub const DICT: u32 = 12;

    /// A class of kind `tag` with `low`.
    pub fn tagged(tag: u32, low: u32) -> u32 {
        tag << 24 | (low & 0xff_ffff)
    }

    /// AFL's bucket of a size, so 0, 1, 2, 3, 4 to 7 and so on up to 128 or more are told apart.
    pub fn size(n: usize) -> u32 {
        u32::from(bucket(u8::try_from(n).unwrap_or(u8::MAX)))
    }

    /// Sign and width in bytes of an integer: the paths of integer code split on sign and on the
    /// widths of the integer types.
    pub fn int(x: i128) -> u32 {
        let sign = u32::from(x > 0) + 2 * u32::from(x < 0);
        let bytes = (128 - x.unsigned_abs().leading_zeros()).div_ceil(8);
        sign << 8 | bytes
    }

    pub fn uint(x: u128) -> u32 {
        u32::from(x > 0) << 8 | (128 - x.leading_zeros()).div_ceil(8)
    }

    /// Text: its length in characters, bucketed, and whether it is all ASCII, the two things
    /// the paths of text code split on. The interpreter's `str` value and the machine's `Str`
    /// block class by this one function, so a case's string features agree.
    pub fn text(s: &str) -> u32 {
        size(s.chars().count()) | u32::from(s.is_ascii()) << 8
    }

    /// Zero, subnormal, normal, infinite or NaN, with the sign.
    pub fn float(f: f64) -> u32 {
        use core::num::FpCategory::*;
        let cat = match f.classify() {
            Zero => 0,
            Subnormal => 1,
            Normal => 2,
            Infinite => 3,
            Nan => 4,
        };
        cat | u32::from(f.is_sign_negative()) << 4
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_trace_counts_saturating_and_logs_distinct_unequal_compares() {
        let mut t = Trace::default();
        for _ in 0..300 {
            t.edge(2, 7, true);
        }
        assert_eq!(t.hits[slot(2, 7, true)], 255);
        assert_eq!(t.hits[slot(2, 7, false)], 0);
        t.cmp(1, 1);
        t.cmp(1, 2);
        t.cmp(1, 2);
        assert_eq!(t.cmps, [(1, 2)]);
        t.clear();
        assert!(t.hits.iter().all(|&h| h == 0) && t.cmps.is_empty());
    }

    #[test]
    fn the_arms_of_one_switch_take_their_own_slots() {
        // Function 3, block 7: its arms, and the same arms of the neighbouring function and
        // block, are all apart.
        let mut seen = crate::os::HashSet::new();
        for (unit, at) in [(3, 7), (3, 8), (4, 7)] {
            for arm in 0..8 {
                assert!(seen.insert(arm_slot(unit, at, arm)), "{unit} {at} {arm}");
            }
        }
    }

    #[test]
    fn buckets_are_one_bit_each() {
        let bits: Vec<u8> = [1u8, 2, 3, 4, 8, 16, 32, 128].map(bucket).to_vec();
        assert_eq!(bits, [1, 2, 4, 8, 16, 32, 64, 128]);
        assert_eq!(bucket(0), 0);
    }
}
