//! The interpreter's coverage sink (R303): the edges the VM's conditional ops take and the
//! integer operands its compares see, recorded on this thread only while a sink is set.
//!
//! An edge is (code index, op index, outcome) hashed into a 64 KiB map of hit counts, as AFL's
//! shared map (Zalewski, AFL technical details). When no sink is set each conditional op pays one
//! predictable branch on a flag the VM read when it started, and nothing else.

use std::cell::{Cell, RefCell};

/// Map size: 64 KiB of 8-bit hit counters.
pub const MAP: usize = 1 << 16;
/// Compares one case may log; the rest of a long loop's compares add nothing new.
const MAX_CMPS: usize = 1024;

thread_local! {
    /// Whether a sink is set on this thread; a VM reads it once, when it is made.
    static ON: Cell<bool> = const { Cell::new(false) };
    static TRACE: RefCell<Trace> = RefCell::new(Trace::default());
}

/// What the running case covered.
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

/// Whether a coverage sink is set on this thread.
pub(crate) fn on() -> bool {
    ON.get()
}

/// Set an empty sink on this thread, so VMs made from now on record into it.
pub fn begin() {
    TRACE.with_borrow_mut(|t| {
        t.hits.fill(0);
        t.cmps.clear();
    });
    ON.set(true);
}

/// Unset the sink and hand `f` what was recorded since `begin`.
pub fn end<T>(f: impl FnOnce(&Trace) -> T) -> T {
    ON.set(false);
    TRACE.with_borrow(f)
}

/// The edge slot of op `pc` of code `code` with `outcome`.
fn slot(code: u32, pc: usize, outcome: bool) -> usize {
    let k = (u64::from(code) << 33) | ((pc as u64) << 1) | u64::from(outcome);
    (k.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 48) as usize
}

/// Record that conditional op `pc` of code `code` went `outcome`.
#[cold]
#[inline(never)]
pub(crate) fn edge(code: u32, pc: usize, outcome: bool) {
    TRACE.with_borrow_mut(|t| {
        let h = &mut t.hits[slot(code, pc, outcome)];
        *h = h.saturating_add(1);
    });
}

/// `edge` of an integer compare and branch, with `cmp` of its operands.
#[cold]
#[inline(never)]
pub(crate) fn cmp_edge(code: u32, pc: usize, outcome: bool, a: i128, b: i128) {
    edge(code, pc, outcome);
    cmp(a, b);
}

/// Log the operands of an integer compare.
#[cold]
#[inline(never)]
pub(crate) fn cmp(a: i128, b: i128) {
    if a == b {
        return;
    }
    TRACE.with_borrow_mut(|t| {
        if t.cmps.len() < MAX_CMPS && !t.cmps.contains(&(a, b)) {
            t.cmps.push((a, b));
        }
    });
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edges_hash_into_distinct_slots_and_record_only_under_a_sink() {
        assert_ne!(slot(0, 3, true), slot(0, 3, false));
        assert_ne!(slot(0, 3, true), slot(1, 3, true));
        assert!(!on());
        begin();
        assert!(on());
        edge(2, 7, true);
        edge(2, 7, true);
        cmp(5, 9);
        cmp(5, 9);
        let (hits, cmps) = end(|t| (t.hits[slot(2, 7, true)], t.cmps.clone()));
        assert_eq!((hits, cmps), (2, vec![(5, 9)]));
        assert!(!on());
        assert_eq!([0, 1, 2, 3, 5, 200].map(bucket), [0, 1, 2, 4, 8, 128]);
    }
}
