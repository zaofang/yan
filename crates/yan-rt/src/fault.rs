//! `std.fault` (7.1, 7.3): `maybe(name)` under the `never` and `sim(seed)` handlers of std.test,
//! shared by both backends. A handler value is its index plus one in [`HANDLERS`]; 0 is the
//! ambient handler, which never fires.

/// The `never` (`None`) and `sim(seed)` handlers made so far.
static HANDLERS: std::sync::Mutex<Vec<Option<u64>>> = std::sync::Mutex::new(Vec::new());

/// Whether point `name` fires under `sim(seed)`: one bit of a hash of the seed and the name.
pub fn fires(seed: u64, name: &str) -> bool {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ seed;
    for b in name.bytes() {
        h = (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
    }
    h ^= h >> 30;
    h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= h >> 27;
    h & 1 == 1
}

/// A new handler: `sim(seed)` with a seed, `never()` without.
pub fn handler(seed: Option<u64>) -> i64 {
    let mut hs = HANDLERS.lock().expect("the fault handlers");
    hs.push(seed);
    hs.len() as i64
}

/// Whether `h` is a handler `never()` or `sim(seed)` made: not the ambient one (0) and not a
/// `replay` handler.
pub fn is_made(h: i64) -> bool {
    h > 0 && h < crate::replay::REPLAY_BASE
}

/// The seed of handler `h`: none for `never()`, the ambient handler and a `replay` handler.
pub fn seed_of(h: i64) -> Option<u64> {
    if !is_made(h) {
        return None;
    }
    let hs = HANDLERS.lock().expect("the fault handlers");
    hs.get(h as usize - 1).copied().flatten()
}

/// `fault.maybe(name)` under handler `h`.
pub fn maybe(h: i64, name: &str) -> bool {
    seed_of(h).is_some_and(|s| fires(s, name))
}

/// `sim(seed)`.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_fault_sim(seed: i64) -> i64 {
    handler(Some(seed as u64))
}

/// `never()`.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_fault_never() -> i64 {
    handler(None)
}

/// `fault.maybe(name)` under handler `h`, 1 when the point fires.
///
/// # Safety
/// `name` is a live `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fault_maybe(h: i64, name: *const String) -> u8 {
    // SAFETY: the caller's contract.
    u8::from(maybe(h, unsafe { &*name }))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The points `sim(3)` fires are those the interpreter fires (fixed bits of the hash).
    #[test]
    fn sim_fires_by_seed_and_name() {
        assert!(fires(3, "disk") && fires(3, "net") && !fires(3, "x"));
        let (s, n) = (handler(Some(3)), handler(None));
        assert!(maybe(s, "disk") && !maybe(n, "disk") && !maybe(0, "disk"));
        assert_eq!((seed_of(s), seed_of(n), seed_of(0)), (Some(3), None, None));
    }
}
