//! `StrView` (4.5) for native code: a `Str` block, the byte offset of the view's first byte and
//! its length in bytes. Both ends of a view fall on char boundaries, so its bytes are a `str`.

use crate::abi::str_block;
#[allow(unused_imports)]
use crate::os::prelude::*;

/// The `len` bytes of `s` from `start`, which are on char boundaries.
pub fn run(s: &str, start: i64, len: i64) -> &str {
    let (a, n) = (start as usize, len as usize);
    &s[a..a + n]
}

/// How many chars `v` holds.
pub fn count(v: &str) -> i64 {
    v.chars().count() as i64
}

/// The byte offset in `v` of its char `k`, or `v.len()` when `k` is not below its char count.
pub fn byte_of(v: &str, k: i64) -> i64 {
    let k = usize::try_from(k).unwrap_or(0);
    v.char_indices().nth(k).map_or(v.len(), |(b, _)| b) as i64
}

/// The char count of the view.
///
/// # Safety
/// `s` is a `Str` block and `start`, `len` a view of it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_view_count(s: *const String, start: i64, len: i64) -> i64 {
    // SAFETY: the caller's contract.
    count(run(unsafe { &*s }, start, len))
}

/// The byte offset, from the view's start, of its char `k` (`byte_of`).
///
/// # Safety
/// `s` is a `Str` block and `start`, `len` a view of it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_view_byte(
    s: *const String,
    start: i64,
    len: i64,
    k: i64,
) -> i64 {
    // SAFETY: the caller's contract.
    byte_of(run(unsafe { &*s }, start, len), k)
}

/// A new `Str` block holding the view's bytes (`copy v`).
///
/// # Safety
/// `s` is a `Str` block and `start`, `len` a view of it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_view_copy(
    s: *const String,
    start: i64,
    len: i64,
) -> *mut String {
    // SAFETY: the caller's contract.
    str_block(run(unsafe { &*s }, start, len))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chars_map_to_their_bytes() {
        let v = run("aé€z", 1, 5);
        assert_eq!(v, "é€");
        assert_eq!(count(v), 2);
        assert_eq!((byte_of(v, 0), byte_of(v, 1), byte_of(v, 2)), (0, 2, 5));
        assert_eq!(byte_of(v, 9), 5);
    }
}
