//! `StrIndex` (RFC 0175): a byte offset of a `str` on a char boundary. Compiled code holds one as
//! an `i64`; these are the checks that make one and move it by a char. None rounds or clamps.

#[allow(unused_imports)]
use crate::os::prelude::*;
/// `n` when it is a char boundary of `s` (`0` and `s.len()` included), else `None`.
pub fn at_byte(s: &str, n: i64) -> Option<i64> {
    usize::try_from(n)
        .ok()
        .filter(|&i| s.is_char_boundary(i))
        .map(|_| n)
}

/// The byte offset of char `k` of `s`, `s.len()` when `k` is its char count, else `None`.
pub fn at_char(s: &str, k: i64) -> Option<i64> {
    let k = usize::try_from(k).ok()?;
    let mut ends = s.char_indices().map(|(b, _)| b).chain([s.len()]);
    ends.nth(k).map(|b| b as i64)
}

/// The boundary one char after `n`, or `None` when `n` is the end or not a boundary.
pub fn after(s: &str, n: i64) -> Option<i64> {
    let i = usize::try_from(n)
        .ok()
        .filter(|&i| i < s.len() && s.is_char_boundary(i))?;
    Some((i + s[i..].chars().next()?.len_utf8()) as i64)
}

/// The boundary one char before `n`, or `None` when `n` is the start or not a boundary.
pub fn before(s: &str, n: i64) -> Option<i64> {
    let i = usize::try_from(n)
        .ok()
        .filter(|&i| i > 0 && s.is_char_boundary(i))?;
    Some((i - s[..i].chars().next_back()?.len_utf8()) as i64)
}

/// The char that starts at byte `n` of `s`: `None` at the end, inside a char or out of range.
pub fn char_at(s: &str, n: i64) -> Option<char> {
    at_byte(s, n).and_then(|n| s[n as usize..].chars().next())
}

/// The byte slice `a..b` of `s` is exact: `Ok(b - a)`, or `Err` of the end that is not a
/// boundary of `s` or is out of order, and which end it is.
pub fn bytes(s: &str, a: i64, b: i64) -> Result<i64, (i64, Op)> {
    at_byte(s, a).ok_or((a, Op::Start))?;
    at_byte(s, b).filter(|&b| b >= a).ok_or((b, Op::End(a)))?;
    Ok(b - a)
}

/// What refused a byte index: a step one char forward or back, or the start or end of a slice
/// (an end carries its start).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Op {
    At,
    After,
    Before,
    Start,
    End(i64),
}

/// The message of the `bounds` panic when `op` refuses byte index `i` of `s` (RFC 0175 D3): out
/// of range, inside a char (with that char's bytes), at an end with no char past it, or the end
/// of a slice before its start.
pub fn refusal(s: &str, i: i64, op: Op) -> String {
    let len = s.len();
    let end = match op {
        Op::Start => "slice start",
        Op::End(_) => "slice end",
        Op::At | Op::After | Op::Before => "byte index",
    };
    match usize::try_from(i).ok().filter(|&n| n <= len) {
        None if matches!(op, Op::At | Op::After | Op::Before) => {
            crate::panic_text::index(i.into(), len as i128)
        }
        None => format!("{end} {i} is out of range for length {len}"),
        Some(n) if !s.is_char_boundary(n) => {
            let a = (0..n).rev().find(|&k| s.is_char_boundary(k)).unwrap_or(0);
            let b = a + s[a..].chars().next().map_or(0, char::len_utf8);
            format!("{end} {i} is inside the char at bytes {a}..{b}")
        }
        _ => match op {
            Op::At => format!("no char at byte index {i}, the end of a str of {len} bytes"),
            Op::After => format!("no char after byte index {i}, the end of a str of {len} bytes"),
            Op::Before => format!("no char before byte index {i}, the start of the str"),
            Op::End(a) => format!("slice end {i} is before its start {a}"),
            Op::Start => unreachable!("a start on a char boundary is never refused"),
        },
    }
}

/// The `bounds` panic when `op` refuses byte index `i` of `s`, with operand fields `index` and
/// `length` (R796).
fn bounds(s: &str, i: i64, op: Op) -> ! {
    crate::abi::set_panic_fields(vec![
        ("index", crate::abi::PanicOperand::Int(i.into())),
        ("length", crate::abi::PanicOperand::Int(s.len() as i128)),
    ]);
    crate::abi::panic_with("bounds", &refusal(s, i, op))
}

/// [`at_byte`], `-1` for `None`.
///
/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_index_at_byte(s: *const String, n: i64) -> i64 {
    // SAFETY: the caller's contract.
    at_byte(unsafe { &*s }, n).unwrap_or(-1)
}

/// [`at_char`], `-1` for `None`.
///
/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_index_at_char(s: *const String, k: i64) -> i64 {
    // SAFETY: the caller's contract.
    at_char(unsafe { &*s }, k).unwrap_or(-1)
}

/// [`after`]; panics `bounds` for `None`.
///
/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_str_after(s: *const String, n: i64) -> i64 {
    // SAFETY: the caller's contract.
    let s = unsafe { &*s };
    after(s, n).unwrap_or_else(|| bounds(s, n, Op::After))
}

/// [`before`]; panics `bounds` for `None`.
///
/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_str_before(s: *const String, n: i64) -> i64 {
    // SAFETY: the caller's contract.
    let s = unsafe { &*s };
    before(s, n).unwrap_or_else(|| bounds(s, n, Op::Before))
}

/// [`char_at`] as a scalar value; panics `bounds` for `None`.
///
/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_str_char_at_index(s: *const String, n: i64) -> i64 {
    // SAFETY: the caller's contract.
    let s = unsafe { &*s };
    char_at(s, n).map_or_else(|| bounds(s, n, Op::At), |c| i64::from(u32::from(c)))
}

/// [`bytes`]: the slice's length; panics `bounds` at the offending end.
///
/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_str_bytes(s: *const String, a: i64, b: i64) -> i64 {
    // SAFETY: the caller's contract.
    let s = unsafe { &*s };
    bytes(s, a, b).unwrap_or_else(|(i, op)| bounds(s, i, op))
}

/// [`bytes`] of the `StrView` of `len` bytes at byte `start` of `s`, `a` and `b` counted from
/// its first byte: the slice's length; panics `bounds` at the offending end, as on that view.
///
/// # Safety
/// `s` is a `Str` block and `start..start + len` a run of whole chars of it.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_str_view_bytes(
    s: *const String,
    start: i64,
    len: i64,
    a: i64,
    b: i64,
) -> i64 {
    // SAFETY: the caller's contract.
    let s = unsafe { &*s };
    let v = &s[start as usize..(start + len) as usize];
    bytes(v, a, b).unwrap_or_else(|(i, op)| bounds(v, i, op))
}

/// The byte offset of the first `part` (the last when `last`) in the `StrView` of `len` bytes at
/// byte `start` of `s`, counted from its first byte; -1 when absent. A `str` is the view of all
/// its bytes.
///
/// # Safety
/// `s` and `part` are `Str` blocks and `start..start + len` a run of whole chars of `s`.
unsafe fn find_in(s: *const String, start: i64, len: i64, part: *const String, last: bool) -> i64 {
    // SAFETY: the caller's contract.
    let (s, p) = unsafe { (&*s, (*part).as_str()) };
    let v = crate::strview::run(s, start, len);
    let i = if last { v.rfind(p) } else { v.find(p) };
    i.map_or(-1, |i| i as i64)
}

/// `find` of a `str` or `StrView` (see [`find_in`]).
///
/// # Safety
/// As [`find_in`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_find(
    s: *const String,
    start: i64,
    len: i64,
    part: *const String,
) -> i64 {
    // SAFETY: the caller's contract.
    unsafe { find_in(s, start, len, part, false) }
}

/// `rfind` of a `str` or `StrView` (see [`find_in`]).
///
/// # Safety
/// As [`find_in`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_rfind(
    s: *const String,
    start: i64,
    len: i64,
    part: *const String,
) -> i64 {
    // SAFETY: the caller's contract.
    unsafe { find_in(s, start, len, part, true) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indices_are_boundaries() {
        let s = "aé€z";
        assert_eq!(
            (0..=8).map(|n| at_byte(s, n)).collect::<Vec<_>>(),
            [
                Some(0),
                Some(1),
                None,
                Some(3),
                None,
                None,
                Some(6),
                Some(7),
                None
            ]
        );
        assert_eq!(at_byte(s, -1), None);
        assert_eq!(
            (0..=5).map(|k| at_char(s, k)).collect::<Vec<_>>(),
            [Some(0), Some(1), Some(3), Some(6), Some(7), None]
        );
        assert_eq!(at_char(s, -1), None);
        assert_eq!(
            (after(s, 1), after(s, 6), after(s, 7), after(s, 2)),
            (Some(3), Some(7), None, None)
        );
        assert_eq!(
            (before(s, 7), before(s, 3), before(s, 0), before(s, 4)),
            (Some(6), Some(1), None, None)
        );
        assert_eq!(
            (char_at(s, 3), char_at(s, 4), char_at(s, 7)),
            (Some('€'), None, None)
        );
        assert_eq!((bytes(s, 1, 6), bytes(s, 7, 7)), (Ok(5), Ok(0)));
        assert_eq!(
            (
                bytes(s, 2, 6),
                bytes(s, 1, 5),
                bytes(s, 3, 1),
                bytes(s, 0, 9)
            ),
            (
                Err((2, Op::Start)),
                Err((5, Op::End(1))),
                Err((1, Op::End(3))),
                Err((9, Op::End(0)))
            )
        );
    }

    #[test]
    fn a_refusal_says_why() {
        let s = "aé€z";
        assert_eq!(
            refusal(s, 9, Op::After),
            "index 9 is out of range for length 7"
        );
        assert_eq!(
            refusal(s, 4, Op::End(1)),
            "slice end 4 is inside the char at bytes 3..6"
        );
        assert_eq!(
            refusal(s, 7, Op::At),
            "no char at byte index 7, the end of a str of 7 bytes"
        );
        assert_eq!(
            refusal(s, 7, Op::After),
            "no char after byte index 7, the end of a str of 7 bytes"
        );
        assert_eq!(
            refusal(s, 0, Op::Before),
            "no char before byte index 0, the start of the str"
        );
        assert_eq!(
            refusal(s, 1, Op::End(3)),
            "slice end 1 is before its start 3"
        );
        assert_eq!(
            refusal(s, -1, Op::Start),
            "slice start -1 is out of range for length 7"
        );
    }

    #[test]
    fn find_counts_from_the_view() {
        let s = String::from("aé€zaé€z");
        let (p, e) = (String::from("é"), String::new());
        // SAFETY: Rust `String`s stand in for `Str` blocks; 3..10 is "€zaé".
        let f = |a, n, q: &String, last| unsafe { find_in(&s, a, n, q, last) };
        assert_eq!(f(0, 14, &p, false), 1);
        assert_eq!(f(0, 14, &p, true), 8);
        assert_eq!(f(3, 7, &p, false), 5);
        assert_eq!(f(3, 3, &p, false), -1);
        assert_eq!(f(3, 7, &e, true), 7);
    }
}
