//! Text and elements that cross between C and an exported function (12.7, RFC 0265).

use crate::abi::{str_block, yan_rt_alloc};
use crate::listblock::List;
#[allow(unused_imports)]
use crate::os::prelude::*;

/// The `n` things at `p`, none of which C need have when `n` is 0.
///
/// # Safety
/// `p` has `n` values of `T` that nothing writes for as long as the slice lives.
unsafe fn run<'a, T>(p: *const T, n: i64) -> Option<&'a [T]> {
    match usize::try_from(n).ok()? {
        0 => Some(&[]),
        // SAFETY: the caller's contract.
        n => Some(unsafe { core::slice::from_raw_parts(p, n) }),
    }
}

/// A new `Str` block of the `n` bytes at `p`, or null when they are not UTF-8 or `n` is negative.
///
/// # Safety
/// `p` has `n` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_of_c(p: *const u8, n: i64) -> *mut String {
    // SAFETY: the caller's contract.
    let bytes = unsafe { run(p, n) };
    match bytes.map(core::str::from_utf8) {
        Some(Ok(s)) => str_block(s),
        _ => core::ptr::null_mut(),
    }
}

/// An `alloc` block that holds the bytes of `s` and a NUL.
///
/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_to_c(s: *const String) -> *mut u64 {
    // SAFETY: the caller's contract.
    let s = unsafe { &*s }.as_bytes();
    // Its words are zero, and it has a byte more than `s`.
    let out = yan_rt_alloc((s.len() / 8 + 1) as u64);
    // SAFETY: a new block, longer than `s`.
    unsafe { core::ptr::copy_nonoverlapping(s.as_ptr(), out.cast(), s.len()) };
    out
}

/// Gives the empty list `l` the `n` elements at `p`, which stay C's: freeing `l` leaves them.
///
/// # Safety
/// `l` is an empty `List` block, and `p` has `n` elements of its layout, aligned, that live until
/// `l` is freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_list_lend(l: *mut List, p: *mut u8, n: i64) {
    // SAFETY: the caller's contract.
    unsafe { (*l).lend(p, n.max(0) as usize) };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::{yan_rt_free_env, yan_rt_str_free};

    #[test]
    fn a_text_crosses_to_c_and_back() {
        for s in ["", "a", "12345678", "né€ in C"] {
            let block = str_block(s);
            // SAFETY: each block is made here and freed once.
            unsafe {
                let c = yan_rt_str_to_c(block);
                assert_eq!(*c.cast::<u8>().add(s.len()), 0);
                let back = yan_rt_str_of_c(c.cast(), s.len() as i64);
                assert_eq!(*back, s);
                yan_rt_str_free(back);
                yan_rt_free_env(c);
                yan_rt_str_free(block);
            }
        }
    }

    #[test]
    fn bytes_that_are_no_text_give_null() {
        // SAFETY: the bytes live through each call.
        unsafe {
            assert!(yan_rt_str_of_c([0xff_u8].as_ptr(), 1).is_null());
            assert!(yan_rt_str_of_c([0x61_u8].as_ptr(), -1).is_null());
            let empty = yan_rt_str_of_c(core::ptr::null(), 0);
            assert_eq!(*empty, "");
            yan_rt_str_free(empty);
        }
    }
}
