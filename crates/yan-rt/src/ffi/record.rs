//! Calls of C functions that take or return a record by value (12.5, RFC 0083 D8), take a variable
//! number of arguments (12.3), or take more than the registers hold.
//!
//! The compiler decides which register or stack word each eight bytes go in (`yan-mir`
//! `ffi/abi.rs`) and writes them to a block of words: the [`INTS`] integer registers, the
//! [`FLOATS`] floating ones, the address of a result that C does not get as an argument, and the
//! stack. This loads the registers from the block, calls, and leaves the result registers in it.

#![allow(unsafe_code)]

#[allow(unused_imports)]
use crate::os::prelude::*;

#[cfg(not(windows))]
use core::mem::MaybeUninit;

use super::{CHECKS, FLOATS, INTS, c_string, checked, symbol};

/// The first floating register in a block, the address of a result in memory, and the first stack
/// word.
pub const FLOATS_AT: usize = INTS;
pub const RESULT_AT: usize = FLOATS_AT + FLOATS;
pub const STACK_AT: usize = RESULT_AT + 1;

/// The most stack words a call passes, and the most words of a record in memory.
pub const STACK: usize = 32;
pub const MEMORY: usize = 64;

/// Which registers a result comes back in, or that C writes it to memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Returns {
    Ints = 0,
    Floats = 1,
    /// The first eight bytes in an integer register, the next in a floating one.
    IntFloat = 2,
    FloatInt = 3,
    /// At the address in the register AAPCS64 has for it.
    Memory = 4,
}

#[cfg(not(windows))]
#[derive(Clone, Copy)]
#[repr(C)]
struct Two<A, B>(A, B);

#[cfg(not(windows))]
#[derive(Clone, Copy)]
#[repr(C)]
struct Words<const N: usize>([MaybeUninit<u64>; N]);

fn registers(b: &[u64]) -> ([i64; INTS], [f64; FLOATS]) {
    let float = |i| f64::from_bits(b[FLOATS_AT + i]);
    (
        core::array::from_fn(|i| b[i] as i64),
        core::array::from_fn(float),
    )
}

/// Calls the function at `a`.
///
/// On Windows the first four arguments are the first four words, whatever their type, and the stack has
/// the rest. This passes each of the four in both registers of its place, as a call through a variadic
/// type does with a float.
///
/// # Safety
/// The function takes its arguments where `block` puts them and returns an `R`.
#[cfg(all(target_arch = "x86_64", windows))]
unsafe fn invoke<R>(a: usize, b: &[u64]) -> R {
    macro_rules! call {
        ($($k:literal)*) => {{
            type F<R> = unsafe extern "C" fn(f64, ...) -> R;
            // SAFETY: the caller's contract.
            let f = unsafe { core::mem::transmute::<usize, F<R>>(a) };
            let (r, s) = (|i: usize| f64::from_bits(b[i]), &b[STACK_AT..]);
            // SAFETY: the caller's contract; C ignores registers and stack words it has no use for.
            unsafe { f(r(0), r(1), r(2), r(3), $(s.get($k).copied().unwrap_or(0)),*) }
        }};
    }
    match b.len() - STACK_AT {
        0..=4 => call!(0 1 2 3),
        _ => {
            call!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31)
        }
    }
}

/// Calls the function at `a`.
///
/// # Safety
/// The function takes its arguments where `block` puts them and returns an `R`.
#[cfg(all(target_arch = "x86_64", not(windows)))]
unsafe fn invoke<R>(a: usize, b: &[u64]) -> R {
    // `Words` of more than sixteen bytes is copied to the stack after the registers. A variadic
    // callee reads the floating registers only when told in `al` that there are some, which a call
    // through this type does.
    type F<const N: usize, R> = unsafe extern "C" fn(
        i64,
        i64,
        i64,
        i64,
        i64,
        i64,
        f64,
        f64,
        f64,
        f64,
        f64,
        f64,
        f64,
        f64,
        Words<N>,
        ...
    ) -> R;
    /// # Safety
    /// As `invoke`.
    unsafe fn with<const N: usize, R>(a: usize, b: &[u64]) -> R {
        let word = |i| MaybeUninit::new(b.get(STACK_AT + i).copied().unwrap_or(0));
        let s = core::array::from_fn(word);
        // SAFETY: the caller's contract.
        let f = unsafe { core::mem::transmute::<usize, F<N, R>>(a) };
        let (i, d) = registers(b);
        // SAFETY: the caller's contract; C ignores registers and stack words it has no use for.
        unsafe {
            f(
                i[0],
                i[1],
                i[2],
                i[3],
                i[4],
                i[5],
                d[0],
                d[1],
                d[2],
                d[3],
                d[4],
                d[5],
                d[6],
                d[7],
                Words(s),
            )
        }
    }
    // SAFETY: the caller's contract.
    unsafe {
        match b.len() - STACK_AT {
            0..=4 => with::<4, R>(a, b),
            _ => with::<STACK, R>(a, b),
        }
    }
}

/// Calls the function at `a`.
///
/// # Safety
/// The function takes its arguments where `block` puts them and returns an `R`.
#[cfg(target_arch = "aarch64")]
unsafe fn invoke<R>(a: usize, b: &[u64]) -> R {
    macro_rules! call {
        ($($k:literal)*) => {{
            type W<const K: usize> = u64;
            type F<R> = extern "C" fn(
                i64, i64, i64, i64, i64, i64, i64, i64,
                f64, f64, f64, f64, f64, f64, f64, f64,
                $(W<$k>),*
            ) -> R;
            // SAFETY: the caller's contract; C ignores registers and stack words it has no use for.
            let f = unsafe { core::mem::transmute::<usize, F<R>>(a) };
            let ((i, d), s) = (registers(b), &b[STACK_AT..]);
            f(
                i[0], i[1], i[2], i[3], i[4], i[5], i[6], i[7],
                d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7],
                $(s.get($k).copied().unwrap_or(0)),*
            )
        }};
    }
    match b.len() - STACK_AT {
        0 => call!(),
        _ => {
            call!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31)
        }
    }
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
unsafe fn invoke<R>(_: usize, _: &[u64]) -> R {
    unreachable!("the compiler refuses a record by value on this target")
}

/// Calls the function at `a` with the arguments in `block`, whose words past [`STACK_AT`] are the
/// stack, and leaves the result registers in it. A result in memory is `size` bytes at the address
/// in [`RESULT_AT`]. `check` holds the error-slot bits of [`super::call`].
///
/// # Safety
/// The function takes its arguments where `block` puts them and returns as `returns` says. That
/// address is valid for `size` bytes when `returns` is [`Returns::Memory`].
pub unsafe fn enter(a: usize, check: i64, block: &mut [u64], returns: Returns, size: usize) {
    let mut floats = [0.0f64; 4];
    // SAFETY: the caller's contract. A register C did not write holds what it held.
    let ints: [i64; 2] = checked(check, || unsafe {
        match returns {
            // One register holds the result, and C writes any record that does not fit to an address that
            // it gets as an argument.
            #[cfg(windows)]
            Returns::Ints => [invoke(a, block), 0],
            #[cfg(windows)]
            Returns::Floats => {
                floats[0] = invoke(a, block);
                [0; 2]
            }
            #[cfg(windows)]
            Returns::IntFloat | Returns::FloatInt | Returns::Memory => {
                unreachable!("the compiler has no such result of {size} bytes on Windows")
            }
            #[cfg(not(windows))]
            Returns::Ints => {
                let r: Two<i64, i64> = invoke(a, block);
                [r.0, r.1]
            }
            #[cfg(all(not(windows), target_arch = "aarch64"))]
            Returns::Floats => {
                #[repr(C)]
                struct Four([f64; 4]);
                floats = invoke::<Four>(a, block).0;
                [0; 2]
            }
            #[cfg(not(any(windows, target_arch = "aarch64")))]
            Returns::Floats => {
                let r: Two<f64, f64> = invoke(a, block);
                (floats[0], floats[1]) = (r.0, r.1);
                [0; 2]
            }
            #[cfg(not(windows))]
            Returns::IntFloat => {
                let r: Two<i64, f64> = invoke(a, block);
                floats[0] = r.1;
                [r.0, 0]
            }
            #[cfg(not(windows))]
            Returns::FloatInt => {
                let r: Two<f64, i64> = invoke(a, block);
                floats[0] = r.0;
                [r.1, 0]
            }
            #[cfg(not(windows))]
            Returns::Memory => {
                let r: Words<MEMORY> = invoke(a, block);
                let to = block[RESULT_AT] as *mut u8;
                core::ptr::copy_nonoverlapping(r.0.as_ptr().cast(), to, size);
                [0; 2]
            }
        }
    });
    for (d, v) in block.iter_mut().zip(ints) {
        *d = v as u64;
    }
    for (d, v) in block[FLOATS_AT..].iter_mut().zip(floats) {
        *d = v.to_bits();
    }
}

/// [`enter`] for `sym` of the library linked as `link`; the first integer register is narrowed to
/// the result type `kind`.
pub fn call(
    link: &str,
    sym: &str,
    kind: u8,
    check: i64,
    block: &mut [u64],
    (returns, size): (Returns, usize),
) -> Result<i64, String> {
    let a = symbol(link, sym)?;
    // SAFETY: the extern block asserts the signature (12.1), and the compiler wrote the block.
    unsafe { enter(a, check, block, returns, size) };
    Ok(super::narrow(block[0] as i64, kind))
}

/// The code native code passes for `returns`, whose record in memory has `size` bytes, with the
/// stack words in the mask `strings` holding C strings.
pub fn code(returns: Returns, size: usize, strings: u32) -> i64 {
    returns as i64 | (size as i64) << 8 | i64::from(strings) << 32
}

/// The words of a block that hold a C string on the stack, by [`code`].
pub fn stack_strings(c: i64) -> impl Iterator<Item = usize> {
    (0..STACK)
        .filter(move |i| c >> (32 + i) & 1 == 1)
        .map(|i| STACK_AT + i)
}

/// The result that [`code`] made `c` from.
pub fn of_code(c: i64) -> (Returns, usize) {
    use Returns::*;
    let all = [Ints, Floats, IntFloat, FloatInt, Memory];
    let returns = all.into_iter().find(|r| *r as i64 == c & 0xff);
    (
        returns.expect("a code the compiler wrote"),
        (c >> 8 & 0xff_ffff) as usize,
    )
}

/// [`call`] for native code, with the kind word of `yan_rt_ffi_call`, a block of `words` words and
/// a [`code`].
///
/// # Safety
/// As [`enter`]; `link`, `sym`, each integer register that `kind` marks as a C string and each
/// stack word that `returns` does point to live `String`s.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_ffi_call_record(
    link: *const String,
    sym: *const String,
    kind: i64,
    block: *mut u64,
    words: i64,
    returns: i64,
) -> i64 {
    // SAFETY: the caller's contract.
    let (link, sym, block) = unsafe {
        (
            &*link,
            &*sym,
            core::slice::from_raw_parts_mut(block, words as usize),
        )
    };
    let mut keep = Vec::new();
    let (mut ints, _) = registers(block);
    // SAFETY: the caller's contract.
    let strings = unsafe { super::c_args(&mut ints, kind >> 8 & 0xff, &mut keep) };
    let r = strings.and_then(|()| {
        for (d, v) in block.iter_mut().zip(ints) {
            *d = v as u64;
        }
        for at in stack_strings(returns) {
            // SAFETY: the caller's contract.
            let s = c_string(unsafe { &*(block[at] as *const String) })?;
            block[at] = s.as_ptr() as u64;
            keep.push(s);
        }
        let returns = of_code(returns);
        call(link, sym, kind as u8, kind & CHECKS, block, returns)
    });
    r.unwrap_or_else(|m| super::fatal(&m))
}

#[cfg(all(test, windows))]
mod tests {
    use super::*;

    /// Six arguments of both types by their places, and what C returns in either register.
    #[test]
    fn a_call_puts_each_argument_in_its_place() {
        extern "C" fn mixed(a: i64, b: f64, c: f32, d: i8, e: f64, f: i64) -> f64 {
            a as f64
                + 10.0 * b
                + 100.0 * f64::from(c)
                + 1e3 * f64::from(d)
                + 1e4 * e
                + 1e5 * f as f64
        }
        extern "C" fn last(_: f64, _: i64, _: f64, _: i64, e: f64, f: i64) -> i64 {
            e as i64 - f
        }
        let word = f64::to_bits;
        let mut block = vec![0u64; STACK_AT];
        block[..4].copy_from_slice(&[1, word(2.0), f32::to_bits(3.0).into(), 4]);
        block.extend([word(5.0), 6]);
        let mut b = block.clone();
        // SAFETY: the block has the arguments of each where Windows puts them.
        unsafe { enter(mixed as *const () as usize, 0, &mut b, Returns::Floats, 0) };
        assert_eq!(f64::from_bits(b[FLOATS_AT]), 654_321.0);
        // SAFETY: as above.
        unsafe { enter(last as *const () as usize, 0, &mut b, Returns::Ints, 0) };
        assert_eq!(b[0] as i64, -1);
        let mut b = [block, vec![0; 4]].concat();
        // SAFETY: as above, with words after them that C ignores.
        unsafe { enter(mixed as *const () as usize, 0, &mut b, Returns::Floats, 0) };
        assert_eq!(f64::from_bits(b[FLOATS_AT]), 654_321.0);
    }
}
