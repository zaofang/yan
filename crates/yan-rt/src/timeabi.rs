//! C-ABI entry points of `Duration` and `Instant` for native code. Both are 128-bit
//! nanosecond counts held as two words, `hi` (signed) then `lo` (unsigned) (R593 to R597).

use crate::abi::{panic, str_block};
#[allow(unused_imports)]
use crate::os::prelude::*;
use crate::time::{
    NS, div_half_even, floor_div, in_duration, in_instant, show_duration, show_instant,
};
use core::cell::Cell;

pub const DADD: i64 = 0;
pub const DSUB: i64 = 1;
pub const DMUL: i64 = 2;
pub const DABS: i64 = 3;
pub const DNEG: i64 = 4;
pub const DFLOORDIV: i64 = 5;
pub const DREM: i64 = 6;
pub const DDIV: i64 = 7;
pub const DQUOT: i64 = 8;
pub const IADD: i64 = 9;
pub const ISUB: i64 = 10;
pub const ISINCE: i64 = 11;
pub const UNIT: i64 = 12;
pub const FROM_UNIX_NANOS: i64 = 13;
pub const FROM_UNIX_SECONDS: i64 = 14;
pub const UNIX_SECONDS: i64 = 15;
pub const NANOS: i64 = 16;
pub const SECONDS: i64 = 17;

crate::os::per_thread! {
    static OUT: Cell<[i64; 3]> = const { Cell::new([0; 3]) };
}

pub fn join(hi: i64, lo: i64) -> i128 {
    (i128::from(hi) << 64) | i128::from(lo as u64)
}

/// The `u128` whose upper and lower 64 bits are the words `hi` and `lo` (#2923).
pub fn join_u128(hi: i64, lo: i64) -> u128 {
    (u128::from(hi as u64) << 64) | u128::from(lo as u64)
}

fn int(n: i128) -> Option<i128> {
    i64::try_from(n).ok().map(i128::from)
}

fn zero_check(d: i128) -> Result<(), &'static str> {
    if d == 0 {
        return Err("div_zero");
    }
    Ok(())
}

/// `a op b` on the time values `a` and `b`; `b` is a plain `int` for the operations that take one.
/// `None` when the result is out of range; `Err` names the panic kind.
pub fn time_op(op: i64, a: i128, b: i128) -> Result<Option<i128>, &'static str> {
    Ok(match op {
        DADD => a.checked_add(b).and_then(in_duration),
        DSUB => a.checked_sub(b).and_then(in_duration),
        DMUL => a.checked_mul(b).and_then(in_duration),
        DABS => Some(a.abs()),
        DNEG => Some(-a),
        DFLOORDIV => {
            zero_check(b)?;
            Some(floor_div(a, b))
        }
        DREM => {
            zero_check(b)?;
            Some(a - b * floor_div(a, b))
        }
        DDIV => {
            zero_check(b)?;
            Some(div_half_even(a, b))
        }
        DQUOT => {
            zero_check(b)?;
            int(floor_div(a, b))
        }
        IADD => in_instant(a + b),
        ISUB => in_instant(a - b),
        ISINCE => Some(a - b),
        UNIT => a.checked_mul(b).and_then(in_duration),
        FROM_UNIX_NANOS => in_instant(a),
        FROM_UNIX_SECONDS => a.checked_mul(NS).and_then(in_instant),
        UNIX_SECONDS => int(a.div_euclid(NS)),
        NANOS => Some(a),
        SECONDS => int(a / NS),
        _ => unreachable!("time op {op}"),
    })
}

/// The words `[hi, lo, ok]` of a [`time_op`] result.
pub fn time_words(v: Option<i128>) -> [i64; 3] {
    let n = v.unwrap_or(0);
    [(n >> 64) as i64, n as i64, i64::from(v.is_some())]
}

/// Returns `[hi, lo, ok]`, valid until the next call.
///
/// # Safety
/// None beyond the C ABI.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_time(
    op: i64,
    ahi: i64,
    alo: i64,
    bhi: i64,
    blo: i64,
) -> *const i64 {
    let r = time_op(op, join(ahi, alo), join(bhi, blo)).unwrap_or_else(|k| panic(k));
    OUT.with(|c| {
        c.set(time_words(r));
        c.as_ptr().cast::<i64>().cast_const()
    })
}

/// `as_seconds_float` (0) and `ratio` (1).
pub fn time_f64(op: i64, a: i128, b: i128) -> Result<f64, &'static str> {
    if op == 0 {
        return Ok(a as f64 / 1e9);
    }
    zero_check(b)?;
    Ok(a as f64 / b as f64)
}

/// `as_seconds_float` (0) and `ratio` (1).
///
/// # Safety
/// None beyond the C ABI.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_time_f64(op: i64, ahi: i64, alo: i64, bhi: i64, blo: i64) -> f64 {
    time_f64(op, join(ahi, alo), join(bhi, blo)).unwrap_or_else(|k| panic(k))
}

/// The text of a `Duration` (`kind` 0), an `Instant` (1), an `i128` (2) or a `u128` (4).
///
/// # Safety
/// None beyond the C ABI.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_time_show(kind: i64, hi: i64, lo: i64) -> *mut String {
    str_block(&time_show(kind, hi, lo))
}

pub fn time_show(kind: i64, hi: i64, lo: i64) -> String {
    if kind == 3 {
        return crate::envhandler::zone_id(hi);
    }
    if kind == 4 {
        return join_u128(hi, lo).to_string();
    }
    let n = join(hi, lo);
    match kind {
        0 => show_duration(n),
        1 => show_instant(n),
        _ => n.to_string(),
    }
}
