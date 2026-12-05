//! Coverage of the operations the VM runs as Rust rather than as Yan code (R303, #2597).
//!
//! The edge sink sees only the VM's own conditional ops, so a property test of std code (a list
//! reversed twice, a string upper-cased) reaches no edge at all: the branches it exercises are in
//! the Rust that implements the std function, which the VM does not instrument. With no edge the
//! fuzzer keeps no input and is plain random testing.
//!
//! Fuzzers meet the same gap with uninstrumented library code. libFuzzer hooks the library at
//! its call boundary (its `memcmp`, `strcmp` and `strstr` interceptors feed the value profile and
//! the compare dictionary from the call's arguments), and AFL++'s CmpLog logs the operands of
//! routine calls. Compiling the interpreter itself with SanitizerCoverage, as cargo-fuzz does,
//! needs a separately built toolchain and would count the interpreter's own dispatch as the
//! program's coverage. So the VM records, at each call of a Rust-implemented operation, one
//! feature per argument and one for the outcome: the call site and that value's class. A class
//! is the part of a value the operation's paths depend on: its kind, its sign and width for a
//! number, AFL's bucketed size for a container or text (Zalewski, AFL technical details), and
//! whether text is ASCII. Features hash into the same map as edges, so a case that first hands
//! `reverse` an empty list, or `upper` a non-ASCII string, is new coverage.
//!
//! Features are recorded per position, not per combination of positions: the map then grows
//! with the classes a site sees, not with their product, as libFuzzer's value profile keeps one
//! feature per compare.

use crate::Value;
use crate::cov::{bucket, feature};

/// The position of the outcome among a call's features; arguments take `0..`.
const OUTCOME: u32 = 0xff;
/// The position of a failure value.
const FAILED: u32 = 0xfe;
/// The domain of a call site's features, apart from an arithmetic op's.
const CALL: u64 = 1 << 62;
/// The domain of an arithmetic op's features.
const ARITH: u64 = 1 << 61;

/// AFL's bucket of a size, so 0, 1, 2, 3, 4 to 7 and so on up to 128 or more are told apart.
fn size(n: usize) -> u32 {
    u32::from(bucket(u8::try_from(n).unwrap_or(u8::MAX)))
}

/// Sign and width in bytes of an integer: the paths of integer code split on sign and on the
/// widths of the integer types.
fn int(x: i128) -> u32 {
    let sign = u32::from(x > 0) + 2 * u32::from(x < 0);
    let bytes = (128 - x.unsigned_abs().leading_zeros()).div_ceil(8);
    sign << 8 | bytes
}

fn uint(x: u128) -> u32 {
    u32::from(x > 0) << 8 | (128 - x.leading_zeros()).div_ceil(8)
}

/// The class of `v`: a kind tag in the high bits, the part of the value its paths depend on in
/// the low bits.
pub(crate) fn class(v: &Value) -> u32 {
    let (tag, low) = match v {
        Value::Unit => (0, 0),
        Value::Bool(b) => (1, u32::from(*b)),
        Value::Int(x) => (2, int(*x)),
        Value::U128(x) => (2, uint(*x)),
        Value::BigInt(x) => {
            let sign = u32::from(x.sign() == num_bigint::Sign::Plus)
                + 2 * u32::from(x.sign() == num_bigint::Sign::Minus);
            let bytes = u32::try_from(x.bits().div_ceil(8)).unwrap_or(u32::MAX);
            (3, sign << 8 | size(bytes as usize))
        }
        Value::Float(f) => (4, float(*f)),
        Value::F32(f) => (4, float(f64::from(*f))),
        Value::Char(c) => (5, char(*c)),
        Value::Str(s) => (6, text(s)),
        Value::Path(s) => (7, text(s)),
        Value::Bytes(b) => (8, size(b.len())),
        Value::ByteArray(b) => (9, size(b.len())),
        Value::Tuple(xs) => (10, size(xs.len())),
        Value::List(xs) => (11, size(xs.len())),
        Value::Dict(m) => (12, size(m.len())),
        Value::Set(s) => (13, size(s.len())),
        Value::Deque(d, max) => (14, size(d.len()) | u32::from(max.is_some()) << 8),
        Value::Heap(xs) => (15, size(xs.len())),
        Value::SortedMap(xs) => (16, size(xs.len())),
        Value::SortedSet(xs) => (17, size(xs.len())),
        // A variant by its name: `Some` and `None`, `Ok` and `Err` take different paths.
        Value::Data { name, .. } => (
            18,
            name.bytes()
                .fold(0u32, |h, b| h.wrapping_mul(31) ^ u32::from(b))
                & 0xff_ffff,
        ),
        Value::Duration(x) | Value::Instant(x) | Value::Mono(x) => (19, int(*x)),
        _ => (20, 0),
    };
    tag << 24 | (low & 0xff_ffff)
}

/// Zero, subnormal, normal, infinite or NaN, with the sign.
fn float(f: f64) -> u32 {
    use std::num::FpCategory::*;
    let cat = match f.classify() {
        Zero => 0,
        Subnormal => 1,
        Normal => 2,
        Infinite => 3,
        Nan => 4,
    };
    cat | u32::from(f.is_sign_negative()) << 4
}

/// ASCII letters by case, digits, whitespace, other ASCII, or the UTF-8 width of the rest.
fn char(c: char) -> u32 {
    match c {
        'a'..='z' => 0,
        'A'..='Z' => 1,
        '0'..='9' => 2,
        _ if c.is_ascii_whitespace() => 3,
        _ if c.is_ascii() => 4,
        _ => 4 + u32::try_from(c.len_utf8()).unwrap_or(4),
    }
}

/// The bucketed length in characters, and whether the text is all ASCII.
fn text(s: &str) -> u32 {
    size(s.chars().count()) | u32::from(s.is_ascii()) << 8
}

/// The classes of a call's arguments, taken before the call, which may move or change them.
pub(crate) fn before(args: &[Value]) -> Vec<u32> {
    args.iter().map(class).collect()
}

/// Record call site `site` of code `code`: the classes `args` of its arguments and its outcome.
#[cold]
#[inline(never)]
pub(crate) fn call(code: u32, site: u32, args: &[u32], out: Result<&Value, &Value>) {
    let at = CALL | u64::from(code) << 32 | u64::from(site);
    record(at, args, out);
}

/// Record arithmetic op `pc` of code `code`: its operands' classes and its result or panic.
#[cold]
#[inline(never)]
pub(crate) fn arith(code: u32, pc: usize, a: i128, b: i128, out: Option<&Value>) {
    let at = ARITH | u64::from(code) << 32 | (pc as u64 & 0xffff_ffff);
    let args = [class(&Value::Int(a)), class(&Value::Int(b))];
    record(at, &args, out.ok_or(&Value::Unit));
}

fn record(at: u64, args: &[u32], out: Result<&Value, &Value>) {
    for (k, c) in args.iter().enumerate() {
        feature(at, u32::try_from(k).unwrap_or(u32::MAX), *c);
    }
    match out {
        Ok(v) => feature(at, OUTCOME, class(v)),
        Err(e) => feature(at, FAILED, class(e)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classes_split_where_std_code_branches() {
        let s = |t: &str| class(&Value::Str(t.into()));
        assert_ne!(s(""), s("a"), "empty and not");
        assert_ne!(s("abc"), s("ábc"), "ASCII and not");
        assert_eq!(s("abcd"), s("wxyz"), "same bucket, same class");
        let i = |x: i128| class(&Value::Int(x));
        assert_ne!(i(-1), i(1));
        assert_ne!(i(0), i(1));
        assert_ne!(i(200), i(70_000));
        assert_eq!(i(3), i(100));
        let l = |n: usize| class(&Value::List(vec![Value::Unit; n]));
        assert_ne!(l(0), l(1));
        assert_ne!(l(3), l(4));
        assert_eq!(l(5), l(7));
        assert_ne!(l(1), class(&Value::Tuple(vec![Value::Unit])));
        assert_ne!(class(&Value::Float(0.0)), class(&Value::Float(f64::NAN)));
    }
}
