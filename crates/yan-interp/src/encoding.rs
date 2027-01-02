//! std.encoding: `bytes`, `bytearray`, UTF-8, hex and base64 (R579 to R585).

use std::rc::Rc;

use yan_rt::bytes::hex;
pub(super) use yan_rt::bytes::repr;
use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::native::opt;
use super::{Value, panic, slice_out_of_range};
use Value::*;

fn bytes(b: impl Into<Rc<[u8]>>) -> Value {
    Bytes(b.into())
}

fn error(at: usize, kind: &str) -> Value {
    Data {
        name: crate::std_origin::name("encoding", "EncodingError"),
        fields: vec![
            ("at".into(), Int(at as i128)),
            (
                "reason".into(),
                Data {
                    name: kind.into(),
                    fields: Vec::new(),
                },
            ),
        ],
    }
}

/// `invalid <kind> at <at>` (R583).
pub(super) fn show_error(fields: &[(super::Sym, Value)]) -> String {
    let [(_, Int(at)), (_, Data { name, .. })] = fields else {
        unreachable!("an EncodingError")
    };
    let kind = match name.as_str() {
        "Utf8" => "UTF-8",
        "Hex" => "hex",
        "Scalar" => "scalar value",
        _ => "base64",
    };
    format!("invalid {kind} at {at}")
}

fn byte(v: &Value) -> u8 {
    match v {
        Int(i) => *i as u8,
        _ => unreachable!("a uint8"),
    }
}

fn hex_decode(s: &str) -> Result<Value, Value> {
    yan_rt::bytes::hex_decode(s)
        .map(bytes)
        .map_err(|at| error(at, "Hex"))
}

fn base64_decode(s: &str, url: bool) -> Result<Value, Value> {
    yan_rt::bytes::base64_decode(s, url)
        .map(bytes)
        .map_err(|at| error(at, "Base64"))
}

macro_rules! f {
    ($id:ident, |$a:ident| { $($pat:pat => $e:expr),+ $(,)? }) => {
        (
            $id,
            Bind::Plain(|$a| {
                Ok(match &mut *$a {
                    $($pat => $e,)+
                    #[allow(unreachable_patterns)]
                    _ => return bad_args($id),
                })
            }),
        )
    };
}

macro_rules! fallible {
    ($id:ident, |$a:ident| { $($pat:pat => $e:expr),+ $(,)? }) => {
        (
            $id,
            Bind::Fallible(|$a| {
                Ok(match $a {
                    $($pat => $e,)+
                    #[allow(unreachable_patterns)]
                    _ => return bad_args($id),
                })
            }),
        )
    };
}

pub(super) static BINDS: &[(Id, Bind)] = &[
    f!(STD_ENCODING_FROM_LIST, |a| { [List(xs)] => bytes(xs.iter().map(byte).collect::<Vec<_>>()) }),
    f!(STD_TEXT_BYTES, |a| { [Str(s)] => bytes(s.as_bytes()) }),
    f!(STD_TEXT_INTO_BYTES, |a| { [Str(s)] => bytes(s.as_bytes()) }),
    f!(STD_ENCODING_LEN, |a| { [Bytes(b)] => Int(b.len() as i128) }),
    f!(STD_ENCODING_AT, |a| {
        [Bytes(b), Int(i)] => opt(usize::try_from(*i).ok().and_then(|i| b.get(i)).map(|c| Int(*c as i128))),
    }),
    f!(STD_ENCODING_SLICE_EXACT, |a| {
        [Bytes(b), Int(x), Int(y)] => match (usize::try_from(*x), usize::try_from(*y)) {
            (Ok(x), Ok(y)) if x <= y && y <= b.len() => bytes(&b[x..y]),
            _ => return slice_out_of_range(*x, *y, b.len()),
        },
    }),
    f!(STD_ENCODING_CONCAT, |a| { [Bytes(x), Bytes(y)] => bytes([&x[..], &y[..]].concat()) }),
    f!(STD_ENCODING_TO_LIST, |a| { [Bytes(b)] => List(b.iter().map(|c| Int(*c as i128)).collect()) }),
    // A `bytes` where a `View[u8]` is expected (4.5). The interpreter's view is a run of
    // values, so it holds the bytes as `int`s; native code borrows the block (#3014).
    f!(STD_ENCODING_VIEW, |a| {
        [Bytes(b)] => View(crate::Run {
            items: std::rc::Rc::new(b.iter().map(|c| Int(*c as i128)).collect()),
            start: 0,
            len: b.len(),
        })
    }),
    f!(STD_ENCODING_STARTS_WITH, |a| { [Bytes(b), Bytes(p)] => Bool(b.starts_with(p)) }),
    f!(STD_ENCODING_ENDS_WITH, |a| { [Bytes(b), Bytes(p)] => Bool(b.ends_with(p)) }),
    f!(STD_ENCODING_FIND, |a| {
        [Bytes(b), Bytes(sub)] => opt(if sub.is_empty() {
            Some(Int(0))
        } else {
            b.windows(sub.len()).position(|w| w == &sub[..]).map(|i| Int(i as i128))
        }),
    }),
    fallible!(STD_ENCODING_DECODE_UTF8, |a| {
        [Bytes(b)] => std::str::from_utf8(b)
            .map(|s| Str(s.into()))
            .map_err(|e| error(e.valid_up_to(), "Utf8")),
    }),
    f!(STD_ENCODING_DECODE_UTF8_LOSSY, |a| { [Bytes(b)] => Str(String::from_utf8_lossy(b).into()) }),
    f!(STD_ENCODING_HEX, |a| { [Bytes(b)] => Str(hex(b).into()) }),
    fallible!(STD_PRELUDE_CHR, |a| {
        [Int(n)] => u32::try_from(*n)
            .ok()
            .and_then(char::from_u32)
            .map(Char)
            .ok_or_else(|| error(0, "Scalar")),
    }),
    fallible!(STD_ENCODING_HEX_DECODE, |a| { [Str(s)] => hex_decode(s) }),
    f!(STD_ENCODING_BASE64, |a| {
        [Bytes(b), Bool(url), Bool(pad)] => Str(yan_rt::bytes::base64(b, *url, *pad).into()),
    }),
    fallible!(STD_ENCODING_BASE64_DECODE, |a| { [Str(s), Bool(url)] => base64_decode(s, *url) }),
    f!(STD_PRELUDE_BYTEARRAY, |a| { [] => ByteArray(Vec::new()) }),
    f!(STD_ENCODING_BYTEARRAY_FROM_BYTES, |a| { [Bytes(b)] => ByteArray(b.to_vec()) }),
    f!(STD_ENCODING_BYTEARRAY_LEN, |a| { [ByteArray(b)] => Int(b.len() as i128) }),
    f!(STD_ENCODING_BYTEARRAY_APPEND, |a| {
        [ByteArray(b), x] => {
            b.push(byte(x));
            Unit
        }
    }),
    f!(STD_ENCODING_BYTEARRAY_EXTEND, |a| {
        [ByteArray(b), Bytes(x)] => {
            b.extend_from_slice(x);
            Unit
        }
    }),
    f!(STD_ENCODING_BYTEARRAY_POP, |a| {
        [ByteArray(b)] => match b.pop() {
            Some(c) => Int(c as i128),
            None => return panic("bounds.pop_bytearray"),
        },
    }),
    f!(STD_ENCODING_BYTEARRAY_CLEAR, |a| {
        [ByteArray(b)] => {
            b.clear();
            Unit
        }
    }),
    f!(STD_ENCODING_BYTEARRAY_TO_BYTES, |a| { [ByteArray(b)] => bytes(&b[..]) }),
];

#[cfg(test)]
mod tests {
    use super::*;
    use yan_rt::bytes::base64;

    fn dec(s: &str, url: bool) -> Option<Vec<u8>> {
        match base64_decode(s, url) {
            Ok(Bytes(b)) => Some(b.to_vec()),
            _ => None,
        }
    }

    #[test]
    fn base64_round_trips_and_is_strict() {
        for n in 0..10 {
            let b: Vec<u8> = (0..n).map(|i| (i * 37 + 250) as u8).collect();
            for url in [false, true] {
                for pad in [false, true] {
                    assert_eq!(dec(&base64(&b, url, pad), url), Some(b.clone()));
                }
            }
        }
        assert_eq!(base64(b"foob", false, true), "Zm9vYg==");
        assert_eq!(dec("Zm9vYh==", false), None, "non-zero trailing bits");
        assert_eq!(dec("Zm9vYg=", false), None, "short padding");
        assert_eq!(dec("Zm9v Yg==", false), None, "whitespace");
        assert_eq!(dec("Zg==Zg==", false), None, "padding in the middle");
        assert_eq!(dec("-_8=", false), None, "the other alphabet");
        assert_eq!(dec("-_8=", true), Some(vec![0xfb, 0xff]));
        assert_eq!(dec("Z", false), None);
    }

    #[test]
    fn repr_is_cpython_style() {
        assert_eq!(repr(b"a\x00'\\\n\xff"), r"b'a\x00\'\\\n\xff'");
    }
}
