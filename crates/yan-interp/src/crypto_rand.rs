//! std.crypto_rand: the OS generator and the `fake_crypto_rand` test handler (7.1). A release run
//! ignores a fake; only `yan test` honours it.

use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::{R, Value, panic};

pub(super) static BINDS: &[(Id, Bind)] = &[
    (
        STD_TEST_FAKE_CRYPTO_RAND,
        Bind::Plain(|a| match a {
            [data @ Value::Bytes(_)] => Ok(crate::record::host(
                "FakeCryptoRand",
                vec![("data".into(), data.clone())],
            )),
            _ => bad_args(STD_TEST_FAKE_CRYPTO_RAND),
        }),
    ),
    (
        STD_CRYPTO_RAND_FILL_BYTES,
        Bind::Cap(|it, a| match a {
            [h, Value::ByteArray(buf)] => fill_bytes(it.test, h, buf),
            _ => bad_args(STD_CRYPTO_RAND_FILL_BYTES),
        }),
    ),
    (
        STD_CRYPTO_RAND_RANDOM_BYTES,
        Bind::Cap(|it, a| match a {
            [h, Value::Int(n)] => random_bytes(it.test, h, *n),
            _ => bad_args(STD_CRYPTO_RAND_RANDOM_BYTES),
        }),
    ),
];

/// The filled buffer of a `fill_bytes` call: what the trace records as its result.
pub(super) fn filled(
    id: Id,
    args: &[Value],
    r: &Result<Value, Value>,
) -> Option<Result<Value, Value>> {
    match (id, args, r) {
        (STD_CRYPTO_RAND_FILL_BYTES, [_, Value::ByteArray(buf)], Ok(_)) => {
            Some(Ok(Value::Bytes(buf.as_slice().into())))
        }
        _ => None,
    }
}

/// Replay of `fill_bytes`: the recorded bytes go back into the buffer, whose length must match.
pub(super) fn restore(id: Id, args: &mut [Value], r: &mut Result<Value, Value>) -> R<()> {
    if id != STD_CRYPTO_RAND_FILL_BYTES {
        return Ok(());
    }
    if let (Ok(Value::Bytes(data)), [_, Value::ByteArray(buf)]) = (&*r, args) {
        if data.len() != buf.len() {
            return super::unsupported(format!(
                "replay of `crypto_rand.fill_bytes`: the buffer holds {} bytes, the trace {}",
                buf.len(),
                data.len()
            ));
        }
        buf.copy_from_slice(data);
        *r = Ok(Value::Unit);
    }
    Ok(())
}

/// The length `n` of `random_bytes(n)`, which panics for a negative one.
fn length(n: i128) -> R<usize> {
    usize::try_from(n).or_else(|_| panic("value"))
}

/// The panic of operation `id` with the arguments `args` of a replay, if it has one: a trace holds
/// no entry of an operation that panicked.
pub(crate) fn check(id: Id, args: &[Value]) -> R<()> {
    match (id, args) {
        (STD_CRYPTO_RAND_RANDOM_BYTES, [_, Value::Int(n)]) => length(*n).map(drop),
        _ => Ok(()),
    }
}

/// `fill_bytes` on a fresh buffer of `n` bytes.
fn random_bytes(test: bool, h: &Value, n: i128) -> R<Value> {
    let mut buf = vec![0u8; length(n)?];
    fill_bytes(test, h, &mut buf)?;
    Ok(Value::Bytes(buf.into()))
}

fn fill_bytes(test: bool, h: &Value, buf: &mut [u8]) -> R<Value> {
    if test
        && let Value::Data { name, fields } = h
        && name == "FakeCryptoRand"
        && let Value::Bytes(data) = &fields[0].1
    {
        for (d, s) in buf.iter_mut().zip(data.iter().cycle()) {
            *d = *s;
        }
        return Ok(Value::Unit);
    }
    if yan_rt::crypto_rand::fill_bytes(buf) {
        Ok(Value::Unit)
    } else {
        panic("crypto_rand")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;

    fn fake() -> Value {
        Value::Data {
            name: "FakeCryptoRand".into(),
            fields: vec![("data".into(), Value::Bytes(Rc::from([1u8, 2, 3])))],
        }
    }

    fn draw(test: bool, h: &Value, n: usize) -> Vec<u8> {
        let mut buf = vec![0u8; n];
        fill_bytes(test, h, &mut buf).unwrap();
        buf
    }

    #[test]
    fn a_filled_buffer_is_recorded_and_restored() {
        let id = STD_CRYPTO_RAND_FILL_BYTES;
        let args = [fake(), Value::ByteArray(vec![1, 2, 3])];
        let Some(Ok(Value::Bytes(b))) = filled(id, &args, &Ok(Value::Unit)) else {
            panic!("the buffer")
        };
        assert_eq!(&*b, [1, 2, 3]);
        let mut args = [fake(), Value::ByteArray(vec![0; 3])];
        let mut r = Ok(Value::Bytes(b));
        restore(id, &mut args, &mut r).unwrap();
        assert!(matches!(&args[1], Value::ByteArray(v) if v == &[1, 2, 3]));
        assert_eq!(r, Ok(Value::Unit));
        let mut short = [fake(), Value::ByteArray(vec![0; 2])];
        assert!(
            restore(
                id,
                &mut short,
                &mut Ok(Value::Bytes([1u8, 2, 3].as_slice().into()))
            )
            .is_err()
        );
    }

    #[test]
    fn a_negative_length_panics() {
        assert!(random_bytes(false, &Value::Cap("crypto_rand".into()), -1).is_err());
    }

    #[test]
    fn random_bytes_has_the_asked_length() {
        let Ok(Value::Bytes(b)) = random_bytes(true, &fake(), 5) else {
            panic!("bytes")
        };
        assert_eq!(&*b, [1, 2, 3, 1, 2]);
    }

    #[test]
    fn a_test_run_honours_the_fake() {
        assert_eq!(draw(true, &fake(), 7), [1, 2, 3, 1, 2, 3, 1]);
    }

    #[test]
    fn a_release_run_ignores_the_fake() {
        let a = draw(false, &fake(), 32);
        assert_ne!(a, draw(false, &fake(), 32));
    }
}
