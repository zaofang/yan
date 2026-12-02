//! std.rand: the `seeded` handler, the OS generator and the derived operations (RFC 0019 D3,
//! D4), all over `next_u64`.

use yan_rt::rand::{ChaCha8, Pcg64Dxsm, below, f64_from, split};
use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::{Interp, R, Value, panic, unsupported};

pub(crate) enum Gen {
    ChaCha8(ChaCha8),
    Pcg64Dxsm(Pcg64Dxsm),
}

/// A `seeded` generator and its split counter `c` (R685, R824): how many splits the handler has
/// made, a `par` or an explicit `split` each.
pub(crate) struct Rng {
    generator: Gen,
    splits: u64,
}

/// A `seeded` handler: the index of its generator in the interpreter.
pub(crate) fn seeded(it: &mut Interp, seed: u64, algorithm: &str) -> Value {
    it.rngs.push(Rng {
        generator: match algorithm {
            "Pcg64Dxsm" => Gen::Pcg64Dxsm(Pcg64Dxsm::new(seed)),
            _ => Gen::ChaCha8(ChaCha8::new(seed)),
        },
        splits: 0,
    });
    Value::Data {
        name: "Seeded".into(),
        fields: vec![
            ("rng".into(), Value::Int(it.rngs.len() as i128 - 1)),
            ("seed".into(), Value::Int(seed.into())),
            ("algorithm".into(), Value::Str(algorithm.into())),
        ],
    }
}

/// The next word under handler `h`; any other handler value is the OS generator.
fn next(it: &mut Interp, h: &Value) -> u64 {
    if let Value::Data { name, fields } = h
        && name == "Seeded"
        && let Value::Int(i) = fields[0].1
    {
        return match &mut it.rngs[i as usize].generator {
            Gen::ChaCha8(g) => g.next_u64(),
            Gen::Pcg64Dxsm(g) => g.next_u64(),
        };
    }
    let mut b = [0u8; 8];
    getrandom::fill(&mut b).expect("the OS generator");
    u64::from_le_bytes(b)
}

fn below_int(it: &mut Interp, h: &Value, n: i128) -> R<i128> {
    if n <= 0 {
        return panic("value");
    }
    Ok(below(n as u64, || next(it, h)).into())
}

/// Takes the next split counter of handler `h` for a split (R685, R824): its current `c`, which
/// then advances. A `par` takes one before its branches start. Any other handler, a replay
/// handler among them, has no counter: 0.
pub(crate) fn take_split(it: &mut Interp, h: &Value) -> u64 {
    if let Value::Data { name, fields } = h
        && name == "Seeded"
        && let Value::Int(i) = fields[0].1
    {
        let r = &mut it.rngs[i as usize];
        let c = r.splits;
        r.splits = c.wrapping_add(1);
        return c;
    }
    0
}

/// The handler for branch `k` of the split of `h` that took counter `c` (R685, R824). Any other
/// handler, a replay handler among them, stands in for every branch.
pub(crate) fn branch(it: &mut Interp, h: &Value, c: u64, k: i128) -> R<Value> {
    match h {
        Value::Data { name, fields } if name == "Seeded" => match &fields[1..] {
            [(_, Value::Int(seed)), (_, Value::Str(alg))] if &**alg == "ChaCha8" => {
                Ok(seeded(it, split(*seed as u64, c, k as u64), alg))
            }
            _ => unsupported("`seeded(seed, Pcg64Dxsm())` in a `par`, which cannot split (E402)"),
        },
        h => Ok(h.clone()),
    }
}

/// Replay of `rand.shuffle`: the recorded permutation reorders the list (7.6, R305). The
/// outcome stays the permutation, which a recorder logs, until `settle`.
pub(super) fn restore(id: Id, args: &mut [Value], r: &Result<Value, Value>) -> R<()> {
    if id != STD_RAND_SHUFFLE {
        return Ok(());
    }
    let (Ok(Value::List(p)), [_, Value::List(xs)]) = (r, args) else {
        return unsupported("replay of `rand.shuffle`: a recorded result that is not a list");
    };
    // A word that is not an index is -1, which no permutation holds.
    let p: Vec<i64> = p
        .iter()
        .map(|v| match v {
            Value::Int(i) => i64::try_from(*i).unwrap_or(-1),
            _ => -1,
        })
        .collect();
    match yan_rt::rand::recorded_permutation(&p, xs.len()) {
        Ok(p) => {
            yan_rt::rand::permute(xs, 1, &p);
            Ok(())
        }
        Err(why) => unsupported(why),
    }
}

/// The program's result of `rand.shuffle` once its permutation is logged: `()`.
pub(super) fn settle(id: Id, r: &mut Result<Value, Value>) {
    if id == STD_RAND_SHUFFLE && r.is_ok() {
        *r = Ok(Value::Unit);
    }
}

pub(super) static BINDS: &[(Id, Bind)] = &[
    (
        STD_RAND_SPLIT,
        Bind::Cap(|it, a| match a {
            // An explicit split is a split of its own: it takes the next counter (R685).
            [h, Value::Int(k)] => {
                let h = h.clone();
                let c = take_split(it, &h);
                branch(it, &h, c, *k)
            }
            _ => bad_args(STD_RAND_SPLIT),
        }),
    ),
    (
        STD_TEST_SEEDED,
        Bind::Cap(|it, a| match a {
            [Value::Int(s), Value::Data { name, .. }] => Ok(seeded(it, *s as u64, name)),
            _ => bad_args(STD_TEST_SEEDED),
        }),
    ),
    (
        STD_RAND_NEXT_U64,
        Bind::Cap(|it, a| Ok(Value::Int(next(it, &a[0]).into()))),
    ),
    (
        STD_RAND_NEXT_F64,
        Bind::Cap(|it, a| Ok(Value::Float(f64_from(next(it, &a[0]))))),
    ),
    (
        STD_RAND_BOOL,
        Bind::Cap(|it, a| Ok(Value::Bool(next(it, &a[0]) >> 63 == 1))),
    ),
    (
        STD_RAND_BELOW,
        Bind::Cap(|it, a| match a {
            [h, Value::Int(n)] => {
                let h = h.clone();
                below_int(it, &h, *n).map(Value::Int)
            }
            _ => bad_args(STD_RAND_BELOW),
        }),
    ),
    (
        STD_RAND_RANGE,
        Bind::Cap(|it, a| match a {
            [h, Value::Int(lo), Value::Int(hi)] => {
                let h = h.clone();
                below_int(it, &h, *hi - *lo).map(|x| Value::Int(*lo + x))
            }
            _ => bad_args(STD_RAND_RANGE),
        }),
    ),
    (
        STD_RAND_CHOICE,
        Bind::Cap(|it, a| match a {
            [_, Value::List(xs)] if xs.is_empty() => panic("bounds"),
            [h, Value::List(xs)] => {
                let h = h.clone();
                let i = below(xs.len() as u64, || next(it, &h)) as usize;
                Ok(xs[i].clone())
            }
            _ => bad_args(STD_RAND_CHOICE),
        }),
    ),
    (
        STD_RAND_SHUFFLE,
        Bind::Cap(|it, a| match a {
            // The outcome is the permutation the trace records; `settle` makes it `()`.
            [h, Value::List(xs)] => {
                let h = h.clone();
                let mut js = Vec::new();
                for i in (1..xs.len()).rev() {
                    let j = below(i as u64 + 1, || next(it, &h)) as usize;
                    xs.swap(i, j);
                    js.push(j);
                }
                let p = yan_rt::rand::permutation(xs.len(), js);
                Ok(Value::List(
                    p.into_iter().map(|i| Value::Int(i as i128)).collect(),
                ))
            }
            _ => bad_args(STD_RAND_SHUFFLE),
        }),
    ),
];

#[cfg(test)]
mod tests {
    use super::*;

    fn ints(xs: &[i128]) -> Value {
        Value::List(xs.iter().map(|&i| Value::Int(i)).collect())
    }

    #[test]
    fn a_shuffle_is_recorded_as_its_permutation_and_replayed_in_that_order() {
        // The bytes native code records for the same permutation (`yan_rt_hook_end` kind 18).
        let r = Ok(ints(&[1, 2, 0]));
        assert_eq!(
            crate::tracewire::outcome("rand", &r),
            b"\x00\x07\x03\x02\x02\x02\x04\x02\x00"
        );
        let mut args = [Value::Unit, ints(&[10, 20, 30])];
        restore(STD_RAND_SHUFFLE, &mut args, &r).unwrap();
        assert!(matches!(&args[1], Value::List(xs) if matches!(xs[..],
            [Value::Int(20), Value::Int(30), Value::Int(10)])));
        let mut r = r;
        settle(STD_RAND_SHUFFLE, &mut r);
        assert!(matches!(r, Ok(Value::Unit)));
        let mut args = [Value::Unit, ints(&[10, 20])];
        assert!(restore(STD_RAND_SHUFFLE, &mut args, &Ok(ints(&[1, 2, 0]))).is_err());
    }
}
