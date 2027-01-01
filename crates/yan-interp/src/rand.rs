//! std.rand: the `seeded` handler, the OS generator and the derived operations (RFC 0019 D3,
//! D4), all over `next_u64`.

use yan_rt::rand::{Stream, below, f64_from};
use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::{Interp, R, Value, panic, unsupported};

/// The index of `h`'s stream in the interpreter, when `h` is a `seeded` handler.
fn stream(h: &Value) -> Option<usize> {
    match h {
        Value::Seeded { stream, .. } => Some(*stream),
        _ => None,
    }
}

/// A `seeded` handler for stream `s` (yan_rt's, shared with native code, R683, R823): the index
/// of its stream in the interpreter, with its seed and algorithm, which a trace header reads.
fn handler(it: &mut Interp, s: Stream, parent: Option<usize>) -> Value {
    let seed = s.seed();
    let stream = it.rngs.len();
    it.rngs.push(s);
    it.rng_parents.push(parent);
    Value::Seeded { stream, seed }
}

/// A `seeded(seed, algorithm)` handler at the start of its stream.
pub(crate) fn seeded(it: &mut Interp, seed: u64, algorithm: &str) -> Value {
    let s = Stream::new(seed, algorithm == "Pcg64Dxsm", 0).expect("0 is a position");
    handler(it, s, None)
}

/// `rand.state()` under `h` (R823): `Some` of a `RandState` for a `seeded` handler, `None` for
/// any other.
fn state(it: &Interp, h: &Value) -> Value {
    super::native::opt(stream(h).map(|i| {
        let b = Value::Bytes(it.rngs[i].state().into());
        super::data(&crate::std_origin::name("rand", "RandState"), "data", b)
    }))
}

/// Resolve authority before drawing a word. Only the platform's rand handle selects the OS.
fn words<'a>(it: &'a mut Interp, h: &Value) -> R<impl FnMut() -> u64 + 'a> {
    let mut stream = match h {
        Value::Seeded { stream, .. } => Some(&mut it.rngs[*stream]),
        Value::Cap(n) if n == "rand" => None,
        _ => return unsupported("invalid `rand` handler"),
    };
    Ok(move || match &mut stream {
        Some(s) => s.next_u64(),
        None => {
            let mut b = [0u8; 8];
            getrandom::fill(&mut b).expect("the OS generator");
            u64::from_le_bytes(b)
        }
    })
}

fn below_int(it: &mut Interp, h: &Value, n: i128) -> R<i128> {
    if n <= 0 {
        return panic("value");
    }
    Ok(below(n as u64, words(it, h)?).into())
}

/// Takes the next split counter of handler `h` for a split (R685, R824): its current `c`, which
/// then advances. A `par` takes one before its branches start. Any other handler, a replay
/// handler among them, has no counter: 0.
pub(crate) fn take_split(it: &mut Interp, h: &Value) -> u64 {
    stream(h).map_or(0, |i| it.rngs[i].take_split())
}

/// The handler for branch `k` of the split of `h` that took counter `c` (R685, R824). Any other
/// handler, a replay handler among them, stands in for every branch.
pub(crate) fn branch(it: &mut Interp, h: &Value, c: u64, k: i128) -> R<Value> {
    let Some(i) = stream(h) else {
        return Ok(h.clone());
    };
    let b = it.rngs[i].branch(c, k as u64);
    Ok(handler(it, b, Some(i)))
}

/// The element of the list that the recorded `rand.choice` took, whose outcome is `outcome`
/// (7.6, R305): the program's own value, so a path replays as a path and a secret with its
/// content.
pub(super) fn chosen(args: &[Value], outcome: &[u8]) -> R<Value> {
    let [_, Value::List(xs)] = args else {
        return unsupported("replay of `rand.choice`: an argument that is not a list");
    };
    let at = match yan_rt::tracewire::from_outcome(outcome) {
        Some((true, v)) => yan_rt::dynslots::chosen(&v, xs.iter().map(crate::tracewire::to_dyn)),
        _ => Err("replay of `rand.choice`: a recorded result that is not canonical"),
    };
    match at {
        Ok(i) => Ok(xs[i].clone()),
        Err(why) => unsupported(why),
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
            [Value::Int(s), Value::Data { name, .. }, Value::Int(at)] => {
                let at = i64::try_from(*at).unwrap_or(-1);
                match Stream::new(*s as u64, &**name == "Pcg64Dxsm", at) {
                    Some(st) => Ok(handler(it, st, None)),
                    None => panic("value"),
                }
            }
            _ => bad_args(STD_TEST_SEEDED),
        }),
    ),
    (
        STD_TEST_SEEDED_STATE,
        Bind::Cap(|it, a| match a {
            [Value::Data { name, fields }] if crate::std_origin::is(name, "rand", "RandState") => {
                match &fields[..] {
                    [(_, Value::Bytes(b))] => match Stream::restore(b) {
                        Some(st) => Ok(handler(it, st, None)),
                        None => panic("value"),
                    },
                    _ => bad_args(STD_TEST_SEEDED_STATE),
                }
            }
            _ => bad_args(STD_TEST_SEEDED_STATE),
        }),
    ),
    (STD_RAND_STATE, Bind::Cap(|it, a| Ok(state(it, &a[0])))),
    (
        STD_RAND_NEXT_U64,
        Bind::Cap(|it, a| Ok(Value::Int(words(it, &a[0])?().into()))),
    ),
    (
        STD_RAND_NEXT_F64,
        Bind::Cap(|it, a| Ok(Value::Float(f64_from(words(it, &a[0])?())))),
    ),
    (
        STD_RAND_BOOL,
        Bind::Cap(|it, a| Ok(Value::Bool(words(it, &a[0])?() >> 63 == 1))),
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
                let i = below(xs.len() as u64, words(it, &h)?) as usize;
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
                    let j = below(i as u64 + 1, words(it, &h)?) as usize;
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

    #[test]
    fn stream_identity_belongs_only_to_seeded_handlers() {
        assert_eq!(
            stream(&super::super::data("Seeded", "rng", Value::Int(0))),
            None
        );
        assert_eq!(stream(&Value::Seeded { stream: 0, seed: 1 }), Some(0));
    }
}
