//! std.fault: `maybe` under the `never` and `sim(seed)` handlers of std.test (7.1, 7.3). Which
//! points fire is `yan_rt::fault::fires`, which native code shares.

use std::cell::{Cell, RefCell};

use yan_std::registry::{Id, id::*};

use super::Value;
use super::bind::{Bind, bad_args};

thread_local! {
    static SEED: Cell<Option<i128>> = const { Cell::new(None) };
    static FIRED: RefCell<Vec<(String, u64)>> = const { RefCell::new(Vec::new()) };
}

/// Make every `sim(seed)` of this thread's run use `seed`, and start recording fired points.
pub(crate) fn begin(seed: Option<i128>) {
    SEED.set(seed);
    FIRED.take();
}

/// The seed `sim(seed)` should use: the `yan test --sim` override, else the program's own.
pub(crate) fn seed(own: i128) -> i128 {
    SEED.get().unwrap_or(own)
}

/// The fault points that fired since [`begin`], as (name, occurrence number from 1).
pub(crate) fn take_fired() -> Vec<(String, u64)> {
    FIRED.take()
}

fn handler(seed: Option<i128>) -> Value {
    crate::record::host(
        "FaultHandler",
        match seed {
            Some(s) => vec![("seed".into(), Value::Int(s))],
            None => Vec::new(),
        },
    )
}

pub(super) static BINDS: &[(Id, Bind)] = &[
    (STD_TEST_NEVER, Bind::Plain(|_| Ok(handler(None)))),
    (
        STD_TEST_SIM,
        Bind::Plain(|a| match a {
            [Value::Int(s)] => Ok(handler(Some(seed(*s)))),
            _ => bad_args(STD_TEST_SIM),
        }),
    ),
    (
        STD_FAULT_MAYBE,
        Bind::Cap(|_, a| match a {
            [Value::Data { fields, .. }, Value::Str(n)] => {
                let fired = match fields.as_slice() {
                    [(k, Value::Int(s)), ..] if &**k == "seed" => {
                        yan_rt::fault::fires(*s as u64, n)
                    }
                    _ => false,
                };
                if fired {
                    FIRED.with_borrow_mut(|f| {
                        let k = f.iter().filter(|(m, _)| m == &**n).count() as u64 + 1;
                        f.push((n.to_string(), k));
                    });
                }
                Ok(Value::Bool(fired))
            }
            [_, Value::Str(_)] => Ok(Value::Bool(false)),
            _ => bad_args(STD_FAULT_MAYBE),
        }),
    ),
];
