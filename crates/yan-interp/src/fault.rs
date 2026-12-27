//! std.fault: `maybe` under the `never` and `sim(seed)` handlers of std.test (7.1, 7.3). Which
//! points fire is `yan_rt::fault::fires`, which native code shares. A run under `yan test` also
//! records the fault plan here: the points that fired and the faults of a `sim` cluster.

use std::cell::{Cell, RefCell};

use yan_rt::fault::Fired;
use yan_std::registry::{Id, id::*};

use super::Value;
use super::bind::{Bind, bad_args};

thread_local! {
    static SEED: Cell<Option<i128>> = const { Cell::new(None) };
    /// The fault plan of the run since [`begin`], or `None` outside a test run, which records
    /// nothing.
    static FIRED: RefCell<Option<Vec<Fired>>> = const { RefCell::new(None) };
}

/// Make every `sim(seed)` of this thread's run use `seed`, and start recording its fault plan.
pub(crate) fn begin(seed: Option<i128>) {
    SEED.set(seed);
    FIRED.set(Some(Vec::new()));
}

/// The seed `sim(seed)` should use: the `yan test --sim` override, else the program's own.
pub(crate) fn seed(own: i128) -> i128 {
    SEED.get().unwrap_or(own)
}

/// The fault plan since [`begin`], in the order the faults fired; recording stops.
pub(crate) fn take_fired() -> Vec<Fired> {
    FIRED.take().unwrap_or_default()
}

/// Adds the fault `make` builds from the plan so far to the plan, when one is being recorded.
pub(crate) fn record(make: impl FnOnce(&[Fired]) -> Fired) {
    FIRED.with_borrow_mut(|f| {
        if let Some(f) = f {
            let next = make(f);
            f.push(next);
        }
    });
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
                    record(|f| Fired::Point {
                        name: n.to_string(),
                        occurrence: f
                            .iter()
                            .filter(|p| matches!(p, Fired::Point { name, .. } if name == &**n))
                            .count() as u64
                            + 1,
                    });
                }
                Ok(Value::Bool(fired))
            }
            [_, Value::Str(_)] => Ok(Value::Bool(false)),
            _ => bad_args(STD_FAULT_MAYBE),
        }),
    ),
];
