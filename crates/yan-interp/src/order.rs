//! The order of values on the interpreter: built-in types by their own order, a record or sum of
//! a derived `Ord` structurally (10.4, R1186), as `yan_rt::map` orders keys in compiled code:
//! fields in declaration order, then a sum's variants in declaration order, then their fields.
//!
//! A sum value carries its variant's name only, and two sums may share variant names (R799), so
//! the declaration order of variants comes from the program's sums, installed per run. An
//! order the interpreter cannot tell is an error, never a silent tie (DL7): `std.cmp` fails at
//! once, and a sort records the first such fault for the VM to raise after the call.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::rc::Rc;

use yan_core::ast::{ItemKind, Module};
use yan_core::facts::BitField;

use super::{R, Value, unsupported};

/// The variants of each sum of the program, by variant name: the sum's
/// index among them and the variant's declaration index.
#[derive(Debug, Default)]
pub(crate) struct Ranks {
    by_variant: HashMap<String, Vec<(usize, usize)>>,
    /// The fields of each `@layout(bits(uN))` record, whose value is one `uN`.
    bits: HashMap<String, Vec<BitField>>,
}

impl Ranks {
    /// The sums of `m`. Yan Core from Yan Agent carries no `@derive` (decorators are spelling
    /// marks), so every sum is listed; the checker admits only `Ord` operands (E221).
    pub(crate) fn of(m: &Module) -> Self {
        let mut by_variant: HashMap<String, Vec<(usize, usize)>> = HashMap::new();
        let sums = m.items.iter().filter_map(|i| match &i.kind {
            ItemKind::Sum(s) => Some(s),
            _ => None,
        });
        for (k, s) in sums.enumerate() {
            for (ix, v) in s.variants.iter().enumerate() {
                by_variant.entry(v.name.clone()).or_default().push((k, ix));
            }
        }
        let bits = m.items.iter().filter_map(|i| match &i.kind {
            ItemKind::Record(r) => Some((r.path.last()?.clone(), BitField::read(&i.attrs)?)),
            _ => None,
        });
        Ranks {
            by_variant,
            bits: bits.collect(),
        }
    }

    /// The order of two variants of one sum, by declaration; an error when no sum declares
    /// both, or when two that do order them differently.
    fn variants(&self, a: &str, b: &str) -> Result<Ordering, String> {
        let empty = Vec::new();
        let bs = self.by_variant.get(b).unwrap_or(&empty);
        let mut found: Option<Ordering> = None;
        for (sum, ia) in self.by_variant.get(a).unwrap_or(&empty) {
            let Some((_, ib)) = bs.iter().find(|(s, _)| s == sum) else {
                continue;
            };
            let o = ia.cmp(ib);
            if found.is_some_and(|f| f != o) {
                return Err(format!(
                    "the order of variants `{a}` and `{b}`: two sums declare both, in \
                     different orders, and the value does not say which sum it is (#2877 item 2)"
                ));
            }
            found = Some(o);
        }
        found.ok_or_else(|| {
            format!("the order of variants `{a}` and `{b}`: no sum of the program declares both")
        })
    }
}

thread_local! {
    static RANKS: RefCell<Rc<Ranks>> = RefCell::new(Rc::new(Ranks::default()));
    static FAULT: RefCell<Option<String>> = const { RefCell::new(None) };
}

/// The ranks of a running program, installed while the guard lives; the previous ones return
/// when it drops, so a nested run (stage 0) leaves its caller's in place.
pub(crate) struct Installed(Rc<Ranks>);

pub(crate) fn install(r: Rc<Ranks>) -> Installed {
    Installed(RANKS.replace(r))
}

impl Drop for Installed {
    fn drop(&mut self) {
        RANKS.set(self.0.clone());
    }
}

/// The fields of a value of `@layout(bits(uN))` record `name`, packed into `word`; `None` for any
/// other record.
pub(crate) fn bit_fields(name: &str, word: &Value) -> Option<Vec<(String, i128)>> {
    let Value::Int(w) = word else { return None };
    RANKS.with_borrow(|r| {
        let fs = r.bits.get(name)?.iter();
        Some(fs.map(|f| (f.name.clone(), f.of(*w as u64))).collect())
    })
}

/// The order of `a` and `b`, two values of one type: the total order of `TotalOrd`, which is the
/// `Ord` order of an `Ord` type and, for a float, `total_cmp` (7.7, RFC 0169 D3, D4,
/// `yan_rt::num::float_cmp`); `Err` when the interpreter cannot tell it.
pub(crate) fn order(a: &Value, b: &Value) -> Result<Ordering, String> {
    use Value::*;
    let seq = |xs: &[Value], ys: &[Value]| -> Result<Ordering, String> {
        for (x, y) in xs.iter().zip(ys) {
            match order(x, y)? {
                Ordering::Equal => {}
                o => return Ok(o),
            }
        }
        Ok(xs.len().cmp(&ys.len()))
    };
    Ok(match (a, b) {
        (Unit, Unit) => Ordering::Equal,
        (Int(x), Int(y)) => x.cmp(y),
        (U128(x), U128(y)) => x.cmp(y),
        (BigInt(x), BigInt(y)) => x.cmp(y),
        (Float(x), Float(y)) => yan_rt::num::float_cmp(*x, *y),
        (F32(x), F32(y)) => yan_rt::num::float_cmp(f64::from(*x), f64::from(*y)),
        (Bool(x), Bool(y)) => x.cmp(y),
        (Char(x), Char(y)) => x.cmp(y),
        (Str(x), Str(y)) => x.cmp(y),
        (StrView(x), StrView(y)) => x.as_str().cmp(y.as_str()),
        (Bytes(x), Bytes(y)) => x.cmp(y),
        (Path(_), Path(_)) | (WindowsPath(_), WindowsPath(_)) => super::path::order(a, b),
        (Duration(x), Duration(y)) | (Instant(x), Instant(y)) | (Mono(x), Mono(y)) => x.cmp(y),
        (PlainDate(x), PlainDate(y)) => x.cmp(y),
        (PlainTime(x), PlainTime(y)) => x.cmp(y),
        (PlainDateTime(x), PlainDateTime(y)) => x.cmp(y),
        (Tuple(xs), Tuple(ys)) | (List(xs), List(ys)) => return seq(xs, ys),
        (View(xs), View(ys)) => return seq(xs.elems(), ys.elems()),
        // One record, or one variant: its fields in declaration order (Yan Core builds them so).
        (
            Data {
                name: n,
                fields: fs,
            },
            Data {
                name: m,
                fields: gs,
            },
        ) if n == m => {
            if let ([(_, x)], [(_, y)]) = (&fs[..], &gs[..])
                && let (Some(xs), Some(ys)) = (bit_fields(n, x), bit_fields(n, y))
            {
                let values = |fs: Vec<(String, i128)>| fs.into_iter().map(|(_, v)| v);
                return Ok(values(xs).cmp(values(ys)));
            }
            for ((_, x), (_, y)) in fs.iter().zip(gs) {
                match order(x, y)? {
                    Ordering::Equal => {}
                    o => return Ok(o),
                }
            }
            fs.len().cmp(&gs.len())
        }
        (Data { name: n, .. }, Data { name: m, .. }) => RANKS.with_borrow(|r| r.variants(n, m))?,
        _ => {
            return Err(format!(
                "the order of {} and {}",
                super::prelude::show(a, true),
                super::prelude::show(b, true)
            ));
        }
    })
}

/// `order` for `std.cmp`: an order the interpreter cannot tell stops the run.
/// `total_cmp(a, b)` (RFC 0169 D3): -1, 0 or 1.
pub(crate) fn total_cmp(a: &Value, b: &Value) -> R<Value> {
    match order(a, b) {
        Ok(o) => Ok(Value::Int((o as i8).into())),
        Err(m) => unsupported(m),
    }
}

pub(crate) fn relate(a: &Value, b: &Value, holds: fn(Ordering) -> bool) -> R<Value> {
    match order(a, b) {
        Ok(o) => Ok(Value::Bool(holds(o))),
        Err(m) => unsupported(m),
    }
}

/// Whether `v` is a component the run-time check compares: an integer. A measure with any other
/// component, such as the structural measure of N05, has no run-time check (RFC 0195 D3).
fn integer(v: &Value) -> bool {
    matches!(v, Value::Int(_) | Value::U128(_) | Value::BigInt(_))
}

/// Every component of a `decreases` measure is at least 0 (RFC 0195 D1); `None` for a measure
/// with a non-integer component (D3).
pub(crate) fn measure_nonneg<'a>(now: impl Iterator<Item = &'a Value> + Clone) -> R<Option<bool>> {
    if !now.clone().all(integer) {
        return Ok(None);
    }
    Ok(Some(now.into_iter().all(|v| match v {
        Value::Int(x) => *x >= 0,
        Value::BigInt(x) => x.sign() != num_bigint::Sign::Minus,
        _ => true,
    })))
}

/// A `decreases` measure is lexicographically smaller than `prev` (RFC 0195 D1); `None` when
/// either has a non-integer component, which is not checked (D3): a generic function entered
/// with `g[bool]` may call `g[i64]`.
pub(crate) fn measure_below<'a>(
    now: impl Iterator<Item = &'a Value> + Clone,
    prev: impl Iterator<Item = &'a Value> + Clone,
) -> R<Option<bool>> {
    if !now.clone().all(integer) || !prev.clone().all(integer) {
        return Ok(None);
    }
    for (a, b) in now.zip(prev) {
        let o = match by_value(a, b) {
            Some(o) => o,
            None => match order(a, b) {
                Ok(o) => o,
                Err(m) => return unsupported(m),
            },
        };
        if o != Ordering::Equal {
            return Ok(Some(o == Ordering::Less));
        }
    }
    Ok(Some(false))
}

/// The order of two integers by value, whatever their representations: a literal passed for a
/// type parameter is an `Int` on the interpreter, where a native instance gives it the
/// argument's type (`g[u128](1)`).
fn by_value(a: &Value, b: &Value) -> Option<Ordering> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => return Some(x.cmp(y)),
        (Value::U128(x), Value::U128(y)) => return Some(x.cmp(y)),
        _ => {}
    }
    let big = |v: &Value| match v {
        Value::Int(x) => Some(num_bigint::BigInt::from(*x)),
        Value::U128(x) => Some(num_bigint::BigInt::from(*x)),
        Value::BigInt(x) => Some(x.clone()),
        _ => None,
    };
    Some(big(a)?.cmp(&big(b)?))
}

/// The order for sorting; the checker admits only `TotalOrd` element types. An order the interpreter
/// cannot tell ties and is recorded, for [`check`].
pub(crate) fn cmp(a: &Value, b: &Value) -> Ordering {
    match order(a, b) {
        Ok(o) => o,
        Err(m) => {
            FAULT.with_borrow_mut(|f| {
                f.get_or_insert(m);
            });
            Ordering::Equal
        }
    }
}

/// Raise the first order a sort could not tell since the last check (DL7).
pub(crate) fn check() -> R<()> {
    match FAULT.take() {
        Some(m) => unsupported(m),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use crate::{Stop, run};

    /// The output of `main` over `items`, or the reason the run stopped.
    fn out(items: &str, body: &str) -> Result<String, String> {
        let src = format!(
            "module t\n{items}\npub fn main(cap io: Io) -> Unit {{\n{body}    ret ()\n}}\n"
        );
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        let mut out = Vec::new();
        match run(&m.unwrap(), &mut out) {
            Ok(0) => Ok(String::from_utf8(out).unwrap()),
            Ok(s) => Err(format!("exit {s}")),
            Err(Stop::Unsupported(w)) => Err(w),
            Err(_) => Err("stopped".into()),
        }
    }

    const SUMS: &str =
        "sum A { X, Y { n: i64 } }\nsum B { Y { n: i64 }, X }\nrecord P { b: i64, a: i64 }";

    fn show(op: &str, ty: &str, a: &str, b: &str) -> String {
        format!(
            "    let _a: {ty} = {a}\n    let _b: {ty} = {b}\n    let _c: bool = std.cmp.{op}[{ty}](let _a, let _b)\n    let _s: Str = std.fmt.show[bool](let _c)\n    std.io.print(cap io, let _s)\n"
        )
    }

    #[test]
    fn floats_order_as_ord_does_so_a_nan_field_ties_and_the_next_decides() {
        use crate::Value::{Data, Float, Int, Tuple};
        use std::cmp::Ordering::{Equal, Greater, Less};
        let rec = |x: f64, y: i128| Data {
            name: "F".into(),
            fields: vec![("x".into(), Float(x)), ("y".into(), Int(y))],
        };
        let nan = f64::NAN;
        let o = |a, b| super::order(&a, &b).unwrap();
        assert_eq!(o(Float(1.0), Float(nan)), Less);
        assert_eq!(o(Float(nan), Float(-nan)), Equal);
        assert_eq!(o(Float(-0.0), Float(0.0)), Equal);
        assert_eq!(o(rec(nan, 1), rec(nan, 2)), Less);
        assert_eq!(o(rec(nan, 0), rec(1.0, 9)), Greater);
        assert_eq!(o(Tuple(vec![Float(nan)]), Tuple(vec![Float(nan)])), Equal);
    }

    #[test]
    fn a_record_orders_by_its_fields_in_declaration_order() {
        let body = [
            show("lt", "P", "P { b: 1, a: 9 }", "P { b: 2, a: 0 }"),
            show("lt", "P", "P { b: 5, a: 1 }", "P { b: 5, a: 0 }"),
            show("le", "P", "P { b: 5, a: 0 }", "P { b: 5, a: 0 }"),
            show("ge", "P", "P { b: 1, a: 1 }", "P { b: 1, a: 2 }"),
        ]
        .concat();
        assert_eq!(out(SUMS, &body).unwrap(), "True\nFalse\nTrue\nFalse\n");
    }

    #[test]
    fn variants_order_by_declaration_then_fields() {
        // `A` alone declares `X` before `Y`: no other sum shares both names here.
        let one = "sum A { X, Y { n: i64 } }";
        let body = [
            show("lt", "A", "A.X {}", "A.Y { n: 0 }"),
            show("gt", "A", "A.Y { n: 2 }", "A.Y { n: 1 }"),
            show("le", "A", "A.Y { n: 0 }", "A.X {}"),
        ]
        .concat();
        assert_eq!(out(one, &body).unwrap(), "True\nTrue\nFalse\n");
    }

    #[test]
    fn two_sums_that_order_shared_variants_differently_fail_loud() {
        let body = show("lt", "A", "A.X {}", "A.Y { n: 0 }");
        let err = out(SUMS, &body).unwrap_err();
        assert!(err.contains("variants `X` and `Y`"), "{err}");
    }

    #[test]
    fn a_sort_that_cannot_tell_an_order_fails_loud() {
        let body = "    let _a: A = A.Y { n: 2 }\n    let _b: A = A.X {}\n    var _l: List[A] = std.list.new[A]()\n    std.list.append[A](inout _l, sink _a)\n    std.list.append[A](inout _l, sink _b)\n    let _i: Iter[A] = std.list.iter[A](let _l)\n    let _s: List[A] = std.prelude.sorted[A, A](let _i, let None, let false)\n    let _t: Str = std.fmt.show[List[A]](let _s)\n    std.io.print(cap io, let _t)\n";
        let err = out(SUMS, body).unwrap_err();
        assert!(
            err.contains("variants `Y` and `X`") || err.contains("variants `X` and `Y`"),
            "{err}"
        );
        let one = "sum A { X, Y { n: i64 } }";
        assert_eq!(out(one, body).unwrap(), "[X(), Y(n=2)]\n");
    }
}
