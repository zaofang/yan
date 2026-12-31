//! The functions that take `key: (T) -> K` (R514): sorts, bisects, `insort`, `sorted`, `min` and
//! `max`. A key is a closure, so these run inside the VM. An omitted key is the identity.

use std::cmp::Ordering;

use super::order::cmp;
use super::vm::Vm;
use yan_std::registry::{Id, id::*};

use super::bind::bad_args;
use super::{R, Value};

impl Vm<'_> {
    /// `key(x)`, or `x` for an omitted key; `Err` is the key's failure (4.6).
    pub(crate) fn key(&mut self, key: &Value, x: &Value) -> R<Result<Value, Value>> {
        match key {
            Value::Closure(f) => self.apply(f, vec![x.clone()]),
            Value::Data { name, fields } if name == "Some" => match fields.first() {
                Some((_, Value::Closure(f))) => self.apply(&f.clone(), vec![x.clone()]),
                _ => Ok(Ok(x.clone())),
            },
            _ => Ok(Ok(x.clone())),
        }
    }

    /// Whether `key` is a closure rather than an omitted key.
    fn has_key(&self, key: &Value) -> bool {
        match key {
            Value::Closure(_) => true,
            Value::Data { name, fields } if name == "Some" => {
                matches!(fields.first(), Some((_, Value::Closure(_))))
            }
            _ => false,
        }
    }

    /// Sort `xs` in place by key, calling `key` once per element before moving any, so a key
    /// that fails leaves `xs` as it was and the failure is the sort's (4.6).
    /// `reverse` sorts descending and keeps equal keys in their input order, as Python's.
    fn sort_by_key(
        &mut self,
        xs: &mut Vec<Value>,
        key: &Value,
        stable: bool,
        reverse: bool,
    ) -> R<Result<(), Value>> {
        // Equal primitive keys cannot be told apart, so stable and unstable agree here.
        if !self.has_key(key)
            && let Some(mut ks) = xs
                .iter()
                .map(|x| match x {
                    Value::Int(n) => i64::try_from(*n).ok(),
                    _ => None,
                })
                .collect::<Option<Vec<i64>>>()
        {
            yan_rt::sort::sort_unstable_i64(&mut ks);
            if reverse {
                ks.reverse();
            }
            *xs = ks.into_iter().map(|k| Value::Int(k.into())).collect();
            return Ok(Ok(()));
        }
        let mut ks = Vec::with_capacity(xs.len());
        for x in xs.iter() {
            ks.push(passed!(self.key(key, x)));
        }
        let mut ix: Vec<usize> = (0..xs.len()).collect();
        let order = |a: &usize, b: &usize| {
            let o = cmp(&ks[*a], &ks[*b]);
            if reverse { o.reverse() } else { o }
        };
        if stable {
            ix.sort_by(order);
        } else {
            ix.sort_unstable_by(order);
        }
        let mut old: Vec<Option<Value>> = std::mem::take(xs).into_iter().map(Some).collect();
        *xs = ix.into_iter().filter_map(|i| old[i].take()).collect();
        Ok(Ok(()))
    }

    /// The first index whose key is not before `x` (`right`: not at or before), or the key's
    /// failure.
    fn bisect(
        &mut self,
        xs: &[Value],
        x: &Value,
        key: &Value,
        right: bool,
    ) -> R<Result<usize, Value>> {
        let (mut lo, mut hi) = (0, xs.len());
        while lo < hi {
            let mid = (lo + hi) / 2;
            let o = cmp(&passed!(self.key(key, &xs[mid])), x);
            if o == Ordering::Less || (right && o == Ordering::Equal) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        Ok(Ok(lo))
    }

    /// `args` are the call's arguments in place; `var` ones are written back by the caller.
    /// `Err` is the failure of the key, which the call returns as its own (4.6, R1173); a `var`
    /// list is then as it was.
    pub(crate) fn keyed_call(&mut self, id: Id, args: &mut [Value]) -> R<Result<Value, Value>> {
        use Value::*;
        // `sort` and `sorted` take `reverse` after `key` (R659).
        let (reverse, args) = match (id, args) {
            (STD_LIST_SORT | STD_MUT_SLICES_SORT | STD_PRELUDE_SORTED, [args @ .., Bool(r)]) => {
                (*r, args)
            }
            (_, args) => (false, args),
        };
        let Some((key, args)) = args.split_last_mut() else {
            return bad_args(id);
        };
        let key = key.clone();
        Ok(Ok(match (id, args) {
            (STD_LIST_SORT | STD_LIST_SORT_UNSTABLE, [List(xs)]) => {
                let stable = id == STD_LIST_SORT;
                passed!(self.sort_by_key(xs, &key, stable, reverse));
                Unit
            }
            // The elements leave the list while the key runs, which cannot reach it (4.3).
            (STD_MUT_SLICES_SORT | STD_MUT_SLICES_SORT_UNSTABLE, [MutView(m)]) => {
                let stable = id == STD_MUT_SLICES_SORT;
                let mut run = self.borrowed(m)?;
                let mut xs: Vec<Value> = (0..m.len).map(|k| run.take(k)).collect();
                let sorted = self.sort_by_key(&mut xs, &key, stable, reverse)?;
                let mut run = self.borrowed(m)?;
                xs.into_iter().enumerate().for_each(|(k, x)| run.set(k, x));
                passed!(Ok(sorted));
                Unit
            }
            (STD_PRELUDE_SORTED, [Iter(i)]) => {
                let mut xs = passed!(self.drain(&i.clone()));
                passed!(self.sort_by_key(&mut xs, &key, true, reverse));
                List(xs)
            }
            (STD_LIST_BISECT_LEFT | STD_LIST_BISECT_RIGHT, [List(xs), x]) => {
                Int(passed!(self.bisect(xs, x, &key, id == STD_LIST_BISECT_RIGHT)) as i128)
            }
            // Over a view, positions count from the view's start (R494).
            (STD_SLICES_BISECT_LEFT | STD_SLICES_BISECT_RIGHT, [View(run), x]) => {
                let right = id == STD_SLICES_BISECT_RIGHT;
                Int(passed!(self.bisect(run.elems(), x, &key, right)) as i128)
            }
            (STD_LIST_INSORT, [List(xs), x]) => {
                let k = passed!(self.key(&key, x));
                let at = passed!(self.bisect(xs, &k, &key, true));
                xs.insert(at, std::mem::take(x));
                Unit
            }
            (STD_PRELUDE_MIN | STD_PRELUDE_MAX, [a, b]) => {
                let kb = passed!(self.key(&key, b));
                let o = cmp(&kb, &passed!(self.key(&key, a)));
                let pick_b = if id == STD_PRELUDE_MIN {
                    o == Ordering::Less
                } else {
                    o == Ordering::Greater
                };
                if pick_b { b.clone() } else { a.clone() }
            }
            _ => return bad_args(id),
        }))
    }
}

/// The ids `keyed_call` handles.
pub(crate) const IDS: &[Id] = &[
    STD_LIST_BISECT_LEFT,
    STD_LIST_BISECT_RIGHT,
    STD_LIST_INSORT,
    STD_LIST_SORT,
    STD_LIST_SORT_UNSTABLE,
    STD_MUT_SLICES_SORT,
    STD_MUT_SLICES_SORT_UNSTABLE,
    STD_PRELUDE_MAX,
    STD_PRELUDE_MIN,
    STD_PRELUDE_SORTED,
    STD_SLICES_BISECT_LEFT,
    STD_SLICES_BISECT_RIGHT,
];
