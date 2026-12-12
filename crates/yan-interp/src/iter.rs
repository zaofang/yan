//! std.iter (R508 to R515): lazy pipelines that pull one item at a time from their end. Adapters
//! call closures, so this stage runs inside the VM.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::fmt;
use std::rc::Rc;

use super::native::opt;
use super::order::cmp;
use super::vm::{Clo, Vm};
use indexmap::IndexMap;

use yan_std::registry::{Id, id::*};

use super::bind::bad_args;
use super::{Key, R, Value, panic, unsupported};

/// A shared, single-pass pipeline; copies of the value pull from the same state.
#[derive(Clone)]
pub(crate) struct It(Rc<RefCell<Stage>>);

impl PartialEq for It {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl fmt::Debug for It {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("<iter>")
    }
}

struct Stage {
    pipe: Pipe,
    /// The item `done` pulled and `current` hands to a `for` body.
    cur: Option<Value>,
}

type F = Rc<Clo>;

enum Pipe {
    Items(VecDeque<Value>),
    Count(i128, i128),
    Repeat(Value, Option<i128>),
    Map(It, F),
    Filter(It, F),
    TakeWhile(It, F, bool),
    DropWhile(It, F, bool),
    Take(It, i128),
    Skip(It, i128),
    StepBy(It, i128, bool),
    Zip(It, It),
    Enumerate(It, i128),
    FlatMap(It, F, VecDeque<Value>),
    Chain(It, It),
    Windows(It, usize, VecDeque<Value>),
    Chunks(It, usize),
    /// Source, step (`None` adds), the running value, whether to emit it first, and the
    /// range of the element type when it is a fixed-width integer (#2939).
    Accumulate(It, Option<F>, Option<Value>, bool, Range),
}

fn it(p: Pipe) -> Value {
    Value::Iter(It(Rc::new(RefCell::new(Stage { pipe: p, cur: None }))))
}

fn items(xs: impl IntoIterator<Item = Value>) -> Value {
    it(Pipe::Items(xs.into_iter().collect()))
}

/// The payload of a `T | None` argument.
fn unwrap_opt(v: &Value) -> Option<&Value> {
    match v {
        Value::Data { name, fields } if name == "None" && fields.is_empty() => None,
        Value::Data { name, fields } if name == "Some" => fields.first().map(|f| &f.1),
        v => Some(v),
    }
}

/// The range of an integer element type, `(lo, hi)`; `int`'s where the call names none.
type Range = (i128, i128);

const INT: Range = (i64::MIN as i128, i64::MAX as i128);

/// The range of the integer type a call of `sum` or `accumulate` names after its arguments
/// (#2939): the interpreter's `Int` holds every width up to `int128`, so the value cannot say.
fn range_of(ty: &[Value]) -> R<Range> {
    match ty {
        [] => Ok(INT),
        [Value::Str(t)] => match super::int_range(t) {
            Some(r) => Ok(r),
            None => unsupported(format!("`{t}` is not an integer type")),
        },
        _ => unsupported("the element type of an integer reduction".to_owned()),
    }
}

/// Python's `accumulate` default, `+` on ints and floats; an integer sum is checked against
/// the element type's range `r` (3.4).
fn add(a: Value, b: Value, r: Range) -> R<Value> {
    match (a, b) {
        (Value::Int(a), Value::Int(b)) => match a.checked_add(b) {
            Some(n) if (r.0..=r.1).contains(&n) => Ok(Value::Int(n)),
            _ => panic("overflow"),
        },
        (Value::Float(a), Value::Float(b)) => Ok(Value::Float(yan_rt::nan::add(a, b))),
        (Value::F32(a), Value::F32(b)) => Ok(Value::F32(yan_rt::nan::canon32(a + b))),
        (Value::BigInt(a), Value::BigInt(b)) => Ok(Value::BigInt(a + b)),
        (a @ Value::U128(_), b @ Value::U128(_)) => {
            crate::uint128::op("add_checked", &[a, b]).expect("a uint128 operation")
        }
        _ => panic("value"),
    }
}

/// Ordered selections of `r` items, by position, in lexicographic index order.
fn permutations(xs: &[Value], r: i128) -> Vec<Vec<Value>> {
    let n = xs.len();
    if r < 0 || r as usize > n {
        return Vec::new();
    }
    let r = r as usize;
    let mut out = Vec::new();
    let mut used = vec![false; n];
    let mut cur = Vec::with_capacity(r);
    fn go(
        xs: &[Value],
        r: usize,
        used: &mut [bool],
        cur: &mut Vec<usize>,
        out: &mut Vec<Vec<Value>>,
    ) {
        if cur.len() == r {
            out.push(cur.iter().map(|&i| xs[i].clone()).collect());
            return;
        }
        for i in 0..xs.len() {
            if !used[i] {
                used[i] = true;
                cur.push(i);
                go(xs, r, used, cur, out);
                cur.pop();
                used[i] = false;
            }
        }
    }
    go(xs, r, &mut used, &mut cur, &mut out);
    out
}

/// Sorted-position selections of `r` items, with repeats allowed when `repeat`.
fn combinations(xs: &[Value], r: i128, repeat: bool) -> Vec<Vec<Value>> {
    if r < 0 {
        return Vec::new();
    }
    fn go(
        xs: &[Value],
        r: usize,
        from: usize,
        repeat: bool,
        cur: &mut Vec<Value>,
        out: &mut Vec<Vec<Value>>,
    ) {
        if cur.len() == r {
            out.push(cur.clone());
            return;
        }
        for i in from..xs.len() {
            cur.push(xs[i].clone());
            go(xs, r, if repeat { i } else { i + 1 }, repeat, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    go(xs, r as usize, 0, repeat, &mut Vec::new(), &mut out);
    out
}

fn truthy(v: Value) -> bool {
    matches!(v, Value::Bool(true))
}

impl Vm<'_> {
    /// The next item of `i`, `None` at its end, or `Err` with the failure of a closure an
    /// adapter called (4.6): the item it was called on is consumed.
    pub(crate) fn pull(&mut self, i: &It) -> R<Result<Option<Value>, Value>> {
        let mut s = i.0.borrow_mut();
        Ok(Ok(match &mut s.pipe {
            Pipe::Items(xs) => xs.pop_front(),
            Pipe::Count(n, step) => {
                let v = *n;
                *n += *step;
                Some(Value::Int(v))
            }
            Pipe::Repeat(_, Some(0)) => None,
            Pipe::Repeat(x, n) => {
                if let Some(n) = n {
                    *n -= 1;
                }
                Some(x.clone())
            }
            Pipe::Accumulate(_, _, acc, first @ true, _) => {
                *first = false;
                acc.clone()
            }
            Pipe::Accumulate(src, f, acc, _, r) => match passed!(self.pull(src)) {
                Some(x) => {
                    // A failing step keeps the running value, so a caller that handles the
                    // failure pulls on from it.
                    let next = match (acc.as_ref(), &*f) {
                        (None, _) => x,
                        (Some(a), Some(f)) => passed!(self.apply(f, vec![a.clone(), x])),
                        (Some(_), None) => add(acc.take().expect("matched"), x, *r)?,
                    };
                    *acc = Some(next.clone());
                    Some(next)
                }
                None => None,
            },
            Pipe::Map(src, f) => match passed!(self.pull(src)) {
                Some(x) => Some(passed!(self.apply(f, vec![x]))),
                None => None,
            },
            Pipe::Filter(src, f) => loop {
                match passed!(self.pull(src)) {
                    Some(x) if truthy(passed!(self.apply(f, vec![x.clone()]))) => break Some(x),
                    Some(_) => {}
                    None => break None,
                }
            },
            Pipe::TakeWhile(_, _, true) => None,
            Pipe::TakeWhile(src, f, done) => match passed!(self.pull(src)) {
                Some(x) if truthy(passed!(self.apply(f, vec![x.clone()]))) => Some(x),
                _ => {
                    *done = true;
                    None
                }
            },
            Pipe::DropWhile(src, f, dropping) => loop {
                match passed!(self.pull(src)) {
                    Some(x) if *dropping && truthy(passed!(self.apply(f, vec![x.clone()]))) => {}
                    x => {
                        *dropping = false;
                        break x;
                    }
                }
            },
            Pipe::Take(_, 0) => None,
            Pipe::Take(src, n) => {
                *n -= 1;
                passed!(self.pull(src))
            }
            Pipe::Skip(src, n) => {
                while *n > 0 {
                    *n -= 1;
                    if passed!(self.pull(src)).is_none() {
                        return Ok(Ok(None));
                    }
                }
                passed!(self.pull(src))
            }
            Pipe::StepBy(src, n, first) => {
                if !*first {
                    for _ in 1..*n {
                        if passed!(self.pull(src)).is_none() {
                            return Ok(Ok(None));
                        }
                    }
                }
                *first = false;
                passed!(self.pull(src))
            }
            Pipe::Zip(a, b) => match passed!(self.pull(a)) {
                Some(x) => passed!(self.pull(b)).map(|y| Value::Tuple(vec![x, y])),
                None => None,
            },
            Pipe::Enumerate(src, i) => {
                let n = *i;
                *i += 1;
                passed!(self.pull(src)).map(|x| Value::Tuple(vec![Value::Int(n), x]))
            }
            Pipe::FlatMap(src, f, buf) => loop {
                if let Some(x) = buf.pop_front() {
                    break Some(x);
                }
                match passed!(self.pull(src)) {
                    Some(x) => match passed!(self.apply(f, vec![x])) {
                        Value::List(ys) => buf.extend(ys),
                        v => return unsupported(format!("flat_map result {v:?}")),
                    },
                    None => break None,
                }
            },
            Pipe::Chain(a, b) => match passed!(self.pull(a)) {
                Some(x) => Some(x),
                None => passed!(self.pull(b)),
            },
            Pipe::Windows(src, n, buf) => {
                while buf.len() < *n {
                    match passed!(self.pull(src)) {
                        Some(x) => buf.push_back(x),
                        None => return Ok(Ok(None)),
                    }
                }
                let w = Value::List(buf.iter().cloned().collect());
                buf.pop_front();
                Some(w)
            }
            Pipe::Chunks(src, n) => {
                let mut c = Vec::new();
                while c.len() < *n {
                    match passed!(self.pull(src)) {
                        Some(x) => c.push(x),
                        None => break,
                    }
                }
                (!c.is_empty()).then_some(Value::List(c))
            }
        }))
    }

    /// Every remaining item of `i`, or the failure of a closure an adapter called.
    pub(crate) fn drain(&mut self, i: &It) -> R<Result<Vec<Value>, Value>> {
        let mut out = Vec::new();
        while let Some(x) = passed!(self.pull(i)) {
            out.push(x);
        }
        Ok(Ok(out))
    }

    /// The std.iter functions and the `iter()` methods of the containers. `Err` is the failure
    /// of a closure one of them called, which the call returns as its own (4.6, R1173).
    pub(crate) fn iter_call(&mut self, id: Id, args: &mut [Value]) -> R<Result<Value, Value>> {
        use Value::*;
        let size = |n: i128| -> R<usize> {
            if n < 1 {
                panic("value")
            } else {
                Ok(n as usize)
            }
        };
        Ok(Ok(match (id, &*args) {
            (STD_LIST_ITER, [List(xs)]) => items(xs.clone()),
            (STD_SLICES_ITER, [View(run)]) => items(run.elems().to_vec()),
            (STD_TEXT_ITER | STD_TEXT_CHARS, [Str(s)]) => {
                items(s.chars().map(Char).collect::<Vec<_>>())
            }
            (STD_SET_ITER, [Set(xs)]) => items(xs.iter().map(|k| k.0.clone())),
            (STD_DICT_ITER, [Dict(d)]) => items(d.keys().map(|k| k.0.clone())),
            (STD_COLLECTIONS_DEQUE_ITER, [Deque(xs, _)]) => items(xs.clone()),
            (STD_COLLECTIONS_SORTED_SET_ITER, [SortedSet(xs)]) => items(xs.clone()),
            (STD_COLLECTIONS_SORTED_DICT_ITER, [SortedMap(kv)]) => {
                items(kv.iter().map(|(k, _)| k.clone()))
            }
            (STD_ITER_COUNT, [Int(a), Int(s)]) => it(Pipe::Count(*a, *s)),
            (STD_ITER_REPEAT, [x, n]) => it(Pipe::Repeat(
                x.clone(),
                match n {
                    Data { fields, .. } => match fields.first() {
                        Some((_, Int(n))) => Some((*n).max(0)),
                        _ => None,
                    },
                    Int(n) => Some((*n).max(0)),
                    _ => None,
                },
            )),
            (STD_ITER_ONCE, [x]) => items([x.clone()]),
            (STD_PRELUDE_SET, [Iter(i)]) => Set(passed!(self.drain(&i.clone()))
                .into_iter()
                .map(Key)
                .collect()),
            (STD_PRELUDE_DICT, [Iter(i)]) => {
                let mut d = IndexMap::default();
                for kv in passed!(self.drain(&i.clone())) {
                    if let Tuple(mut kv) = kv
                        && let (Some(v), Some(k)) = (kv.pop(), kv.pop())
                    {
                        d.insert(Key(k), v);
                    }
                }
                Dict(d)
            }
            (STD_ITER_EMPTY, []) => items([]),
            (STD_ITERTOOLS_PERMUTATIONS, [List(xs), r]) => {
                let r = match unwrap_opt(r) {
                    Some(Int(r)) => *r,
                    _ => xs.len() as i128,
                };
                items(permutations(xs, r).into_iter().map(List))
            }
            (STD_ITERTOOLS_COMBINATIONS, [List(xs), Int(r)]) => {
                items(combinations(xs, *r, false).into_iter().map(List))
            }
            (STD_ITERTOOLS_COMBINATIONS_WITH_REPLACEMENT, [List(xs), Int(r)]) => {
                items(combinations(xs, *r, true).into_iter().map(List))
            }
            (STD_ITERTOOLS_PRODUCT, [List(a), List(b)]) => items(
                a.iter()
                    .flat_map(|x| b.iter().map(move |y| Tuple(vec![x.clone(), y.clone()]))),
            ),
            (STD_ITERTOOLS_PAIRWISE, [List(xs)]) => items(xs.windows(2).map(|w| Tuple(w.to_vec()))),
            (STD_ITERTOOLS_ACCUMULATE, [List(xs), f, init, ty @ ..]) => {
                let r = range_of(ty)?;
                let f = match unwrap_opt(f) {
                    Some(Closure(f)) => Some(f.clone()),
                    _ => None,
                };
                let init = unwrap_opt(init).cloned();
                let first = init.is_some();
                it(Pipe::Accumulate(
                    It(Rc::new(RefCell::new(Stage {
                        pipe: Pipe::Items(xs.iter().cloned().collect()),
                        cur: None,
                    }))),
                    f,
                    init,
                    first,
                    r,
                ))
            }
            (_, [Iter(i), rest @ ..]) => {
                let i = i.clone();
                match (id, rest) {
                    (STD_ITER_OPS_MAP, [Closure(f)]) => it(Pipe::Map(i, f.clone())),
                    (STD_ITER_OPS_FILTER, [Closure(f)]) => it(Pipe::Filter(i, f.clone())),
                    (STD_ITER_OPS_TAKE_WHILE, [Closure(f)]) => {
                        it(Pipe::TakeWhile(i, f.clone(), false))
                    }
                    (STD_ITER_OPS_DROP_WHILE, [Closure(f)]) => {
                        it(Pipe::DropWhile(i, f.clone(), true))
                    }
                    (STD_ITER_OPS_TAKE, [Int(n)]) => it(Pipe::Take(i, (*n).max(0))),
                    (STD_ITER_OPS_SKIP, [Int(n)]) => it(Pipe::Skip(i, (*n).max(0))),
                    (STD_ITER_OPS_STEP_BY, [Int(n)]) => {
                        it(Pipe::StepBy(i, size(*n)? as i128, true))
                    }
                    (STD_ITER_OPS_ZIP, [Iter(b)]) => it(Pipe::Zip(i, b.clone())),
                    (STD_ITER_OPS_ENUMERATE, []) => it(Pipe::Enumerate(i, 0)),
                    (STD_ITER_OPS_FLAT_MAP, [Closure(f)]) => {
                        it(Pipe::FlatMap(i, f.clone(), VecDeque::new()))
                    }
                    (STD_ITER_OPS_CHAIN, [Iter(b)]) => it(Pipe::Chain(i, b.clone())),
                    (STD_ITER_OPS_WINDOWS, [Int(n)]) => {
                        it(Pipe::Windows(i, size(*n)?, VecDeque::new()))
                    }
                    (STD_ITER_OPS_CHUNKS, [Int(n)]) => it(Pipe::Chunks(i, size(*n)?)),
                    (STD_ITER_OPS_NEXT, []) => opt(passed!(self.pull(&i))),
                    (STD_ITER_OPS_COLLECT, []) => List(passed!(self.drain(&i))),
                    (STD_ITER_OPS_FOLD, [init, Closure(f)]) => {
                        let mut acc = init.clone();
                        while let Some(x) = passed!(self.pull(&i)) {
                            acc = passed!(self.apply(f, vec![acc, x]));
                        }
                        acc
                    }
                    (STD_ITER_OPS_COUNT, []) => Int(passed!(self.drain(&i)).len() as i128),
                    (STD_ITER_OPS_ANY, [Closure(f)]) => loop {
                        match passed!(self.pull(&i)) {
                            Some(x) if truthy(passed!(self.apply(f, vec![x.clone()]))) => {
                                break Bool(true);
                            }
                            Some(_) => {}
                            None => break Bool(false),
                        }
                    },
                    (STD_ITER_OPS_ALL, [Closure(f)]) => loop {
                        match passed!(self.pull(&i)) {
                            Some(x) if !truthy(passed!(self.apply(f, vec![x.clone()]))) => {
                                break Bool(false);
                            }
                            Some(_) => {}
                            None => break Bool(true),
                        }
                    },
                    (STD_ITER_OPS_CONTAINS, [x]) => loop {
                        match passed!(self.pull(&i)) {
                            Some(y) if y == *x => break Bool(true),
                            Some(_) => {}
                            None => break Bool(false),
                        }
                    },
                    (STD_ITER_OPS_FIND, [Closure(f)]) => loop {
                        match passed!(self.pull(&i)) {
                            Some(x) if truthy(passed!(self.apply(f, vec![x.clone()]))) => {
                                break opt(Some(x));
                            }
                            Some(_) => {}
                            None => break opt(None),
                        }
                    },
                    // The first of equal extremes, as Python's.
                    (
                        STD_ITER_OPS_MIN
                        | STD_ITER_OPS_MAX
                        | STD_ITER_OPS_MIN_NONEMPTY
                        | STD_ITER_OPS_MAX_NONEMPTY,
                        [key],
                    ) => {
                        let key = key.clone();
                        let mut best: Option<(Value, Value)> = None;
                        while let Some(x) = passed!(self.pull(&i)) {
                            let k = passed!(self.key(&key, &x));
                            let o = best.as_ref().map(|(b, _)| cmp(&k, b));
                            let wins = match o {
                                None => true,
                                Some(o)
                                    if matches!(
                                        id,
                                        STD_ITER_OPS_MIN | STD_ITER_OPS_MIN_NONEMPTY
                                    ) =>
                                {
                                    o.is_lt()
                                }
                                Some(o) => o.is_gt(),
                            };
                            if wins {
                                best = Some((k, x));
                            }
                        }
                        match best {
                            // R658: an empty iterable with no `default`, as Python's `ValueError`.
                            None if matches!(
                                id,
                                STD_ITER_OPS_MIN_NONEMPTY | STD_ITER_OPS_MAX_NONEMPTY
                            ) =>
                            {
                                return panic("value");
                            }
                            Some((_, x))
                                if matches!(
                                    id,
                                    STD_ITER_OPS_MIN_NONEMPTY | STD_ITER_OPS_MAX_NONEMPTY
                                ) =>
                            {
                                x
                            }
                            b => opt(b.map(|(_, x)| x)),
                        }
                    }
                    (STD_ITER_OPS_SUM, []) => sum(passed!(self.drain(&i)), INT)?,
                    // An integer sum checked against its element type's range (#2939).
                    (STD_ITER_OPS_SUM, ty @ [Str(_)]) => {
                        let r = range_of(ty)?;
                        sum(passed!(self.drain(&i)), r)?
                    }
                    // The typed zero of an `f32` sum, for an empty input.
                    (STD_ITER_OPS_SUM, [zero]) => {
                        let xs = passed!(self.drain(&i));
                        if xs.is_empty() {
                            zero.clone()
                        } else {
                            sum(xs, INT)?
                        }
                    }
                    (STD_ITER_OPS_SUM_FLOAT, []) => sum_float(passed!(self.drain(&i))),
                    (STD_ITER_OPS_DONE, []) => {
                        let x = passed!(self.pull(&i));
                        let done = x.is_none();
                        i.0.borrow_mut().cur = x;
                        Bool(done)
                    }
                    (STD_ITER_OPS_CURRENT, []) => i.0.borrow_mut().cur.take().unwrap_or_default(),
                    _ => return bad_args(id),
                }
            }
            _ => return bad_args(id),
        }))
    }
}

/// `sum` in the reduction order of 9.3 (R382). Integers are summed exactly and then checked
/// against the element type's range `r` (3.4), so whether it overflows does not depend on the
/// order; a `bigint` sum is exact and never overflows (#3566).
fn sum(xs: Vec<Value>, r: Range) -> R<Value> {
    // An `f32` sum folds in binary32 (#2892 item 2); an empty one cannot tell its type here.
    if !xs.is_empty() && xs.iter().all(|x| matches!(x, Value::F32(_))) {
        let fs: Vec<f32> = xs
            .iter()
            .map(|x| match x {
                Value::F32(f) => *f,
                _ => 0.0,
            })
            .collect();
        return Ok(Value::F32(yan_rt::num::sum_f32(&fs)));
    }
    if !xs.is_empty() && xs.iter().all(|x| matches!(x, Value::U128(_))) {
        return xs
            .into_iter()
            .try_fold(Value::U128(0), |a, b| add(a, b, INT));
    }
    if !xs.is_empty() && xs.iter().all(|x| matches!(x, Value::BigInt(_))) {
        let bs = xs.iter().filter_map(|x| match x {
            Value::BigInt(b) => Some(b),
            _ => None,
        });
        return Ok(Value::BigInt(bs.sum()));
    }
    if xs.iter().all(|x| matches!(x, Value::Int(_))) {
        let ns = xs.iter().map(|x| match x {
            Value::Int(n) => *n,
            _ => 0,
        });
        // An `int128` total can pass `i128` midway and come back; the exact sum is a bigint.
        let t = ns.clone().try_fold(0i128, i128::checked_add).or_else(|| {
            i128::try_from(ns.map(num_bigint::BigInt::from).sum::<num_bigint::BigInt>()).ok()
        });
        return match t {
            Some(t) if (r.0..=r.1).contains(&t) => Ok(Value::Int(t)),
            _ => panic("overflow"),
        };
    }
    Ok(sum_float(xs))
}

/// The float `sum`; unlike [`sum`] it knows from the element type that an empty input is a float.
pub(crate) fn sum_float(xs: Vec<Value>) -> Value {
    let fs: Vec<f64> = xs
        .iter()
        .map(|x| match x {
            Value::Float(f) => *f,
            _ => 0.0,
        })
        .collect();
    Value::Float(yan_rt::num::sum_f64(&fs))
}

/// The ids `iter_call` handles.
pub(crate) const IDS: &[Id] = &[
    STD_COLLECTIONS_DEQUE_ITER,
    STD_COLLECTIONS_SORTED_DICT_ITER,
    STD_COLLECTIONS_SORTED_SET_ITER,
    STD_DICT_ITER,
    STD_ITER_COUNT,
    STD_ITER_EMPTY,
    STD_ITER_ONCE,
    STD_ITER_OPS_ALL,
    STD_ITER_OPS_ANY,
    STD_ITER_OPS_CHAIN,
    STD_ITER_OPS_CHUNKS,
    STD_ITER_OPS_COLLECT,
    STD_ITER_OPS_CONTAINS,
    STD_ITER_OPS_COUNT,
    STD_ITER_OPS_CURRENT,
    STD_ITER_OPS_DONE,
    STD_ITER_OPS_DROP_WHILE,
    STD_ITER_OPS_ENUMERATE,
    STD_ITER_OPS_FILTER,
    STD_ITER_OPS_FIND,
    STD_ITER_OPS_FLAT_MAP,
    STD_ITER_OPS_FOLD,
    STD_ITER_OPS_MAP,
    STD_ITER_OPS_MAX,
    STD_ITER_OPS_MAX_NONEMPTY,
    STD_ITER_OPS_MIN,
    STD_ITER_OPS_MIN_NONEMPTY,
    STD_ITER_OPS_NEXT,
    STD_ITER_OPS_SKIP,
    STD_ITER_OPS_STEP_BY,
    STD_ITER_OPS_SUM,
    STD_ITER_OPS_SUM_FLOAT,
    STD_ITER_OPS_TAKE,
    STD_ITER_OPS_TAKE_WHILE,
    STD_ITER_OPS_WINDOWS,
    STD_ITER_OPS_ZIP,
    STD_ITER_REPEAT,
    STD_ITERTOOLS_ACCUMULATE,
    STD_ITERTOOLS_COMBINATIONS,
    STD_ITERTOOLS_COMBINATIONS_WITH_REPLACEMENT,
    STD_ITERTOOLS_PAIRWISE,
    STD_ITERTOOLS_PERMUTATIONS,
    STD_ITERTOOLS_PRODUCT,
    STD_LIST_ITER,
    STD_PRELUDE_DICT,
    STD_PRELUDE_SET,
    STD_SET_ITER,
    STD_SLICES_ITER,
    STD_TEXT_CHARS,
    STD_TEXT_ITER,
];

#[cfg(test)]
mod tests {
    use super::*;

    fn ints(ns: &[i128]) -> Vec<Value> {
        ns.iter().map(|n| Value::Int(*n)).collect()
    }

    #[test]
    fn an_integer_sum_is_checked_against_its_element_type() {
        // #2939: a `uint64` total past `int` is a `uint64`; an `int8` total past `int8` is not.
        let u64r = range_of(&[Value::Str("u64".into())]).expect("an integer type");
        let total = u64::MAX as i128 - 1;
        assert_eq!(
            sum(ints(&[total - 1, 1]), u64r).ok(),
            Some(Value::Int(total))
        );
        let i8r = range_of(&[Value::Str("i8".into())]).expect("an integer type");
        assert_eq!(sum(ints(&[100, 27]), i8r).ok(), Some(Value::Int(127)));
        assert!(sum(ints(&[100, 28]), i8r).is_err());
        // An `int128` total that passes `i128` midway is exact.
        let i128r = range_of(&[Value::Str("i128".into())]).expect("an integer type");
        assert_eq!(
            sum(ints(&[i128::MAX, 1, -1]), i128r).ok(),
            Some(Value::Int(i128::MAX))
        );
        assert!(sum(ints(&[i128::MAX, 1]), i128r).is_err());
        assert_eq!(range_of(&[]).ok(), Some(INT));
    }

    #[test]
    fn a_bigint_sum_is_an_exact_bigint() {
        // #3566: it was summed as floats, so `sum([bigint(1), bigint(2)])` gave `0.0`.
        let big = |n: i128| Value::BigInt(num_bigint::BigInt::from(n));
        let xs = vec![big(i64::MAX.into()), big(i64::MAX.into()), big(3)];
        assert_eq!(sum(xs, INT).ok(), Some(big(2 * i128::from(i64::MAX) + 3)));
        assert_eq!(add(big(1), big(2), INT).ok(), Some(big(3)));
    }

    #[test]
    fn accumulate_adds_in_the_element_type() {
        let i8r = range_of(&[Value::Str("i8".into())]).expect("an integer type");
        assert_eq!(
            add(Value::Int(100), Value::Int(27), i8r).ok(),
            Some(Value::Int(127))
        );
        assert!(add(Value::Int(100), Value::Int(28), i8r).is_err());
        let u64r = range_of(&[Value::Str("u64".into())]).expect("an integer type");
        assert!(add(Value::Int(i64::MAX as i128), Value::Int(1), u64r).is_ok());
    }
}
