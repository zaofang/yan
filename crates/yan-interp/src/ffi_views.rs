//! `View` and `MutView` arguments of extern calls (12.5): the values of each run become scalar
//! words, which `yan_rt::ffi::views::call` lays out as a C array for the call.

use yan_rt::ffi::INTS;
use yan_rt::ffi::views::{CScalar, Elem, Plan, Refused};

use crate::ptr::PtrVal;
use crate::{R, Value, unsupported};

/// Makes the call `run` of `symbol`, which takes the integer registers, with `views`, each an
/// integer slot and the view there; the run a `MutView` borrows in `stack` is rewritten from the
/// elements C left.
pub(crate) fn call<T>(
    symbol: &str,
    plan: &Plan,
    ints: [i64; INTS],
    views: &[(usize, &Value)],
    stack: &mut [Value],
    run: impl FnOnce([i64; INTS]) -> Result<T, String>,
) -> R<Result<T, Refused>> {
    let mut owned: Vec<Vec<u64>> = Vec::new();
    let mut order = Vec::new();
    for (slot, elem, mutable) in plan.views() {
        let view = views.iter().find(|(s, _)| *s == slot).map(|(_, v)| *v);
        let xs = match view {
            Some(Value::View(run)) => run.elems(),
            Some(&Value::MutView { at, start, len }) => run_of(stack, at, start, len)?,
            _ => return unsupported(format!("a view argument of `{}`", symbol)),
        };
        let mut words = Vec::with_capacity(xs.len() * elem.words);
        for x in xs {
            words.extend(to_words(elem, x).ok_or_else(|| {
                crate::Stop::Unsupported(format!("a view element of `{}`", symbol))
            })?);
        }
        owned.push(words);
        order.push((view, elem, mutable));
    }
    let mut data: Vec<&mut [u64]> = owned.iter_mut().map(|w| &mut w[..]).collect();
    let r = yan_rt::ffi::views::call(symbol, plan, ints, &mut data, run);
    let r = match r.map_err(crate::Stop::Unsupported)? {
        Ok(r) => r,
        Err(refused) => return Ok(Err(refused)),
    };
    for ((view, elem, mutable), words) in order.into_iter().zip(owned) {
        let Some(&Value::MutView { at, start, len }) = view.filter(|_| mutable) else {
            continue;
        };
        let xs = run_of(stack, at, start, len)?;
        for (x, w) in xs.iter_mut().zip(words.chunks_exact(elem.words.max(1))) {
            from_words(elem, x, w);
        }
    }
    Ok(Ok(r))
}

/// The `len` elements from `start` of the list in slot `at`, the place a `MutView` borrows.
fn run_of(stack: &mut [Value], at: usize, start: usize, len: usize) -> R<&mut [Value]> {
    match stack.get_mut(at) {
        Some(Value::List(xs)) => Ok(&mut xs[start..start + len]),
        v => unsupported(format!("a `MutView` whose list is gone: {v:?}")),
    }
}

/// The leaf of `v` that `path` names through record fields.
fn leaf<'v>(v: &'v Value, path: &[String]) -> Option<&'v Value> {
    path.iter().try_fold(v, |v, f| match v {
        Value::Data { fields, .. } => fields.iter().find(|(n, _)| **n == **f).map(|(_, x)| x),
        _ => None,
    })
}

fn leaf_mut<'v>(v: &'v mut Value, path: &[String]) -> Option<&'v mut Value> {
    path.iter().try_fold(v, |v, f| match v {
        Value::Data { fields, .. } => fields.iter_mut().find(|(n, _)| **n == **f).map(|(_, x)| x),
        _ => None,
    })
}

/// The scalar words of one element: an integer sign- or
/// zero-extended, an `f64` by its bits, a pointer as its address.
pub(crate) fn to_words(elem: &Elem, x: &Value) -> Option<Vec<u64>> {
    let mut w = vec![0u64; elem.words];
    for f in &elem.fields {
        match (f.c, leaf(x, &f.path)?) {
            (CScalar::Int { .. }, Value::Int(n)) => w[f.word] = *n as u64,
            (CScalar::Bool, Value::Bool(b)) => w[f.word] = u64::from(*b),
            (CScalar::F64, Value::Float(x)) => w[f.word] = x.to_bits(),
            (CScalar::Ptr, Value::Ptr(p)) => w[f.word] = p.addr,
            _ => return None,
        }
    }
    Some(w)
}

/// Writes the words of one element C may have changed back into `x`. A pointer that C changed
/// loses its provenance (6.6).
fn from_words(elem: &Elem, x: &mut Value, w: &[u64]) {
    for f in &elem.fields {
        let Some(v) = leaf_mut(x, &f.path) else {
            continue;
        };
        match f.c {
            CScalar::Ptr if matches!(v, Value::Ptr(p) if p.addr == w[f.word]) => {}
            c => *v = word_value(c, w[f.word]),
        }
    }
}

/// The value of the scalar `c` in the word `w`. A pointer from C has no provenance.
pub(crate) fn word_value(c: CScalar, w: u64) -> Value {
    match c {
        CScalar::Int {
            bytes: 8,
            signed: false,
        } => Value::Int(i128::from(w)),
        CScalar::Int { .. } => Value::Int(i128::from(w as i64)),
        CScalar::Bool => Value::Bool(w != 0),
        CScalar::F64 => Value::Float(f64::from_bits(w)),
        CScalar::Ptr => Value::Ptr(PtrVal {
            addr: w,
            prov: None,
        }),
    }
}
