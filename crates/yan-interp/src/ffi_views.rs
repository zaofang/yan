//! `View` and `MutView` arguments of extern calls (12.5): the values of each run become scalar
//! words, which `yan_rt::ffi::views::call` lays out as a C array for the call.

use yan_core::facts::UNNAMED;
use yan_rt::ffi::INTS;
use yan_rt::ffi::views::{CScalar, Elem, Field, Plan, Refused};

use crate::mutview::Lists;
use crate::ptr::PtrVal;
use crate::{R, Value, unsupported};

/// Makes the call `run` of `symbol`, which takes the integer registers, with `views`, each an
/// integer slot and the view there; the run a `MutView` borrows in `lists` is rewritten from the
/// elements C left.
pub(crate) fn call<T>(
    symbol: &str,
    plan: &Plan,
    ints: [i64; INTS],
    views: &[(usize, &Value)],
    lists: &mut Lists<'_>,
    run: impl FnOnce([i64; INTS]) -> Result<T, String>,
) -> R<Result<T, Refused>> {
    let mut owned: Vec<Vec<u64>> = Vec::new();
    let mut order = Vec::new();
    for (slot, elem, mutable) in plan.views() {
        let view = views.iter().find(|(s, _)| *s == slot).map(|(_, v)| *v);
        let xs = match view {
            Some(Value::View(run)) => run.elems().into(),
            Some(Value::MutView(m)) => m.run(lists.stack, lists.mutexes)?,
            _ => return unsupported(format!("a view argument of `{}`", symbol)),
        };
        let mut words = Vec::with_capacity(xs.len() * elem.words);
        for x in xs.iter() {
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
        let Some(Value::MutView(m)) = view.filter(|_| mutable) else {
            continue;
        };
        let mut xs = m.run_mut(lists.again())?;
        for (k, w) in (0..m.len).zip(words.chunks_exact(elem.words.max(1))) {
            let mut x = xs.take(k);
            from_words(elem, &mut x, w);
            xs.set(k, x);
        }
    }
    Ok(Ok(r))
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
            (CScalar::Int { .. }, v) if !f.variants.is_empty() => {
                w[f.word] = enum_int(&f.variants, v)? as u64;
            }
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
            _ => *v = word_value(f, w[f.word]),
        }
    }
}

/// The integer that the C enum `v` is, whose variants stand for 0 and up (12.3).
pub(crate) fn enum_int(variants: &[String], v: &Value) -> Option<i128> {
    match v {
        Value::Data { name, fields } if **name == *UNNAMED => match fields.first() {
            Some((_, Value::Int(n))) => Some(*n),
            _ => None,
        },
        Value::Data { name, .. } => {
            (variants.iter().position(|v| **v == **name)).and_then(|k| k.try_into().ok())
        }
        _ => None,
    }
}

/// The C enum that the integer `n` is.
pub(crate) fn enum_value(variants: &[String], n: i128) -> Value {
    match usize::try_from(n).ok().and_then(|k| variants.get(k)) {
        Some(v) => Value::Data {
            name: v.as_str().into(),
            fields: Vec::new(),
        },
        None => Value::Data {
            name: UNNAMED.into(),
            fields: vec![("value".into(), Value::Int(n))],
        },
    }
}

/// The value of the scalar `f` in the word `w`. A pointer from C has no provenance.
pub(crate) fn word_value(f: &Field, w: u64) -> Value {
    let v = scalar_value(f.c, w);
    match v {
        Value::Int(n) if !f.variants.is_empty() => enum_value(&f.variants, n),
        v => v,
    }
}

fn scalar_value(c: CScalar, w: u64) -> Value {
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
