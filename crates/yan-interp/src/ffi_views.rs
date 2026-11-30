//! `View` and `MutView` arguments of extern calls (12.5): each list crosses in the Yan slot words
//! native code keeps it in, through the one `yan_rt::ffi::views::call` both backends use.
//! Interim, #1524 item 2: deleted at L4 with `yan_rt::ffi::views`.

use yan_rt::ffi::views::{CScalar, Elem, Plan};
use yan_rt::ffi::{FLOATS, INTS};

use crate::ptr::PtrVal;
use crate::{R, Value, panic, unsupported};

/// Calls `e` with `views`, each an integer slot and the index of its `List` in `args`; a
/// `MutView`'s list in `args` is rewritten from the elements C left.
pub(crate) fn call(
    e: &yan_mir::ffi::ExternFn,
    plan: &Plan,
    check: i64,
    ints: [i64; INTS],
    floats: [f64; FLOATS],
    views: &[(usize, usize)],
    args: &mut [Value],
) -> R<i64> {
    let mut owned: Vec<Vec<u64>> = Vec::new();
    let mut order = Vec::new();
    for (slot, elem, mutable) in plan.views() {
        let Some(&(_, at)) = views.iter().find(|(s, _)| *s == slot) else {
            return unsupported(format!("a view argument of `{}`", e.symbol));
        };
        let Value::List(xs) = &args[at] else {
            return unsupported(format!("a view argument of `{}`", e.symbol));
        };
        let mut words = Vec::with_capacity(xs.len() * elem.words);
        for x in xs {
            words.extend(to_words(elem, x).ok_or_else(|| {
                crate::Stop::Unsupported(format!("a view element of `{}`", e.symbol))
            })?);
        }
        owned.push(words);
        order.push((at, elem, mutable));
    }
    let mut data: Vec<&mut [u64]> = owned.iter_mut().map(|w| &mut w[..]).collect();
    let r = yan_rt::ffi::views::call(
        &e.link,
        &e.symbol,
        e.kind(),
        check,
        plan,
        ints,
        floats,
        &mut data,
    )
    .map_err(crate::Stop::Unsupported)?;
    let r = match r {
        Ok(r) => r,
        Err(refused) => return panic(refused.kind()),
    };
    for ((at, elem, mutable), words) in order.into_iter().zip(owned) {
        if !mutable {
            continue;
        }
        let Value::List(xs) = &mut args[at] else {
            unreachable!("a view argument was checked to be a list")
        };
        for (x, w) in xs.iter_mut().zip(words.chunks_exact(elem.words.max(1))) {
            from_words(elem, x, w);
        }
    }
    Ok(r)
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

/// The Yan slot words of one element, as native code keeps it: an integer sign- or
/// zero-extended, an `f64` by its bits, a pointer as its address and then its provenance.
fn to_words(elem: &Elem, x: &Value) -> Option<Vec<u64>> {
    let mut w = vec![0u64; elem.words];
    for f in &elem.fields {
        match (f.c, leaf(x, &f.path)?) {
            (CScalar::Int { .. }, Value::Int(n)) => w[f.word] = *n as u64,
            (CScalar::F64, Value::Float(x)) => w[f.word] = x.to_bits(),
            (CScalar::Ptr, Value::Ptr(p)) => {
                w[f.word] = p.addr;
                w[f.word + 1] = p.prov.map_or(0, |p| u64::from(p) + 1);
            }
            _ => return None,
        }
    }
    Some(w)
}

/// Writes the words of one element C may have changed back into `x`.
fn from_words(elem: &Elem, x: &mut Value, w: &[u64]) {
    for f in &elem.fields {
        let Some(v) = leaf_mut(x, &f.path) else {
            continue;
        };
        *v = match f.c {
            CScalar::Int {
                bytes: 8,
                signed: false,
            } => Value::Int(i128::from(w[f.word])),
            CScalar::Int { .. } => Value::Int(i128::from(w[f.word] as i64)),
            CScalar::F64 => Value::Float(f64::from_bits(w[f.word])),
            CScalar::Ptr => Value::Ptr(PtrVal {
                addr: w[f.word],
                prov: w[f.word + 1].checked_sub(1).map(|p| p as u32),
            }),
        };
    }
}
