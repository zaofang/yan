//! `m[key k]` (RFC 0280): the value that a dict or a sorted dict holds under `k`, where it is.

use super::{Key, R, Value};
use crate::collections::find_key;

/// The value under `k`; `None` where `v` has no such key, or is no dict.
pub(crate) fn at<'v>(v: &'v Value, k: &Value) -> Option<&'v Value> {
    match v {
        Value::Dict(d) => d.get(&Key(k.clone())),
        Value::SortedMap(m) => find_key(m, k).ok().map(|i| &m[i].1),
        _ => None,
    }
}

/// Where the value under `k` is, which [`nth`] and [`nth_mut`] take.
pub(crate) fn position(v: &Value, k: &Value) -> Option<usize> {
    match v {
        Value::Dict(d) => d.get_index_of(&Key(k.clone())),
        Value::SortedMap(m) => find_key(m, k).ok(),
        _ => None,
    }
}

pub(crate) fn nth(v: &Value, i: usize) -> Option<&Value> {
    match v {
        Value::Dict(d) => d.get_index(i).map(|(_, v)| v),
        Value::SortedMap(m) => m.get(i).map(|(_, v)| v),
        _ => None,
    }
}

pub(crate) fn nth_mut(v: &mut Value, i: usize) -> Option<&mut Value> {
    match v {
        Value::Dict(d) => d.get_index_mut(i).map(|(_, v)| v),
        Value::SortedMap(m) => m.get_mut(i).map(|(_, v)| v),
        _ => None,
    }
}

/// The panic of `index` for a key that `v` lacks, shown as its static type `ty` says (R884).
pub(crate) fn missing<T>(v: &Value, k: &Value, ty: &str) -> R<T> {
    match v {
        Value::Dict(_) => crate::missing_key_panic(k, ty, false),
        Value::SortedMap(_) => crate::missing_key_panic(k, ty, true),
        v => crate::unsupported(format!("an entry of {v:?}")),
    }
}

/// Whether a dict or a sorted dict finds one entry under `a` and under `b`. A sorted dict takes float keys,
/// by `total_cmp`, where a NaN is a NaN; no other key's equality differs from its order.
pub(crate) fn same_key(a: &Value, b: &Value) -> bool {
    crate::order::order(a, b).map_or_else(|_| a == b, |o| o.is_eq())
}
