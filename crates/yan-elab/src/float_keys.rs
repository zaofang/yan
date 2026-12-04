//! A float is never a `dict` key or `set` element (7.7, R344): floats implement `Eq` by IEEE
//! 754 `==`, under which a NaN is unequal to itself (clause 5.11), and no `Hash`, so a hashed
//! container keyed by them could not find a NaN and backends would disagree on how many NaN
//! keys it holds (#2892 item 1). A type with a float component is not `Hash` either (tuples by
//! their elements, `@derive(Hash)` by its fields, E282). This module is the one check, used
//! wherever a `dict` or `set` type is formed: annotations, signatures and fields (through
//! [`crate::tybounds`]), literals and comprehensions, and the type a generic call returns.

use std::collections::HashSet;

use yan_diag::Span;

use crate::ty::Ty;
use crate::{Cx, Globals};

/// Whether a value of `t` holds a float anywhere: the scalar itself, an element, a field of a
/// record or of a sum's variant, or a type argument a generic record or sum stores.
pub(crate) fn holds_float(g: &Globals, t: &Ty) -> bool {
    holds(g, t, &mut HashSet::new())
}

fn holds(g: &Globals, t: &Ty, seen: &mut HashSet<String>) -> bool {
    match t {
        t if t.is_float() => true,
        Ty::List(e) | Ty::Set(e) | Ty::Option(e) | Ty::Array(_, e) => holds(g, e, seen),
        Ty::Dict(k, v) | Ty::Result(k, v) => holds(g, k, seen) || holds(g, v, seen),
        Ty::Tuple(ts) | Ty::Union(ts) | Ty::Coll(_, ts) => ts.iter().any(|t| holds(g, t, seen)),
        Ty::Data(n) => fields(g, n, &[], seen),
        Ty::Inst(n, args) => {
            let ps = g.type_params.get(n).into_iter().flatten().cloned();
            let map: Vec<(String, Ty)> = ps.zip(args.iter().cloned()).collect();
            fields(g, n, &map, seen)
        }
        _ => false,
    }
}

/// Whether a field of record or sum `n`, with `map` substituted, holds a float.
fn fields(g: &Globals, n: &str, map: &[(String, Ty)], seen: &mut HashSet<String>) -> bool {
    let key = if map.is_empty() {
        n.to_owned()
    } else {
        let args: Vec<String> = map.iter().map(|(_, t)| t.to_string()).collect();
        format!("{n}[{}]", args.join(", "))
    };
    if !seen.insert(key) {
        return false;
    }
    let record = g.records.get(n).into_iter().flatten();
    let variants = g.sums.get(n).into_iter().flatten().flat_map(|(_, fs)| fs);
    record
        .chain(variants)
        .any(|f| holds(g, &f.ty.subst(map), seen))
}

/// Each `dict` key type and `set` element type inside `t` that holds a float, outermost first.
/// A record or sum named in `t` is not entered: its fields are checked where it is declared.
pub(crate) fn offenders(g: &Globals, t: &Ty) -> Vec<Ty> {
    let mut out = Vec::new();
    walk(g, t, &mut out);
    out
}

fn walk(g: &Globals, t: &Ty, out: &mut Vec<Ty>) {
    match t {
        Ty::Dict(k, v) => {
            if holds_float(g, k) {
                out.push((**k).clone());
            }
            walk(g, k, out);
            walk(g, v, out);
        }
        Ty::Set(e) => {
            if holds_float(g, e) {
                out.push((**e).clone());
            }
            walk(g, e, out);
        }
        Ty::List(e) | Ty::Option(e) | Ty::Array(_, e) => walk(g, e, out),
        Ty::Result(a, b) => {
            walk(g, a, out);
            walk(g, b, out);
        }
        Ty::Tuple(ts) | Ty::Union(ts) | Ty::Coll(_, ts) | Ty::Inst(_, ts) => {
            ts.iter().for_each(|t| walk(g, t, out))
        }
        Ty::Fn(_, ps, r) => {
            ps.iter().for_each(|t| walk(g, t, out));
            walk(g, r, out);
        }
        _ => {}
    }
}

/// E221 at `at` for each `dict` key or `set` element type inside `t` that holds a float, with a
/// note naming the containers that do take floats. A type both written and built on one line
/// (`d: dict[float, int] = {}`) is reported once. Returns whether `t` has such a type.
pub(crate) fn check(g: &Globals, t: &Ty, at: Span, item: &str, cx: &mut Cx) -> bool {
    let bad = offenders(g, t);
    for k in &bad {
        let k = if cx.yn { k.yn() } else { k.to_string() };
        let message = yan_diag::message("E221", &[("t", &k), ("b", "Hash")]);
        let note = yan_diag::message("E221.note_float_key", &[]);
        let said = cx.diags.iter().any(|d| {
            d.code == "E221"
                && d.item == item
                && d.span.line == at.line
                && d.message == message
                && d.notes.contains(&note)
        });
        if said {
            continue;
        }
        cx.err("E221", at, item, message);
        if let Some(d) = cx.diags.last_mut() {
            d.notes.push(note);
        }
    }
    !bad.is_empty()
}
