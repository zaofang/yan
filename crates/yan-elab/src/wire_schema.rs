//! A codec call written with its schema literal, `json.parse[T](s, "{..}")` or
//! `csv.dump[T](rows, ",", "{..}")`: what raise prints for a typed call with no `WireCall` mark.
//! The literal is read only when it describes `T`: the same shape as the schema elaboration
//! writes for `T`, differing only in wire names and item options (R874 to R887). Wire names
//! must still be distinct, as `@wire` requires (E331).

use serde_json::Value as J;
use yan_hir as j;

use crate::{Globals, csvwire, jsonwire, ty::Ty};

/// `args` without a trailing schema literal, and the literal, when `args` has `n` arguments
/// before one.
pub(crate) fn split(args: &[j::Arg], n: usize) -> Option<(&[j::Arg], &str)> {
    let (last, rest) = args.split_last()?;
    if rest.len() != n || last.name.is_some() {
        return None;
    }
    match &last.kind {
        j::ArgKind::Expr(j::Expr {
            kind: j::ExprKind::Lit(j::Lit::Str { prefix, value }),
            ..
        }) if prefix.is_empty() => Some((rest, value)),
        _ => None,
    }
}

/// Why `written` is not a json schema of `t`, if it is not.
pub(crate) fn check_json(g: &Globals, t: &Ty, written: &str) -> Result<(), String> {
    let want = jsonwire::plain(g, t).ok_or_else(|| describes(t))?;
    check(want, written, t)
}

/// Why `written` is not a csv schema of row type `t`, if it is not.
pub(crate) fn check_csv(g: &Globals, t: &Ty, written: &str) -> Result<(), String> {
    let want = csvwire::plain(g, t)?;
    check(want, written, t)
}

fn describes(t: &Ty) -> String {
    yan_diag::message("E201.schema_describes", &[("t", &t.to_string())])
}

fn check(want: J, written: &str, t: &Ty) -> Result<(), String> {
    let mut got: J = serde_json::from_str(written).map_err(|_| describes(t))?;
    distinct(&got).map_err(|n| {
        yan_diag::message(
            "E201.schema_wire_names",
            &[("t", &t.to_string()), ("n", &n)],
        )
    })?;
    strip(&mut got, false);
    if got == want {
        Ok(())
    } else {
        Err(describes(t))
    }
}

/// Removes the wire names (`w`) and item options (`tag`, `unk`) a written schema may carry. The
/// keys of the `defs` map are type names, so they are kept.
fn strip(v: &mut J, defs_map: bool) {
    match v {
        J::Object(m) => {
            if !defs_map {
                m.remove("w");
                m.remove("tag");
                m.remove("unk");
            }
            for (k, x) in m.iter_mut() {
                strip(x, !defs_map && k == "defs");
            }
        }
        J::Array(xs) => xs.iter_mut().for_each(|x| strip(x, false)),
        _ => {}
    }
}

/// The first wire name a record, variant or sum uses twice, or a json tag a variant field
/// also uses.
fn distinct(v: &J) -> Result<(), String> {
    let wire = |x: &J| {
        x.get("w")
            .or_else(|| x.get("n"))
            .and_then(J::as_str)
            .map(str::to_owned)
    };
    let once = |xs: &[J], also: Option<&str>| -> Result<(), String> {
        let mut seen: Vec<String> = also.into_iter().map(str::to_owned).collect();
        for n in xs.iter().filter_map(wire) {
            if seen.contains(&n) {
                return Err(n);
            }
            seen.push(n);
        }
        Ok(())
    };
    match v {
        J::Object(m) => {
            if let Some(J::Array(fs)) = m.get("rec") {
                once(fs, None)?;
            }
            if let Some(J::Array(vs)) = m.get("sum") {
                once(vs, None)?;
                let tag = m.get("tag").and_then(J::as_str).unwrap_or("tag");
                for fs in vs.iter().filter_map(|x| x.get("fs")?.as_array()) {
                    once(fs, Some(tag))?;
                }
            }
            if let Some(J::Array(es)) = m.get("enum") {
                once(es, None)?;
            }
            m.values().try_for_each(distinct)
        }
        J::Array(xs) => xs.iter().try_for_each(distinct),
        _ => Ok(()),
    }
}

#[cfg(test)]
mod selftest {
    use super::*;

    #[test]
    fn strip_keeps_type_names_in_defs() {
        let mut v: J = serde_json::from_str(
            r#"{"defs":{"w":{"rec":[{"n":"a","t":"int","w":"x"}],"unk":true}},"root":{"named":"w"}}"#,
        )
        .unwrap();
        strip(&mut v, false);
        assert_eq!(
            v.to_string(),
            r#"{"defs":{"w":{"rec":[{"n":"a","t":"int"}]}},"root":{"named":"w"}}"#
        );
    }

    #[test]
    fn a_wire_name_used_twice_is_found() {
        let v: J = serde_json::from_str(
            r#"{"def":{"rec":[{"n":"a","t":"int","w":"x"},{"n":"x","t":"int"}]},"root":"R"}"#,
        )
        .unwrap();
        assert_eq!(distinct(&v), Err("x".into()));
        let tag: J =
            serde_json::from_str(r#"{"sum":[{"n":"A","fs":[{"n":"k","t":"int"}]}],"tag":"k"}"#)
                .unwrap();
        assert_eq!(distinct(&tag), Err("k".into()));
    }
}
