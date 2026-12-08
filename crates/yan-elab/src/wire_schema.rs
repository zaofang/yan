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

/// The validated json schema of `t`, or why the literal does not describe it.
pub(crate) fn check_json(g: &Globals, t: &Ty, written: &str) -> Result<String, String> {
    let want = jsonwire::plain(g, t).ok_or_else(|| describes(t))?;
    check(want, written, t)
}

/// The validated csv schema of row type `t`, or why the literal does not describe it.
pub(crate) fn check_csv(g: &Globals, t: &Ty, written: &str) -> Result<String, String> {
    let want = csvwire::plain(g, t)?;
    check(want, written, t)
}

fn describes(t: &Ty) -> String {
    yan_diag::message("E201.schema_describes", &[("t", &t.to_string())])
}

fn check(want: J, written: &str, t: &Ty) -> Result<String, String> {
    // Match the native parser's syntax, depth and duplicate key rules before canonicalizing.
    yan_rt::json::parse(written, 128).map_err(|_| describes(t))?;
    let got: J = serde_json::from_str(written).map_err(|_| describes(t))?;
    let mut shape = got.clone();
    if !strip_metadata(&mut shape) || shape != want {
        return Err(describes(t));
    }
    distinct(&got).map_err(|n| {
        yan_diag::message(
            "E201.schema_wire_names",
            &[("t", &t.to_string()), ("n", &n)],
        )
    })?;
    Ok(got.to_string())
}

/// Strip metadata only where schema generation can put it. Type expressions (except CSV
/// enum entries), defaults and envelopes must match exactly: native codecs dispatch on the
/// first member of a type expression, so accepting an extra key can change its layout.
fn strip_metadata(sc: &mut J) -> bool {
    if let Some(defs) = sc.get_mut("defs").and_then(J::as_object_mut) {
        defs.values_mut().all(|def| strip_def(def, false))
    } else if let Some(def) = sc.get_mut("def") {
        strip_def(def, true)
    } else {
        false
    }
}

fn take_option(v: &mut J, key: &str, valid: fn(&J) -> bool) -> bool {
    let Some(m) = v.as_object_mut() else {
        return false;
    };
    m.remove(key).as_ref().is_none_or(valid)
}

fn strip_def(def: &mut J, csv: bool) -> bool {
    if !take_option(def, "unk", J::is_boolean) {
        return false;
    }
    if let Some(fs) = def.get_mut("rec") {
        strip_fields(fs, csv)
    } else {
        take_option(def, "tag", J::is_string)
            && def.get_mut("sum").is_some_and(|vs| {
                strip_entries(vs, |v| {
                    v.get_mut("fs").is_some_and(|fs| strip_fields(fs, csv))
                })
            })
    }
}

fn strip_fields(fs: &mut J, csv: bool) -> bool {
    strip_entries(fs, |f| !csv || f.get_mut("t").is_some_and(strip_cell))
}

fn strip_cell(t: &mut J) -> bool {
    if let Some(inner) = t.get_mut("opt") {
        strip_cell(inner)
    } else if let Some(es) = t.get_mut("enum") {
        strip_entries(es, |_| true)
    } else {
        true
    }
}

fn strip_entries(v: &mut J, mut strip_children: impl FnMut(&mut J) -> bool) -> bool {
    v.as_array_mut().is_some_and(|xs| {
        xs.iter_mut()
            .all(|x| take_option(x, "w", J::is_string) && strip_children(x))
    })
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
    fn stripping_metadata_keeps_type_names_in_defs() {
        let mut v: J = serde_json::from_str(
            r#"{"defs":{"w":{"rec":[{"n":"a","t":"int","w":"x"}],"unk":true}},"root":{"named":"w"}}"#,
        )
        .unwrap();
        assert!(strip_metadata(&mut v));
        assert_eq!(
            v.to_string(),
            r#"{"defs":{"w":{"rec":[{"n":"a","t":"int"}]}},"root":{"named":"w"}}"#
        );
    }

    #[test]
    fn rejects_options_outside_their_schema_locations() {
        let ty = Ty::Int;
        for (plain, written) in [
            (
                r#"{"root":{"named":"R"},"defs":{"R":{"rec":[]}}}"#,
                r#"{"root":{"named":"R","w":"renamed"},"defs":{"R":{"rec":[]}}}"#,
            ),
            (
                r#"{"root":"R","def":{"rec":[{"n":"a","t":{"opt":"int"}}]}}"#,
                r#"{"root":"R","def":{"rec":[{"n":"a","t":{"opt":"int","unk":true}}]}}"#,
            ),
            (
                r#"{"root":"R","def":{"rec":[]}}"#,
                r#"{"root":"R","def":{"rec":[],"tag":"kind"}}"#,
            ),
        ] {
            assert!(check(serde_json::from_str(plain).unwrap(), written, &ty).is_err());
        }
    }

    #[test]
    fn rejects_duplicate_schema_members_before_canonicalizing() {
        let plain = serde_json::json!({"root": "int", "defs": {}});
        let written = r#"{"root":"str","root":"int","defs":{}}"#;
        assert!(check(plain, written, &Ty::Int).is_err());
    }

    #[test]
    fn canonical_schema_keeps_valid_wire_options() {
        let plain = r#"{"root":"R","def":{"sum":[{"n":"A","fs":[{"n":"c","t":{"opt":{"enum":[{"n":"Red"}]}}}]}]}}"#;
        let written = r#"{"root":"R","def":{"sum":[{"n":"A","w":"a","fs":[{"n":"c","t":{"opt":{"enum":[{"n":"Red","w":"r"}]}},"w":"color"}]}],"tag":"kind","unk":true}}"#;
        let canonical = check(serde_json::from_str(plain).unwrap(), written, &Ty::Int).unwrap();
        assert_eq!(
            serde_json::from_str::<J>(&canonical).unwrap(),
            serde_json::from_str::<J>(written).unwrap(),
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
