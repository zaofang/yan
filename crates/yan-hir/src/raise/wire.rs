//! The `json` and `csv` codec calls and the item-level `@wire(...)` (17.3, 17.4). Elaboration
//! lowers `json.parse[T](s)` to a call carrying `T`'s schema literal and folds `@wire` into those
//! literals. A `WireCall` mark prints the typed call back while the schema's root is `T`; a
//! `Wire` mark prints the decorator back while its keys name the item's fields or variants.
//! Without a mark the call prints with its schema literal written out, `json.parse[T](s, "..")`,
//! which elaboration reads, so a raise without marks loads.

use super::*;
use yan_surface::WireArg;

impl Marks<'_> {
    /// The path of call `c` and its `WireCall` mark: whether `[T]` and a delimiter were written.
    fn call_wire(&self, c: &y::Call) -> Option<(Vec<u32>, bool, bool)> {
        let p = self
            .paths
            .get(&(c as *const y::Call))
            .filter(|_| self.sourced)?;
        self.trivia.at(&self.key, p).iter().find_map(|t| match t {
            Trivia::Mark(Mark::WireCall { typed, delimiter }) => {
                Some((p.clone(), *typed, *delimiter))
            }
            _ => None,
        })
    }
}

impl Fold<'_> {
    /// A `std.json` or `std.csv` `parse` or `dump` call: its typed form from a `WireCall` mark,
    /// else the form with the schema literal written out. `None` for any other call.
    pub(super) fn marked_wire(&mut self, c: &y::Call) -> R<Option<Expr>> {
        let p = c.path.join(".");
        let (module, op, n) = match p.as_str() {
            "std.json.parse" => ("json", "parse", 2),
            "std.json.dump" => ("json", "dump", 2),
            "std.csv.parse" => ("csv", "parse", 3),
            "std.csv.dump" => ("csv", "dump", 3),
            _ => return Ok(None),
        };
        let vals = self.values(c);
        let schema = match vals.last() {
            Some(y::Atom::Lit(y::Literal::Str(s), _)) if vals.len() == n => s.clone(),
            _ => return Ok(None),
        };
        let t = match c.targs.as_slice() {
            [y::TArg::Type(t)] => Some(t),
            _ => None,
        };
        let written = t.and_then(type_expr);
        let f = |t: Option<Expr>| {
            let f = attr(name(module), op);
            match t {
                Some(t) => e(ExprKind::Index(Box::new(f), Box::new(t))),
                None => f,
            }
        };
        if let Some((m, typed, delimiter)) = self.marks.call_wire(c) {
            let root = t.and_then(|t| {
                if module == "json" {
                    json_root(t)
                } else {
                    csv_root(t)
                }
            });
            let default_delim =
                |a: &y::Atom| matches!(a, y::Atom::Lit(y::Literal::Str(d), _) if d == ",");
            let ok = written.is_some()
                && root.is_some_and(|r| schema.ends_with(&format!(",\"root\":{r}}}")))
                && (typed || op == "dump")
                && (module == "json" || delimiter || default_delim(vals[1]));
            if ok {
                self.marks.accept(m);
                let mut args = vec![arg(self.atom(vals[0])?)];
                if module == "csv" && delimiter {
                    args.push(arg(self.atom(vals[1])?));
                }
                return Ok(Some(call(f(written.filter(|_| typed)), args)));
            }
            self.marks.refuse(m);
        }
        let Some(written) = written else {
            return no("a codec call whose type argument has no Yan Agent spelling");
        };
        let args = vals[..n]
            .iter()
            .map(|a| self.atom(a).map(arg))
            .collect::<R<_>>()?;
        Ok(Some(call(f(Some(written)), args)))
    }
}

/// The `@wire(...)` decorators of an item from its `Wire` marks, each printed while its keys
/// name a field (a record) or a variant or variant field (a sum) and `tag` is on a sum.
pub(super) fn decorators(marks: &Marks, kind: &ItemKind) -> Vec<Decorator> {
    let wires = marks.root(|m| match m {
        Mark::Wire(args) => Some(args.clone()),
        _ => None,
    });
    let (names, sum): (Vec<&str>, bool) = match kind {
        ItemKind::Record(r) => (r.fields.iter().map(|f| f.name.as_str()).collect(), false),
        ItemKind::Type(TypeDef {
            rhs: TypeRhs::Sum(vs),
            ..
        }) => (
            vs.iter()
                .flat_map(|v| {
                    std::iter::once(v.name.as_str()).chain(v.fields.iter().map(|f| f.name.as_str()))
                })
                .collect(),
            true,
        ),
        _ => return Vec::new(),
    };
    let valid = |a: &WireArg| match a {
        WireArg::Names(ks) => ks.iter().all(|(k, _, _)| names.contains(&k.as_str())),
        WireArg::Tag(_) => sum,
        WireArg::Unknown(_) => true,
    };
    wires
        .into_iter()
        .filter(|args| args.iter().all(valid))
        .map(|args| Decorator {
            span: AT,
            path: vec!["wire".into()],
            args: Some(args.iter().map(wire_arg).collect()),
        })
        .collect()
}

fn str_lit(s: &str) -> Expr {
    e(ExprKind::Lit(Lit::Str {
        prefix: String::new(),
        value: s.to_owned(),
    }))
}

fn wire_arg(a: &WireArg) -> Arg {
    let (n, x) = match a {
        WireArg::Names(ks) => (
            "names",
            e(ExprKind::Dict(
                ks.iter()
                    .map(|(k, w, named)| (if *named { name(k) } else { str_lit(k) }, str_lit(w)))
                    .collect(),
            )),
        ),
        WireArg::Tag(t) => ("tag", str_lit(t)),
        WireArg::Unknown(ignore) => (
            "unknown",
            str_lit(if *ignore { "ignore" } else { "reject" }),
        ),
    };
    Arg {
        name: Some(n.into()),
        kind: ArgKind::Expr(x),
        span: AT,
    }
}

/// A Yan Core type as the type argument of a codec call, spelled as Yan Agent writes it there:
/// a name, or `list`, `set` and `Option` of those. A `dict` has no spelling there: the
/// argument list of `[..]` after a call takes one type.
fn type_expr(t: &y::Type) -> Option<Expr> {
    let y::Type::Named(n) = t else {
        return None;
    };
    let args = n
        .args
        .iter()
        .map(|a| match a {
            y::TArg::Type(t) => type_expr(t),
            y::TArg::Nat(_) => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let [p] = n.path.as_slice() else {
        return None;
    };
    let bare = args.is_empty();
    let scalar = |s: &str| bare.then(|| name(s));
    let index = |s: &str, mut args: Vec<Expr>| {
        Some(e(ExprKind::Index(
            Box::new(name(s)),
            Box::new(args.remove(0)),
        )))
    };
    match (p.as_str(), args.len()) {
        ("i64", _) => scalar("int"),
        ("f64", _) => scalar("float"),
        ("bool", _) => scalar("bool"),
        ("Str", _) => scalar("str"),
        ("char", _) => scalar("char"),
        ("List", 1) => index("list", args),
        ("Set", 1) => index("set", args),
        ("Option", 1) => index("Option", args),
        ("Map", 2) => Some(e(ExprKind::Index(
            Box::new(name("dict")),
            Box::new(e(ExprKind::Tuple(args))),
        ))),
        (n, 0) if n.starts_with(|c: char| c.is_ascii_uppercase()) => Some(name(n)),
        _ => None,
    }
}

/// The `root` of the json schema elaboration writes for `t` (R875), as compact JSON.
fn json_root(t: &y::Type) -> Option<String> {
    let y::Type::Named(n) = t else {
        return None;
    };
    let args = n
        .args
        .iter()
        .map(|a| match a {
            y::TArg::Type(t) => json_root(t),
            y::TArg::Nat(_) => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let [p] = n.path.as_slice() else {
        return None;
    };
    Some(match (p.as_str(), args.as_slice()) {
        ("i64", []) => "\"int\"".into(),
        ("f64", []) => "\"float\"".into(),
        ("bool", []) => "\"bool\"".into(),
        ("Str", []) => "\"str\"".into(),
        ("char", []) => "\"char\"".into(),
        ("List", [a]) => format!("{{\"list\":{a}}}"),
        ("Set", [a]) => format!("{{\"set\":{a}}}"),
        ("Option", [a]) => format!("{{\"opt\":{a}}}"),
        ("Map", [k, v]) => format!("{{\"dict\":[{k},{v}]}}"),
        (n, []) => format!("{{\"named\":{}}}", serde_str(n)),
        _ => return None,
    })
}

/// The `root` of the csv schema of row type `t` (R878): the row type's name.
fn csv_root(t: &y::Type) -> Option<String> {
    match t {
        y::Type::Named(n) if n.args.is_empty() && n.path.len() == 1 => Some(serde_str(&n.path[0])),
        _ => None,
    }
}

/// A type name as a JSON string; a type name needs no escapes.
fn serde_str(n: &str) -> String {
    format!("\"{n}\"")
}

#[cfg(test)]
mod selftest {
    use super::*;

    fn named(p: &str, args: Vec<y::Type>) -> y::Type {
        y::Type::Named(y::Named {
            path: vec![p.into()],
            args: args.into_iter().map(y::TArg::Type).collect(),
        })
    }

    #[test]
    fn roots_match_the_schema_elaboration_writes() {
        let t = named("List", vec![named("Shape", vec![])]);
        assert_eq!(json_root(&t).unwrap(), r#"{"list":{"named":"Shape"}}"#);
        let d = named("Map", vec![named("Str", vec![]), named("i64", vec![])]);
        assert_eq!(json_root(&d).unwrap(), r#"{"dict":["str","int"]}"#);
        assert_eq!(csv_root(&named("Row", vec![])).unwrap(), r#""Row""#);
        assert!(csv_root(&t).is_none());
    }

    #[test]
    fn a_tuple_type_has_no_codec_type_argument() {
        assert!(type_expr(&y::Type::Tuple(vec![named("i64", vec![])])).is_none());
        assert!(type_expr(&named("List", vec![named("i64", vec![])])).is_some());
    }

    /// `Map` prints as written in an annotation, `dict[str, int]`: a bare tuple in the index
    /// (13.2 `postfix`, #2830), not `dict[(str, int)]`.
    #[test]
    fn a_map_type_argument_is_dict_of_a_bare_pair() {
        let d = named("Map", vec![named("Str", vec![]), named("i64", vec![])]);
        let t = type_expr(&d).expect("a spelling");
        let ExprKind::Index(b, k) = &t.kind else {
            panic!("an index: {t:?}")
        };
        assert!(matches!(&b.kind, ExprKind::Name(n) if n == "dict"));
        let ExprKind::Tuple(xs) = &k.kind else {
            panic!("a tuple: {k:?}")
        };
        assert!(!k.paren);
        let names: Vec<_> = xs
            .iter()
            .map(|x| match &x.kind {
                ExprKind::Name(n) => n.as_str(),
                k => panic!("a name: {k:?}"),
            })
            .collect();
        assert_eq!(names, ["str", "int"]);
        assert!(type_expr(&named("Map", vec![named("Str", vec![])])).is_none());
    }
}
