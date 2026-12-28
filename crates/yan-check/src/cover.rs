//! Match coverage (R606): which values of the scrutinee the arms of a match leave unmatched,
//! reading payload, tuple, record and list patterns as well as variant names. This is the
//! usefulness check of Maranget, "Warnings for pattern matching" (JFP 2007): a value is
//! unmatched when a row of wildcards is useful against the arms, and the computation that
//! decides it builds a witness, a pattern of values no arm matches. A type whose values are not
//! a finite set of constructors (an integer, a string) is covered only by a wildcard or binder;
//! its literals cover nothing here. A list's constructors are its lengths: each length up to one
//! past the longest fixed pattern and the longest prefix, and every longer length as one (RFC
//! 0223 D1).

use std::collections::HashSet;

use yan_core::ast::{Literal, Name, Pat, Type};

/// One constructor of a type: its name and its fields' names and types.
pub(crate) struct Ctor {
    pub name: String,
    pub fields: Vec<(Name, Type)>,
    pub form: Form,
}

/// How a constructor is written as a pattern.
#[derive(Clone, Copy)]
pub(crate) enum Form {
    Tuple,
    Bool,
    Named,
}

/// The values of a type, for coverage.
pub(crate) enum Space {
    Ctors(Vec<Ctor>),
    /// A list or view of the element type: its lengths.
    List(Type),
    /// Values no constructor names, such as integers: only a wildcard or binder covers them.
    Open,
    /// A type whose declaration the module does not hold: its patterns are not checked.
    Unknown,
}

static WILD: Pat = Pat::Wild;

/// What coverage reads a pattern against: a type's values, and the module's variants, with
/// fields or without (`yan_core::bindings::variants`). A bare name among them tests for that
/// variant as `B { .. }` does and is no wildcard, whatever type it meets (R1558); any other bare
/// name binds and covers every value.
pub(crate) struct Values<'a> {
    pub space: &'a dyn Fn(&Type) -> Space,
    pub variants: &'a HashSet<Name>,
}

enum Head<'p> {
    Wild,
    Ctor(usize, Vec<&'p Pat>),
    /// A literal, range or slice pattern: it matches some values, so it covers no constructor.
    Opaque,
}

/// The variants in `ctors` of the scrutinee that some value reaches without matching any of
/// `arms`. `v` gives a type's values.
pub(crate) fn unmatched<'a>(ctors: &'a [Ctor], arms: &[&Pat], v: &Values) -> Vec<&'a str> {
    let rows: Vec<Vec<&Pat>> = arms.iter().map(|p| vec![*p]).collect();
    let rows = expand(rows);
    (ctors.iter().enumerate())
        .filter(|(i, c)| {
            let tys: Vec<Type> = c.fields.iter().map(|(_, t)| t.clone()).collect();
            missing(&specialize(&rows, *i, ctors, v), &tys, v).is_some()
        })
        .map(|(_, c)| c.name.as_str())
        .collect()
}

/// A value of type `ty` that no arm matches, written as a pattern; `None` when every value
/// matches one.
pub(crate) fn witness(ty: &Type, arms: &[&Pat], v: &Values) -> Option<Pat> {
    let rows: Vec<Vec<&Pat>> = arms.iter().map(|p| vec![*p]).collect();
    missing(&rows, std::slice::from_ref(ty), v).and_then(|mut w| w.pop())
}

/// A row of patterns over `tys` that matches values no row of `rows` matches, or `None` when
/// a row of wildcards is not useful against `rows`.
fn missing(rows: &[Vec<&Pat>], tys: &[Type], v: &Values) -> Option<Vec<Pat>> {
    let Some((ty, rest)) = tys.split_first() else {
        return rows.is_empty().then(Vec::new);
    };
    let rows = expand(rows.to_vec());
    let heads_wild = rows.iter().all(|r| wild(r[0], &[], v));
    let (head, tail) = match (v.space)(ty) {
        Space::Ctors(ctors) => {
            let used: HashSet<usize> = (rows.iter())
                .filter_map(|r| match head(r[0], &ctors, v) {
                    Head::Ctor(i, _) => Some(i),
                    _ => None,
                })
                .collect();
            if !ctors.is_empty() && used.len() == ctors.len() {
                return (0..ctors.len()).find_map(|i| {
                    let c = &ctors[i];
                    let tys: Vec<Type> = (c.fields.iter().map(|(_, t)| t.clone()))
                        .chain(rest.iter().cloned())
                        .collect();
                    let mut w = missing(&specialize(&rows, i, &ctors, v), &tys, v)?;
                    let tail = w.split_off(c.fields.len());
                    Some([vec![build(c, w)], tail].concat())
                });
            }
            let tail = missing(&default(&rows, Some(&ctors), v), rest, v)?;
            // A constructor no row names, with wildcards for its fields.
            let head = match (0..ctors.len()).find(|i| !used.contains(i)) {
                Some(i) if !used.is_empty() => {
                    let c = &ctors[i];
                    build(c, vec![Pat::Wild; c.fields.len()])
                }
                _ => Pat::Wild,
            };
            (head, tail)
        }
        Space::List(elem) if !heads_wild => return list(&rows, &elem, rest, v),
        Space::Unknown if !heads_wild => return None,
        Space::Open => {
            let tail = missing(&default(&rows, None, v), rest, v)?;
            (fresh_int(&rows).unwrap_or(Pat::Wild), tail)
        }
        Space::List(_) | Space::Unknown => (Pat::Wild, missing(&default(&rows, None, v), rest, v)?),
    };
    Some([vec![head], tail].concat())
}

/// [`missing`] for a list column whose rows hold slice patterns: each length up to `n` is a
/// constructor with that many elements, and every length from `n` on is one with `n`, where `n`
/// is one past the longest fixed pattern and at least the longest prefix.
fn list(rows: &[Vec<&Pat>], elem: &Type, rest: &[Type], v: &Values) -> Option<Vec<Pat>> {
    let shape = |p: &Pat| match p {
        Pat::Slice { elems, rest } => Some((elems.len(), rest.is_some())),
        _ => None,
    };
    let n = (rows.iter().filter_map(|r| shape(r[0])))
        .map(|(k, open)| if open { k } else { k + 1 })
        .max()
        .unwrap_or(0);
    (0..=n).find_map(|len| {
        let longer = len == n;
        let spec: Vec<Vec<&Pat>> = (rows.iter())
            .filter_map(|r| {
                let mut out: Vec<&Pat> = match r[0] {
                    p if wild(p, &[], v) => vec![&WILD; len],
                    Pat::Slice { elems, rest } => {
                        let fits = match rest {
                            Some(_) => elems.len() <= len,
                            None => elems.len() == len && !longer,
                        };
                        if !fits {
                            return None;
                        }
                        let mut out: Vec<&Pat> = elems.iter().collect();
                        out.resize(len, &WILD);
                        out
                    }
                    _ => return None,
                };
                out.extend_from_slice(&r[1..]);
                Some(out)
            })
            .collect();
        let tys: Vec<Type> = std::iter::repeat_n(elem.clone(), len)
            .chain(rest.iter().cloned())
            .collect();
        let mut w = missing(&spec, &tys, v)?;
        let tail = w.split_off(len);
        let head = Pat::Slice {
            elems: w,
            rest: longer.then_some(None),
        };
        Some([vec![head], tail].concat())
    })
}

/// A constructor's pattern over `fields`.
fn build(c: &Ctor, fields: Vec<Pat>) -> Pat {
    match c.form {
        Form::Tuple => Pat::Tuple(fields),
        Form::Bool => Pat::Lit(Literal::Bool(c.name == "true")),
        Form::Named => Pat::Ctor {
            path: c.name.split('.').map(str::to_owned).collect(),
            fields: (!c.fields.is_empty()).then(|| {
                let names = c.fields.iter().map(|(n, _)| n.clone());
                (names.zip(fields).collect(), false)
            }),
        },
    }
}

/// An integer no literal or range at the head of `rows` matches, the one nearest zero, when an
/// integer literal is among them: a witness that reads as a value.
fn fresh_int(rows: &[Vec<&Pat>]) -> Option<Pat> {
    let int = |l: &Literal| match l {
        Literal::Int(s) => s.replace('_', "").parse::<i128>().ok(),
        _ => None,
    };
    let mut taken: Vec<(i128, i128)> = Vec::new();
    for r in rows {
        match r[0] {
            Pat::Lit(l) => taken.push(int(l).map(|k| (k, k))?),
            Pat::Range(a, b) => taken.push((int(a)?, int(b)?)),
            _ => {}
        }
    }
    if taken.is_empty() {
        return None;
    }
    (0..=taken.len() as i128)
        .flat_map(|k| [k, -k])
        .find(|k| !taken.iter().any(|(a, b)| a <= k && k <= b))
        .map(|k| Pat::Lit(Literal::Int(k.to_string())))
}

/// Rows whose first pattern is an or-pattern, one row per alternative.
fn expand(rows: Vec<Vec<&Pat>>) -> Vec<Vec<&Pat>> {
    let mut out = Vec::new();
    let mut todo = rows;
    while let Some(r) = todo.pop() {
        match r.first() {
            Some(Pat::Or(ps)) => todo.extend(ps.iter().rev().map(|p| {
                let mut s = r.clone();
                s[0] = p;
                s
            })),
            _ => out.push(r),
        }
    }
    out.reverse();
    out
}

/// The rows that match constructor `i`, with its fields in place of the first column.
fn specialize<'p>(
    rows: &[Vec<&'p Pat>],
    i: usize,
    ctors: &[Ctor],
    v: &Values,
) -> Vec<Vec<&'p Pat>> {
    let arity = ctors[i].fields.len();
    (rows.iter())
        .filter_map(|r| {
            let mut out: Vec<&Pat> = match head(r[0], ctors, v) {
                Head::Wild => vec![&WILD; arity],
                Head::Ctor(j, fs) if j == i => fs,
                _ => return None,
            };
            out.extend_from_slice(&r[1..]);
            Some(out)
        })
        .collect()
}

/// The rows whose first pattern matches every value, without that column.
fn default<'p>(rows: &[Vec<&'p Pat>], ctors: Option<&[Ctor]>, v: &Values) -> Vec<Vec<&'p Pat>> {
    (rows.iter())
        .filter(|r| match ctors {
            Some(c) => matches!(head(r[0], c, v), Head::Wild),
            None => wild(r[0], &[], v),
        })
        .map(|r| r[1..].to_vec())
        .collect()
}

/// Whether `p` matches every value: a wildcard, or a bare name that binds ([`Values`]).
fn wild(p: &Pat, ctors: &[Ctor], v: &Values) -> bool {
    match p {
        Pat::Wild => true,
        Pat::Bind(n) => !v.variants.contains(n) && !ctors.iter().any(|c| &c.name == n),
        _ => false,
    }
}

fn head<'p>(p: &'p Pat, ctors: &[Ctor], v: &Values) -> Head<'p> {
    if wild(p, ctors, v) {
        return Head::Wild;
    }
    let index = |name: &str| ctors.iter().position(|c| c.name == name);
    match p {
        // A variant of another type covers nothing here, as its `B { .. }` does.
        Pat::Bind(n) => match index(n) {
            Some(i) => Head::Ctor(i, vec![&WILD; ctors[i].fields.len()]),
            None => Head::Opaque,
        },
        Pat::Ctor { path, fields } => {
            let found = index(&path.join(".")).or_else(|| path.last().and_then(|l| index(l)));
            // A constructor of another type is an error reported elsewhere; it covers nothing.
            let Some(i) = found else { return Head::Opaque };
            let decl = &ctors[i].fields;
            let mut subs: Vec<&Pat> = vec![&WILD; decl.len()];
            for (k, (name, p)) in fields.iter().flat_map(|(fs, _)| fs).enumerate() {
                let at = decl.iter().position(|(n, _)| n == name).or(Some(k));
                if let Some(at) = at.filter(|&a| a < decl.len()) {
                    subs[at] = p;
                }
            }
            Head::Ctor(i, subs)
        }
        Pat::Tuple(ps) if ctors.len() == 1 && ctors[0].fields.len() == ps.len() => {
            Head::Ctor(0, ps.iter().collect())
        }
        Pat::Lit(Literal::Bool(b)) => match index(if *b { "true" } else { "false" }) {
            Some(i) => Head::Ctor(i, Vec::new()),
            None => Head::Opaque,
        },
        _ => Head::Opaque,
    }
}
