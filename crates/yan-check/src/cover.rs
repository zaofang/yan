//! Match coverage (R606): which variants of a sum the arms of a match leave unmatched, reading
//! payload patterns as well as variant names. This is the usefulness check of Maranget,
//! "Warnings for pattern matching" (JFP 2007): a value is unmatched when a row of wildcards is
//! useful against the arms. A type whose values are not a finite set of constructors (an
//! integer, a string) is covered only by a wildcard or binder; its literals cover nothing here.

use std::collections::HashSet;

use yan_core::ast::{Literal, Name, Pat, Type};

/// One constructor of a type: its name and its fields' names and types.
pub(crate) struct Ctor {
    pub name: String,
    pub fields: Vec<(Name, Type)>,
}

static WILD: Pat = Pat::Wild;

enum Head<'p> {
    Wild,
    Ctor(usize, Vec<&'p Pat>),
    /// A literal, range or slice pattern: it matches some values, so it covers no constructor.
    Opaque,
}

/// The variants in `ctors` of the scrutinee that some value reaches without matching any of
/// `arms`. `space` gives a type's constructors, or `None` for a type with no finite set of them.
pub(crate) fn unmatched<'a>(
    ctors: &'a [Ctor],
    arms: &[&Pat],
    space: &dyn Fn(&Type) -> Option<Vec<Ctor>>,
) -> Vec<&'a str> {
    let rows: Vec<Vec<&Pat>> = arms.iter().map(|p| vec![*p]).collect();
    let rows = expand(rows);
    (ctors.iter().enumerate())
        .filter(|(i, c)| {
            let tys: Vec<Type> = c.fields.iter().map(|(_, t)| t.clone()).collect();
            useful(&specialize(&rows, *i, ctors), &tys, space)
        })
        .map(|(_, c)| c.name.as_str())
        .collect()
}

/// Whether a row of wildcards over `tys` matches a value that no row of `rows` matches.
fn useful(rows: &[Vec<&Pat>], tys: &[Type], space: &dyn Fn(&Type) -> Option<Vec<Ctor>>) -> bool {
    let Some((ty, rest)) = tys.split_first() else {
        return rows.is_empty();
    };
    let rows = expand(rows.to_vec());
    if let Some(ctors) = space(ty) {
        let used: HashSet<usize> = (rows.iter())
            .filter_map(|r| match head(r[0], &ctors) {
                Head::Ctor(i, _) => Some(i),
                _ => None,
            })
            .collect();
        if !ctors.is_empty() && used.len() == ctors.len() {
            return (0..ctors.len()).any(|i| {
                let tys: Vec<Type> = (ctors[i].fields.iter().map(|(_, t)| t.clone()))
                    .chain(rest.iter().cloned())
                    .collect();
                useful(&specialize(&rows, i, &ctors), &tys, space)
            });
        }
        return useful(&default(&rows, Some(&ctors)), rest, space);
    }
    useful(&default(&rows, None), rest, space)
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
fn specialize<'p>(rows: &[Vec<&'p Pat>], i: usize, ctors: &[Ctor]) -> Vec<Vec<&'p Pat>> {
    let arity = ctors[i].fields.len();
    (rows.iter())
        .filter_map(|r| {
            let mut out: Vec<&Pat> = match head(r[0], ctors) {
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
fn default<'p>(rows: &[Vec<&'p Pat>], ctors: Option<&[Ctor]>) -> Vec<Vec<&'p Pat>> {
    (rows.iter())
        .filter(|r| match ctors {
            Some(c) => matches!(head(r[0], c), Head::Wild),
            None => wild(r[0], &[]),
        })
        .map(|r| r[1..].to_vec())
        .collect()
}

fn wild(p: &Pat, ctors: &[Ctor]) -> bool {
    match p {
        Pat::Wild => true,
        Pat::Bind(n) => !ctors.iter().any(|c| &c.name == n),
        _ => false,
    }
}

fn head<'p>(p: &'p Pat, ctors: &[Ctor]) -> Head<'p> {
    if wild(p, ctors) {
        return Head::Wild;
    }
    let index = |name: &str| ctors.iter().position(|c| c.name == name);
    match p {
        Pat::Bind(n) => match index(n) {
            Some(i) => Head::Ctor(i, vec![&WILD; ctors[i].fields.len()]),
            None => Head::Wild,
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
