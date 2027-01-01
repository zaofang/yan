//! What a C header says of its pointers beside their types. Clang keeps some of the words and drops others, so they are
//! read from the tokens of a declaration.

use super::clang::Cursor;

/// The words that compilers and systems define away where they do not know them.
pub const KNOWN: &str = "\
#ifndef __has_feature
#define __has_feature(x) 0
#endif
#define __counted_by(n)
#define __counted_by_or_null(n)
#define __sized_by(n)
#define __sized_by_or_null(n)
#define __null_terminated
#define __single
#define __noescape
#define __lifetimebound
";

/// What a parameter points to.
#[derive(Clone, Debug, PartialEq)]
pub enum Of {
    /// Nothing is said.
    Unknown,
    /// As many elements as the parameter of this name says.
    Counted(String),
    /// As many bytes.
    Sized(String),
    /// A text that ends in a NUL.
    Text,
    One,
    /// One element, which C writes and does not read.
    Out,
    /// At least so many elements: `a[static 4]`.
    Array(u64),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub of: Of,
    /// C uses it during the call alone.
    pub noescape: bool,
    pub nonnull: bool,
}

/// What is said of a function.
#[derive(Debug)]
pub struct Said {
    pub params: Vec<Param>,
    /// It reads and writes nothing that its caller could tell, and gives the same for the same.
    pub pure: bool,
    pub returns_nonnull: bool,
    /// What frees its result.
    pub freed_by: Option<String>,
}

impl Said {
    pub fn of(f: &Cursor) -> Said {
        let whole = f.tokens();
        let mut params: Vec<Param> = (f.parameters().iter())
            .map(|p| param(&p.tokens(), &whole, &p.name()))
            .collect();
        let mut out = Said {
            params: Vec::new(),
            pure: false,
            returns_nonnull: false,
            freed_by: None,
        };
        for (name, args) in attributes(&whole) {
            let number = |i: usize| {
                args.get(i)
                    .and_then(|a| a.parse::<usize>().ok())
                    .and_then(|n| n.checked_sub(1))
            };
            match name.as_str() {
                "const" => out.pure = true,
                "returns_nonnull" => out.returns_nonnull = true,
                "malloc" if !args.is_empty() => out.freed_by = Some(args[0].clone()),
                "nonnull" if args.is_empty() => params.iter_mut().for_each(|p| p.nonnull = true),
                "nonnull" => (0..args.len()).filter_map(number).for_each(|i| {
                    if let Some(p) = params.get_mut(i) {
                        p.nonnull = true;
                    }
                }),
                // `access` says how many elements there are; that C keeps none of them is another word.
                "access" => {
                    let Some(p) = number(1).and_then(|i| params.get_mut(i)) else {
                        continue;
                    };
                    let count = number(2).and_then(|k| f.parameters().get(k).map(Cursor::name));
                    p.of = match (&p.of, count) {
                        (Of::Unknown, Some(n)) => Of::Counted(n),
                        (Of::Unknown | Of::One, None)
                            if args[0].trim_matches('_') == "write_only" =>
                        {
                            Of::Out
                        }
                        (Of::Unknown, None) => Of::One,
                        _ => continue,
                    };
                }
                "null_terminated_string_arg" => {
                    if let Some(p) = number(0).and_then(|i| params.get_mut(i)) {
                        p.of = Of::Text;
                    }
                }
                _ => {}
            }
        }
        out.params = params;
        out
    }
}

/// What the tokens of a parameter say of it. An attribute after the name of a parameter is in those of the function alone.
fn param(own: &[String], whole: &[String], name: &str) -> Param {
    let mut tokens = own.to_vec();
    if let Some(at) = whole.windows(own.len().max(1)).position(|w| w == own) {
        let mut depth = 0;
        for t in &whole[at + own.len()..] {
            match t.as_str() {
                "(" => depth += 1,
                ")" | "," if depth == 0 => break,
                ")" => depth -= 1,
                _ => {}
            }
            tokens.push(t.clone());
        }
    }
    let has = |w: &[&str]| tokens.iter().any(|t| w.contains(&t.as_str()));
    let of = |w: &[&str]| {
        let at = tokens.iter().position(|t| w.contains(&t.as_str()))?;
        // `n`, and nothing that is worked out from it.
        match tokens.get(at + 1..at + 4) {
            Some([a, n, b]) if a == "(" && b == ")" => Some(n.clone()),
            _ => None,
        }
    };
    let fixed = tokens.windows(3).find_map(|w| match w {
        [a, s, n] if a == "[" && s == "static" => n.parse().ok(),
        _ => None,
    });
    Param {
        of: if let Some(n) = of(&["__counted_by", "__counted_by_or_null"]).filter(|n| n != name) {
            Of::Counted(n)
        } else if let Some(n) = of(&["__sized_by", "__sized_by_or_null"]) {
            Of::Sized(n)
        } else if has(&["__null_terminated"]) {
            Of::Text
        } else if has(&["__single"]) {
            Of::One
        } else if let Some(n) = fixed {
            Of::Array(n)
        } else {
            Of::Unknown
        },
        noescape: has(&["__noescape", "noescape", "__noescape__"]),
        nonnull: has(&["_Nonnull", "__nonnull", "static"]),
    }
}

/// The attributes in `tokens`, each with its arguments: those of `__attribute__((...))`, and the words that systems
/// have for some.
fn attributes(tokens: &[String]) -> Vec<(String, Vec<String>)> {
    let mut out = Vec::new();
    let mut at = 0;
    while at < tokens.len() {
        let t = tokens[at].as_str();
        at += 1;
        match t {
            "__attribute_const__" | "__pure2" => out.push(("const".to_owned(), Vec::new())),
            "__attribute__" | "__attribute" => {
                let (inside, next) = group(tokens, at);
                let (inside, _) = group(inside, 0);
                at = next;
                let mut i = 0;
                while i < inside.len() {
                    let name = inside[i].trim_matches('_').to_owned();
                    i += 1;
                    let mut args = Vec::new();
                    if inside.get(i).is_some_and(|t| t == "(") {
                        let (of, next) = group(inside, i);
                        args = of.iter().filter(|t| *t != ",").cloned().collect();
                        i = next;
                    }
                    if name != "," {
                        out.push((name, args));
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// What is between the parenthesis at `at` and its end, and where it goes on after that.
fn group(tokens: &[String], at: usize) -> (&[String], usize) {
    if tokens.get(at).is_none_or(|t| t != "(") {
        return (&[], at);
    }
    let mut depth = 0;
    for (i, t) in tokens.iter().enumerate().skip(at) {
        match t.as_str() {
            "(" => depth += 1,
            ")" => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return (&tokens[at + 1..i], i + 1);
        }
    }
    (&[], tokens.len())
}
