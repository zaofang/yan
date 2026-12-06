//! The intrinsic registry (R561): one entry per std intrinsic and capability operation, plus the
//! scalar `<op>_<ty>` family. Ids are indices into [`ENTRIES`], which is sorted by path; they are
//! stable within one build only.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Id(pub u16);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    /// Reads its arguments only.
    Pure,
    /// Writes a `var` argument.
    Mutates,
    /// A capability operation.
    Cap,
}

/// The stages an intrinsic may run in (stage 0 is compile time).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Any,
    RunOnly,
}

#[derive(Debug)]
pub struct Entry {
    pub path: &'static str,
    /// The declaration in the std sources, or the arity and result for a scalar op.
    pub sig: &'static str,
    pub min_args: usize,
    pub max_args: usize,
    pub effect: Effect,
    /// Declares `fail`: the interpreter and native code return a failure value.
    pub fails: bool,
    /// Takes a `Callable` it may call back.
    pub callback: bool,
}

impl Entry {
    pub fn stage(&self) -> Stage {
        match self.effect {
            Effect::Cap => Stage::RunOnly,
            Effect::Pure | Effect::Mutates => Stage::Any,
        }
    }
}

include!(concat!(env!("OUT_DIR"), "/registry.rs"));

pub fn id(path: &str) -> Option<Id> {
    ENTRIES
        .binary_search_by(|e| e.path.cmp(path))
        .ok()
        .map(|i| Id(i as u16))
}

pub fn entry(id: Id) -> &'static Entry {
    &ENTRIES[id.0 as usize]
}

/// Whether `name` is a std capability trait (`Io`, `Fs`).
pub fn is_capability(name: &str) -> bool {
    CAPABILITIES.binary_search(&name).is_ok()
}

/// Whether `name` is a trait the std sources declare (`Sched`, `Concurrent`, `AsPath`).
pub fn is_trait(name: &str) -> bool {
    TRAITS.binary_search(&name).is_ok()
}

/// For each parameter of `e`'s declaration, in order, the index of the type parameter that is
/// the parameter's whole type (`x: T` in `show[T: Show](x: T)`), if one is. A literal argument
/// there has the type the call's type argument at that index names (#2894 item 8). Empty for a
/// scalar op, whose `sig` is its arity.
pub fn type_param_args(e: &Entry) -> Vec<Option<usize>> {
    let Some(rest) = e.sig.split_once("def ").map(|(_, r)| r) else {
        return Vec::new();
    };
    let Some(open) = rest.find(['[', '(']) else {
        return Vec::new();
    };
    let (tparams, rest) = match rest[open..].strip_prefix('[') {
        Some(r) => match bracketed(r, '[', ']') {
            Some((inside, after)) => (split_top(inside), after.trim_start()),
            None => return Vec::new(),
        },
        None => (Vec::new(), &rest[open..]),
    };
    let names: Vec<&str> = tparams
        .iter()
        .map(|t| t.split(':').next().unwrap_or("").trim())
        .collect();
    let Some((params, _)) = rest.strip_prefix('(').and_then(|r| bracketed(r, '(', ')')) else {
        return Vec::new();
    };
    split_top(params)
        .iter()
        .map(|p| {
            let p = top_level(p, '=').map_or(*p, |i| &p[..i]);
            let ty = p.split_once(':')?.1.trim();
            names.iter().position(|n| *n == ty)
        })
        .collect()
}

/// The text up to the `close` that ends a group whose `open` was just passed, and the rest.
fn bracketed(s: &str, open: char, close: char) -> Option<(&str, &str)> {
    let mut depth = 1;
    for (i, c) in s.char_indices() {
        if c == open {
            depth += 1;
        } else if c == close {
            depth -= 1;
            if depth == 0 {
                return Some((&s[..i], &s[i + 1..]));
            }
        }
    }
    None
}

/// The first `c` in `s` outside brackets and parentheses.
fn top_level(s: &str, c: char) -> Option<usize> {
    let mut depth = 0i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '[' | '(' => depth += 1,
            ']' | ')' => depth -= 1,
            _ if ch == c && depth == 0 => return Some(i),
            _ => {}
        }
    }
    None
}

/// `s` split at its top-level commas, blank pieces dropped.
fn split_top(mut s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    while let Some(i) = top_level(s, ',') {
        out.push(&s[..i]);
        s = &s[i + 1..];
    }
    out.push(s);
    out.retain(|p| !p.trim().is_empty());
    out
}

#[cfg(test)]
mod selftest {
    use super::*;

    #[test]
    fn a_parameter_typed_by_a_type_parameter_names_its_index() {
        let at = |p: &str| type_param_args(entry(id(p).unwrap()));
        assert_eq!(at("std.fmt.show"), [Some(0)]);
        assert_eq!(at("std.list.get"), [None, None]);
        assert_eq!(at("std.list.insert"), [None, None, Some(0)]);
        assert_eq!(at("std.dict.insert"), [None, Some(0), Some(1)]);
        assert_eq!(at("std.math.sqrt"), [None, None]);
        assert!(at("add_checked_i64").is_empty());
    }

    #[test]
    fn ids_round_trip_and_cover_the_families() {
        for (i, e) in ENTRIES.iter().enumerate() {
            assert_eq!(id(e.path), Some(Id(i as u16)), "{}", e.path);
        }
        assert_eq!(id("std.list.append"), Some(id::STD_LIST_APPEND));
        assert_eq!(entry(id::STD_LIST_APPEND).effect, Effect::Mutates);
        assert_eq!(entry(id::STD_IO_PRINT).stage(), Stage::RunOnly);
        assert!(entry(id::STD_REGEX_COMPILE).fails);
        assert!(entry(id::STD_LIST_SORT).callback);
        assert_eq!(
            (
                entry(id::STD_PRELUDE_RANGE).min_args,
                entry(id::STD_PRELUDE_RANGE).max_args
            ),
            (1, 2)
        );
        assert!(id("add_checked_i64").is_some() && id("not_bool").is_some());
        assert!(id("not_i64").is_some() && id("not_f64").is_none());
    }
}
