//! `ffi/NAME.overlay.yag`: what a header leaves out, for a library whose headers the package does not own (12.6).
//!
//! ```python
//! @pure
//! def zlib_version() -> Any: ...
//!
//! def crc32(crc: Any, buf: Counted[len], len: Any) -> Any: ...
//! ```
//!
//! A `def` names a function as the module has it, and says of each parameter what a word of C would: `Counted[n]`,
//! `Sized[n]`, `Text`, `One`, `Out` or `NonNull`, and `Any` for nothing. Each but the last two also says that C keeps nothing of
//! what the parameter points to. A result is `Owned[f]`, `NonNull` or `Any`.

use std::collections::HashMap;

use yan_hir as h;

use crate::annotations::{Of, Param, Said};

pub struct Overlay {
    of: HashMap<String, Entry>,
}

struct Entry {
    line: u32,
    pure: bool,
    params: Vec<(String, h::Type)>,
    result: Option<h::Type>,
    used: bool,
}

impl Overlay {
    pub fn none() -> Overlay {
        Overlay { of: HashMap::new() }
    }

    pub fn parse(file: &str, src: &str) -> Result<Overlay, String> {
        let (m, diags) = yan_yag::parse(file, src, false);
        let (Some(m), true) = (m, diags.is_empty()) else {
            let of: Vec<_> = diags
                .iter()
                .map(|d| format!("{file}:{}: {}", d.span.line, d.message))
                .collect();
            return Err(of.join("\n"));
        };
        let mut of = HashMap::new();
        for it in m.items {
            let h::ItemKind::Func(f) = it.kind else {
                return Err(format!(
                    "{file}:{}: an overlay has only the `def` of each function",
                    it.span.line
                ));
            };
            let pure = it.decorators.iter().any(|d| d.path == ["pure"]);
            let entry = Entry {
                line: f.name_span.line,
                pure,
                params: (f.params.into_iter())
                    .filter_map(|p| match p {
                        h::Param::Value { name, ty, .. } => Some((name, ty)),
                        _ => None,
                    })
                    .collect(),
                result: f.ret.and_then(|r| r.ty),
                used: false,
            };
            of.insert(f.name, entry);
        }
        Ok(Overlay { of })
    }

    /// Adds to `said` what the overlay says of the function `name`, whose parameters are `params`.
    pub fn add(&mut self, name: &str, params: &[String], said: &mut Said) -> Result<(), String> {
        let Some(e) = self.of.get_mut(name) else {
            return Ok(());
        };
        e.used = true;
        said.pure |= e.pure;
        let bad = |what: String| Err(format!("the overlay's line {}: {what}", e.line));
        for (p, t) in &e.params {
            let Some(i) = params.iter().position(|q| q == p) else {
                return bad(format!(
                    "`{name}` has no parameter `{p}`: it has {}",
                    params.join(", ")
                ));
            };
            let Some((word, arg)) = word(t) else {
                return bad(format!(
                    "`{p}` is none of `Counted[n]`, `Sized[n]`, `Text`, `One`, `Out`, `NonNull` and `Any`"
                ));
            };
            let of = match (word, arg) {
                ("Any", None) => continue,
                ("NonNull", None) => {
                    said.params[i].nonnull = true;
                    continue;
                }
                ("Counted", Some(n)) if params.contains(&n) => Of::Counted(n),
                ("Sized", Some(n)) if params.contains(&n) => Of::Sized(n),
                ("Text", None) => Of::Text,
                ("One", None) => Of::One,
                ("Out", None) => Of::Out,
                (_, Some(n)) => return bad(format!("`{name}` has no parameter `{n}`")),
                (w, None) => return bad(format!("`{w}` says nothing of a parameter")),
            };
            said.params[i] = Param {
                of,
                noescape: true,
                nonnull: said.params[i].nonnull,
            };
        }
        match e.result.as_ref().map(word) {
            None | Some(Some(("Any", None))) => {}
            Some(Some(("NonNull", None))) => said.returns_nonnull = true,
            Some(Some(("Owned", Some(f)))) => said.freed_by = Some(f),
            Some(_) => return bad("a result is `Owned[f]`, `NonNull` or `Any`".to_owned()),
        }
        Ok(())
    }

    /// The functions that the headers do not have.
    pub fn unused(&self) -> Vec<String> {
        let mut of: Vec<_> = self
            .of
            .iter()
            .filter(|(_, e)| !e.used)
            .map(|(n, e)| (e.line, n))
            .collect();
        of.sort();
        of.iter()
            .map(|(l, n)| format!("the overlay's line {l}: the headers have no function `{n}`"))
            .collect()
    }
}

/// `Counted[len]` as `Counted` and `len`.
fn word(t: &h::Type) -> Option<(&str, Option<String>)> {
    let h::Type::Named { path, args } = t else {
        return None;
    };
    let [w] = path.as_slice() else { return None };
    match args.as_slice() {
        [] => Some((w, None)),
        [h::TArg::Type(h::Type::Named { path, args })] if args.is_empty() => {
            Some((w, Some(path.join("."))))
        }
        _ => None,
    }
}
