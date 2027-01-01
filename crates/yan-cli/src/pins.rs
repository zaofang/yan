//! What `yan ffi import` read and wrote, pinned in `yan.lock` (12.6, 19.1): a `[[c_import]]` table for each module, with
//! the digests of its text, of its headers and of its overlay. `yan audit` tells a module that was edited since by them.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use toml::Value;
use yan_diag::Diagnostic;

use crate::lock;

const TABLE: &str = "c_import";

/// One imported module.
#[derive(Clone, Debug, PartialEq)]
pub struct Pin {
    pub module: String,
    pub text: String,
    /// The name of each header and its digest.
    pub headers: Vec<(String, String)>,
    pub overlay: Option<String>,
}

pub fn digest(text: &[u8]) -> String {
    format!("sha256:{}", crate::store::sha256(text))
}

/// The pins of a lock, by module; a lock that does not parse has none.
fn read(text: &str) -> BTreeMap<String, Pin> {
    let of = |v: &Value, k: &str| v.get(k).and_then(Value::as_str).map(str::to_owned);
    let pin = |v: &Value| {
        let headers = v.get("headers")?.as_array()?.iter();
        Some(Pin {
            module: of(v, "module")?,
            text: of(v, "text")?,
            headers: headers
                .map(|h| Some((of(h, "name")?, of(h, "digest")?)))
                .collect::<Option<_>>()?,
            overlay: of(v, "overlay"),
        })
    };
    let Ok(table) = text.parse::<toml::Table>() else {
        return BTreeMap::new();
    };
    let all = table.get(TABLE).and_then(Value::as_array);
    let all = all.into_iter().flatten().filter_map(pin);
    all.map(|p| (p.module.clone(), p)).collect()
}

fn write(p: &Pin) -> String {
    let q = lock::quoted;
    let headers: Vec<_> = (p.headers.iter())
        .map(|(n, d)| format!("{{ name = {}, digest = {} }}", q(n), q(d)))
        .collect();
    let mut out = format!(
        "\n[[{TABLE}]]\nmodule = {}\ntext = {}\nheaders = [{}]\n",
        q(&p.module),
        q(&p.text),
        headers.join(", ")
    );
    if let Some(d) = &p.overlay {
        out += &format!("overlay = {}\n", q(d));
    }
    out
}

/// The file of module `ffi.a.b` of the package at `root`.
fn file(root: &Path, module: &str) -> PathBuf {
    let mut p = root.to_path_buf();
    p.extend(module.split('.'));
    p.with_extension("yn")
}

/// `new`, the text of a lock without pins, with those that the lock at `root` has of modules that are still there.
pub fn keep(root: &Path, new: &str) -> String {
    let old = std::fs::read_to_string(root.join("yan.lock")).unwrap_or_default();
    let mut pins = read(&old);
    pins.retain(|m, _| file(root, m).is_file());
    with(new, &pins)
}

/// The pinned data comes after the first fields and before the packages (R893).
fn with(text: &str, pins: &BTreeMap<String, Pin>) -> String {
    let at = text.find("\n[[package]]").unwrap_or(text.len());
    let pins: String = pins.values().map(write).collect();
    format!("{}{pins}{}", &text[..at], &text[at..])
}

/// `text` without its pins.
fn without(text: &str) -> String {
    let mut out = String::new();
    let mut inside = false;
    for block in text.split_inclusive('\n') {
        if block.starts_with("[[") {
            inside = block.trim_end() == format!("[[{TABLE}]]");
            if inside {
                // The empty line before it.
                out.truncate(out.trim_end_matches('\n').len());
                out.push('\n');
            } else if !out.is_empty() && !out.ends_with("\n\n") {
                out.push('\n');
            }
        }
        if !inside {
            out += block;
        }
    }
    out
}

/// Pins `p` in the lock of the package at `root`, and returns the headers that differ from those of the last import.
pub fn pin(root: &Path, p: Pin) -> Result<Vec<String>, Box<Diagnostic>> {
    let _guard = lock::project_write_guard(root)?;
    let old = match std::fs::read_to_string(root.join("yan.lock")) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => lock::EMPTY.to_owned(),
        Err(e) => return Err(lock::malformed(&e.to_string())),
    };
    lock::checked_records(&old)?;
    let mut pins = read(&old);
    let before = pins
        .get(&p.module)
        .map(|q| q.headers.clone())
        .unwrap_or_default();
    let changed = (p.headers.iter())
        .filter(|(n, d)| before.iter().any(|(m, e)| n == m && d != e))
        .map(|(n, _)| n.clone())
        .collect();
    pins.insert(p.module.clone(), p);
    let staged = lock::stage(root, &with(&without(&old), &pins))?;
    lock::install_lock(root, staged)?;
    Ok(changed)
}

/// What of the imported modules of the package at `root` is not as `yan ffi import` left it: the module, and why.
pub fn edits(root: &Path) -> Vec<(String, String)> {
    let text = std::fs::read_to_string(root.join("yan.lock")).unwrap_or_default();
    let mut out = Vec::new();
    for p in read(&text).into_values() {
        let at = file(root, &p.module);
        // A module that is gone is no longer imported.
        let Ok(now) = std::fs::read(&at) else {
            continue;
        };
        if digest(&now) != p.text {
            out.push((
                p.module.clone(),
                "edited since `yan ffi import` wrote it; the next import undoes the edit, so it belongs in the overlay \
                 or in a module of its own"
                    .to_owned(),
            ));
        }
        let overlay = std::fs::read(at.with_extension("overlay.yag"))
            .ok()
            .map(|t| digest(&t));
        if overlay != p.overlay {
            out.push((
                p.module,
                "its overlay changed since the import: run `yan ffi import` again".to_owned(),
            ));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(module: &str) -> Pin {
        Pin {
            module: module.to_owned(),
            text: digest(b"a"),
            headers: vec![("a.h".to_owned(), digest(b"h"))],
            overlay: None,
        }
    }

    #[test]
    fn pins_stand_before_the_packages_and_stay_when_the_lock_is_written_again() {
        let d = tempfile::tempdir().unwrap();
        let root = d.path();
        std::fs::create_dir(root.join("ffi")).unwrap();
        std::fs::write(root.join("ffi/a.yn"), "a").unwrap();
        std::fs::write(root.join("ffi/b.yn"), "a").unwrap();
        let bare =
            "format = 1\n\n[[package]]\nname = \"@t/x\"\nversion = \"1.0.0\"\nsource = \"path\"\n";
        std::fs::write(root.join("yan.lock"), bare).unwrap();
        assert_eq!(pin(root, of("ffi.b")).unwrap(), Vec::<String>::new());
        pin(root, of("ffi.a")).unwrap();
        let text = std::fs::read_to_string(root.join("yan.lock")).unwrap();
        let at = |s: &str| text.find(s).unwrap();
        assert!(
            at("ffi.a") < at("ffi.b") && at("ffi.b") < at("[[package]]"),
            "{text}"
        );
        assert_eq!(keep(root, bare), text);
        assert_eq!(without(&text), bare);
        assert_eq!(edits(root), []);

        let mut new = of("ffi.a");
        new.headers[0].1 = digest(b"other");
        assert_eq!(pin(root, new).unwrap(), ["a.h"]);
        std::fs::write(root.join("ffi/a.yn"), "b").unwrap();
        std::fs::write(root.join("ffi/b.overlay.yag"), "").unwrap();
        let of: Vec<_> = edits(root).into_iter().map(|(m, _)| m).collect();
        assert_eq!(of, ["ffi.a", "ffi.b"]);
        std::fs::remove_file(root.join("ffi/a.yn")).unwrap();
        assert!(!keep(root, bare).contains("ffi.a"));
    }
}
