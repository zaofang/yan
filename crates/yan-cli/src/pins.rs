//! What `yan ffi import` read and wrote, pinned in `yan.lock` (12.6, 19.1): a `[[c_import]]` table for each module, with
//! the digests of its text, of its headers and of its overlay. `yan audit` tells a module that was edited since by them.
//! And the profiles that `yan profile --merge` wrote (RFC 0277): a `[[profile]]` table for each, with its path and its
//! digest, which `yan build --pgo` holds it to.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use toml::Value;
use yan_diag::Diagnostic;

use crate::lock;

const MODULE: &str = "c_import";
const PROFILE: &str = "profile";

/// What a lock pins besides packages.
#[derive(Default)]
struct Pins {
    /// The imported modules, by name.
    modules: BTreeMap<String, Pin>,
    /// The digest of each profile, by its path from the root.
    profiles: BTreeMap<String, String>,
}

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

/// The pins of a lock; one that does not parse has none.
fn read(text: &str) -> Pins {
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
        return Pins::default();
    };
    let all = |name| {
        let all = table.get(name).and_then(Value::as_array);
        all.into_iter().flatten()
    };
    Pins {
        modules: all(MODULE)
            .filter_map(pin)
            .map(|p| (p.module.clone(), p))
            .collect(),
        profiles: all(PROFILE)
            .filter_map(|v| Some((of(v, "path")?, of(v, "digest")?)))
            .collect(),
    }
}

fn write(p: &Pin) -> String {
    let q = lock::quoted;
    let headers: Vec<_> = (p.headers.iter())
        .map(|(n, d)| format!("{{ name = {}, digest = {} }}", q(n), q(d)))
        .collect();
    let mut out = format!(
        "\n[[{MODULE}]]\nmodule = {}\ntext = {}\nheaders = [{}]\n",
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

/// `new`, the text of a lock without pins, with those that the lock at `root` has of files that are still there.
pub fn keep(root: &Path, new: &str) -> String {
    let old = std::fs::read_to_string(root.join("yan.lock")).unwrap_or_default();
    let mut pins = read(&old);
    pins.modules.retain(|m, _| file(root, m).is_file());
    pins.profiles.retain(|p, _| root.join(p).is_file());
    with(new, &pins)
}

/// The pinned data comes after the first fields and before the packages (R893).
fn with(text: &str, pins: &Pins) -> String {
    let at = text.find("\n[[package]]").unwrap_or(text.len());
    let q = lock::quoted;
    let modules = pins.modules.values().map(write);
    let profiles = (pins.profiles.iter())
        .map(|(p, d)| format!("\n[[{PROFILE}]]\npath = {}\ndigest = {}\n", q(p), q(d)));
    let pins: String = modules.chain(profiles).collect();
    format!("{}{pins}{}", &text[..at], &text[at..])
}

/// `text` without its pins.
fn without(text: &str) -> String {
    let mut out = String::new();
    let mut inside = false;
    for block in text.split_inclusive('\n') {
        if block.starts_with("[[") {
            inside = [MODULE, PROFILE]
                .iter()
                .any(|t| block.trim_end() == format!("[[{t}]]"));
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

/// Changes the pins in the lock of the package at `root`.
fn change<T>(root: &Path, by: impl FnOnce(&mut Pins) -> T) -> Result<T, Box<Diagnostic>> {
    let _guard = lock::project_write_guard(root)?;
    let old = match std::fs::read_to_string(root.join("yan.lock")) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => lock::EMPTY.to_owned(),
        Err(e) => return Err(lock::malformed(&e.to_string())),
    };
    lock::checked_records(&old)?;
    let mut pins = read(&old);
    let out = by(&mut pins);
    let staged = lock::stage(root, &with(&without(&old), &pins))?;
    lock::install_lock(root, staged)?;
    Ok(out)
}

/// Pins `p` in the lock of the package at `root`, and returns the headers that differ from those of the last import.
pub fn pin(root: &Path, p: Pin) -> Result<Vec<String>, Box<Diagnostic>> {
    change(root, |pins| {
        let before = pins.modules.get(&p.module);
        let before = before.map(|q| q.headers.clone()).unwrap_or_default();
        let changed = (p.headers.iter())
            .filter(|(n, d)| before.iter().any(|(m, e)| n == m && d != e))
            .map(|(n, _)| n.clone())
            .collect();
        pins.modules.insert(p.module.clone(), p);
        changed
    })
}

/// Pins the profile at `path` from `root`, whose bytes are `data`.
pub fn pin_profile(root: &Path, path: &str, data: &[u8]) -> Result<(), Box<Diagnostic>> {
    change(root, |pins| {
        pins.profiles.insert(path.to_owned(), digest(data));
    })
}

/// That `data` is the profile at `path` which the lock at `root` pins (E020).
pub fn check_profile(root: &Path, path: &str, data: &[u8]) -> Result<(), Box<Diagnostic>> {
    let text = std::fs::read_to_string(root.join("yan.lock")).unwrap_or_default();
    let message = match read(&text).profiles.get(path) {
        Some(want) if *want == digest(data) => return Ok(()),
        Some(want) => yan_diag::message("E020.profile_hash", &[("path", path), ("want", want)]),
        None => yan_diag::message("E020.profile_unpinned", &[("path", path)]),
    };
    Err(lock::fail("E020", message))
}

/// What of the imported modules of the package at `root` is not as `yan ffi import` left it: the module, and why.
pub fn edits(root: &Path) -> Vec<(String, String)> {
    let text = std::fs::read_to_string(root.join("yan.lock")).unwrap_or_default();
    let mut out = Vec::new();
    for p in read(&text).modules.into_values() {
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

    #[test]
    fn a_profile_is_held_to_the_digest_that_the_lock_has() {
        let d = tempfile::tempdir().unwrap();
        let root = d.path();
        let code = |path: &str, data: &[u8]| check_profile(root, path, data).map_err(|d| d.message);
        let unpinned = code("app.yprof", b"1").unwrap_err();
        assert!(unpinned.contains("does not pin `app.yprof`"), "{unpinned}");

        std::fs::write(root.join("app.yprof"), "1").unwrap();
        pin_profile(root, "app.yprof", b"1").unwrap();
        code("app.yprof", b"1").unwrap();
        let other = code("app.yprof", b"2").unwrap_err();
        assert!(other.contains(&digest(b"1")), "{other}");

        // An import and a new lock leave it, and a profile that is gone is not kept.
        std::fs::create_dir(root.join("ffi")).unwrap();
        std::fs::write(root.join("ffi/a.yn"), "a").unwrap();
        pin(root, of("ffi.a")).unwrap();
        code("app.yprof", b"1").unwrap();
        assert!(keep(root, lock::EMPTY).contains("[[profile]]"));
        std::fs::remove_file(root.join("app.yprof")).unwrap();
        assert!(!keep(root, lock::EMPTY).contains("[[profile]]"));
    }
}
