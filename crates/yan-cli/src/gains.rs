//! An update that gains a capability (19.4, R673, R1716): a locked package moves to a version whose
//! ceiling lists what the locked version's did not.

use std::path::Path;

use yan_diag::Diagnostic;

use crate::lock::{fail, manifest_at, verify_info};
use crate::registry::Registries;
use crate::store;

/// A package's ceiling; `None` when its manifest has no `capabilities`, which grants them all.
type Ceiling = Option<Vec<String>>;

/// What one version may do, and the foreign libraries that it holds.
struct Version {
    ceiling: Ceiling,
    libs: Vec<String>,
}

/// A package whose version the new lock changes.
pub(crate) struct Moved<'a> {
    pub name: &'a str,
    pub old: (&'a str, &'a str),
    pub new: (&'a str, &'a str),
}

/// E005 when `m` gains a capability.
pub(crate) fn check(
    root: &Path,
    registries: &Registries,
    m: &Moved<'_>,
) -> Result<(), Box<Diagnostic>> {
    let read = |(version, digest)| read(root, registries, m.name, version, digest);
    // A locked version whose ceiling cannot be read had nothing that the new one may keep.
    let old = read(m.old).map_or_else(|| Some(Vec::new()), |v| v.ceiling);
    let new = read(m.new).unwrap_or(Version {
        ceiling: None,
        libs: Vec::new(),
    });
    let Some(gain) = gain(&old, &new) else {
        return Ok(());
    };
    let message = yan_diag::message(
        "E005.capabilities",
        &[("name", m.name), ("version", m.new.0), ("gain", &gain)],
    );
    Err(fail("E005", message))
}

/// What `new` grants that `old` does not, as the diagnostic names it.
fn gain(old: &Ceiling, new: &Version) -> Option<String> {
    let old = old.as_ref()?;
    let Some(ceiling) = &new.ceiling else {
        return Some("every capability, since it has no `capabilities` field".to_owned());
    };
    // `proc`, `py` and every foreign library, another package's too (R1032), are unconfined (7.1).
    let unconfined =
        |c: &String| matches!(whole(c), "proc" | "py") || c.contains(':') || new.libs.contains(c);
    let added: Vec<String> = (ceiling.iter())
        .filter(|c| !old.contains(c) && !old.iter().any(|o| o == whole(c)))
        .map(|c| match unconfined(c) {
            true => format!("`{c}`, which grants every capability"),
            false => format!("`{c}`"),
        })
        .collect();
    (!added.is_empty()).then(|| added.join(" and "))
}

/// The capability that the ceiling entry `c` narrows, as `net` for `net.only(..)`, or `c`.
fn whole(c: &str) -> &str {
    match c.split_once('(') {
        Some((path, _)) => path.split('.').next().unwrap_or(path),
        None => c,
    }
}

/// `name` at `version`: its manifest's ceiling from its archive, or the index's for an archive
/// without a manifest; `None` where neither can be read.
fn read(
    root: &Path,
    registries: &Registries,
    name: &str,
    version: &str,
    digest: &str,
) -> Option<Version> {
    let kept = store::source(
        &store::workspace_roots(root),
        digest.trim_start_matches("sha256:"),
    );
    if let Some(dir) = kept.ok().flatten()
        && let Some(m) = manifest_at(&dir)
    {
        let libs = yan_db::foreign_set(&dir).libs;
        return Some(Version {
            ceiling: m.capabilities,
            libs: libs.into_iter().map(|l| l.name).collect(),
        });
    }
    let mut info = registries.index(name).ok()?.info(name, version).ok()??;
    info.digest = digest.to_owned();
    if !digest.is_empty() {
        verify_info(root, registries, name, &mut info).ok()?;
    }
    Some(Version {
        ceiling: info.ceiling,
        libs: info.libs.into_iter().map(|l| l.name).collect(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn list(caps: &[&str]) -> Ceiling {
        Some(caps.iter().map(|c| (*c).to_owned()).collect())
    }

    #[test]
    fn a_gain_is_what_the_old_ceiling_does_not_list() {
        let g = |old: &Ceiling, new: Ceiling| {
            let libs = vec!["zlib".to_owned()];
            gain(old, &Version { ceiling: new, libs })
        };
        assert_eq!(
            g(&list(&[]), list(&["net", "counter"])).unwrap(),
            "`net` and `counter`"
        );
        assert_eq!(
            g(&list(&["io"]), list(&["io", "proc", "zlib"])).unwrap(),
            "`proc`, which grants every capability and `zlib`, which grants every capability"
        );
        assert_eq!(
            g(&list(&["net.only(\"a\")"]), list(&["net"])).unwrap(),
            "`net`"
        );
        let narrowed = list(&["net.only(connect=\"a.example:443\")"]);
        assert_eq!(g(&list(&["net"]), narrowed.clone()), None);
        assert!(g(&list(&["net.only(connect=\"b.example:443\")"]), narrowed).is_some());
        assert!(g(&list(&["io"]), None).unwrap().starts_with("every"));
        assert_eq!(g(&list(&["io", "net"]), list(&["net"])), None);
        assert_eq!(g(&None, list(&["proc"])), None);
        assert_eq!(g(&None, None), None);
    }
}
