//! `yan approve` and `yan vendor` (19.4, R948): local approval bundles under `.yan/bundles/` and
//! the vendored copy of every locked archive.

use std::collections::HashSet;
use std::path::{Path, PathBuf};
#[cfg(unix)]
use std::{ffi::OsStr, os::unix::ffi::OsStrExt};

use crate::deps::Failure;
use crate::lock::fail;
use crate::registry::Registries;
use crate::store;

const BUNDLES: &str = ".yan/bundles";

fn bundle_dirs(root: &Path) -> [PathBuf; 2] {
    [root.join(BUNDLES), root.join("vendor/bundles")]
}

/// The digests (`sha256:...`) of the approval bundles for `name` at `version`.
pub fn approvals_of(root: &Path, name: &str, version: &str) -> Vec<String> {
    let mut found = Vec::new();
    for dir in bundle_dirs(root) {
        for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let Ok(bytes) = std::fs::read(entry.path()) else {
                continue;
            };
            let digest = format!("sha256:{}", store::sha256(&bytes));
            let Ok(v) = serde_json::from_slice::<serde_json::Value>(&bytes) else {
                continue;
            };
            let is = |k: &str, want: &str| v.get(k).and_then(|x| x.as_str()) == Some(want);
            if is("package", name) && is("version", version) && !found.contains(&digest) {
                found.push(digest);
            }
        }
    }
    found.sort();
    found
}

/// `yan approve @org/name@x.y.z`: write the bundle, then refresh the lock if the package is in it.
pub fn approve(root: &Path, spec: &str) -> Result<String, Failure> {
    let (name, version) = spec
        .rfind('@')
        .filter(|i| *i > 0)
        .map(|i| (&spec[..i], &spec[i + 1..]))
        .ok_or_else(|| Failure::Msg(format!("`{spec}` is not `@org/name@x.y.z`")))?;
    let index = Registries::load(root)?.index(name)?;
    let info = index.info(name, version)?.ok_or_else(|| {
        fail(
            "E003",
            yan_diag::message("E003.index", &[("name", name), ("version", version)]),
        )
    })?;
    let record = serde_json::json!({
        "package": name,
        "version": version,
        "digest": info.digest,
        "capability_digest": info.capability_digest,
        "publisher": info.publisher,
        "signer": "local",
    });
    let text = serde_json::to_string_pretty(&record).unwrap_or_default() + "\n";
    let digest = store::sha256(text.as_bytes());
    let dir = root.join(BUNDLES);
    std::fs::create_dir_all(&dir)
        .and_then(|()| std::fs::write(dir.join(format!("{digest}.json")), text))
        .map_err(|e| Failure::Msg(format!("cannot write the bundle: {e}")))?;
    if crate::lock::is_locked(root, name) {
        crate::lock::write(root)?;
    }
    Ok(format!(
        "approved {name} {version} (sha256:{digest}, signer local)"
    ))
}

fn write_if_changed(path: &Path, bytes: &[u8]) -> Result<bool, Failure> {
    if std::fs::read(path).is_ok_and(|old| old == bytes) {
        return Ok(false);
    }
    let io = |e: std::io::Error| Failure::Msg(format!("{}: {e}", path.display()));
    std::fs::create_dir_all(path.parent().unwrap_or(Path::new("."))).map_err(io)?;
    std::fs::write(path, bytes).map_err(io)?;
    Ok(true)
}

/// Prune only through directory handles. Each checkout-controlled component is
/// opened separately because NOFOLLOW applies only to the final component.
#[cfg(unix)]
fn prune(
    root: &Path,
    keep: [(&str, &HashSet<String>); 2],
    out: &mut Vec<String>,
) -> Result<(), Failure> {
    use rustix::fs::{AtFlags, CWD, Dir, Mode, OFlags, openat, unlinkat};
    use rustix::io::Errno;

    let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
    let io = |path: &Path, e: Errno| Failure::Msg(format!("cannot prune {}: {e}", path.display()));
    let root_fd = openat(CWD, root, flags, Mode::empty()).map_err(|e| io(root, e))?;
    let vendor = match openat(&root_fd, "vendor", flags, Mode::empty()) {
        Ok(fd) => fd,
        Err(Errno::NOENT) => return Ok(()),
        Err(e) => return Err(io(&root.join("vendor"), e)),
    };

    // Check both children before removing anything.
    let mut dirs = Vec::new();
    for (name, keep) in keep {
        let fd = match openat(&vendor, name, flags, Mode::empty()) {
            Ok(fd) => fd,
            Err(Errno::NOENT) => continue,
            Err(e) => return Err(io(&root.join("vendor").join(name), e)),
        };
        dirs.push((name, keep, fd));
    }
    for (name, keep, fd) in dirs {
        let entries = Dir::read_from(&fd).map_err(|e| io(&root.join("vendor").join(name), e))?;
        for entry in entries.flatten() {
            let file = entry.file_name();
            if matches!(file.to_bytes(), b"." | b"..") {
                continue;
            }
            let path = Path::new(OsStr::from_bytes(file.to_bytes()));
            let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
            if !keep.contains(stem) && unlinkat(&fd, file, AtFlags::empty()).is_ok() {
                out.push(format!("removed {}", Path::new(name).join(path).display()));
            }
        }
    }
    Ok(())
}

/// `yan vendor`: `vendor/archives/<sha256>.zip` and `vendor/bundles/<sha256>.json` for everything
/// `yan.lock` references, each digest verified while copying; deterministic and idempotent.
pub fn vendor(root: &Path) -> Result<Vec<String>, Failure> {
    if !cfg!(unix) {
        return Err(Failure::Msg(
            "vendor pruning requires directory-relative filesystem operations".into(),
        ));
    }
    let text = std::fs::read_to_string(root.join("yan.lock"))
        .map_err(|_| fail("E020", yan_diag::message("E020.lock_missing_run", &[])))?;
    let table: toml::Table = text.parse().map_err(|e: toml::de::Error| {
        fail(
            "E020",
            yan_diag::message("E020.lock_parse", &[("error", &e.to_string())]),
        )
    })?;
    let records = table
        .get("package")
        .and_then(toml::Value::as_array)
        .cloned()
        .unwrap_or_default();
    let configured = crate::registry::configured_store(root);
    let roots = store::roots(root, configured.as_deref());
    let registries = Registries::load(root)?;
    let (mut out, mut archives, mut bundles) = (Vec::new(), HashSet::new(), HashSet::new());
    for p in &records {
        let field = |k: &str| p.get(k).and_then(toml::Value::as_str);
        let (Some(name), Some(version), Some(digest)) =
            (field("name"), field("version"), field("digest"))
        else {
            continue;
        };
        let hex = digest.trim_start_matches("sha256:");
        let bytes = match store::find(&roots, digest)? {
            Some((_, bytes)) => bytes,
            None => {
                let bytes = registries
                    .index(name)?
                    .archive(name, version)?
                    .ok_or_else(|| {
                        fail(
                            "E020",
                            yan_diag::message(
                                "E020.no_archive",
                                &[("name", name), ("version", version)],
                            ),
                        )
                    })?;
                if store::sha256(&bytes) != hex {
                    return Err(fail(
                        "E020",
                        yan_diag::message(
                            "E020.archive_hash",
                            &[("name", name), ("version", version), ("digest", digest)],
                        ),
                    )
                    .into());
                }
                bytes
            }
        };
        archives.insert(hex.to_owned());
        if write_if_changed(
            &root.join("vendor/archives").join(format!("{hex}.zip")),
            &bytes,
        )? {
            out.push(format!("vendored {name} {version}"));
        }
        for b in p
            .get("approvals")
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
        {
            let Some(b) = b.as_str().map(|b| b.trim_start_matches("sha256:")) else {
                continue;
            };
            let found = bundle_dirs(root)
                .iter()
                .find_map(|d| std::fs::read(d.join(format!("{b}.json"))).ok());
            let Some(body) = found.filter(|body| store::sha256(body) == b) else {
                return Err(fail(
                    "E020",
                    yan_diag::message("E020.bundle", &[("bundle", b), ("name", name)]),
                )
                .into());
            };
            bundles.insert(b.to_owned());
            write_if_changed(
                &root.join("vendor/bundles").join(format!("{b}.json")),
                &body,
            )?;
        }
    }
    #[cfg(unix)]
    prune(
        root,
        [("archives", &archives), ("bundles", &bundles)],
        &mut out,
    )?;
    if out.is_empty() {
        out.push("vendor is up to date".into());
    }
    Ok(out)
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::{fs, os::unix::fs::symlink};

    #[test]
    fn prune_rejects_symlinked_directory_components() {
        let root = std::env::temp_dir().join(format!("yan-vendor-prune-{}", std::process::id()));
        fs::create_dir(&root).unwrap();

        let keep = HashSet::new();
        let mut out = Vec::new();
        let target = root.join("ordinary-dir");
        fs::create_dir(&target).unwrap();
        for component in ["vendor", "vendor/archives", "vendor/bundles"] {
            let linked = root.join(component);
            fs::create_dir_all(linked.parent().unwrap()).unwrap();
            symlink(&target, &linked).unwrap();
            let result = prune(&root, [("archives", &keep), ("bundles", &keep)], &mut out);
            fs::remove_file(linked).unwrap();
            assert!(matches!(result, Err(Failure::Msg(message)) if message.contains(component)));
            assert!(out.is_empty());
        }

        fs::remove_dir_all(root).unwrap();
    }
}
