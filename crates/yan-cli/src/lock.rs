//! `yan.lock` (19.1, R892 to R896): reading it, E019 for a newer format, E020 under `--locked`, and
//! `yan lock`, which writes it from the manifest and the workspace members.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use yan_diag::{Diagnostic, Span};

use crate::closure;
use crate::registry::{Index, Info, Registries};
use yan_db::closure::{Key, Node};
pub(crate) use yan_db::closure::{identity, requirement};

/// The newest lock `format` this toolchain reads.
const FORMAT: i64 = 1;

/// The identity a requirement `"@org/name x.y[.z]"` pins: the name and its major (the minor in 0.y.z).
pub(crate) fn fail(code: &str, message: String) -> Box<Diagnostic> {
    Box::new(Diagnostic::error(
        code,
        "yan.lock",
        Span::default(),
        "",
        message,
    ))
}

/// Check `yan.lock` of the package at `root` against its manifest requirements. A missing lock
/// is an error only under `locked`; one that is there but cannot be read as text, such as one
/// that is not UTF-8, does not parse (E020), never taken for missing. A lock is read, never
/// written.
pub fn check(
    root: &Path,
    requirements: &[String],
    locked: bool,
    offline: bool,
) -> Result<(), Box<Diagnostic>> {
    let path = root.join("yan.lock");
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return if locked && !requirements.is_empty() {
                Err(fail("E020", yan_diag::message("E020.lock_missing", &[])))
            } else {
                Ok(())
            };
        }
        Err(e) => return Err(malformed(&e.to_string())),
    };
    let table = lock_table(&text, true)?;
    if let Some(want) = table.get("pylock").and_then(toml::Value::as_str) {
        let have = std::fs::read(root.join("pylock.toml"))
            .map(|b| format!("sha256:{}", crate::store::sha256(&b)));
        if have.as_deref().ok() != Some(want) {
            return Err(fail(
                "E020",
                yan_diag::message("E020.pylock_hash", &[("want", want)]),
            ));
        }
    }
    if let Some(top) = manifest_at(root) {
        for p in table
            .get("package")
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
        {
            let ffi: Vec<String> = p
                .get("ffi")
                .and_then(toml::Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(|x| x.as_str().map(str::to_owned))
                .collect();
            let libs: Vec<String> = recorded_set(p)
                .libs
                .into_iter()
                .map(|l| format!("lib {}", l.name))
                .collect();
            consent(
                &top,
                p.get("name").and_then(toml::Value::as_str).unwrap_or(""),
                ffi.first().or(libs.first()),
            )?;
        }
    }
    if !locked {
        return Ok(());
    }
    let records: Vec<&toml::Value> = table
        .get("package")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .collect();
    let pinned: Vec<(String, String)> = records
        .iter()
        .filter_map(|p| {
            Some(identity(
                p.get("name")?.as_str()?,
                p.get("version")?.as_str()?,
            ))
        })
        .collect();
    // A requirement on the root's own identity binds to the root, which the lock does not list.
    let own = manifest_at(root).and_then(|m| Some((m.name?, m.version?)));
    let binds_root = |r: &str, id: &Key| {
        own.as_ref().is_some_and(|(n, v)| {
            identity(n, v) == *id
                && r.split_once(' ')
                    .is_some_and(|(_, want)| local_satisfies(v, want.trim()))
        })
    };
    for r in requirements {
        match requirement(r) {
            Some(id) if pinned.contains(&id) || binds_root(r, &id) => {}
            _ => {
                return Err(fail(
                    "E020",
                    yan_diag::message("E020.unpinned", &[("requirement", r)]),
                ));
            }
        }
    }
    let roots = crate::store::workspace_roots(root);
    for p in &records {
        let Some(digest) = p.get("digest").and_then(toml::Value::as_str) else {
            unpinned_record_is_local(p, manifest_at(root).as_ref())?;
            continue;
        };
        match crate::store::source(&roots, digest)? {
            Some(dir) => {
                verify_set(p, &dir)?;
                verify_identity(p, &dir)?;
            }
            None if offline => {
                return Err(fail(
                    "E020",
                    yan_diag::message("E020.offline", &[("digest", digest)]),
                ));
            }
            None => {}
        }
    }
    let nodes: Vec<Node> = crate::graph::packages(root)
        .iter()
        .map(closure::from_package)
        .collect();
    closure::check(&nodes)
}

/// E020 when a record without `digest` is not local: it needs a `path` override or a `source`
/// that is a member directory, else nothing pins its contents.
fn unpinned_record_is_local(
    record: &toml::Value,
    top: Option<&yan_elab::Manifest>,
) -> Result<(), Box<Diagnostic>> {
    let text = |k: &str| record.get(k).and_then(toml::Value::as_str);
    let member =
        text("source").is_some_and(|s| top.is_some_and(|m| m.members.iter().any(|d| d == s)));
    if text("path").is_some() || member {
        return Ok(());
    }
    Err(fail(
        "E020",
        yan_diag::message(
            "E020.record_source",
            &[("name", text("name").unwrap_or(""))],
        ),
    ))
}

/// The foreign set a `[[package]]` record states (R1034).
fn recorded_set(p: &toml::Value) -> yan_db::ForeignSet {
    let mut modules: Vec<String> = p
        .get("ffi")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|x| x.as_str().map(str::to_owned))
        .collect();
    let mut libs: Vec<yan_db::ForeignLib> = p
        .get("libs")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|x| {
            Some(yan_db::ForeignLib {
                name: x.get("name")?.as_str()?.to_owned(),
                link: x.get("link")?.as_str()?.to_owned(),
            })
        })
        .collect();
    modules.sort();
    libs.sort();
    yan_db::ForeignSet { modules, libs }
}

/// E020 when the set recomputed from the verified archive differs from the record's (R1034).
fn verify_set(record: &toml::Value, dir: &Path) -> Result<(), Box<Diagnostic>> {
    if recorded_set(record) == yan_db::foreign_set(dir) {
        return Ok(());
    }
    let name = record
        .get("name")
        .and_then(toml::Value::as_str)
        .unwrap_or("");
    Err(fail(
        "E020",
        yan_diag::message("E020.record_set", &[("name", name)]),
    ))
}

/// E020 when the foreign set an index `.info` states differs from the one recomputed from its
/// archive. The archive comes from the workspace store or the index, is hashed against the
/// `.info` digest, and is kept in the workspace store so the build that follows needs no fetch.
pub(crate) fn verify_info(
    top: &Path,
    registries: &Registries,
    name: &str,
    info: &mut Info,
) -> Result<(), Box<Diagnostic>> {
    let roots = crate::store::workspace_roots(top);
    let digest = info.digest.trim_start_matches("sha256:");
    let dir = match crate::store::source(&roots, digest)? {
        Some(dir) => dir,
        None => {
            let bytes = registries
                .index(name)?
                .archive(name, &info.version)?
                .ok_or_else(|| {
                    fail(
                        "E020",
                        yan_diag::message(
                            "E020.index_archive",
                            &[("name", name), ("version", &info.version)],
                        ),
                    )
                })?;
            if crate::store::sha256(&bytes) != digest {
                return Err(fail(
                    "E020",
                    yan_diag::message(
                        "E020.archive_hash",
                        &[
                            ("name", name),
                            ("version", &info.version),
                            ("digest", &format!("sha256:{digest}")),
                        ],
                    ),
                ));
            }
            let store = &roots[0];
            crate::store::keep(store, digest, &bytes)?;
            crate::store::unpack(store, digest, &bytes)?
        }
    };
    let have = yan_db::foreign_set(&dir);
    let mut modules = info.ffi.clone();
    let mut libs = info.libs.clone();
    modules.sort();
    libs.sort();
    if have != (yan_db::ForeignSet { modules, libs }) {
        return Err(fail(
            "E020",
            yan_diag::message(
                "E020.index_set",
                &[("name", name), ("version", &info.version)],
            ),
        ));
    }
    // The static-index conformance fixtures include manifest-less archives. There is
    // no source policy to override for those; a present manifest must parse and agree.
    let path = dir.join("package.yag");
    let source = match std::fs::read_to_string(&path) {
        Ok(source) => source,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(fail("E018", format!("{}: {e}", path.display()))),
    };
    let manifest = crate::patch::parse(&path.display().to_string(), &source)
        .ok()
        .and_then(|m| yan_elab::manifest(&m))
        .ok_or_else(|| fail("E018", yan_diag::message("E018.manifest", &[])))?;
    archive_policy(name, info, manifest)
}

/// Resolution used the index's dependencies to select versions. They must match the
/// verified archive before those edges can authorize a closure. Read its ceiling from source.
fn archive_policy(
    name: &str,
    info: &mut Info,
    manifest: yan_elab::Manifest,
) -> Result<(), Box<Diagnostic>> {
    let mut requirements = info.requirements.clone();
    requirements.sort_unstable();
    let mut dependencies = manifest.dependencies;
    dependencies.sort_unstable();
    if manifest.name.as_deref() != Some(name)
        || manifest.version.as_deref() != Some(info.version.as_str())
    {
        return Err(fail(
            "E020",
            yan_diag::message(
                "E020.identity",
                &[
                    ("name", name),
                    ("version", &info.version),
                    ("archive_name", manifest.name.as_deref().unwrap_or("")),
                    ("archive_version", manifest.version.as_deref().unwrap_or("")),
                ],
            ),
        ));
    }
    if requirements != dependencies {
        return Err(fail(
            "E020",
            format!(
                "the index dependencies of `{name}` {} differ from its verified archive",
                info.version
            ),
        ));
    }
    info.ceiling = manifest.capabilities;
    Ok(())
}

/// E020 when the archive's own manifest names another package or version than the record: the
/// closure check keys on the record, so the two must be one fact.
fn verify_identity(record: &toml::Value, dir: &Path) -> Result<(), Box<Diagnostic>> {
    let Some(m) = manifest_at(dir) else {
        return Ok(());
    };
    let field = |k: &str| record.get(k).and_then(toml::Value::as_str);
    let differs = |have: Option<&str>, want: Option<&str>| have.is_some() && have != want;
    if differs(m.name.as_deref(), field("name")) || differs(m.version.as_deref(), field("version"))
    {
        return Err(fail(
            "E020",
            yan_diag::message(
                "E020.identity",
                &[
                    ("name", field("name").unwrap_or("")),
                    ("version", field("version").unwrap_or("")),
                    ("archive_name", m.name.as_deref().unwrap_or("")),
                    ("archive_version", m.version.as_deref().unwrap_or("")),
                ],
            ),
        ));
    }
    Ok(())
}

/// E019: the lock's `format` is newer than this toolchain reads.
fn newer_format(format: i64) -> Box<Diagnostic> {
    fail(
        "E019",
        yan_diag::message(
            "E019",
            &[
                ("format", &format.to_string()),
                ("version", env!("CARGO_PKG_VERSION")),
                ("max", &FORMAT.to_string()),
            ],
        ),
    )
}

/// E020 for a `yan.lock` that does not parse, with the way out: `yan lock --recover` (R896).
pub(crate) fn malformed(error: &str) -> Box<Diagnostic> {
    Box::new(
        Diagnostic::error(
            "E020",
            "yan.lock",
            Span::default(),
            "",
            yan_diag::message("E020.lock_parse", &[("error", error)]),
        )
        .with_note(yan_diag::message("E020.note_recover", &[])),
    )
}

/// The bytes of `yan.lock`, or none when there is no lock.
fn lock_bytes(root: &Path) -> Result<Option<Vec<u8>>, Box<Diagnostic>> {
    match std::fs::read(root.join("yan.lock")) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(fail("E020", format!("cannot read yan.lock: {e}"))),
    }
}

fn lock_table(text: &str, require_format: bool) -> Result<toml::Table, Box<Diagnostic>> {
    let table: toml::Table = text
        .parse()
        .map_err(|e: toml::de::Error| malformed(&e.to_string()))?;
    let format = table.get("format").and_then(toml::Value::as_integer);
    match format {
        Some(f) if f > FORMAT => return Err(newer_format(f)),
        Some(_) => {}
        None if !require_format && !table.contains_key("format") => {}
        None => return Err(fail("E020", yan_diag::message("E020.lock_format", &[]))),
    }
    Ok(table)
}

/// The `[[package]]` records of an existing lock, with errors kept for security gates.
pub(crate) fn read_records(root: &Path) -> Result<Vec<toml::Value>, Box<Diagnostic>> {
    lock_bytes(root)?.map_or(Ok(Vec::new()), |bytes| bytes_records(&bytes))
}

/// The `[[package]]` records of lock bytes; text that is not UTF-8 does not parse.
fn bytes_records(bytes: &[u8]) -> Result<Vec<toml::Value>, Box<Diagnostic>> {
    checked_records(std::str::from_utf8(bytes).map_err(|e| malformed(&e.to_string()))?)
}

/// The `[[package]]` records of lock text, with errors kept for security gates.
pub(crate) fn checked_records(text: &str) -> Result<Vec<toml::Value>, Box<Diagnostic>> {
    package_records(lock_table(text, true)?)
}

fn package_records(mut table: toml::Table) -> Result<Vec<toml::Value>, Box<Diagnostic>> {
    match table.remove("package") {
        Some(toml::Value::Array(records)) => Ok(records),
        None => Ok(Vec::new()),
        _ => Err(malformed(
            "`package` is not an array of `[[package]]` records",
        )),
    }
}

pub(crate) fn records(root: &Path) -> Vec<toml::Value> {
    std::fs::read_to_string(root.join("yan.lock"))
        .map_or_else(|_| Vec::new(), |text| parse_records(&text))
}

/// Best-effort graph discovery accepts legacy locks without a header, but never uses records
/// from a declared format that this toolchain does not understand.
pub(crate) fn parse_records(text: &str) -> Vec<toml::Value> {
    lock_table(text, false)
        .and_then(package_records)
        .unwrap_or_default()
}

/// Whether `yan.lock` has a record for `name`, at any version.
pub fn is_locked(root: &Path, name: &str) -> bool {
    records(root)
        .iter()
        .any(|p| p.get("name").and_then(toml::Value::as_str) == Some(name))
}

/// The registry version `yan.lock` records for the package a requirement names.
pub(crate) fn locked_registry_version(
    root: &Path,
    name: &str,
    version: &str,
) -> Result<Option<String>, Box<Diagnostic>> {
    let key = identity(name, version);
    Ok(read_records(root)?.iter().find_map(|p| {
        if p.get("path").is_some() || p.get("digest").is_none() {
            return None;
        }
        let v = p.get("version")?.as_str()?;
        (identity(p.get("name")?.as_str()?, v) == key).then(|| v.to_owned())
    }))
}

pub(crate) fn manifest_at(dir: &Path) -> Option<yan_elab::Manifest> {
    let src = std::fs::read_to_string(dir.join("package.yag")).ok()?;
    parse_manifest(&src)
}

/// The manifest `src` holds, or its errors: text that does not parse or is no data (E144), no
/// `Package(...)`, and what [`yan_elab::manifest_fields`] does not take.
pub(crate) fn checked_manifest(src: &str) -> Result<yan_elab::Manifest, Vec<Diagnostic>> {
    let error = |code: &str, at, message| {
        Diagnostic::error(code, "package.yag", at, "", message).with_item("package")
    };
    let (m, mut bad) = yan_yag::parse("package.yag", src, false);
    bad.retain(|d| d.severity == yan_diag::Severity::Error);
    if let Some(m) = &m {
        let calls = yan_yag::profile::violations(m).into_iter();
        bad.extend(calls.map(|(at, why)| error("E144", at, why)));
        if bad.is_empty() {
            let issues = yan_elab::manifest_fields::issues(m).into_iter();
            bad.extend(issues.map(|i| error(i.code, i.span, i.message)));
        }
    }
    if !bad.is_empty() {
        return Err(bad);
    }
    m.and_then(|m| yan_elab::manifest(&m)).ok_or_else(|| {
        let message = yan_diag::message("E018.no_package", &[]);
        vec![error("E018", yan_db::Refused::TOP, message)]
    })
}

pub(crate) fn parse_manifest(src: &str) -> Option<yan_elab::Manifest> {
    let (m, _) = yan_yag::parse("package.yag", src, false);
    yan_elab::manifest(&m?)
}

/// Numeric dotted components, so that `1.10` orders after `1.9`.
pub(crate) fn parts(version: &str) -> Vec<u64> {
    crate::registry::version_core(version)
        .split('.')
        .map(|p| p.parse().unwrap_or(0))
        .collect()
}

struct Locked {
    name: String,
    version: String,
    source: String,
    key: (String, String),
    digest: Option<String>,
    capability_digest: Option<String>,
    /// The `ffi` modules and extern libraries the package holds (R1018).
    ffi: Vec<String>,
    libs: Vec<yan_db::ForeignLib>,
    publisher: Option<String>,
    approvals: Vec<String>,
    rebuilds: Vec<String>,
    /// The directory of an override, relative to the root (R950).
    path: Option<String>,
    /// The subgraphs that use the package: `dep`, `dev`, `tool` (R951).
    kinds: Vec<&'static str>,
}

const MAX_ROUNDS: usize = 64;

#[derive(Clone)]
/// The greatest stable minimum (R894), or an exact prerelease (R643).
struct Min {
    name: String,
    want: String,
    requirers: Vec<String>,
}

fn raise(mins: &mut BTreeMap<Key, Min>, requirer: &str, req: &str) -> Result<(), Box<Diagnostic>> {
    let Some((name, want)) = req.split_once(' ') else {
        return Err(fail(
            "E018",
            yan_diag::message("E018.requirement", &[("requirement", req)]),
        ));
    };
    let want = want.trim();
    let min = mins.entry(identity(name, want)).or_insert_with(|| Min {
        name: name.to_owned(),
        want: want.to_owned(),
        requirers: Vec::new(),
    });
    if !min.requirers.iter().any(|r| r == requirer) {
        min.requirers.push(requirer.to_owned());
    }
    if crate::registry::is_prerelease(want) || crate::registry::is_prerelease(&min.want) {
        if min.want != want {
            return Err(min.unsatisfied(&format!("{} and {want}", min.want)));
        }
    } else if parts(want) > parts(&min.want) {
        min.want = want.to_owned();
    }
    Ok(())
}

impl Min {
    fn unsatisfied(&self, want: &str) -> Box<Diagnostic> {
        fail(
            "E021",
            yan_diag::message(
                "E021.unsatisfied",
                &[
                    ("name", &self.name),
                    ("want", want),
                    ("requirers", &self.requirers.join(", ")),
                ],
            ),
        )
    }
}

/// Workspace and override versions have numeric minimums, but prereleases must match exactly.
pub(crate) fn local_satisfies(version: &str, want: &str) -> bool {
    if crate::registry::is_prerelease(version) || crate::registry::is_prerelease(want) {
        crate::registry::satisfies(version, want)
    } else {
        parts(version) >= parts(want)
    }
}

/// Minimal version selection: the smallest published version at or above the minimum. A yanked
/// version is never newly selected but stays where the lock already pins it (19.3).
fn select(index: &Index, m: &Min, pinned: Option<&str>) -> Result<Info, Box<Diagnostic>> {
    let mut best: Option<Info> = None;
    for v in index.versions(&m.name)?.into_iter().flatten() {
        if !crate::registry::satisfies(&v, &m.want) {
            continue;
        }
        let Some(i) = index.info(&m.name, &v)? else {
            continue;
        };
        let older = best.as_ref().is_none_or(|b| {
            parts(&i.version) < parts(&b.version)
                || (parts(&i.version) == parts(&b.version) && i.version == m.want)
        });
        if (!i.yanked || pinned == Some(i.version.as_str())) && older {
            best = Some(i);
        }
    }
    let chosen = best.ok_or_else(|| m.unsatisfied(&m.want))?;
    match &chosen.malicious {
        Some(advisory) => Err(malicious(index, &m.name, &chosen, advisory)),
        None => Ok(chosen),
    }
}

/// E007 for `bad`, naming the nearest clean version above it (R947).
pub(crate) fn malicious(index: &Index, name: &str, bad: &Info, advisory: &str) -> Box<Diagnostic> {
    let lookup = || -> Result<String, Box<Diagnostic>> {
        let mut clean: Option<Info> = None;
        for v in index
            .versions(name)?
            .into_iter()
            .flatten()
            .filter(|v| parts(v) > parts(&bad.version) && !crate::registry::is_prerelease(v))
        {
            if let Some(info) = index.info(name, &v)?
                && info.malicious.is_none()
                && !info.yanked
                && clean
                    .as_ref()
                    .is_none_or(|c| parts(&info.version) < parts(&c.version))
            {
                clean = Some(info);
            }
        }
        Ok(clean.map_or("none".into(), |c| c.version))
    };
    let clean =
        lookup().unwrap_or_else(|e| format!("could not determine ({}: {})", e.code, e.message));
    fail(
        "E007",
        yan_diag::message(
            "E007",
            &[
                ("name", name),
                ("version", &bad.version),
                ("advisory", advisory),
                ("clean", &clean),
            ],
        ),
    )
}

/// The manifests of the root's `members`, each with its directory, once per directory as the
/// compiler's graph holds them, the root's own directory never; a missing one is E018.
pub(crate) fn workspace_members(
    root: &Path,
    top: &yan_elab::Manifest,
) -> Result<Vec<(String, yan_elab::Manifest)>, Box<Diagnostic>> {
    let mut dirs: Vec<&String> = Vec::new();
    for dir in &top.members {
        if !crate::graph::same_member(root, &root.join(dir))
            && !dirs
                .iter()
                .any(|d| crate::graph::same_member(&root.join(d), &root.join(dir)))
        {
            dirs.push(dir);
        }
    }
    dirs.into_iter()
        .map(|dir| {
            manifest_at(&root.join(dir))
                .map(|m| (dir.clone(), m))
                .ok_or_else(|| fail("E018", yan_diag::message("E018.member", &[("dir", dir)])))
        })
        .collect()
}

/// The members whose name and version have identity `key`, as directory, name and version: a
/// requirement with that identity resolves to such a member before any registry (R894).
pub(crate) fn members_providing<'a>(
    members: &'a [(String, yan_elab::Manifest)],
    key: &Key,
) -> impl Iterator<Item = (&'a String, &'a str, &'a str)> + 'a {
    let key = key.clone();
    members.iter().filter_map(move |(dir, m)| {
        let (n, v) = (m.name.as_deref()?, m.version.as_deref()?);
        (identity(n, v) == key).then_some((dir, n, v))
    })
}

/// A workspace package of requirement `r`'s identity: the root (no directory) or a member, as
/// (directory, name, version, key). None sends it to a registry.
type Local<'a> = (Option<&'a String>, &'a str, &'a str, Key);

fn local<'a>(
    top: &'a yan_elab::Manifest,
    members: &'a [(String, yan_elab::Manifest)],
    r: &str,
) -> Result<Option<Local<'a>>, Box<Diagnostic>> {
    let Some((name, version)) = r.split_once(' ') else {
        return Err(fail(
            "E018",
            yan_diag::message("E018.requirement", &[("requirement", r)]),
        ));
    };
    let key = identity(name, version.trim());
    let root = top
        .name
        .as_deref()
        .zip(top.version.as_deref())
        .filter(|&(n, v)| identity(n, v) == key);
    Ok(match root {
        Some((n, v)) => Some((None, n, v, key)),
        None => members_providing(members, &key)
            .next()
            .map(|(dir, n, v)| (Some(dir), n, v, key)),
    })
}

/// Whether requirement `r` binds inside the workspace (`local`); its package must meet it
/// (E021.member_below). A member is recorded in `out` once; the root is not listed.
fn bind_local(
    top: &yan_elab::Manifest,
    members: &[(String, yan_elab::Manifest)],
    r: &str,
    out: &mut Vec<Locked>,
) -> Result<bool, Box<Diagnostic>> {
    let Some((dir, n, v, key)) = local(top, members, r)? else {
        return Ok(false);
    };
    let version = r.split_once(' ').map_or("", |(_, v)| v);
    if !local_satisfies(v, version.trim()) {
        return Err(fail(
            "E021",
            yan_diag::message(
                "E021.member_below",
                &[("name", n), ("version", v), ("requirement", r)],
            ),
        ));
    }
    if let Some(dir) = dir
        && !out.iter().any(|l| l.key == key)
    {
        out.push(Locked {
            name: n.to_owned(),
            version: v.to_owned(),
            source: dir.clone(),
            key,
            digest: None,
            capability_digest: None,
            ffi: Vec::new(),
            libs: Vec::new(),
            publisher: None,
            approvals: Vec::new(),
            rebuilds: Vec::new(),
            path: None,
            kinds: Vec::new(),
        });
    }
    Ok(true)
}

/// Resolve every requirement of the package at `root` and of its members: against the members
/// first (19.1: members share one lock), then against the indexes `registries` maps (R894,
/// R895). A namespace with no mapping is E021.
fn resolve(
    root: &Path,
    top: &yan_elab::Manifest,
    registries: &Registries,
    previous: &[toml::Value],
) -> Result<Vec<Locked>, Box<Diagnostic>> {
    let members = workspace_members(root, top)?;
    // Two local packages of one identity are an error whatever their requirements resolve to.
    closure::check_identity(&closure_nodes(root, top, &members, &BTreeMap::new()))?;
    let overrides = load_overrides(root, top)?;
    let pinned = |key: &Key| {
        previous.iter().find_map(|p| {
            let (n, v) = (p.get("name")?.as_str()?, p.get("version")?.as_str()?);
            (identity(n, v) == *key).then(|| v.to_owned())
        })
    };
    let wanted = top
        .requirements
        .iter()
        .map(|r| (top.name.as_deref().unwrap_or("."), r))
        .chain(members.iter().flat_map(|(_, m)| {
            m.requirements
                .iter()
                .map(|r| (m.name.as_deref().unwrap_or("."), r))
        }));
    let mut out: Vec<Locked> = Vec::new();
    let mut mins: BTreeMap<Key, Min> = BTreeMap::new();
    for (requirer, r) in wanted {
        if !bind_local(top, &members, r, &mut out)? {
            raise(&mut mins, requirer, r)?;
        }
    }
    // Minimums are rebuilt each round from the roots and the requirements of the versions
    // currently chosen, so a superseded version's requirements stop constraining (R894).
    let roots = mins;
    let mut chosen: BTreeMap<Key, (String, Info)> = BTreeMap::new();
    let mut settled = false;
    for _ in 0..MAX_ROUNDS {
        let mut mins = roots.clone();
        for (key, (_, info)) in &chosen {
            let who = format!("{} {}", key.0, info.version);
            // A registry version's requirement on a local identity binds to it too (R894),
            // checked once the versions settle, since a superseded one's no longer applies.
            for req in &info.requirements {
                if local(top, &members, req)?.is_none() {
                    raise(&mut mins, &who, req)?;
                }
            }
        }
        let mut next: BTreeMap<Key, (String, Info)> = BTreeMap::new();
        for (key, m) in &mins {
            if let Some((path, manifest, digest, ffi)) = overrides.get(key) {
                next.insert(
                    key.clone(),
                    (
                        "override".to_owned(),
                        overridden(m, path, manifest, digest.clone(), ffi.clone())?,
                    ),
                );
                continue;
            }
            let index = registries.index(&m.name)?;
            let info = select(&index, m, pinned(key).as_deref())?;
            next.insert(key.clone(), (index.source, info));
        }
        let stable = next.len() == chosen.len()
            && next
                .iter()
                .all(|(k, (_, i))| chosen.get(k).is_some_and(|(_, c)| c.version == i.version));
        chosen = next;
        if stable {
            settled = true;
            break;
        }
    }
    if !settled {
        return Err(fail("E021", yan_diag::message("E021.unsettled", &[])));
    }
    for (_, info) in chosen.values() {
        for req in &info.requirements {
            bind_local(top, &members, req, &mut out)?;
        }
    }
    // The index is untrusted for consent (RFC 0079, #1485): a registry version's `.info` foreign
    // set must equal the one recomputed from its archive before consent reads it.
    for (key, (_, info)) in &mut chosen {
        if !overrides.contains_key(key) && !info.digest.is_empty() {
            verify_info(root, registries, &key.0, info)?;
        }
    }
    for (key, (_, info)) in &chosen {
        let lib = info.libs.first().map(|l| format!("lib {}", l.name));
        consent(top, &key.0, info.ffi.first().or(lib.as_ref()))?;
    }
    closure::check(&closure_nodes(root, top, &members, &chosen))?;
    let kinds = subgraph_kinds(top, &members, &chosen);
    // Members used as tools also need explicit tool membership for `yan x`.
    for member in &mut out {
        if let Some(kinds) = kinds
            .get(&member.key)
            .filter(|kinds| kinds.contains(&"tool"))
        {
            member.kinds.clone_from(kinds);
        }
    }
    for (key, (source, info)) in chosen {
        // Approvals bind to the final artifact; rebuild attestations are preserved as before.
        out.push(Locked {
            approvals: if overrides.contains_key(&key) {
                Vec::new()
            } else {
                crate::vendor::approvals_of(root, &key.0, &info)
            },
            rebuilds: kept(previous, &key.0, &info.version, "rebuilds"),
            capability_digest: info.capability_digest,
            ffi: info.ffi,
            libs: info.libs,
            name: key.0.clone(),
            version: info.version,
            source,
            kinds: kinds.get(&key).cloned().unwrap_or_default(),
            path: overrides.get(&key).map(|(p, ..)| p.clone()),
            digest: Some(info.digest).filter(|d| !d.is_empty()),
            // An override keeps the publisher its (name, major) was pinned to, so returning to the
            // registry is still checked against that identity (E005, 19.4).
            publisher: if overrides.contains_key(&key) {
                previous
                    .iter()
                    .find(|p| {
                        p.get("name")
                            .and_then(toml::Value::as_str)
                            .zip(p.get("version").and_then(toml::Value::as_str))
                            .is_some_and(|(n, v)| identity(n, v) == key)
                    })
                    .and_then(|p| p.get("publisher")?.as_str())
                    .map(str::to_owned)
            } else {
                Some(info.publisher).filter(|p| !p.is_empty())
            },
            key,
        });
    }
    out.sort_by(|a, b| a.key.cmp(&b.key));
    Ok(out)
}

/// The graph the closure check reads at resolution: the root, the members and every chosen package.
fn closure_nodes(
    root: &Path,
    top: &yan_elab::Manifest,
    members: &[(String, yan_elab::Manifest)],
    chosen: &BTreeMap<Key, (String, Info)>,
) -> Vec<Node> {
    let own = |dir: &Path, m: &yan_elab::Manifest| Node {
        name: m.name.clone().unwrap_or_else(|| ".".into()),
        key: m
            .name
            .as_deref()
            .zip(m.version.as_deref())
            .map(|(n, v)| identity(n, v)),
        ceiling: m.capabilities.clone(),
        libs: yan_db::foreign_set(dir)
            .libs
            .into_iter()
            .map(|l| l.name)
            .collect(),
        deps: closure::deps_of(&m.dependencies),
        dev_deps: closure::deps_of(&m.dev_dependencies),
    };
    let mut nodes = vec![own(root, top)];
    nodes.extend(members.iter().map(|(dir, m)| own(&root.join(dir), m)));
    nodes.extend(chosen.iter().map(|(key, (_, info))| Node {
        name: key.0.clone(),
        key: Some(key.clone()),
        ceiling: info.ceiling.clone(),
        libs: info.libs.iter().map(|l| l.name.clone()).collect(),
        deps: closure::deps_of(&info.requirements),
        dev_deps: Vec::new(),
    }));
    nodes
}

/// The subgraphs each chosen package is reachable from: `dependencies` (`dep`), `dev_dependencies`
/// (`dev`) and `tools` (`tool`), from the root and the members (R951).
fn subgraph_kinds(
    top: &yan_elab::Manifest,
    members: &[(String, yan_elab::Manifest)],
    chosen: &BTreeMap<Key, (String, Info)>,
) -> BTreeMap<Key, Vec<&'static str>> {
    let mut out: BTreeMap<Key, Vec<&'static str>> = BTreeMap::new();
    let manifests: Vec<&yan_elab::Manifest> = std::iter::once(top)
        .chain(members.iter().map(|(_, m)| m))
        .collect();
    type Roots = fn(&yan_elab::Manifest) -> &Vec<String>;
    let kinds: [(&'static str, Roots); 3] = [
        ("dep", |m| &m.dependencies),
        ("dev", |m| &m.dev_dependencies),
        ("tool", |m| &m.tools),
    ];
    for (kind, roots) in kinds {
        let mut todo: Vec<Key> = manifests
            .iter()
            .flat_map(|m| roots(m))
            .filter_map(|r| requirement(r))
            .collect();
        let mut seen: Vec<Key> = Vec::new();
        while let Some(key) = todo.pop() {
            if seen.contains(&key) {
                continue;
            }
            if let Some((_, member)) = members.iter().find(|(_, member)| {
                member
                    .name
                    .as_deref()
                    .zip(member.version.as_deref())
                    .is_some_and(|(n, v)| identity(n, v) == key)
            }) {
                todo.extend(member.dependencies.iter().filter_map(|r| requirement(r)));
            } else if top
                .name
                .as_deref()
                .zip(top.version.as_deref())
                .is_some_and(|(n, v)| identity(n, v) == key)
            {
                todo.extend(top.dependencies.iter().filter_map(|r| requirement(r)));
            } else if let Some((_, info)) = chosen.get(&key) {
                todo.extend(info.requirements.iter().filter_map(|r| requirement(r)));
            }
            out.entry(key.clone()).or_default().push(kind);
            seen.push(key);
        }
    }
    out
}

/// An override's package: where it is recorded, its manifest and, for a git commit, the digest of
/// its archive.
type Overridden = (
    String,
    yan_elab::Manifest,
    Option<String>,
    yan_db::ForeignSet,
);

/// The root's `overrides` (R950): `"@org/name major": "path/to/dir"` or
/// `"git+https://host/repo@<commit> sha256:<hex>"`, each replacing that (name, major).
fn load_overrides(
    root: &Path,
    top: &yan_elab::Manifest,
) -> Result<BTreeMap<Key, Overridden>, Box<Diagnostic>> {
    let mut out = BTreeMap::new();
    for (key, path) in &top.overrides {
        let (name, major) = key.split_once(' ').ok_or_else(|| {
            fail(
                "E018",
                yan_diag::message("E018.override_key", &[("key", key)]),
            )
        })?;
        let (recorded, dir, digest) = match path.strip_prefix("git+") {
            Some(spec) => {
                let (url, commit, digest) = git_spec(key, spec)?;
                let dir = fetch_git(root, key, url, commit, digest)?;
                (
                    format!("git+{url}@{commit}"),
                    dir,
                    Some(format!("sha256:{digest}")),
                )
            }
            None if path.contains("://") => {
                return Err(fail(
                    "E017",
                    yan_diag::message("E017.override_url", &[("key", key)]),
                ));
            }
            None => (path.clone(), root.join(path), None),
        };
        let manifest = manifest_at(&dir).ok_or_else(|| {
            fail(
                "E018",
                yan_diag::message(
                    "E018.override_manifest",
                    &[("key", key), ("recorded", &recorded)],
                ),
            )
        })?;
        if manifest.name.as_deref() != Some(name) {
            return Err(fail(
                "E018",
                yan_diag::message(
                    "E018.override_name",
                    &[("key", key), ("recorded", &recorded), ("name", name)],
                ),
            ));
        }
        let ffi = yan_db::foreign_set(&dir);
        out.insert(
            identity(name, major.trim()),
            (recorded, manifest, digest, ffi),
        );
    }
    Ok(out)
}

/// `https://host/repo@<commit> sha256:<hex>`: the URL, the 40-hex commit and the archive digest.
pub(crate) fn git_spec<'a>(
    key: &str,
    spec: &'a str,
) -> Result<(&'a str, &'a str, &'a str), Box<Diagnostic>> {
    let bad = || {
        fail(
            "E018",
            yan_diag::message("E018.override_git", &[("key", key), ("spec", spec)]),
        )
    };
    let (at, digest) = spec.split_once(" sha256:").ok_or_else(bad)?;
    let (url, commit) = at.rsplit_once('@').ok_or_else(bad)?;
    let hex = |s: &str, n: usize| s.len() == n && s.bytes().all(|b| b.is_ascii_hexdigit());
    if !url.starts_with("https://") || !hex(commit, 40) || !hex(digest, 64) {
        return Err(bad());
    }
    Ok((url, commit, digest))
}

/// The unpacked tree of `commit` of `url`, whose zip archive (`git archive`) must hash to
/// `digest` (E020). The archive is looked up in the stores of the workspace at `root` in their
/// order, like a registry archive, and a fetched one is kept in the first, so a rebuild needs no
/// network (R944, R950).
pub(crate) fn fetch_git(
    root: &Path,
    key: &str,
    url: &str,
    commit: &str,
    digest: &str,
) -> Result<PathBuf, Box<Diagnostic>> {
    let roots = crate::store::workspace_roots(root);
    // A kept copy is read like any store entry and re-verified against the digest: a copy that is
    // present but refused or unreadable is E020, never replaced by a fresh fetch (RFC 0173 D6,
    // R1420).
    if let Some(dir) = crate::store::source(&roots, digest)? {
        return Ok(dir);
    }
    let store = &roots[0];
    let git = |dir: &Path, args: &[&str]| {
        let out = std::process::Command::new("git")
            .args(args)
            .current_dir(dir)
            .output()
            .map_err(|e| {
                fail(
                    "E017",
                    yan_diag::message("E017.git_run", &[("key", key), ("error", &e.to_string())]),
                )
            })?;
        if out.status.success() {
            Ok(out.stdout)
        } else {
            Err(fail(
                "E017",
                yan_diag::message(
                    "E017.git_failed",
                    &[
                        ("key", key),
                        ("command", args[0]),
                        ("stderr", String::from_utf8_lossy(&out.stderr).trim()),
                    ],
                ),
            ))
        }
    };
    let io = |e: std::io::Error| {
        fail(
            "E017",
            yan_diag::message(
                "E017.override_io",
                &[("key", key), ("error", &e.to_string())],
            ),
        )
    };
    // Each fetch has a scratch repository of its own, removed when it ends: workspaces sharing a
    // store may fetch the same commit at once.
    std::fs::create_dir_all(store).map_err(io)?;
    let tmp = tempfile::Builder::new()
        .prefix(&format!("git-{digest}-"))
        .tempdir_in(store)
        .map_err(io)?;
    git(tmp.path(), &["init", "--quiet"])?;
    git(
        tmp.path(),
        &["fetch", "--quiet", "--depth", "1", url, commit],
    )?;
    let bytes = git(tmp.path(), &["archive", "--format=zip", commit])?;
    tmp.close().map_err(io)?;
    // Bounded like a registry archive, so the kept copy can be read back.
    if bytes.len() as u64 > crate::store::ARCHIVE_BYTES {
        return Err(io(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!("archive exceeds {} bytes", crate::store::ARCHIVE_BYTES),
        )));
    }
    if crate::store::sha256(&bytes) != digest {
        return Err(fail(
            "E020",
            yan_diag::message(
                "E020.override_archive",
                &[("key", key), ("commit", commit), ("digest", digest)],
            ),
        ));
    }
    crate::store::keep(store, digest, &bytes)?;
    crate::store::unpack(store, digest, &bytes)
}

/// The version an override stands for, which must meet the accumulated minimum.
fn overridden(
    m: &Min,
    path: &str,
    manifest: &yan_elab::Manifest,
    digest: Option<String>,
    foreign: yan_db::ForeignSet,
) -> Result<Info, Box<Diagnostic>> {
    let version = manifest.version.clone().unwrap_or_default();
    if !local_satisfies(&version, &m.want) {
        return Err(fail(
            "E021",
            yan_diag::message(
                "E021.override_below",
                &[
                    ("path", path),
                    ("version", &version),
                    ("name", &m.name),
                    ("want", &m.want),
                    ("requirers", &m.requirers.join(", ")),
                ],
            ),
        ));
    }
    Ok(Info {
        version,
        digest: digest.unwrap_or_default(),
        publisher: String::new(),
        capability_digest: None,
        ceiling: manifest.capabilities.clone(),
        ffi: foreign.modules,
        libs: foreign.libs,
        requirements: manifest.dependencies.clone(),
        yan: manifest.yan.clone(),
        yanked: false,
        yank_reason: None,
        fixes: Vec::new(),
        affects: Vec::new(),
        malicious: None,
        published: 0,
    })
}

/// E023: a package holding `ffi` modules or extern libraries that the root's `allow_ffi` does not
/// name (R1018, R1019). The consent is by name, so an update that gives a package its first
/// `ffi` module is refused too.
fn consent(
    top: &yan_elab::Manifest,
    name: &str,
    foreign: Option<&String>,
) -> Result<(), Box<Diagnostic>> {
    match foreign {
        Some(first) if !top.allow_ffi.iter().any(|a| a == name) => Err(fail(
            "E023",
            yan_diag::message("E023.resolved", &[("name", name), ("first", first)]),
        )),
        _ => Ok(()),
    }
}

pub(crate) fn quoted(s: &str) -> String {
    toml::Value::String(s.to_owned()).to_string()
}

/// The canonical text: `format` first, records sorted by (name, major), fields in fixed order.
fn render(packages: &[Locked], pylock: Option<&str>) -> String {
    let mut text = format!("format = {FORMAT}\n");
    if let Some(d) = pylock {
        text += &format!("pylock = {}\n", quoted(d));
    }
    for p in packages {
        text += &format!(
            "\n[[package]]\nname = {}\nversion = {}\nsource = {}\n",
            quoted(&p.name),
            quoted(&p.version),
            quoted(&p.source)
        );
        for (field, value) in [
            ("digest", &p.digest),
            ("capability_digest", &p.capability_digest),
            ("publisher", &p.publisher),
            ("path", &p.path),
        ] {
            if let Some(v) = value {
                text += &format!("{field} = {}\n", quoted(v));
            }
        }
        for (field, values) in [("approvals", &p.approvals), ("rebuilds", &p.rebuilds)] {
            if !values.is_empty() {
                let items: Vec<_> = values.iter().map(|v| quoted(v)).collect();
                text += &format!("{field} = [{}]\n", items.join(", "));
            }
        }
        if !p.ffi.is_empty() {
            let items: Vec<_> = p.ffi.iter().map(|k| quoted(k)).collect();
            text += &format!("ffi = [{}]\n", items.join(", "));
        }
        if !p.libs.is_empty() {
            let items: Vec<_> = p
                .libs
                .iter()
                .map(|l| {
                    format!(
                        "{{ name = {}, link = {} }}",
                        quoted(&l.name),
                        quoted(&l.link)
                    )
                })
                .collect();
            text += &format!("libs = [{}]\n", items.join(", "));
        }
        if !p.kinds.is_empty() {
            let items: Vec<_> = p.kinds.iter().map(|k| quoted(k)).collect();
            text += &format!("kinds = [{}]\n", items.join(", "));
        }
    }
    text
}

/// The digest of `pylock.toml` when the root or a member declares `python` requirements: the
/// environment is `uv`'s, the lock pins its result (R950). A missing file is E021.
fn pylock_digest(root: &Path, top: &yan_elab::Manifest) -> Result<Option<String>, Box<Diagnostic>> {
    let python = !top.python.is_empty()
        || top
            .members
            .iter()
            .any(|d| manifest_at(&root.join(d)).is_some_and(|m| !m.python.is_empty()));
    if !python {
        return Ok(None);
    }
    let bytes = std::fs::read(root.join("pylock.toml"))
        .map_err(|_| fail("E021", yan_diag::message("E021.pylock", &[])))?;
    Ok(Some(format!("sha256:{}", crate::store::sha256(&bytes))))
}

pub(crate) enum Gate<'a> {
    None,
    Agent(&'a str, &'a str),
}

pub(crate) struct Prepared {
    packages: Vec<Locked>,
    previous: Vec<toml::Value>,
    pylock: Option<String>,
}

/// Resolve a proposed manifest without writing either file.
pub(crate) fn prepare(
    root: &Path,
    top: &yan_elab::Manifest,
    registries: &Registries,
) -> Result<Prepared, Box<Diagnostic>> {
    prepare_from(root, top, registries, read_records(root)?)
}

/// Resolve against `previous`, the records already read from the lock.
fn prepare_from(
    root: &Path,
    top: &yan_elab::Manifest,
    registries: &Registries,
    previous: Vec<toml::Value>,
) -> Result<Prepared, Box<Diagnostic>> {
    let packages = resolve(root, top, registries, &previous)?;
    Ok(Prepared {
        packages,
        previous,
        pylock: pylock_digest(root, top)?,
    })
}

impl Prepared {
    /// What a move of a locked version needs an approval for: a gained capability, and another
    /// publisher (19.4).
    pub(crate) fn approved(
        &self,
        root: &Path,
        registries: &Registries,
    ) -> Result<(), Box<Diagnostic>> {
        self.gains(root, registries)?;
        self.publishers()
    }

    /// E005 when the publisher of a locked package changes, unless the new version is approved.
    fn publishers(&self) -> Result<(), Box<Diagnostic>> {
        for p in &self.previous {
            let field = |k: &str| p.get(k).and_then(toml::Value::as_str);
            let (Some(name), Some(version)) = (field("name"), field("version")) else {
                continue;
            };
            let key = identity(name, version);
            let Ok(i) = self.packages.binary_search_by(|p| p.key.cmp(&key)) else {
                continue;
            };
            let to = &self.packages[i];
            let publisher = field("publisher");
            // An override that never had a pinned publisher pins none to compare.
            let unpinned_override = field("path").is_some() && publisher.is_none();
            if !unpinned_override && publisher != to.publisher.as_deref() && to.approvals.is_empty()
            {
                let message =
                    yan_diag::message("E005", &[("name", &to.name), ("version", &to.version)]);
                return Err(fail("E005", message));
            }
        }
        Ok(())
    }

    /// E005 when a locked registry package moves to a version that gains a capability, unless that
    /// version is approved (R1716). An override is the root's own choice.
    pub(crate) fn gains(
        &self,
        root: &Path,
        registries: &Registries,
    ) -> Result<(), Box<Diagnostic>> {
        for p in &self.previous {
            let field = |k: &str| p.get(k).and_then(toml::Value::as_str);
            let (Some(name), Some(version), Some(digest), None) = (
                field("name"),
                field("version"),
                field("digest"),
                field("path"),
            ) else {
                continue;
            };
            let key = identity(name, version);
            let Ok(i) = self.packages.binary_search_by(|p| p.key.cmp(&key)) else {
                continue;
            };
            let to = &self.packages[i];
            if to.version == version || to.path.is_some() || !to.approvals.is_empty() {
                continue;
            }
            let moved = crate::gains::Moved {
                name,
                old: (version, digest),
                new: (&to.version, to.digest.as_deref().unwrap_or_default()),
            };
            crate::gains::check(root, registries, &moved)?;
        }
        Ok(())
    }

    /// Check the exact package graph that will be written.
    pub(crate) fn finish(self, gate: Gate<'_>) -> Result<String, Box<Diagnostic>> {
        let prior = self.previous.iter().filter_map(|p| {
            Some((
                identity(p.get("name")?.as_str()?, p.get("version")?.as_str()?),
                p.get("publisher").and_then(toml::Value::as_str),
                p.get("path").and_then(toml::Value::as_str).is_some(),
            ))
        });
        match gate {
            Gate::None => {}
            Gate::Agent(name, version) => {
                let key = identity(name, version);
                let chosen = self.packages.iter().find(|p| p.key == key);
                if !prior.into_iter().any(|(p, _, _)| p == key)
                    && !chosen.is_some_and(|p| !p.approvals.is_empty())
                {
                    return Err(fail(
                        "E004",
                        yan_diag::message(
                            "E004",
                            &[
                                ("name", name),
                                ("version", chosen.map_or(version, |p| &p.version)),
                            ],
                        ),
                    ));
                }
            }
        }
        Ok(render(&self.packages, self.pylock.as_deref()))
    }
}

fn lock_write_error(e: std::io::Error) -> Box<Diagnostic> {
    fail(
        "E020",
        yan_diag::message("E020.lock_write", &[("error", &e.to_string())]),
    )
}

/// Hold the same project lock from the first manifest read through publication. Keep the guard
/// file in place: removing it could give competing writers different files to lock.
pub(crate) fn project_write_guard(root: &Path) -> Result<std::fs::File, Box<Diagnostic>> {
    let file = yan_rt::beneath::open_artifact(root, Path::new(".yan/dependency-write.lock"), true)
        .map_err(lock_write_error)?;
    // A process forked by another thread holds a copy of a just-released lock until it execs, so a
    // short contention is retried before it is reported as another writer.
    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(500);
    loop {
        match file.try_lock() {
            Ok(()) => return Ok(file),
            Err(std::fs::TryLockError::WouldBlock) if std::time::Instant::now() < deadline => {
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            Err(std::fs::TryLockError::WouldBlock) => {
                return Err(lock_write_error(std::io::Error::other(
                    "another dependency command is writing this project",
                )));
            }
            Err(std::fs::TryLockError::Error(e)) => return Err(lock_write_error(e)),
        }
    }
}

/// `yan lock`: write `yan.lock` for the package at `root`. Returns whether the file changed. A
/// lock that does not parse is refused, so its publisher records are never dropped unseen.
pub fn write(root: &Path) -> Result<bool, Box<Diagnostic>> {
    write_lock(root, None)
}

/// `yan lock --recover`: as `yan lock`, but a lock that does not parse is rebuilt from the records
/// that still parse one by one (R896). Returns whether the file changed. When the lock did not
/// parse, a summary and then each record the new lock no longer carries go to `report`, one per
/// line, before the new lock replaces the old one: they are the only record of what it drops, so
/// an interruption must not lose them with the old lock (R1418). A report that cannot be written
/// leaves the old lock in place.
pub fn recover(root: &Path, report: &mut dyn std::io::Write) -> Result<bool, Box<Diagnostic>> {
    write_lock(root, Some(report))
}

fn write_lock(
    root: &Path,
    recover: Option<&mut dyn std::io::Write>,
) -> Result<bool, Box<Diagnostic>> {
    let _guard = project_write_guard(root)?;
    let src = std::fs::read_to_string(root.join("package.yag"))
        .map_err(|_| fail("E018", yan_diag::message("E018.manifest", &[])))?;
    let top = checked_manifest(&src).map_err(|mut ds| Box::new(ds.remove(0)))?;
    let registries = Registries::load(root)?;
    let (previous, salvaged) = match lock_bytes(root)? {
        None => (Vec::new(), None),
        Some(bytes) => match refuse_newer_format(&bytes).and_then(|()| bytes_records(&bytes)) {
            Ok(records) => (records, None),
            Err(d) if d.code == "E019" => return Err(d),
            Err(_) if recover.is_some() => {
                let salvaged = Salvage::of(&bytes);
                let records = salvaged.records.iter().map(|(_, r)| r.clone()).collect();
                (records, Some(salvaged))
            }
            Err(d) => return Err(d),
        },
    };
    let prepared = prepare_from(root, &top, &registries, previous)?;
    // A requirement edited by hand moves versions too. A salvaged record may have lost its
    // publisher, which the report names.
    match salvaged {
        Some(_) => prepared.gains(root, &registries)?,
        None => prepared.approved(root, &registries)?,
    }
    let report = salvaged.map(|s| s.report(&prepared.packages));
    let text = prepared.finish(Gate::None)?;
    let staged = stage_lock(root, &text)?;
    if let (Some(lines), Some(out)) = (report, recover) {
        print_report(out, &lines)?;
    }
    install_lock(root, staged)
}

/// Write `lines` to `out` and flush them, so they are out before the lock they describe is
/// installed; the lock is not written when they cannot be.
fn print_report(out: &mut dyn std::io::Write, lines: &[String]) -> Result<(), Box<Diagnostic>> {
    lines
        .iter()
        .try_for_each(|l| writeln!(out, "{l}"))
        .and_then(|()| out.flush())
        .map_err(|e| {
            lock_write_error(std::io::Error::other(format!(
                "the report of what the rebuilt lock drops could not be printed ({e})"
            )))
        })
}

/// The strings of `field` across every earlier record of `name` at `version`, in file order and
/// without repeats, so a duplicate record's attestations are not lost.
fn kept(previous: &[toml::Value], name: &str, version: &str, field: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let values = previous
        .iter()
        .filter(|p| {
            p.get("name").and_then(toml::Value::as_str) == Some(name)
                && p.get("version").and_then(toml::Value::as_str) == Some(version)
        })
        .filter_map(|p| p.get(field)?.as_array())
        .flatten()
        .filter_map(toml::Value::as_str);
    for v in values {
        if !out.iter().any(|o| o == v) {
            out.push(v.to_owned());
        }
    }
    out
}

/// E019 when the lock states a `format` newer than this toolchain reads, whether or not the rest
/// parses: rewriting such a lock would drop what this toolchain cannot read (19.1). The preamble
/// before the first `[[package]]` header is read whole, or line by line when it does not parse.
fn refuse_newer_format(bytes: &[u8]) -> Result<(), Box<Diagnostic>> {
    let lines: Vec<&[u8]> = bytes.split(|b| *b == b'\n').collect();
    let head = &lines[..package_headers(&lines)
        .first()
        .copied()
        .unwrap_or(lines.len())];
    let format = |t: toml::Table| t.get("format")?.as_integer();
    let stated = Salvage::table(head).map_or_else(
        || {
            head.iter()
                .find_map(|l| Salvage::table(std::slice::from_ref(l)).and_then(format))
        },
        format,
    );
    match stated {
        Some(f) if f > FORMAT => Err(newer_format(f)),
        _ => Ok(()),
    }
}

/// The indices of the `[[package]]` header lines, spacing and a trailing comment allowed.
fn package_headers(lines: &[&[u8]]) -> Vec<usize> {
    (0..lines.len())
        .filter(|&i| {
            let line = lines[i];
            let code = line
                .split(|b| *b == b'#')
                .next()
                .unwrap_or(line)
                .trim_ascii();
            code.strip_prefix(b"[[")
                .and_then(|c| c.strip_suffix(b"]]"))
                .is_some_and(|key| key.trim_ascii() == b"package")
        })
        .collect()
}

/// What can be read of a `yan.lock` that does not parse as a whole. Each `[[package]]` record is
/// parsed alone, from its header line to the next, as the canonical text writes them; a record
/// that does not parse, or lacks a string `name` or `version`, is unreadable and nothing of it is
/// guessed.
struct Salvage {
    /// Each readable record with the line of its header.
    records: Vec<(usize, toml::Value)>,
    /// The header line of each unreadable record.
    unreadable: Vec<usize>,
}

impl Salvage {
    fn of(bytes: &[u8]) -> Salvage {
        let lines: Vec<&[u8]> = bytes.split(|b| *b == b'\n').collect();
        let headers = package_headers(&lines);
        let mut out = Salvage {
            records: Vec::new(),
            unreadable: Vec::new(),
        };
        for (k, &h) in headers.iter().enumerate() {
            let body = &lines[h + 1..headers.get(k + 1).copied().unwrap_or(lines.len())];
            let record = Self::table(body).filter(|t| {
                t.get("name").is_some_and(toml::Value::is_str)
                    && t.get("version").is_some_and(toml::Value::is_str)
            });
            match record {
                Some(t) => out.records.push((h + 1, toml::Value::Table(t))),
                None => out.unreadable.push(h + 1),
            }
        }
        out
    }

    fn table(lines: &[&[u8]]) -> Option<toml::Table> {
        std::str::from_utf8(&lines.join(&b'\n')).ok()?.parse().ok()
    }

    /// A summary line, then one line per record of the old lock that `packages` does not carry
    /// with the same name, version and publisher, in file order.
    fn report(&self, packages: &[Locked]) -> Vec<String> {
        let read = self.records.len();
        let mut out = vec![if read == 0 {
            "yan.lock does not parse and no record in it could be read; rebuilt it from the manifest"
                .to_owned()
        } else {
            format!(
                "yan.lock does not parse; rebuilt it from the manifest and the {read} record{} that could be read",
                if read == 1 { "" } else { "s" }
            )
        }];
        let mut dropped: Vec<(usize, String)> = self
            .unreadable
            .iter()
            .map(|&line| {
                (
                    line,
                    format!("yan.lock:{line}: dropped a record that does not parse"),
                )
            })
            .collect();
        for (line, r) in &self.records {
            let field = |f: &str| r.get(f).and_then(toml::Value::as_str);
            let (name, version, publisher) = (
                field("name").unwrap_or_default(),
                field("version").unwrap_or_default(),
                field("publisher"),
            );
            let carried = packages.iter().any(|p| {
                p.name == name && p.version == version && p.publisher.as_deref() == publisher
            });
            if !carried {
                let publisher = publisher.map_or("no publisher".to_owned(), |p| {
                    format!("publisher {}", quoted(p))
                });
                dropped.push((
                    *line,
                    format!("yan.lock:{line}: dropped {name} {version}, {publisher}"),
                ));
            }
        }
        dropped.sort();
        out.extend(dropped.into_iter().map(|(_, l)| l));
        out
    }
}

pub(crate) fn stage_lock(
    root: &Path,
    text: &str,
) -> Result<Option<tempfile::NamedTempFile>, Box<Diagnostic>> {
    stage(root, &crate::pins::keep(root, text))
}

/// The text of a lock that pins nothing.
pub(crate) const EMPTY: &str = "format = 1\n";

pub(crate) fn stage(
    root: &Path,
    text: &str,
) -> Result<Option<tempfile::NamedTempFile>, Box<Diagnostic>> {
    let path = root.join("yan.lock");
    if std::fs::read_to_string(&path).is_ok_and(|old| old == text) {
        return Ok(None);
    }
    crate::replace_file::stage(root, &path, text)
        .map(Some)
        .map_err(lock_write_error)
}

pub(crate) fn install_lock(
    root: &Path,
    staged: Option<tempfile::NamedTempFile>,
) -> Result<bool, Box<Diagnostic>> {
    let Some(staged) = staged else {
        return Ok(false);
    };
    crate::replace_file::install(staged, &root.join("yan.lock")).map_err(lock_write_error)?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A directory `members` lists twice is one member, as in the compiler's graph: it is not
    /// two packages holding one identity (E345, RFC 0176 D1).
    #[test]
    fn a_member_listed_twice_is_one_member() {
        let dir = tempfile::tempdir().unwrap();
        let http = dir.path().join("http");
        std::fs::create_dir_all(&http).unwrap();
        let manifest = "package: Package = Package(name=\"@t/http\", version=\"1.2.0\")\n";
        std::fs::write(http.join("package.yag"), manifest).unwrap();
        let top = yan_elab::Manifest {
            members: vec!["http".into(), "./http".into(), "http".into()],
            ..Default::default()
        };
        let members = workspace_members(dir.path(), &top).unwrap();
        assert_eq!(members.len(), 1);
        assert_eq!(members[0].0, "http");
    }

    /// A root that lists its own directory among `members` is one package, as in the compiler's
    /// graph: not two of one identity (E345, RFC 0176 D1).
    #[test]
    fn a_root_listed_as_its_own_member_is_the_root() {
        let dir = tempfile::tempdir().unwrap();
        let manifest = "package: Package = Package(name=\"@t/app\", version=\"1.0.0\")\n";
        std::fs::write(dir.path().join("package.yag"), manifest).unwrap();
        let top = yan_elab::Manifest {
            name: Some("@t/app".into()),
            version: Some("1.0.0".into()),
            members: vec![".".into(), "./".into()],
            ..Default::default()
        };
        assert!(workspace_members(dir.path(), &top).unwrap().is_empty());
        let registries = Registries::load(dir.path()).unwrap();
        assert!(
            resolve(dir.path(), &top, &registries, &[])
                .unwrap()
                .is_empty()
        );
    }

    /// A member's requirement on the root resolves to the root, not a registry, and locks nothing
    /// (RFC 0176 D1).
    #[test]
    fn a_member_requiring_the_root_resolves_to_it() {
        let dir = tempfile::tempdir().unwrap();
        let m = dir.path().join("m");
        std::fs::create_dir_all(&m).unwrap();
        let manifest = "package: Package = Package(name=\"@t/m\", version=\"0.1.0\", \
                        dependencies={\"app\": \"@t/app 1.0.0\"})\n";
        std::fs::write(m.join("package.yag"), manifest).unwrap();
        let top = yan_elab::Manifest {
            name: Some("@t/app".into()),
            version: Some("1.2.0".into()),
            members: vec!["m".into()],
            ..Default::default()
        };
        assert_eq!(
            workspace_members(dir.path(), &top).unwrap()[0]
                .1
                .requirements
                .len(),
            1
        );
        let registries = Registries::load(dir.path()).unwrap();
        let locked = resolve(dir.path(), &top, &registries, &[]).unwrap();
        assert!(
            locked.is_empty(),
            "{:?}",
            locked.iter().map(|l| &l.name).collect::<Vec<_>>()
        );
    }

    /// A registry version's requirement on a member's identity binds to the member, so the
    /// workspace holds one package of that identity (R894, R1452); a member below it is E021.
    #[test]
    fn a_transitive_requirement_on_a_member_resolves_to_it() {
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path();
        std::fs::create_dir_all(p.join(".yan")).unwrap();
        std::fs::write(
            p.join(".yan/config.yag"),
            "config: Config = Config(registries={\"@r\": \"index\"})\n",
        )
        .unwrap();
        let v = p.join("index/@r/dep/@v");
        std::fs::create_dir_all(&v).unwrap();
        std::fs::write(v.join("list"), "1.0.0\n").unwrap();
        std::fs::write(
            v.join("1.0.0.info"),
            r#"{"digest":"","publisher":"p","time":"2020-01-01T00:00:00Z","requirements":["@t/util 1.0.0"]}"#,
        )
        .unwrap();
        std::fs::create_dir_all(p.join("util")).unwrap();
        let util = |v: &str| {
            let m = format!("package: Package = Package(name=\"@t/util\", version=\"{v}\")\n");
            std::fs::write(p.join("util/package.yag"), m).unwrap();
        };
        let top = yan_elab::Manifest {
            name: Some("@t/app".into()),
            version: Some("1.0.0".into()),
            members: vec!["util".into()],
            requirements: vec!["@r/dep 1.0.0".into()],
            ..Default::default()
        };
        let registries = Registries::load(p).unwrap();
        util("1.2.0");
        let mut locked: Vec<_> = resolve(p, &top, &registries, &[])
            .unwrap()
            .into_iter()
            .map(|l| (l.name, l.version, l.source))
            .collect();
        locked.sort();
        assert_eq!(locked.len(), 2, "{locked:?}");
        assert_eq!(locked[0].0, "@r/dep");
        assert_eq!(locked[1], ("@t/util".into(), "1.2.0".into(), "util".into()));
        util("1.0.0-rc.1");
        let e = resolve(p, &top, &registries, &[]).err().map(|d| d.code);
        assert_eq!(e.as_deref(), Some("E021"));
    }

    /// An index under `p` mapped to `@r`, listing each (name, version, requirements).
    fn registry(p: &Path, versions: &[(&str, &str, &str)]) -> Registries {
        std::fs::create_dir_all(p.join(".yan")).unwrap();
        std::fs::write(
            p.join(".yan/config.yag"),
            "config: Config = Config(registries={\"@r\": \"index\"})\n",
        )
        .unwrap();
        for (name, version, reqs) in versions {
            let v = p.join(format!("index/@r/{name}/@v"));
            std::fs::create_dir_all(&v).unwrap();
            let list = v.join("list");
            let old = std::fs::read_to_string(&list).unwrap_or_default();
            std::fs::write(&list, format!("{old}{version}\n")).unwrap();
            let info = format!(
                r#"{{"digest":"","publisher":"p","time":"2020-01-01T00:00:00Z","requirements":[{reqs}]}}"#
            );
            std::fs::write(v.join(format!("{version}.info")), info).unwrap();
        }
        Registries::load(p).unwrap()
    }

    /// A requirement on the root from a version the resolution later supersedes is not checked
    /// (R894): only the settled versions' requirements bind.
    #[test]
    fn a_superseded_version_requirement_on_the_root_is_dropped() {
        let dir = tempfile::tempdir().unwrap();
        let registries = registry(
            dir.path(),
            &[
                ("a", "1.0.0", r#""@t/app 1.5.0""#),
                ("a", "1.1.0", ""),
                ("b", "1.0.0", r#""@r/a 1.1.0""#),
            ],
        );
        let top = yan_elab::Manifest {
            name: Some("@t/app".into()),
            version: Some("1.0.0".into()),
            requirements: vec!["@r/a 1.0.0".into(), "@r/b 1.0.0".into()],
            ..Default::default()
        };
        let mut locked: Vec<_> = resolve(dir.path(), &top, &registries, &[])
            .unwrap()
            .into_iter()
            .map(|l| (l.name, l.version))
            .collect();
        locked.sort();
        assert_eq!(
            locked,
            [
                ("@r/a".into(), "1.1.0".into()),
                ("@r/b".into(), "1.0.0".into())
            ]
        );
    }

    /// A tool that requires the root reaches the root's dependencies, which are then tools too.
    #[test]
    fn a_tool_requiring_the_root_reaches_its_dependencies() {
        let dir = tempfile::tempdir().unwrap();
        let registries = registry(
            dir.path(),
            &[("t", "1.0.0", r#""@t/app 1.0.0""#), ("lib", "1.0.0", "")],
        );
        let top = yan_elab::Manifest {
            name: Some("@t/app".into()),
            version: Some("1.0.0".into()),
            requirements: vec!["@r/t 1.0.0".into(), "@r/lib 1.0.0".into()],
            dependencies: vec!["@r/lib 1.0.0".into()],
            tools: vec!["@r/t 1.0.0".into()],
            ..Default::default()
        };
        let locked = resolve(dir.path(), &top, &registries, &[]).unwrap();
        let lib = locked.iter().find(|l| l.name == "@r/lib").unwrap();
        assert!(lib.kinds.contains(&"tool"), "{:?}", lib.kinds);
    }

    /// Two local packages of one identity are E345 before any requirement resolves.
    #[test]
    fn local_duplicates_are_e345_before_resolution() {
        let dir = tempfile::tempdir().unwrap();
        for (d, v) in [("a", "1.2.0"), ("b", "1.4.0")] {
            let p = dir.path().join(d);
            std::fs::create_dir_all(&p).unwrap();
            let manifest = format!(
                "package: Package = Package(name=\"@t/foo\", version=\"{v}\", \
                 dependencies={{\"x\": \"@none/x 1.0.0\"}})\n"
            );
            std::fs::write(p.join("package.yag"), manifest).unwrap();
        }
        let top = yan_elab::Manifest {
            members: vec!["a".into(), "b".into()],
            ..Default::default()
        };
        let registries = Registries::load(dir.path()).unwrap();
        let Err(err) = resolve(dir.path(), &top, &registries, &[]) else {
            panic!("two members named @t/foo resolved");
        };
        assert_eq!(err.code, "E345", "{}", err.message);
    }

    /// A kept override archive that is present but refused is E020 before any fetch, never
    /// replaced by a fresh `git archive` (RFC 0173 D6, R1420).
    #[test]
    fn a_refused_kept_override_archive_is_e020_without_a_fetch() {
        let dir = tempfile::tempdir().unwrap();
        let store = dir.path().join(".yan/store");
        let digest = "1".repeat(64);
        std::fs::create_dir_all(store.join("archives").join(format!("{digest}.zip"))).unwrap();
        let url = dir.path().join("no-such-repo").display().to_string();
        let err = fetch_git(dir.path(), "k", &url, &"2".repeat(40), &digest).unwrap_err();
        assert_eq!(err.code, "E020", "{}", err.message);
        assert!(!store.exists() || scratch(&store).is_empty());
    }

    fn scratch(store: &Path) -> Vec<std::ffi::OsString> {
        std::fs::read_dir(store)
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .filter(|n| n.to_string_lossy().starts_with("git-"))
            .collect()
    }

    /// A fetch works in a scratch repository of its own and removes it, also when the fetch
    /// fails, so a fetch in another workspace sharing the store is not disturbed.
    #[test]
    fn a_failed_fetch_leaves_no_scratch_repository() {
        let dir = tempfile::tempdir().unwrap();
        let store = dir.path().join(".yan/store");
        let digest = "1".repeat(64);
        let shared = store.join(format!("git-{digest}"));
        std::fs::create_dir_all(&shared).unwrap();
        let url = dir.path().join("no-such-repo").display().to_string();
        let err = fetch_git(dir.path(), "k", &url, &"2".repeat(40), &digest).unwrap_err();
        assert_eq!(err.code, "E017", "{}", err.message);
        assert!(shared.is_dir(), "another fetch's directory is left alone");
        assert_eq!(scratch(&store), [shared.file_name().unwrap().to_owned()]);
    }

    /// A kept override archive is looked up in every store of the workspace in order, like a
    /// registry archive: a copy in `vendor/` is used without a fetch (R944; #3292 item 23).
    #[test]
    fn a_kept_override_archive_in_a_later_store_is_used_without_a_fetch() {
        let dir = tempfile::tempdir().unwrap();
        let bytes = crate::store::tests::zip_of(&[("package.yag", b"x")]);
        let digest = crate::store::sha256(&bytes);
        let vendor = dir.path().join("vendor");
        std::fs::create_dir_all(vendor.join("archives")).unwrap();
        std::fs::write(
            vendor.join("archives").join(format!("{digest}.zip")),
            &bytes,
        )
        .unwrap();
        let url = dir.path().join("no-such-repo").display().to_string();
        let got = fetch_git(dir.path(), "k", &url, &"2".repeat(40), &digest)
            .unwrap_or_else(|e| panic!("{}: {}", e.code, e.message));
        assert_eq!(got, vendor.join("src").join(&digest));
        assert_eq!(std::fs::read(got.join("package.yag")).unwrap(), b"x");
        assert!(!dir.path().join(".yan/store").exists());
    }

    #[test]
    fn failed_lock_publication_preserves_the_existing_lock() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let path = root.join("yan.lock");
        std::fs::write(&path, "format = 1\n").unwrap();
        let staged = stage_lock(root, "format = 2\n").unwrap().unwrap();
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "format = 1\n");
        std::fs::remove_file(staged.path()).unwrap();
        assert_eq!(install_lock(root, Some(staged)).unwrap_err().code, "E020");
        assert_eq!(std::fs::read_to_string(path).unwrap(), "format = 1\n");
    }

    fn run(lock: Option<&str>, reqs: &[&str], locked: bool) -> Option<String> {
        let dir = std::env::temp_dir().join(format!("yan-lock-{}", std::process::id()));
        let dir = dir.join(format!(
            "{:x}",
            lock.map_or(0, |l| l.len()) + reqs.len() * 7919
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = std::fs::remove_file(dir.join("yan.lock"));
        if let Some(l) = lock {
            std::fs::write(dir.join("yan.lock"), l).unwrap();
        }
        let reqs: Vec<String> = reqs.iter().map(|s| (*s).to_owned()).collect();
        check(&dir, &reqs, locked, false).err().map(|d| d.code)
    }

    #[test]
    fn resolution_uses_the_ceiling_of_the_verified_manifest() {
        let src = "package: Package = Package(name=\"@a/b\", version=\"1.0.0\", capabilities=[])\n";
        let manifest =
            yan_elab::manifest(&crate::patch::parse("package.yag", src).unwrap()).unwrap();
        let mut info = Info {
            version: "1.0.0".into(),
            ceiling: None,
            digest: String::new(),
            publisher: String::new(),
            capability_digest: None,
            ffi: Vec::new(),
            libs: vec![yan_db::ForeignLib {
                name: "zlib".into(),
                link: "z".into(),
            }],
            requirements: Vec::new(),
            yan: None,
            yanked: false,
            yank_reason: None,
            fixes: Vec::new(),
            affects: Vec::new(),
            malicious: None,
            published: 0,
        };
        archive_policy("@a/b", &mut info, manifest.clone()).unwrap();
        assert_eq!(info.ceiling, Some(Vec::new()));
        info.requirements.push("@a/c 1.0.0".into());
        assert_eq!(
            archive_policy("@a/b", &mut info, manifest)
                .unwrap_err()
                .code,
            "E020"
        );
    }

    #[test]
    fn locked_package_with_ffi_needs_the_roots_consent() {
        let lock =
            "format = 1\n\n[[package]]\nname = \"@a/b\"\nversion = \"1.4.2\"\nffi = [\"ffi/\"]\n";
        let root = |allow: &str| {
            let dir = std::env::temp_dir().join(format!(
                "yan-lock-ffi-{}-{}",
                std::process::id(),
                allow.len()
            ));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("yan.lock"), lock).unwrap();
            std::fs::write(
                dir.join("package.yag"),
                format!("package: Package = Package(name=\"@r/root\", version=\"0.1.0\", yan=\"1.x\"{allow})\n"),
            )
            .unwrap();
            check(&dir, &[], false, false).err().map(|d| d.code)
        };
        assert_eq!(root("").as_deref(), Some("E023"));
        assert_eq!(root(", allow_ffi=[\"@a/b\"]"), None);
    }

    const LOCK: &str =
        "format = 1\n\n[[package]]\nname = \"@a/b\"\nversion = \"1.4.2\"\ndigest = \"sha256:00\"\n";

    #[test]
    fn newer_format_is_e019_even_unlocked() {
        assert_eq!(
            run(Some("format = 2\n"), &[], false).as_deref(),
            Some("E019")
        );
        assert_eq!(run(Some("format = 1\n"), &[], false), None);
    }

    #[test]
    fn missing_lock_is_e020_only_under_locked_with_dependencies() {
        assert_eq!(run(None, &["@a/b 1.4"], true).as_deref(), Some("E020"));
        assert_eq!(run(None, &["@a/b 1.4"], false), None);
        assert_eq!(run(None, &[], true), None);
    }

    /// A requirement the root's own identity meets needs no record (`yan lock` writes none).
    #[test]
    fn locked_accepts_a_requirement_the_root_meets() {
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path();
        std::fs::write(
            p.join("package.yag"),
            "package: Package = Package(name=\"@t/app\", version=\"1.2.0\")\n",
        )
        .unwrap();
        std::fs::write(p.join("yan.lock"), "format = 1\n").unwrap();
        let code = |r: &str| check(p, &[r.to_owned()], true, true).err().map(|d| d.code);
        assert_eq!(code("@t/app 1.0.0"), None);
        assert_eq!(code("@t/app 1.4.0").as_deref(), Some("E020"));
        assert_eq!(code("@t/other 1.0.0").as_deref(), Some("E020"));
    }

    #[test]
    fn locked_requires_each_name_and_major_pinned() {
        assert_eq!(run(Some(LOCK), &["@a/b 1.0"], true), None);
        assert_eq!(
            run(Some(LOCK), &["@a/b 2.0"], true).as_deref(),
            Some("E020")
        );
        assert_eq!(
            run(Some(LOCK), &["@a/c 1.0"], true).as_deref(),
            Some("E020")
        );
    }

    #[test]
    fn locked_record_without_digest_path_or_member_source_is_e020() {
        let bare = "format = 1\n\n[[package]]\nname = \"@a/b\"\nversion = \"1.4.2\"\n";
        assert_eq!(
            run(Some(bare), &["@a/b 1.0"], true).as_deref(),
            Some("E020")
        );
        let path = format!("{bare}path = \"../b\"\n");
        assert_eq!(run(Some(&path), &["@a/b 1.0"], true), None);
    }

    fn workspace(tag: &str, root_reqs: &str, member_pkg: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("yan-ws-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("b")).unwrap();
        std::fs::write(
            dir.join("package.yag"),
            format!("package: Package = Package(members=[\"b\"], dependencies=[{root_reqs}])\n"),
        )
        .unwrap();
        std::fs::write(
            dir.join("b/package.yag"),
            format!("package: Package = Package({member_pkg})\n"),
        )
        .unwrap();
        dir
    }

    #[test]
    fn writes_members_canonically_and_is_idempotent() {
        let dir = workspace("w", "\"@a/b 1.4\"", "name=\"@a/b\", version=\"1.4.2\"");
        assert!(write(&dir).unwrap());
        assert_eq!(
            std::fs::read_to_string(dir.join("yan.lock")).unwrap(),
            "format = 1\n\n[[package]]\nname = \"@a/b\"\nversion = \"1.4.2\"\nsource = \"b\"\n"
        );
        assert!(!write(&dir).unwrap());
        assert!(check(&dir, &["@a/b 1.0".into()], true, false).is_ok());
    }

    /// A malformed lock: a member record that is still carried, a record with a publisher that
    /// is not, and a truncated record (R896, RFC 0173 D5).
    const BROKEN: &str = "format = 1\n\n[[package]]\nname = \"@a/b\"\nversion = \"1.4.2\"\nsource = \"b\"\n\n[[package]]\nname = \"@r/old\"\nversion = \"2.0.0\"\nsource = \"index\"\npublisher = \"o\"\n\n[[package]]\nname = \"@r/gone\n";

    #[test]
    fn plain_lock_refuses_a_malformed_lock_and_names_recover() {
        let dir = workspace("rf", "\"@a/b 1.4\"", "name=\"@a/b\", version=\"1.4.2\"");
        std::fs::write(dir.join("yan.lock"), BROKEN).unwrap();
        let d = write(&dir).unwrap_err();
        assert_eq!(d.code, "E020");
        assert!(d.notes.iter().any(|n| n.contains("yan lock --recover")));
        assert_eq!(
            std::fs::read_to_string(dir.join("yan.lock")).unwrap(),
            BROKEN
        );
    }

    /// `recover` with its report collected as lines.
    fn recovered(dir: &Path) -> Result<(bool, Vec<String>), Box<Diagnostic>> {
        let mut out = Vec::new();
        let changed = recover(dir, &mut out)?;
        let text = String::from_utf8(out).unwrap();
        Ok((changed, text.lines().map(str::to_owned).collect()))
    }

    #[test]
    fn recover_rebuilds_a_malformed_lock_and_lists_what_it_drops() {
        let dir = workspace("rc", "\"@a/b 1.4\"", "name=\"@a/b\", version=\"1.4.2\"");
        std::fs::write(dir.join("yan.lock"), BROKEN).unwrap();
        let (changed, report) = recovered(&dir).unwrap();
        assert!(changed);
        assert_eq!(
            report,
            [
                "yan.lock does not parse; rebuilt it from the manifest and the 2 records that could be read",
                "yan.lock:8: dropped @r/old 2.0.0, publisher \"o\"",
                "yan.lock:14: dropped a record that does not parse",
            ]
        );
        assert_eq!(
            std::fs::read_to_string(dir.join("yan.lock")).unwrap(),
            "format = 1\n\n[[package]]\nname = \"@a/b\"\nversion = \"1.4.2\"\nsource = \"b\"\n"
        );
        // On a lock that parses, `--recover` is `yan lock`.
        assert_eq!(recovered(&dir).unwrap(), (false, Vec::new()));
    }

    /// A writer that records what it is given and, on each flush, what `yan.lock` then holds.
    struct Watch<'a> {
        lock: &'a Path,
        text: Vec<u8>,
        lock_at_flush: Vec<String>,
        fail: bool,
    }

    impl std::io::Write for Watch<'_> {
        fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
            if self.fail {
                return Err(std::io::Error::other("closed"));
            }
            self.text.extend_from_slice(b);
            Ok(b.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            self.lock_at_flush
                .push(std::fs::read_to_string(self.lock).unwrap());
            Ok(())
        }
    }

    /// The report of what `--recover` drops is written and flushed while the old lock is still
    /// in place, so an interruption before the new lock is installed cannot lose both (R1418).
    #[test]
    fn recover_reports_what_it_drops_before_replacing_the_lock() {
        let dir = workspace("ro", "\"@a/b 1.4\"", "name=\"@a/b\", version=\"1.4.2\"");
        let lock = dir.join("yan.lock");
        std::fs::write(&lock, BROKEN).unwrap();
        let mut out = Watch {
            lock: &lock,
            text: Vec::new(),
            lock_at_flush: Vec::new(),
            fail: false,
        };
        assert!(recover(&dir, &mut out).unwrap());
        assert_eq!(out.lock_at_flush, [BROKEN]);
        assert_eq!(String::from_utf8(out.text).unwrap().lines().count(), 3);
        assert_ne!(std::fs::read_to_string(&lock).unwrap(), BROKEN);
    }

    /// A report that cannot be written is E020 and leaves the old lock as it was.
    #[test]
    fn recover_keeps_the_lock_when_its_report_cannot_be_written() {
        let dir = workspace("rw", "\"@a/b 1.4\"", "name=\"@a/b\", version=\"1.4.2\"");
        let lock = dir.join("yan.lock");
        std::fs::write(&lock, BROKEN).unwrap();
        let mut out = Watch {
            lock: &lock,
            text: Vec::new(),
            lock_at_flush: Vec::new(),
            fail: true,
        };
        assert_eq!(recover(&dir, &mut out).unwrap_err().code, "E020");
        assert_eq!(std::fs::read_to_string(&lock).unwrap(), BROKEN);
    }

    #[test]
    fn recover_says_when_nothing_could_be_read() {
        let dir = workspace("rn", "\"@a/b 1.4\"", "name=\"@a/b\", version=\"1.4.2\"");
        std::fs::write(dir.join("yan.lock"), [0xff, b'\n', b'=']).unwrap();
        assert_eq!(write(&dir).unwrap_err().code, "E020");
        let (changed, report) = recovered(&dir).unwrap();
        assert!(changed);
        assert_eq!(
            report,
            [
                "yan.lock does not parse and no record in it could be read; rebuilt it from the manifest"
            ]
        );
    }

    #[test]
    fn recover_keeps_e019_for_a_newer_format() {
        let dir = workspace("r9", "\"@a/b 1.4\"", "name=\"@a/b\", version=\"1.4.2\"");
        let newer = "format = 9\n\n[[package]]\nname = \"@a/b\n";
        std::fs::write(dir.join("yan.lock"), newer).unwrap();
        assert_eq!(recovered(&dir).unwrap_err().code, "E019");
        assert_eq!(
            std::fs::read_to_string(dir.join("yan.lock")).unwrap(),
            newer
        );
    }

    #[test]
    fn a_newer_format_is_kept_when_the_lock_parses_or_its_preamble_does_not() {
        for (tag, newer) in [
            ("parses", "format = 9\n"),
            (
                "preamble",
                "format = 999\nbroken =\n\n[[package]]\nname = \"@a/b\"\n",
            ),
        ] {
            let dir = workspace(
                &format!("r9{tag}"),
                "\"@a/b 1.4\"",
                "name=\"@a/b\", version=\"1.4.2\"",
            );
            std::fs::write(dir.join("yan.lock"), newer).unwrap();
            assert_eq!(write(&dir).unwrap_err().code, "E019", "{tag}");
            assert_eq!(recovered(&dir).unwrap_err().code, "E019", "{tag}");
            assert_eq!(
                std::fs::read_to_string(dir.join("yan.lock")).unwrap(),
                newer
            );
        }
    }

    #[test]
    fn package_headers_allow_spacing_and_a_trailing_comment() {
        let lines: Vec<&[u8]> = vec![
            b"[[package]]",
            b"[[package]] # kept",
            b"  [[ package ]]\t",
            b"[package]",
            b"[[packages]]",
            b"# [[package]]",
        ];
        assert_eq!(package_headers(&lines), [0, 1, 2]);
    }

    #[test]
    fn kept_rebuilds_join_every_duplicate_record() {
        let previous = parse_records(
            "format = 1\n\n[[package]]\nname = \"@a/b\"\nversion = \"1.4.2\"\nrebuilds = [\"x\"]\n\n[[package]]\nname = \"@a/b\"\nversion = \"1.4.2\"\nrebuilds = [\"y\", \"x\"]\n\n[[package]]\nname = \"@a/b\"\nversion = \"1.5.0\"\nrebuilds = [\"z\"]\n",
        );
        assert_eq!(kept(&previous, "@a/b", "1.4.2", "rebuilds"), ["x", "y"]);
    }

    #[test]
    fn unprovided_or_too_old_requirement_is_e021() {
        let dir = workspace("x", "\"@a/c 1.0\"", "name=\"@a/b\", version=\"1.4.2\"");
        assert_eq!(write(&dir).unwrap_err().code, "E021");
        let dir = workspace("y", "\"@a/b 1.5\"", "name=\"@a/b\", version=\"1.4.2\"");
        assert_eq!(write(&dir).unwrap_err().code, "E021");
    }

    const Z: &[u8] = b"unsafe extern \"C\" lib zlib link \"z\"\n  safe f() -> c_int\n";

    /// A workspace whose lock pins an archive holding `ffi/z.yn`, with `record` as foreign fields.
    fn foreign_world(tag: &str, record: &str) -> (PathBuf, [String; 1]) {
        let dir = std::env::temp_dir().join(format!("yan-lock-set-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let bytes = crate::store::tests::zip_of(&[("package.yag", b""), ("ffi/z.yn", Z)]);
        let digest = crate::store::sha256(&bytes);
        std::fs::create_dir_all(dir.join("vendor/archives")).unwrap();
        std::fs::write(dir.join(format!("vendor/archives/{digest}.zip")), bytes).unwrap();
        std::fs::write(
            dir.join("yan.lock"),
            format!(
                "format = 1\n\n[[package]]\nname = \"@a/b\"\nversion = \"1.0.0\"\ndigest = \"sha256:{digest}\"\n{record}"
            ),
        )
        .unwrap();
        (dir, ["@a/b 1.0.0".to_owned()])
    }

    #[test]
    fn locked_build_recomputes_the_foreign_set_from_the_archive() {
        let ok = "ffi = [\"ffi/z.yn\"]\nlibs = [{ name = \"zlib\", link = \"z\" }]\n";
        let (dir, reqs) = foreign_world("ok", ok);
        assert!(check(&dir, &reqs, true, false).is_ok());
        for (tag, bad) in [
            ("none", ""),
            (
                "ffi",
                "ffi = [\"ffi/y.yn\"]\nlibs = [{ name = \"zlib\", link = \"z\" }]\n",
            ),
            (
                "libs",
                "ffi = [\"ffi/z.yn\"]\nlibs = [{ name = \"zlib\", link = \"zz\" }]\n",
            ),
            ("nolibs", "ffi = [\"ffi/z.yn\"]\n"),
        ] {
            let (dir, reqs) = foreign_world(tag, bad);
            assert_eq!(
                check(&dir, &reqs, true, false).unwrap_err().code,
                "E020",
                "{tag}"
            );
        }
    }

    #[test]
    fn locked_build_checks_the_ceiling_against_the_closure_libraries() {
        let ok = "ffi = [\"ffi/z.yn\"]\nlibs = [{ name = \"zlib\", link = \"z\" }]\n";
        let (dir, reqs) = foreign_world("closure", ok);
        let manifest = b"package: Package = Package(name=\"@a/b\", version=\"1.0.0\", capabilities=[\"zlib\"])\n";
        let bytes = crate::store::tests::zip_of(&[("package.yag", manifest), ("ffi/z.yn", Z)]);
        let digest = crate::store::sha256(&bytes);
        std::fs::write(dir.join(format!("vendor/archives/{digest}.zip")), bytes).unwrap();
        let lock = std::fs::read_to_string(dir.join("yan.lock")).unwrap();
        let old = lock
            .split("sha256:")
            .nth(1)
            .unwrap()
            .lines()
            .next()
            .unwrap()
            .trim_end_matches('"')
            .to_owned();
        std::fs::write(dir.join("yan.lock"), lock.replace(&old, &digest)).unwrap();
        let root = |caps: &str| {
            std::fs::write(
                dir.join("package.yag"),
                format!("package: Package = Package(name=\"@a/app\", version=\"0.1.0\", dependencies={{\"b\": \"@a/b 1.0.0\"}}, allow_ffi=[\"@a/b\"], capabilities=[{caps}])\n"),
            )
            .unwrap();
        };
        root("\"@a/b:zlib\"");
        let r = check(&dir, &reqs, true, false);
        assert!(r.is_ok(), "{:?}", r.err().map(|e| (e.code, e.message)));
        root("\"zlib\"");
        let e = check(&dir, &reqs, true, false).unwrap_err();
        assert_eq!(e.code, "E314");
        assert!(
            e.message.contains("`@a/b:zlib`") && e.message.contains("@a/app -> @a/b"),
            "{}",
            e.message
        );
    }

    #[test]
    fn libs_round_trip_through_the_lock() {
        let p = Locked {
            name: "@a/b".into(),
            version: "1.0.0".into(),
            source: "index".into(),
            key: identity("@a/b", "1.0.0"),
            digest: None,
            capability_digest: None,
            ffi: vec!["ffi/z.yn".into()],
            libs: vec![yan_db::ForeignLib {
                name: "zlib".into(),
                link: "z".into(),
            }],
            publisher: None,
            approvals: Vec::new(),
            rebuilds: Vec::new(),
            path: None,
            kinds: Vec::new(),
        };
        let text = render(&[p], None);
        assert!(
            text.contains("ffi = [\"ffi/z.yn\"]\nlibs = [{ name = \"zlib\", link = \"z\" }]\n")
        );
        let table: toml::Table = text.parse().unwrap();
        let rec = &table["package"].as_array().unwrap()[0];
        assert_eq!(recorded_set(rec).libs[0].link, "z");
    }
}
