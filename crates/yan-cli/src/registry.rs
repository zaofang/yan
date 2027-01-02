//! Static package indexes served from a directory (19.3, R636, R895): `registries` from
//! `.yan/config.yag`, `<index>/@org/name/@v/list` and `<ver>.info`.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::time::{Duration, Instant};

use ureq::http::Uri;

use std::path::{Path, PathBuf};

use yan_diag::Diagnostic;

use crate::lock::{fail, parts};

/// `min_release_age`'s default in days (19.4).
const DEFAULT_AGE_DAYS: i64 = 7;
const DAY_SECONDS: i64 = 86400;
const METADATA_TIMEOUT: Duration = Duration::from_secs(60);
const MAX_METADATA_REQUESTS: usize = 1024;
// Budget the input bytes backing retained parsed records; all reads still have a body limit.
const INFO_CACHE_BYTES: usize = 16 * 1024 * 1024;

#[derive(Default)]
struct Metadata {
    deadline: Option<Instant>,
    requests: usize,
    info_bytes: usize,
    info: HashMap<(String, String, String), Option<Info>>,
    lists: HashMap<(String, String), Option<Vec<String>>>,
}

impl Metadata {
    fn remaining(&mut self) -> Result<Duration, Box<Diagnostic>> {
        let deadline = *self
            .deadline
            .get_or_insert_with(|| Instant::now() + METADATA_TIMEOUT);
        deadline
            .checked_duration_since(Instant::now())
            .filter(|d| !d.is_zero())
            .ok_or_else(|| fail("E017", "registry metadata time limit exceeded".into()))
    }

    fn request(&mut self) -> Result<Duration, Box<Diagnostic>> {
        let remaining = self.remaining()?;
        if self.requests >= MAX_METADATA_REQUESTS {
            return Err(fail(
                "E017",
                "registry metadata request limit exceeded".into(),
            ));
        }
        self.requests += 1;
        Ok(remaining)
    }
}

#[derive(Clone, Debug)]
pub struct Info {
    pub version: String,
    pub digest: String,
    pub publisher: String,
    pub capability_digest: Option<String>,
    /// The version's declared ceiling (`.info` `capabilities`); `None` when it names none.
    pub ceiling: Option<Vec<String>>,
    /// The `ffi` modules and extern libraries of the version (`.info`, 19.2).
    pub ffi: Vec<String>,
    /// The extern libraries of the version (`.info`, R1034).
    pub libs: Vec<yan_db::ForeignLib>,
    pub requirements: Vec<String>,
    /// The version's own `yan` toolchain requirement (`.info` `yan`, R1295).
    pub yan: Option<String>,
    pub yanked: bool,
    /// The publisher's reason for the yank, as written (R949); display it through `reason_line`.
    pub yank_reason: Option<String>,
    /// Advisory ids this version fixes and is affected by (R949).
    pub fixes: Vec<String>,
    pub affects: Vec<String>,
    /// The advisory text of a malicious mark (R947).
    pub malicious: Option<String>,
    pub published: i64,
}

enum Location {
    Dir(PathBuf),
    Http(String),
}

pub struct Index {
    pub source: String,
    location: Location,
    cool_off: i64,
    exclude: Rc<HashSet<String>>,
    metadata: Rc<RefCell<Metadata>>,
}

/// Namespace to index and the cool-off, from the workspace's `.yan/config.yag` and then the
/// user's (R943).
pub struct Registries {
    entries: Vec<(String, String, PathBuf)>,
    cool_off: i64,
    /// The root's `exclude` (19.1, R1717).
    exclude: Rc<HashSet<String>>,
    metadata: Rc<RefCell<Metadata>>,
}

fn read(base: &Path) -> Result<yan_elab::Config, Box<Diagnostic>> {
    let path = base.join(".yan/config.yag");
    let src = match std::fs::read_to_string(&path) {
        Ok(src) => src,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Default::default()),
        Err(e) => return Err(fail("E018", format!("{}: {e}", path.display()))),
    };
    let (m, diagnostics) = yan_yag::parse("config.yag", &src, false);
    if let Some(d) = diagnostics
        .into_iter()
        .find(|d| d.severity == yan_diag::Severity::Error)
    {
        return Err(fail("E018", format!("{}: {}", path.display(), d.message)));
    }
    let config = m.map(|m| yan_elab::config(&m)).unwrap_or_default();
    if config.invalid_release_age
        || config
            .min_release_age
            .is_some_and(|days| days.checked_mul(DAY_SECONDS).is_none())
    {
        return Err(fail(
            "E018",
            format!(
                "{}: min_release_age must be an integer between 0 and {} days",
                path.display(),
                i64::MAX / DAY_SECONDS
            ),
        ));
    }
    match config.unknown.first() {
        Some(n) => Err(fail(
            "E018",
            yan_diag::message(
                "E018.config_field",
                &[("field", n), ("path", &path.display().to_string())],
            ),
        )),
        None => Ok(config),
    }
}

/// The `store` path of the workspace configuration, else the user's (R943).
pub fn configured_store(root: &Path) -> Option<String> {
    let workspace = read(root).ok()?.store;
    workspace.or_else(|| {
        let home = std::env::var_os("HOME")?;
        read(Path::new(&home)).ok()?.store
    })
}

fn configs(root: &Path) -> Result<(yan_elab::Config, yan_elab::Config), Box<Diagnostic>> {
    let workspace = read(root)?;
    let user = match std::env::var_os("HOME") {
        Some(home) => read(Path::new(&home))?,
        None => Default::default(),
    };
    Ok((workspace, user))
}

pub(crate) fn checked_store(root: &Path) -> Result<Option<String>, Box<Diagnostic>> {
    let (workspace, user) = configs(root)?;
    Ok(workspace.store.or(user.store))
}

impl Registries {
    pub fn load(root: &Path) -> Result<Self, Box<Diagnostic>> {
        let (workspace, user) = configs(root)?;
        let top = crate::lock::manifest_at(root).unwrap_or_default();
        let entries = [
            (root, &workspace),
            (
                Path::new(&std::env::var_os("HOME").unwrap_or_default()),
                &user,
            ),
        ]
        .into_iter()
        .flat_map(|(base, c)| {
            c.registries
                .iter()
                .map(|(ns, to)| (ns.clone(), to.clone(), base.join(to)))
        })
        .collect();
        // A value of the workspace or the manifest below the user's (or the default) is ignored.
        let floor = user.min_release_age.unwrap_or(DEFAULT_AGE_DAYS);
        Ok(Self {
            entries,
            cool_off: floor
                .max(workspace.min_release_age.unwrap_or(0))
                .max(top.min_release_age.unwrap_or(0))
                .checked_mul(DAY_SECONDS)
                .ok_or_else(|| {
                    fail(
                        "E018",
                        "min_release_age exceeds the supported duration".into(),
                    )
                })?,
            exclude: Rc::new(top.exclude.into_iter().collect()),
            metadata: Default::default(),
        })
    }

    /// The index of `name`'s namespace. A mapped namespace never falls back (19.4).
    pub fn index(&self, name: &str) -> Result<Index, Box<Diagnostic>> {
        let ns = name.split('/').next().unwrap_or(name);
        let (_, source, dir) = self.entries.iter().find(|(n, ..)| n == ns).ok_or_else(|| {
            fail(
                "E021",
                yan_diag::message("E021.namespace", &[("namespace", ns)]),
            )
        })?;
        let location = if source.contains("://") {
            Location::Http(http_base(source)?)
        } else {
            Location::Dir(dir.clone())
        };
        Ok(Index {
            source: source.clone(),
            location,
            cool_off: self.cool_off,
            exclude: self.exclude.clone(),
            metadata: self.metadata.clone(),
        })
    }
}

/// `https://`, or `http://` on a loopback host, for tests (R946); anything else is E017.
fn http_base(source: &str) -> Result<String, Box<Diagnostic>> {
    destination(source)?;
    if source.contains(['?', '#']) {
        return Err(fail(
            "E017",
            "registry base URL cannot contain a query or fragment".into(),
        ));
    }
    Ok(source.trim_end_matches('/').to_owned())
}

fn destination(url: &str) -> Result<Uri, Box<Diagnostic>> {
    let uri = url.parse::<Uri>().ok().filter(|uri| {
        let Some(authority) = uri.authority() else {
            return false;
        };
        !authority.as_str().contains('@')
            && match (uri.scheme_str(), uri.host()) {
                (Some("https"), Some(host)) => !host.is_empty(),
                (Some("http"), Some("127.0.0.1" | "[::1]")) => true,
                _ => false,
            }
    });
    uri.ok_or_else(|| fail("E017", yan_diag::message("E017.scheme", &[("source", url)])))
}

const LIST_LIMIT: u64 = 1 << 20;
const ARCHIVE_LIMIT: u64 = crate::store::ARCHIVE_BYTES;

/// GET a validated destination, following only same-authority HTTPS redirects.
fn get(
    url: &str,
    limit: u64,
    metadata: Option<&RefCell<Metadata>>,
) -> Result<Option<Vec<u8>>, Box<Diagnostic>> {
    let refuse = |why: String| {
        fail(
            "E017",
            yan_diag::message("E017.fetch", &[("url", url), ("why", &why)]),
        )
    };
    let mut at = destination(url)?;
    for _ in 0..5 {
        let timeout = metadata
            .map(|m| m.borrow_mut().request())
            .transpose()?
            .unwrap_or(METADATA_TIMEOUT);
        let config = ureq::Agent::config_builder()
            .max_redirects(0)
            .http_status_as_error(false)
            .timeout_connect(Some(Duration::from_secs(10)))
            .timeout_global(Some(timeout));
        let config = if at.scheme_str() == Some("http") {
            config.proxy(None)
        } else {
            config
        };
        let agent: ureq::Agent = config.build().into();
        let mut resp = agent
            .get(at.clone())
            .call()
            .map_err(|e| refuse(e.to_string()))?;
        let status = resp.status().as_u16();
        match status {
            404 => return Ok(None),
            200..=299 => {
                // The limit holds for the decoded body, which is what is checked and cached; a
                // body of exactly `limit` bytes reaches its end. The wire may carry up to twice
                // that, room for a content encoding's overhead on data that does not compress.
                use std::io::Read;
                let mut bytes = Vec::new();
                resp.body_mut()
                    .with_config()
                    .limit(limit.saturating_mul(2))
                    .reader()
                    .take(limit.saturating_add(1))
                    .read_to_end(&mut bytes)
                    .map_err(|e| refuse(e.to_string()))?;
                if bytes.len() as u64 > limit {
                    return Err(refuse(format!("the response exceeds {limit} bytes")));
                }
                return Ok(Some(bytes));
            }
            301 | 302 | 303 | 307 | 308 => {
                let to = resp
                    .headers()
                    .get("location")
                    .and_then(|l| l.to_str().ok())
                    .ok_or_else(|| refuse(yan_diag::message("E017.no_location", &[])))?;
                let next = destination(to)?;
                if next.authority() != at.authority() || next.scheme_str() != Some("https") {
                    return Err(refuse(yan_diag::message("E017.off_host", &[("to", to)])));
                }
                at = next;
            }
            _ => {
                return Err(refuse(yan_diag::message(
                    "E017.status",
                    &[("status", &status.to_string())],
                )));
            }
        }
    }
    Err(refuse(yan_diag::message("E017.redirects", &[])))
}

/// Check both ends of a blocking filesystem read. This cannot interrupt a stalled syscall.
fn read_directory_metadata<T>(
    metadata: &RefCell<Metadata>,
    read: impl FnOnce() -> Result<T, Box<Diagnostic>>,
) -> Result<T, Box<Diagnostic>> {
    metadata.borrow_mut().request()?;
    let result = read();
    metadata.borrow_mut().remaining()?;
    result
}

impl Index {
    fn read(&self, name: &str, file: &str, limit: u64) -> Result<Option<Vec<u8>>, Box<Diagnostic>> {
        let metadata = (limit == LIST_LIMIT).then_some(self.metadata.as_ref());
        match &self.location {
            Location::Dir(dir) => {
                let path = dir.join(name).join("@v").join(file);
                let read = || {
                    let input = match std::fs::File::open(&path) {
                        Ok(input) => input,
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
                        Err(e) => return Err(fail("E017", format!("{}: {e}", path.display()))),
                    };
                    use std::io::Read;
                    let mut bytes = Vec::new();
                    input
                        .take(limit + 1)
                        .read_to_end(&mut bytes)
                        .map_err(|e| fail("E017", format!("{}: {e}", path.display())))?;
                    if bytes.len() as u64 > limit {
                        return Err(fail(
                            "E017",
                            format!("{} exceeds the registry body limit", path.display()),
                        ));
                    }
                    Ok(Some(bytes))
                };
                match metadata {
                    Some(m) => read_directory_metadata(m, read),
                    None => read(),
                }
            }
            Location::Http(base) => get(&format!("{base}/{name}/@v/{file}"), limit, metadata),
        }
    }

    /// Every published version that the root does not exclude, or `None` when the index has no
    /// such package.
    pub fn versions(&self, name: &str) -> Result<Option<Vec<String>>, Box<Diagnostic>> {
        self.metadata.borrow_mut().remaining()?;
        let key = (self.source.clone(), name.to_owned());
        if let Some(list) = self.metadata.borrow().lists.get(&key) {
            return Ok(list.clone());
        }
        let Some(bytes) = self.read(name, "list", LIST_LIMIT)? else {
            self.metadata.borrow_mut().lists.insert(key, None);
            return Ok(None);
        };
        let text = std::str::from_utf8(&bytes).map_err(|_| {
            fail(
                "E017",
                format!("registry version list for {name} is not UTF-8"),
            )
        })?;
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        for version in text.lines().map(str::trim).filter(|v| !v.is_empty()) {
            validate_version(version)?;
            let excluded = self.exclude.contains(&format!("{name} {version}"));
            if seen.insert(version) && !excluded {
                out.push(version.to_owned());
            }
        }
        self.metadata
            .borrow_mut()
            .lists
            .insert(key, Some(out.clone()));
        Ok(Some(out))
    }

    /// The archive bytes of `version`, or `None` when the index has none.
    pub fn archive(&self, name: &str, version: &str) -> Result<Option<Vec<u8>>, Box<Diagnostic>> {
        validate_version(version)?;
        self.read(name, &format!("{version}.zip"), ARCHIVE_LIMIT)
    }

    pub fn info(&self, name: &str, version: &str) -> Result<Option<Info>, Box<Diagnostic>> {
        validate_version(version)?;
        self.metadata.borrow_mut().remaining()?;
        let key = (self.source.clone(), name.to_owned(), version.to_owned());
        if let Some(info) = self.metadata.borrow().info.get(&key) {
            return Ok(info.clone());
        }
        let bytes = self.read(name, &format!("{version}.info"), LIST_LIMIT)?;
        let size = bytes.as_ref().map_or(0, Vec::len);
        let info = bytes
            .map(|text| {
                parse_info(&text, version).ok_or_else(|| {
                    fail(
                        "E017",
                        format!("invalid registry metadata for {name} {version}"),
                    )
                })
            })
            .transpose()?;
        let mut metadata = self.metadata.borrow_mut();
        if size <= INFO_CACHE_BYTES - metadata.info_bytes {
            metadata.info_bytes += size;
            metadata.info.insert(key, info.clone());
        }
        Ok(info)
    }

    /// The names in `name`'s namespace nearest to it (E003).
    pub fn nearest(&self, name: &str) -> Vec<String> {
        let (ns, local) = name.split_once('/').unwrap_or(("", name));
        // An HTTP index has no search snapshot yet (R645), so nothing is nearest.
        let Location::Dir(dir) = &self.location else {
            return Vec::new();
        };
        let mut near: Vec<(usize, String)> = std::fs::read_dir(dir.join(ns))
            .into_iter()
            .flatten()
            .filter_map(|e| e.ok()?.file_name().into_string().ok())
            .map(|n| (distance(local, &n), n))
            .filter(|(d, _)| *d <= 2)
            .collect();
        near.sort();
        near.into_iter()
            .take(3)
            .map(|(_, n)| format!("{ns}/{n}"))
            .collect()
    }
}

fn dotted_version(core: &str, min_components: usize) -> bool {
    (min_components..=3).contains(&core.split('.').count())
        && core.split('.').all(|p| {
            !p.is_empty()
                && p.bytes().all(|b| b.is_ascii_digit())
                && (p.len() == 1 || !p.starts_with('0'))
                && p.parse::<u64>().is_ok()
        })
}

pub(crate) fn version_core(version: &str) -> &str {
    version.split(['-', '+']).next().unwrap_or("")
}

pub(crate) fn is_prerelease(version: &str) -> bool {
    version
        .split('+')
        .next()
        .is_some_and(|core| core.contains('-'))
}

/// A complete published semver version (19.1, R643).
fn published_version(version: &str) -> bool {
    let (release, build) = version
        .split_once('+')
        .map_or((version, None), |(r, b)| (r, Some(b)));
    let (core, pre) = release
        .split_once('-')
        .map_or((release, None), |(c, p)| (c, Some(p)));
    let identifiers = |suffix: &str, prerelease: bool| {
        suffix.split('.').all(|part| {
            !part.is_empty()
                && part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
                && !(prerelease
                    && part.len() > 1
                    && part.starts_with('0')
                    && part.bytes().all(|b| b.is_ascii_digit()))
        })
    };
    dotted_version(core, 3)
        && pre.is_none_or(|p| identifiers(p, true))
        && build.is_none_or(|b| identifiers(b, false))
}

fn validate_version(version: &str) -> Result<(), Box<Diagnostic>> {
    if published_version(version) {
        return Ok(());
    }
    Err(fail(
        "E017",
        format!("invalid registry version {version:?}"),
    ))
}

fn parse_info(text: &[u8], version: &str) -> Option<Info> {
    let v: serde_json::Value = serde_json::from_slice(text).ok()?;
    let s = |k: &str| v.get(k).and_then(|x| x.as_str()).map(str::to_owned);
    let strings = |k: &str| -> Vec<String> {
        v.get(k)
            .and_then(|r| r.as_array())
            .map(|r| {
                r.iter()
                    .filter_map(|x| x.as_str().map(str::to_owned))
                    .collect()
            })
            .unwrap_or_default()
    };
    Some(Info {
        version: version.to_owned(),
        digest: s("digest")?,
        publisher: s("publisher")?,
        capability_digest: s("capability_digest"),
        ceiling: v
            .get("capabilities")
            .is_some()
            .then(|| strings("capabilities")),
        ffi: strings("ffi"),
        libs: v
            .get("libs")
            .and_then(|r| r.as_array())
            .map(|r| {
                r.iter()
                    .filter_map(|x| {
                        Some(yan_db::ForeignLib {
                            name: x.get("name")?.as_str()?.to_owned(),
                            link: x.get("link")?.as_str()?.to_owned(),
                        })
                    })
                    .collect()
            })
            .unwrap_or_default(),
        requirements: strings("requirements"),
        yan: s("yan"),
        fixes: strings("fixes"),
        affects: strings("affects"),
        yank_reason: s("yank_reason"),
        yanked: v.get("yanked").and_then(|y| y.as_bool()).unwrap_or(false),
        malicious: v
            .get("malicious")
            .and_then(|m| m.as_bool())
            .filter(|m| *m)
            .map(|_| s("advisory").unwrap_or_default()),
        published: epoch(&s("time")?)?,
    })
}

fn distance(a: &str, b: &str) -> usize {
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.iter().enumerate() {
        let mut prev = row[0];
        row[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let cur = row[j + 1];
            row[j + 1] = (prev + usize::from(ca != cb)).min(cur + 1).min(row[j] + 1);
            prev = cur;
        }
    }
    row[b.len()]
}

/// Seconds since the epoch of `YYYY-MM-DDTHH:MM:SSZ`.
fn epoch(t: &str) -> Option<i64> {
    let n: Vec<i64> = t
        .trim_end_matches('Z')
        .split(['-', 'T', ':'])
        .map(|p| p.parse().ok())
        .collect::<Option<_>>()?;
    let [y, m, d, h, mi, s] = n[..] else {
        return None;
    };
    let [y, m, d, h, mi, s] = [y, m, d, h, mi, s].map(i128::from);
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days = era * 146_097 + doe - 719_468;
    i64::try_from(days * i128::from(DAY_SECONDS) + h * 3600 + mi * 60 + s).ok()
}

pub fn now() -> i64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs() as i64)
}

/// Whether `version` satisfies the requirement text `want` (`1`, `1.4`, `1.4.2`): the same
/// major (the minor in 0.y.z) and not below it.
pub fn satisfies(version: &str, want: &str) -> bool {
    if is_prerelease(version) || is_prerelease(want) {
        return version == want && published_version(version);
    }
    (dotted_version(version, 1) || published_version(version))
        && (dotted_version(want, 1) || published_version(want))
        && crate::lock::identity("", version) == crate::lock::identity("", want)
        && parts(version) >= parts(want)
}

/// A yank reason for one line of output: control characters dropped, 200 characters (R949).
pub fn reason_line(reason: &str) -> String {
    let clean: String = reason.chars().filter(|c| !c.is_control()).collect();
    if clean.chars().count() > 200 {
        format!("{}...", clean.chars().take(200).collect::<String>())
    } else {
        clean
    }
}

impl Index {
    /// Whether `info` is younger than the cool-off (19.4).
    pub fn cooling(&self, info: &Info, now: i64) -> bool {
        i128::from(info.published) + i128::from(self.cool_off) > i128::from(now)
    }
}

/// Every version satisfying `want` that is not yanked and, unless `exact`, is older than the
/// cool-off (19.4) or fixes one of the `affected` advisories (R949), newest first.
pub fn candidates(
    index: &Index,
    name: &str,
    want: &str,
    exact: bool,
    affected: &[String],
    now: i64,
) -> Result<Vec<Info>, Box<Diagnostic>> {
    let mut out = Vec::new();
    for v in index.versions(name)?.iter().flatten() {
        if !satisfies(v, want) {
            continue;
        }
        let Some(i) = index.info(name, v)? else {
            continue;
        };
        if !i.yanked
            && i.malicious.is_none()
            && (exact || !index.cooling(&i, now) || i.fixes.iter().any(|f| affected.contains(f)))
        {
            out.push(i);
        }
    }
    out.sort_by_key(|i| std::cmp::Reverse(parts(&i.version)));
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_directory_metadata_read_that_finishes_late_is_rejected() {
        let metadata = RefCell::new(Metadata::default());
        let read = read_directory_metadata(&metadata, || {
            metadata.borrow_mut().deadline = Some(Instant::now());
            Ok(Some(b"late metadata"))
        });
        assert!(matches!(read, Err(e) if e.code == "E017" && e.message.contains("time limit")));
    }

    #[test]
    fn the_manifest_raises_the_cool_off_and_never_lowers_it() {
        let dir = tempfile::tempdir().unwrap();
        for (days, want) in [(30, 30), (3, 7)] {
            let text = format!("package: Package = Package(min_release_age={days})\n");
            std::fs::write(dir.path().join("package.yag"), text).unwrap();
            let cool_off = Registries::load(dir.path()).unwrap().cool_off;
            assert_eq!(cool_off, want * DAY_SECONDS);
        }
    }

    #[test]
    fn a_full_info_cache_still_reads_and_validates_new_records() {
        let body = r#"{"digest":"sha256:ab","publisher":"p","time":"2020-01-01T00:00:00Z"}"#;
        let index = http_index(&serve(vec![ok(body), ok(body), ok("malformed")]));
        index.metadata.borrow_mut().info_bytes = INFO_CACHE_BYTES - body.len();
        assert!(index.info("@a/b", "1.0.0").unwrap().is_some());
        assert!(index.info("@a/b", "2.0.0").unwrap().is_some());
        assert!(matches!(index.info("@a/b", "3.0.0"), Err(e) if e.code == "E017"));
        assert!(index.info("@a/b", "1.0.0").unwrap().is_some());
        let metadata = index.metadata.borrow();
        assert_eq!(metadata.info_bytes, INFO_CACHE_BYTES);
        assert_eq!(metadata.info.len(), 1);
        assert_eq!(metadata.requests, 3);
    }

    #[test]
    fn cool_off_accepts_yan_integer_literal_radices() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir(dir.path().join(".yan")).unwrap();
        for days in ["0xE", "0o16", "0b11_10", "1_4"] {
            std::fs::write(
                dir.path().join(".yan/config.yag"),
                format!(r#"config: Config = Config(registries={{"@a":"index"}}, min_release_age={days})"#),
            ).unwrap();
            let index = Registries::load(dir.path()).unwrap().index("@a").unwrap();
            assert_eq!(index.cool_off, 14 * DAY_SECONDS);
        }
    }

    #[test]
    fn unsupported_cool_off_is_a_config_error_and_time_comparison_does_not_wrap() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir(dir.path().join(".yan")).unwrap();
        for days in [i64::MAX.to_string(), format!("{}0", i64::MAX), "-1".into()] {
            std::fs::write(
                dir.path().join(".yan/config.yag"),
                format!("config: Config = Config(min_release_age={days})"),
            )
            .unwrap();
            assert!(
                matches!(Registries::load(dir.path()), Err(e) if e.code == "E018" && e.message.contains("min_release_age"))
            );
        }
        let mut index = http_index("http://127.0.0.1");
        index.cool_off = i64::MAX;
        let mut info = parse_info(
            br#"{"digest":"sha256:ab","publisher":"p","time":"2020-01-01T00:00:00Z"}"#,
            "1.0.0",
        )
        .unwrap();
        info.published = i64::MAX;
        assert!(index.cooling(&info, i64::MAX));
    }

    #[test]
    fn repeated_versions_use_one_metadata_lookup_and_limits_fail_loudly() {
        let response = r#"{"digest":"sha256:ab","publisher":"p","time":"2020-01-01T00:00:00Z"}"#;
        let index = http_index(&serve(vec![ok("1.0.0\n1.0.0\n1.0.0\n"), ok(response)]));
        for _ in 0..2 {
            let found = candidates(&index, "@a/b", "1", false, &[], now()).unwrap();
            assert_eq!(found.len(), 1);
        }
        assert_eq!(index.metadata.borrow().requests, 2);
        index.metadata.borrow_mut().requests = MAX_METADATA_REQUESTS;
        assert!(
            matches!(index.info("@a/b", "1.1.0"), Err(e) if e.message.contains("request limit"))
        );
        index.metadata.borrow_mut().deadline = Some(Instant::now());
        assert!(matches!(index.info("@a/b", "1.1.0"), Err(e) if e.message.contains("time limit")));
    }

    #[test]
    fn epoch_matches_known_dates() {
        assert_eq!(epoch("1970-01-01T00:00:00Z"), Some(0));
        assert_eq!(epoch("2000-03-01T00:00:00Z"), Some(951_868_800));
    }

    #[test]
    fn satisfies_is_same_major_and_not_below() {
        assert!(satisfies("1.5.0", "1.4"));
        assert!(!satisfies("1.3.9", "1.4"));
        assert!(!satisfies("2.0.0", "1.4"));
        assert!(satisfies("0.3.2", "0.3.1"));
        assert!(!satisfies("0.4.0", "0.3.1"));
        assert!(satisfies("1.4.2+local-build", "1.4.2"));
        assert!(!satisfies("1.4.2-rc.1", "1.4"));
        assert!(satisfies("1.4.2-rc.1", "1.4.2-rc.1"));
        assert!(!published_version("1.04.2"));
        assert!(!published_version("1.4.2-rc.01"));
    }

    #[test]
    fn distance_counts_edits() {
        assert_eq!(distance("http", "htpp"), 1);
        assert_eq!(distance("http", "http"), 0);
    }

    /// A loopback server answering each request with the next canned response.
    fn serve(responses: Vec<String>) -> String {
        serve_bytes(responses.into_iter().map(String::into_bytes).collect())
    }

    fn serve_bytes(responses: Vec<Vec<u8>>) -> String {
        use std::io::{Read, Write};
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        std::thread::spawn(move || {
            for r in responses {
                let (mut c, _) = listener.accept().unwrap();
                let mut buf = [0; 2048];
                let _ = c.read(&mut buf);
                c.write_all(&r).unwrap();
            }
        });
        format!("http://{addr}")
    }

    fn ok(body: &str) -> String {
        format!(
            "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
            body.len()
        )
    }

    fn http_index(base: &str) -> Index {
        Index {
            source: base.into(),
            location: Location::Http(http_base(base).unwrap()),
            cool_off: 0,
            exclude: Default::default(),
            metadata: Default::default(),
        }
    }

    #[test]
    fn an_http_index_serves_list_and_info_and_404_is_absent() {
        let info = r#"{"digest":"sha256:ab","publisher":"p","yanked":false,"time":"2020-01-01T00:00:00Z"}"#;
        let base = serve(vec![
            ok("1.0.0\n1.1.0\n"),
            ok(info),
            "HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n".into(),
        ]);
        let index = http_index(&base);
        assert_eq!(index.versions("@a/b").unwrap().unwrap(), ["1.0.0", "1.1.0"]);
        assert_eq!(index.info("@a/b", "1.0.0").unwrap().unwrap().publisher, "p");
        assert!(index.versions("@a/none").unwrap().is_none());
    }

    #[test]
    fn a_server_error_an_oversize_body_and_a_foreign_redirect_fail_loudly() {
        let big = "x".repeat(LIST_LIMIT as usize + 1);
        let base = serve(vec![
            "HTTP/1.1 500 Oops\r\nContent-Length: 0\r\nConnection: close\r\n\r\n".into(),
            ok(&big),
            "HTTP/1.1 302 Found\r\nLocation: http://127.0.0.2:1/x\r\nContent-Length: 0\r\nConnection: close\r\n\r\n".into(),
        ]);
        let index = http_index(&base);
        for _ in 0..3 {
            assert_eq!(index.versions("@a/b").unwrap_err().code, "E017");
        }
    }

    /// The limit counts decoded bytes: a body of exactly the limit is read, and a gzip body
    /// whose wire size is under the limit but which decodes past it is refused.
    #[test]
    fn http_bodies_are_limited_after_decoding() {
        // 4096 zero bytes, gzipped.
        const GZ: [u8; 38] = [
            0x1f, 0x8b, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0xff, 0xed, 0xc1, 0x01, 0x0d,
            0x00, 0x00, 0x00, 0xc2, 0xa0, 0xf7, 0x4f, 0x6d, 0x0f, 0x07, 0x14, 0x00, 0x00, 0x00,
            0xf0, 0x6e, 0x11, 0x00, 0x1c, 0xc7, 0x00, 0x10, 0x00, 0x00,
        ];
        let gz = |len: usize| {
            let mut r = format!(
                "HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: {len}\r\nConnection: close\r\n\r\n"
            )
            .into_bytes();
            r.extend_from_slice(&GZ);
            r
        };
        let base = serve_bytes(vec![
            ok("12345678").into_bytes(),
            gz(GZ.len()),
            gz(GZ.len()),
        ]);
        let url = format!("{base}/x");
        assert_eq!(get(&url, 8, None).unwrap().unwrap(), b"12345678");
        assert_eq!(get(&url, 1024, None).unwrap_err().code, "E017");
        assert_eq!(get(&url, 4096, None).unwrap().unwrap(), [0; 4096]);
    }

    #[test]
    fn an_archive_the_store_could_not_read_back_is_refused_before_caching() {
        let dir = tempfile::tempdir().unwrap();
        let at = dir.path().join("@a/b/@v");
        std::fs::create_dir_all(&at).unwrap();
        std::fs::File::create(at.join("1.0.0.zip"))
            .unwrap()
            .set_len(crate::store::ARCHIVE_BYTES + 1)
            .unwrap();
        let index = Index {
            source: dir.path().display().to_string(),
            location: Location::Dir(dir.path().to_owned()),
            cool_off: 0,
            exclude: Default::default(),
            metadata: Default::default(),
        };
        assert_eq!(index.archive("@a/b", "1.0.0").unwrap_err().code, "E017");
    }

    #[test]
    fn only_https_and_loopback_http_are_urls() {
        assert!(http_base("https://example.org/idx/").is_ok());
        assert!(http_base("http://127.0.0.1:8080").is_ok());
        assert!(http_base("http://[::1]:8080").is_ok());
        assert!(http_base("http://example.org").is_err());
        assert!(http_base("https://user@example.org").is_err());
        assert!(http_base("http://user@127.0.0.1").is_err());
        assert!(http_base("http://127.0.0.1.example.org").is_err());
        assert!(http_base("ftp://example.org").is_err());
    }

    #[test]
    fn info_carries_ffi_and_libs() {
        let body = br#"{"digest":"sha256:ab","publisher":"p","time":"2020-01-01T00:00:00Z","ffi":["ffi/z.yn"],"libs":[{"name":"zlib","link":"z"}]}"#;
        let i = parse_info(body, "1.0.0").unwrap();
        assert_eq!(i.ffi, ["ffi/z.yn"]);
        assert_eq!(
            i.libs,
            [yan_db::ForeignLib {
                name: "zlib".into(),
                link: "z".into()
            }]
        );
    }
}
