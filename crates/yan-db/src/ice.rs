//! Internal compiler errors (#2231): a panic in toolchain code is caught at the boundary of the
//! command or server request that ran it and becomes an I002 record with the query stack, instead
//! of a crash. The CLI exits 70 (`EX_SOFTWARE`); the servers drop the request and keep serving.

use std::cell::{Cell, RefCell};
use std::io::Write;
use std::panic::{self, AssertUnwindSafe, PanicHookInfo};
use std::path::{Path, PathBuf};
use std::sync::{Once, OnceLock};

use yan_diag::{Diagnostic, Span};

pub const CODE: &str = "I002";
/// `EX_SOFTWARE` of sysexits.h: an internal software error.
pub const EXIT: u8 = 70;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ice {
    pub message: String,
    /// `file:line:col` of the panic in toolchain source.
    pub location: String,
    /// The salsa queries that were running, innermost first.
    pub queries: Vec<String>,
}

thread_local! {
    static DEPTH: Cell<u32> = const { Cell::new(0) };
    static LAST: RefCell<Option<Ice>> = const { RefCell::new(None) };
}

/// Runs `f`; a panic inside it is returned as an `Ice`. Panics outside any `catch` still reach
/// the default hook, so a panic on another thread is never silenced.
pub fn catch<T>(f: impl FnOnce() -> T) -> Result<T, Ice> {
    install();
    DEPTH.with(|d| d.set(d.get() + 1));
    let out = panic::catch_unwind(AssertUnwindSafe(f));
    DEPTH.with(|d| d.set(d.get() - 1));
    out.map_err(|payload| {
        LAST.with(|l| l.borrow_mut().take()).unwrap_or_else(|| Ice {
            message: payload_text(payload.as_ref()),
            location: String::new(),
            queries: Vec::new(),
        })
    })
}

fn install() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        let default = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            if DEPTH.with(Cell::get) == 0 {
                return default(info);
            }
            let ice = capture(info);
            LAST.with(|l| *l.borrow_mut() = Some(ice));
        }));
    });
}

fn capture(info: &PanicHookInfo<'_>) -> Ice {
    let queries = salsa::Backtrace::capture()
        .map(|b| {
            b.to_string()
                .lines()
                .filter_map(|l| l.trim().split_once(": ").map(|(_, q)| q.to_owned()))
                .collect()
        })
        .unwrap_or_default();
    Ice {
        message: payload_text(info.payload()),
        location: info
            .location()
            .map(|l| format!("{}:{}:{}", l.file(), l.line(), l.column()))
            .unwrap_or_default(),
        queries,
    }
}

fn payload_text(p: &(dyn std::any::Any + Send)) -> String {
    p.downcast_ref::<&str>()
        .map(|s| (*s).to_owned())
        .or_else(|| p.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "a panic with no message".to_owned())
}

/// BLAKE3 of the running toolchain binary, `blake3:<hex>`, or empty when it cannot be read.
pub fn toolchain_hash() -> &'static str {
    static H: OnceLock<String> = OnceLock::new();
    H.get_or_init(|| {
        std::env::current_exe().and_then(std::fs::read).map_or_else(
            |_| String::new(),
            |b| format!("blake3:{}", blake3::hash(&b).to_hex()),
        )
    })
}

impl Ice {
    /// The record written to `<root>/.yan/ice/<hash>.json`: the toolchain, the panic and the query
    /// stack, never source text.
    pub fn json(&self) -> String {
        serde_json::json!({
            "code": CODE,
            "version": env!("CARGO_PKG_VERSION"),
            "toolchain": toolchain_hash(),
            "message": self.message,
            "location": self.location,
            "queries": self.queries,
        })
        .to_string()
    }

    /// Writes the record under `root` and returns its path; `None` when the directory cannot be
    /// written, which the diagnostic then says.
    pub fn write(&self, root: &Path) -> Option<PathBuf> {
        let text = self.json();
        let dir = Path::new(".yan/ice");
        let path = dir.join(format!(
            "{}.json",
            &blake3::hash(text.as_bytes()).to_hex()[..16]
        ));
        match yan_rt::beneath::publish_new(root, &path, |f| f.write_all(text.as_bytes())) {
            Ok(()) => Some(root.join(path)),
            // The name is the record's hash: an earlier report of the same panic is this record,
            // read back without following a symlink and never past this record's length.
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                let limit = text.len() as u64;
                (yan_rt::beneath::read_artifact_within(root, &path, limit).ok()? == text.as_bytes())
                    .then(|| root.join(path))
            }
            Err(_) => None,
        }
    }

    /// Writes the record under `root` and returns the I002 diagnostic that points to it.
    pub fn report(&self, file: &str, root: &Path) -> Diagnostic {
        self.diagnostic(file, self.write(root).as_deref())
    }

    /// The I002 diagnostic: the panic, where it happened, the innermost query and the record.
    pub fn diagnostic(&self, file: &str, record: Option<&Path>) -> Diagnostic {
        let mut d = Diagnostic::error(
            CODE,
            file,
            Span::default(),
            "",
            yan_diag::message(
                CODE,
                &[
                    ("what", &self.message),
                    ("at", &self.location),
                    ("query", self.queries.first().map_or("none", String::as_str)),
                ],
            ),
        );
        d.notes.push(match record {
            Some(p) => format!("details in {}", p.display()),
            None => "the record could not be written under .yan/ice".to_owned(),
        });
        d
    }
}

/// A query that panics, so the boundary can be tested end to end (`yan debug-ice`).
#[salsa::tracked]
pub fn probe(db: &dyn crate::Db, file: crate::SourceFile) -> u32 {
    let n = file.text(db).len();
    panic!("debug-ice probe after {n} bytes")
}

#[cfg(test)]
mod tests {
    use super::{CODE, catch};

    #[cfg(unix)]
    #[test]
    fn reports_are_exclusive_and_refuse_links() {
        let temp = tempfile::tempdir().unwrap();
        let ice = catch(|| panic!("boom")).unwrap_err();
        let path = ice.write(temp.path()).unwrap();
        // A repeat of the same panic points at the record already written.
        assert_eq!(ice.write(temp.path()).as_deref(), Some(path.as_path()));
        assert_eq!(std::fs::read_to_string(&path).unwrap(), ice.json());
        std::fs::write(&path, "{").unwrap();
        assert!(ice.write(temp.path()).is_none());
        std::fs::remove_file(&path).unwrap();
        let outside = tempfile::NamedTempFile::new().unwrap();
        std::os::unix::fs::symlink(outside.path(), &path).unwrap();
        assert!(ice.write(temp.path()).is_none());
        assert_eq!(outside.as_file().metadata().unwrap().len(), 0);
    }

    /// An existing record is read no further than the new record's length: an enlarged one is
    /// refused from its size without being read into memory.
    #[cfg(unix)]
    #[test]
    fn an_enlarged_record_is_refused_without_reading_it() {
        let temp = tempfile::tempdir().unwrap();
        let ice = catch(|| panic!("grown")).unwrap_err();
        let path = ice.write(temp.path()).unwrap();
        let text = ice.json();
        let rel = path.strip_prefix(temp.path()).unwrap();
        let within = |limit| yan_rt::beneath::read_artifact_within(temp.path(), rel, limit);
        assert_eq!(within(text.len() as u64).unwrap(), text.as_bytes());
        assert!(within(text.len() as u64 - 1).is_err());
        // Sparse: a read to the end would allocate 16 GiB.
        std::fs::OpenOptions::new()
            .write(true)
            .open(&path)
            .unwrap()
            .set_len(1 << 34)
            .unwrap();
        assert!(within(text.len() as u64).is_err());
        assert!(ice.write(temp.path()).is_none());
    }

    #[cfg(unix)]
    #[test]
    fn partial_report_does_not_reserve_the_final_name() {
        use std::io::{self, Write};
        let dir = tempfile::tempdir().unwrap();
        let ice = catch(|| panic!("retry")).unwrap_err();
        let text = ice.json();
        let relative = std::path::PathBuf::from(format!(
            ".yan/ice/{}.json",
            &blake3::hash(text.as_bytes()).to_hex()[..16]
        ));
        let result = yan_rt::beneath::publish_new(dir.path(), &relative, |f| {
            f.write_all(b"{")?;
            Err(io::Error::other("interrupted write"))
        });
        assert!(result.is_err());
        assert!(!dir.path().join(&relative).exists());
        assert_eq!(
            std::fs::read_to_string(ice.write(dir.path()).unwrap()).unwrap(),
            text
        );
    }

    #[test]
    fn a_panic_inside_catch_becomes_an_ice() {
        let ice = catch(|| -> u32 { panic!("boom {}", 1) }).unwrap_err();
        assert_eq!(ice.message, "boom 1");
        assert!(ice.location.contains("ice.rs"), "{}", ice.location);
        assert!(catch(|| 3).is_ok_and(|n| n == 3));
    }

    #[test]
    fn a_query_panic_names_the_query() {
        let mut db = crate::Database::new(false, false);
        let f = db.file(std::path::Path::new("m.yag"), "x");
        let ice = catch(|| super::probe(&db, f)).unwrap_err();
        assert!(ice.message.starts_with("debug-ice probe"), "{ice:?}");
        assert!(ice.queries.iter().any(|q| q.contains("probe")), "{ice:?}");
        let d = ice.diagnostic("m.yag", None);
        assert_eq!(d.code, CODE);
        assert!(ice.json().contains("\"queries\":[\""), "{}", ice.json());
        // The database still answers after the panic.
        assert!(crate::diagnostics(&db, f).is_ok());
    }
}
