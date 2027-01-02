//! Profiles that a release build reads (RFC 0277). `yan build --release --instrument` makes a
//! program that writes `yan-N.profraw` where it runs, `yan profile --merge` makes one profile of
//! such files and pins its digest in `yan.lock`, and `yan build --release --pgo` reads it.

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::{graph, llvm, pins, print_diags, tool_failure};

/// What a build does with profiles.
#[derive(Clone, Debug, Default, PartialEq)]
pub enum Profiling {
    #[default]
    Without,
    /// The program counts what runs, and writes a profile as it ends.
    Instrument,
    /// The program is made for the profile at this path.
    Use(PathBuf),
}

impl Profiling {
    /// Of the two options of `yan build`, which exclude each other.
    pub fn of(instrument: bool, pgo: Option<PathBuf>) -> Profiling {
        match pgo {
            _ if instrument => Profiling::Instrument,
            Some(p) => Profiling::Use(p),
            None => Profiling::Without,
        }
    }

    /// The profile to read, which the lock of the workspace of the program `file` has to pin. A
    /// file outside every package has no lock.
    pub fn profile(&self, file: &Path) -> Result<Option<Vec<u8>>, ExitCode> {
        let Profiling::Use(path) = self else {
            return Ok(None);
        };
        let data =
            std::fs::read(path).map_err(|e| tool_failure(&format!("{}: {e}", path.display())))?;
        if let Some(root) = root_of(file).map_err(|e| tool_failure(&e))? {
            let name = within(&root, path).map_err(|e| tool_failure(&e))?;
            pins::check_profile(&root, &name, &data).map_err(|d| {
                print_diags(&[*d]);
                ExitCode::FAILURE
            })?;
        }
        Ok(Some(data))
    }
}

/// The directory of the lock that holds for `file`.
fn root_of(file: &Path) -> Result<Option<PathBuf>, String> {
    let file = std::path::absolute(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let dir = file.parent().unwrap_or(&file);
    Ok(graph::workspace_root(dir).map(Path::to_path_buf))
}

/// The path of `profile` from `root`, as a lock writes it.
fn within(root: &Path, profile: &Path) -> Result<String, String> {
    let of = |p: &Path| {
        p.canonicalize()
            .map_err(|e| format!("{}: {e}", p.display()))
    };
    let (root, full) = (of(root)?, of(profile)?);
    let Ok(rest) = full.strip_prefix(&root) else {
        return Err(format!(
            "{} is outside {}, whose `yan.lock` pins profiles",
            profile.display(),
            root.display()
        ));
    };
    let parts = rest.components().map(|c| c.as_os_str().to_string_lossy());
    Ok(parts.collect::<Vec<_>>().join("/"))
}

/// `yan profile --merge FILES -o OUTPUT`.
pub fn merge(files: &[PathBuf], output: &Path) -> ExitCode {
    let Some(tool) = llvm::generator()
        .map(|g| g.with_file_name("llvm-profdata"))
        .filter(|t| t.is_file())
    else {
        return tool_failure("llvm-profdata not found beside the yan executable");
    };
    let made = tempfile::tempdir()
        .map_err(|e| e.to_string())
        .and_then(|dir| {
            let to = dir.path().join("merged");
            let run = Command::new(&tool)
                .args(["merge", "--failure-mode=any", "-o"])
                .arg(&to)
                .arg("--")
                .args(files)
                .output()
                .map_err(|e| format!("{}: {e}", tool.display()))?;
            if !run.status.success() {
                let said = String::from_utf8_lossy(&run.stderr);
                return Err(format!("cannot merge the profiles: {}", said.trim_end()));
            }
            std::fs::read(&to).map_err(|e| format!("{}: {e}", to.display()))
        });
    let data = match made {
        Ok(d) => d,
        Err(what) => return tool_failure(&what),
    };
    if let Err(e) = std::fs::write(output, &data) {
        return tool_failure(&format!("{}: {e}", output.display()));
    }
    let root = match root_of(output) {
        Ok(Some(r)) => r,
        Ok(None) => return ExitCode::SUCCESS,
        Err(what) => return tool_failure(&what),
    };
    let name = match within(&root, output) {
        Ok(n) => n,
        Err(what) => return tool_failure(&what),
    };
    if let Err(d) = pins::pin_profile(&root, &name, &data) {
        print_diags(&[*d]);
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
