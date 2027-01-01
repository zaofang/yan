//! `yan build`: compile to an object and link it with `libyan_rt.a` through the system `cc` (M1b).
//! `--verify` builds twice in separate roots and refuses any byte difference (19.5, E010).
//! `--emit mir` writes the canonical MIR text (22.4) in place of the executable. A release build
//! goes through LLVM where its generator lies beside `yan` ([`crate::llvm`]).

use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use yan_core::target::Target;
use yan_db::Database;
use yan_diag::{Diagnostic, Span};
use yan_rt::stamp::STAMP;

use crate::{checked, inline_arms, llvm, lower_native_reporting, print_diags, tool_failure};

#[derive(Clone, Copy, PartialEq, clap::ValueEnum)]
pub enum Emit {
    Exe,
    Mir,
}

pub fn run(file: &Path, output: &Path, verify: bool, emit: Emit, mut db: Database) -> ExitCode {
    if verify && emit == Emit::Mir {
        return tool_failure("--verify applies to executables, not to --emit mir");
    }
    let build = db.build_mode();
    let files = db
        .open(file)
        .map(|f| yan_db::module_files(&db, f))
        .unwrap_or_default();
    let edition = crate::tracebuild::edition(&mut db, file);
    let module = match checked(&mut db, file) {
        Ok(m) => m,
        Err(code) => return code,
    };
    let (mut program, inline) =
        match lower_native_reporting(&file.display().to_string(), &files, module, build) {
            Ok(p) => p,
            Err(code) => return code,
        };
    match yan_core::hash::hash_module(module) {
        Ok(hashes) => {
            let b = crate::tracebuild::build(edition, &hashes, &["main"]);
            program.name_build(&b.edition, &b.roots);
        }
        Err(e) => return tool_failure(&e.to_string()),
    }
    print_diags(&inline_arms(&file.display().to_string(), &inline));
    if emit == Emit::Mir {
        return match std::fs::write(output, program.to_string()) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => tool_failure(&format!("{}: {e}", output.display())),
        };
    }
    let target = Target::current();
    let Some(rt) = runtime_library(target) else {
        return tool_failure(&format!(
            "{} not found beside the yan executable",
            runtime_name(target)
        ));
    };
    let Some(name) = output.file_name() else {
        return tool_failure("expected an executable output filename");
    };
    let release = build == yan_core::build_mode::BuildMode::UncheckedProven;
    let generator = release.then(llvm::generator).flatten();
    if generator.is_none() && !target.is_host() {
        return tool_failure("yan-cg-llvm not found beside the yan executable");
    }
    let lto = match generator
        .as_deref()
        .filter(|_| target.is_host())
        .map(|g| llvm::lto(g, verify))
        .transpose()
    {
        Ok(l) => l.flatten(),
        Err(what) => return tool_failure(&what),
    };
    if let Err(what) = same_sources(lto.as_ref().map_or(&rt, |l| &l.runtime)) {
        return tool_failure(&what);
    }
    // A release build is the same wherever its sources lie (19.5, #4783). Any other build names
    // them in full, so that a debugger finds them from any directory.
    let recorded = |f: &Path| match release {
        true => yan_db::recorded_path(&db, file, f),
        false => std::path::absolute(f).unwrap_or_else(|_| f.to_path_buf()),
    };
    let source = recorded(file);
    let file_of = |item: &str| yan_db::file_of_item(&files, item).map(&recorded);
    let build = |root: &Path| -> Result<Vec<u8>, String> {
        let object = match &generator {
            Some(g) => {
                let of_each = program.funcs.iter().map(|f| file_of(&f.name));
                let files: Vec<_> = std::iter::once(Some(source.clone()))
                    .chain(of_each)
                    .collect();
                llvm::object(g, &program.to_string(), &files, lto.is_some(), root)?
            }
            None => yan_cg_cranelift::compile_object_debug_in(&program, &source, &file_of)
                .map_err(|what| format!("not supported yet: {what}"))?,
        };
        let bin = root.join("bin");
        std::fs::create_dir(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
        let exe = bin.join(name);
        match &generator {
            Some(g) if !target.is_host() => link_module(g, &object, &rt, root, &exe)?,
            _ => link(&object, &rt, lto.as_ref(), root, &exe)?,
        }
        std::fs::read(&exe).map_err(|e| format!("{}: {e}", exe.display()))
    };
    let built: Result<Vec<Vec<u8>>, String> = (0..if verify { 2 } else { 1 })
        .map(|_| {
            let dir = scratch()?;
            let root = dir
                .path()
                .canonicalize()
                .map_err(|e| format!("{}: {e}", dir.path().display()))?;
            build(&root)
        })
        .collect();
    let built = match built {
        Ok(b) => b,
        Err(msg) => return tool_failure(&msg),
    };
    if let [a, b] = built.as_slice()
        && let Some(at) = first_difference(a, b)
    {
        print_diags(&[Diagnostic::error(
            "E010",
            &file.display().to_string(),
            Span::default(),
            "",
            yan_diag::message(
                "E010",
                &[
                    ("at", &at.to_string()),
                    ("left", &a.len().to_string()),
                    ("right", &b.len().to_string()),
                ],
            ),
        )]);
        return ExitCode::FAILURE;
    }
    if let Err(e) = write_executable(output, &built[0]) {
        return tool_failure(&format!("{}: {e}", output.display()));
    }
    ExitCode::SUCCESS
}

fn scratch() -> Result<tempfile::TempDir, String> {
    crate::scratch::private("yan-build-").map_err(|e| format!("build scratch: {e}"))
}

fn first_difference(a: &[u8], b: &[u8]) -> Option<usize> {
    a.iter()
        .zip(b)
        .position(|(x, y)| x != y)
        .or_else(|| (a.len() != b.len()).then(|| a.len().min(b.len())))
}

fn write_executable(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    std::fs::write(path, bytes)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755))?;
    }
    Ok(())
}

/// The runtime archive of `target`.
fn runtime_name(target: &Target) -> &'static str {
    if target.is_host() {
        "libyan_rt.a"
    } else {
        "libyan_rt_wasm32.a"
    }
}

/// The runtime archive sits beside the resolved `yan` executable (`target/<profile>`, or the
/// release archive's directory behind a Homebrew symlink).
fn runtime_library(target: &Target) -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?.canonicalize().ok()?;
    let lib = exe.parent()?.join(runtime_name(target));
    lib.is_file().then_some(lib)
}

/// Fails unless `runtime` was built from the sources that this `yan` was. The symbols that an
/// archive defines are listed in its first member, after 8 bytes that name the format and a header
/// of 60 whose bytes 48 to 58 are the size.
fn same_sources(runtime: &Path) -> Result<(), String> {
    let symbols = || -> std::io::Result<Vec<u8>> {
        let mut file = std::fs::File::open(runtime)?;
        let mut head = [0; 68];
        file.read_exact(&mut head)?;
        let size = String::from_utf8_lossy(&head[56..66]).trim().parse();
        let mut out = Vec::new();
        file.take(size.unwrap_or(0)).read_to_end(&mut out)?;
        Ok(out)
    };
    let symbols = symbols().map_err(|e| format!("{}: {e}", runtime.display()))?;
    if symbols.windows(STAMP.len()).any(|w| w == STAMP.as_bytes()) {
        return Ok(());
    }
    Err(format!(
        "{} was built from other sources than this yan; build both again",
        runtime.display()
    ))
}

/// The executable of `object`, a debug build's for the host, linked inside `root`.
pub(crate) fn host_executable(object: &[u8], root: &Path) -> Result<PathBuf, String> {
    let host = Target::current();
    let rt = runtime_library(host)
        .ok_or_else(|| format!("{} not found beside the yan executable", runtime_name(host)))?;
    same_sources(&rt)?;
    let exe = root.join("program");
    link(object, &rt, None, root, &exe)?;
    Ok(exe)
}

/// Links inside `root` with relative input names, so the root's path never reaches the output.
/// On macOS the debug map records object paths; `-oso_prefix` strips the root from them. With `lto`
/// the program is bitcode, which lld optimizes with the runtime's.
fn link(
    object: &[u8],
    rt: &Path,
    lto: Option<&llvm::Lto>,
    root: &Path,
    exe: &Path,
) -> Result<(), String> {
    let o = root.join("program.o");
    std::fs::File::create_new(&o)
        .and_then(|mut f| f.write_all(object))
        .map_err(|e| format!("{}: {e}", o.display()))?;
    // The linker owns this output, within the private workspace.
    std::fs::File::create_new(exe).map_err(|e| format!("{}: {e}", exe.display()))?;
    let mut cc = Command::new("cc");
    cc.current_dir(root)
        .env("TMPDIR", root)
        .arg("program.o")
        .arg(lto.map_or(rt, |l| &l.runtime))
        .args(["-lpthread", "-ldl", "-lm", "-o"])
        .arg(exe);
    if let Some(l) = lto {
        cc.args(l.arguments());
    }
    if cfg!(target_os = "macos") {
        cc.arg(format!("-Wl,-oso_prefix,{}/", root.display()));
    }
    let linked = cc.output().map_err(|e| format!("cc: {e}"))?;
    if !linked.status.success() {
        return Err(format!(
            "cc failed\n{}",
            String::from_utf8_lossy(&linked.stderr)
        ));
    }
    Ok(())
}

/// Links a WebAssembly module inside `root` (RFC 0242 D8), with the lld beside `generator`. It
/// exports its memory and `_start`, which runs `main`, and imports nothing. The stack lies below
/// the module's data, so that one that overflows leaves the memory and the engine stops the program.
fn link_module(
    generator: &Path,
    object: &[u8],
    rt: &Path,
    root: &Path,
    exe: &Path,
) -> Result<(), String> {
    let o = root.join("program.o");
    std::fs::write(&o, object).map_err(|e| format!("{}: {e}", o.display()))?;
    let lld = generator.with_file_name("ld.lld");
    let linked = Command::new(&lld)
        .current_dir(root)
        .args(["-flavor", "wasm", "--no-entry", "--export=_start"])
        .args(["--stack-first", "-z", "stack-size=1048576", "--gc-sections"])
        .args(["--fatal-warnings", "program.o"])
        .arg(rt)
        .arg("-o")
        .arg(exe)
        .output()
        .map_err(|e| format!("{}: {e}", lld.display()))?;
    if linked.status.success() {
        return Ok(());
    }
    Err(String::from_utf8_lossy(&linked.stderr).into_owned())
}

#[cfg(test)]
mod tests {
    use super::first_difference;

    #[cfg(unix)]
    #[test]
    fn native_build_scratch_is_fresh_and_private() {
        use std::os::unix::fs::PermissionsExt;

        let first = super::scratch().unwrap();
        let second = super::scratch().unwrap();
        assert_ne!(first.path(), second.path());
        assert_eq!(
            first.path().metadata().unwrap().permissions().mode() & 0o777,
            0o700
        );
        let mut entries = first.path().read_dir().unwrap();
        assert!(entries.next().is_none());
    }

    #[test]
    fn first_difference_finds_content_and_length_changes() {
        assert_eq!(first_difference(b"abc", b"abc"), None);
        assert_eq!(first_difference(b"abc", b"abd"), Some(2));
        assert_eq!(first_difference(b"ab", b"abc"), Some(2));
    }
}
