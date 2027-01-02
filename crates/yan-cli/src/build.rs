//! `yan build`: compile to an object and link it with `libyan_rt.a` through the system `cc` (M1b).
//! `--verify` builds twice in separate roots and refuses any byte difference (19.5, E010).
//! `--emit mir` writes the canonical MIR text (22.4) in place of the executable, and `--emit
//! staticlib` or `cdylib` a library whose `@export` functions C calls (12.7). A release build
//! goes through LLVM where its generator lies beside `yan` ([`crate::llvm`]).

use std::ffi::OsString;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use yan_core::ast::ItemKind;
use yan_core::attrs::exported;
use yan_core::target::{Abi, Os, Target};
use yan_db::Database;
use yan_diag::{Diagnostic, Span};
use yan_mir::Made;
use yan_rt::stamp::STAMP;

use crate::pgo::Profiling;
use crate::{
    checked, inline_arms, llvm, lower_native_reporting, native_refusal, print_diags, tool_failure,
};

#[derive(Clone, Copy, PartialEq, clap::ValueEnum)]
pub enum Emit {
    Exe,
    Mir,
    /// An archive with what the library needs, which C links.
    Staticlib,
    /// A shared library.
    Cdylib,
}

impl Emit {
    fn made(self) -> Made {
        match self {
            Emit::Exe | Emit::Mir => Made::Program,
            Emit::Staticlib | Emit::Cdylib => Made::Library,
        }
    }
}

pub fn run(
    file: &Path,
    output: &Path,
    verify: bool,
    profiling: &Profiling,
    emit: Emit,
    mut db: Database,
) -> ExitCode {
    if verify && emit == Emit::Mir {
        return tool_failure("--verify applies to what C or the system loads, not to --emit mir");
    }
    let build = db.build_mode();
    let release = build == yan_core::build_mode::BuildMode::UncheckedProven;
    if *profiling != Profiling::Without && !(release && emit == Emit::Exe) {
        return tool_failure(
            "`--instrument` and `--pgo` are for the executable of a release build: add `--release`",
        );
    }
    let profile = match profiling.profile(file) {
        Ok(p) => p,
        Err(code) => return code,
    };
    let files = db
        .open(file)
        .map(|f| yan_db::module_files(&db, f))
        .unwrap_or_default();
    let edition = crate::tracebuild::edition(&mut db, file);
    let made = emit.made();
    let opened = db.open(file);
    let module = match checked(&mut db, file) {
        Err(code) => return code,
        Ok(m) if made == Made::Program => m,
        Ok(_) => match opened.and_then(|f| exporting(&db, f)) {
            Ok(m) => m,
            Err(what) => return tool_failure(&what),
        },
    };
    let shown = file.display().to_string();
    let refused = yan_mir::refused_exports(module);
    if made == Made::Library && !refused.is_empty() {
        let refused: Vec<_> = refused
            .iter()
            .map(|r| native_refusal(&shown, &files, r))
            .collect();
        print_diags(&refused);
        return ExitCode::FAILURE;
    }
    let (mut program, inline) = match lower_native_reporting(&shown, &files, module, build, made) {
        Ok(p) => p,
        Err(code) => return code,
    };
    match yan_core::hash::hash_module(module) {
        Ok(hashes) => {
            let exported = module.items.iter().filter_map(|it| match &it.kind {
                ItemKind::Fn(f) => exported(it).map(|_| f.path[0].as_str()),
                _ => None,
            });
            let roots = match made {
                Made::Program => vec!["main"],
                Made::Library => exported.collect(),
            };
            let b = crate::tracebuild::build(edition, &hashes, &roots);
            program.name_build(&b.edition, &b.roots);
        }
        Err(e) => return tool_failure(&e.to_string()),
    }
    print_diags(&inline_arms(&shown, &inline));
    if made == Made::Library && program.exports.is_empty() {
        return tool_failure(&format!("{shown}: a library needs an `@export` function"));
    }
    if emit == Emit::Mir {
        return match std::fs::write(output, program.to_string()) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => tool_failure(&format!("{}: {e}", output.display())),
        };
    }
    let target = Target::current();
    if made == Made::Library && !target.is_host() {
        return tool_failure("a library is built for the host only");
    }
    let board = target.is_host() && yan_db::embedded(&db, file);
    if board && let Err(what) = on_board(&program, made) {
        return tool_failure(&format!("not supported yet: {what}"));
    }
    let runtime = if board { BOARD } else { runtime_name(target) };
    let Some(rt) = beside_yan(runtime) else {
        return tool_failure(&format!("{runtime} not found beside the yan executable"));
    };
    let Some(name) = output.file_name() else {
        return tool_failure("expected an executable output filename");
    };
    let generator = release.then(llvm::generator).flatten();
    if generator.is_none() && !target.is_host() {
        return tool_failure("yan-cg-llvm not found beside the yan executable");
    }
    let lto = match generator
        .as_deref()
        // The runtime's bitcode is for the linker of a program that has an operating system.
        .filter(|_| target.is_host() && made == Made::Program && !board)
        .map(|g| llvm::lto(g, verify))
        .transpose()
    {
        Ok(l) => l.flatten(),
        Err(what) => return tool_failure(&what),
    };
    if *profiling != Profiling::Without && lto.is_none() {
        return tool_failure(
            "not supported yet: a profile in a build that the LLVM linker does not optimize",
        );
    }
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
                let how = match (&lto, profiling, &profile) {
                    (None, ..) => llvm::How::Object,
                    (_, Profiling::Instrument, _) => llvm::How::Counting,
                    (.., Some(p)) => llvm::How::Profiled(p),
                    _ => llvm::How::Bitcode,
                };
                llvm::object(g, &program.to_string(), &files, how, root)?
            }
            None => yan_cg_cranelift::compile_object_debug_in(&program, &source, &file_of)
                .map_err(|what| format!("not supported yet: {what}"))?,
        };
        let bin = root.join("bin");
        std::fs::create_dir(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
        let exe = bin.join(name);
        match &generator {
            Some(g) if target.os == Os::Windows && !target.is_host() => {
                write_object(&object, root)?;
                link_windows(g, &rt, root, &exe)?;
            }
            Some(g) if !target.is_host() => link_module(g, &object, &rt, root, &exe)?,
            _ if board => {
                write_object(&object, root)?;
                link_board(&rt, root, &exe)?;
            }
            _ => {
                write_object(&object, root)?;
                match emit {
                    Emit::Staticlib => archive(&rt, root, &exe)?,
                    Emit::Cdylib => {
                        let shared = shared_with(&program, root)?;
                        link(&rt, &shared, root, &exe)?;
                    }
                    Emit::Exe | Emit::Mir => {
                        let of = lto.as_ref();
                        let mut with = of.map(llvm::Lto::arguments).unwrap_or_default();
                        match profiling {
                            Profiling::Instrument => with.extend(llvm::counting_runtime()?),
                            Profiling::Use(_) => with.push(llvm::NEVER_RAN_IS_COLD.into()),
                            Profiling::Without => {}
                        }
                        link(of.map_or(&rt, |l| &l.runtime), &with, root, &exe)?;
                    }
                }
            }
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
    if board {
        match yan_stack::bound(&built[0], &program) {
            Ok(most) => println!("{shown}: {most} bytes of stack at most"),
            Err(why) => {
                print_diags(&[Diagnostic::error(
                    "E321",
                    &shown,
                    Span::default(),
                    "",
                    yan_diag::message("E321", &[("why", &why)]),
                )]);
                return ExitCode::FAILURE;
            }
        }
    }
    let written = match emit {
        Emit::Staticlib => std::fs::write(output, &built[0]),
        _ => write_executable(output, &built[0]),
    };
    if let Err(e) = written {
        return tool_failure(&format!("{}: {e}", output.display()));
    }
    ExitCode::SUCCESS
}

/// The program of `file`, which has no error, with every function that C may call.
pub(crate) fn exporting(
    db: &Database,
    file: yan_db::SourceFile,
) -> Result<&yan_core::ast::Module, String> {
    use yan_db::{Loaded, Program};
    let stopped = |d: &[Diagnostic]| Err(yan_diag::render_lines(d).join("\n"));
    match yan_db::exporting(db, file).as_ref().map_err(Clone::clone)? {
        Some(Loaded::Ready(m, ..)) => return Ok(m),
        Some(Loaded::Stopped(d)) => return stopped(d),
        None => {}
    }
    match yan_db::program(db, file)? {
        Program::Ready(m) => Ok(m),
        Program::Stopped(d) => stopped(d),
    }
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

/// Whether `yan build --release` makes a program for `target`, which is not the host's.
pub(crate) fn made_here(target: &Target) -> bool {
    target.freestanding.is_some() || (target.os == Os::Windows && target.abi == Abi::Gnu)
}

/// The runtime archive of `target`.
fn runtime_name(target: &Target) -> &'static str {
    match target.os {
        _ if target.is_host() => "libyan_rt.a",
        Os::Windows => "windows/libyan_rt.a",
        _ => "libyan_rt_wasm32.a",
    }
}

/// The runtime of a program with the profile `embedded`, which has the host's processor for its
/// board and no operating system (17.1, RFC 0256).
const BOARD: &str = "libyan_rt_board.a";

/// A runtime archive sits beside the resolved `yan` executable (`target/<profile>`, or the
/// release archive's directory behind a Homebrew symlink).
fn beside_yan(archive: &str) -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?.canonicalize().ok()?;
    let lib = exe.parent()?.join(archive);
    lib.is_file().then_some(lib)
}

/// Why `yan build` makes no program without an operating system from `p`.
fn on_board(p: &yan_mir::Program, made: Made) -> Result<(), String> {
    if made == Made::Library {
        return Err("a library with the profile `embedded`".into());
    }
    let calls_c = |f: &yan_mir::Func| {
        let insts = f.blocks.iter().flat_map(|b| &b.insts);
        insts
            .filter_map(|i| match i {
                yan_mir::Inst::Rt { f, .. } => Some(f),
                _ => None,
            })
            .any(|f| f.calls_c())
    };
    if let Some(f) = p.funcs.iter().find(|f| calls_c(f)) {
        return Err(format!(
            "a call of a foreign function in a program with the profile `embedded` (`{}`)",
            f.name
        ));
    }
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let what = "a program with the profile `embedded`, which an x86-64 Linux host builds";
        return Err(what.into());
    }
    Ok(())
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
    let rt = beside_yan(runtime_name(host))
        .ok_or_else(|| format!("{} not found beside the yan executable", runtime_name(host)))?;
    same_sources(&rt)?;
    let exe = root.join("program");
    write_object(object, root)?;
    link(&rt, &[], root, &exe)?;
    Ok(exe)
}

fn write_object(object: &[u8], root: &Path) -> Result<(), String> {
    let o = root.join("program.o");
    std::fs::write(&o, object).map_err(|e| format!("{}: {e}", o.display()))
}

/// Links `program.o` inside `root` with relative input names, so the root's path never reaches the
/// output. On macOS the debug map records object paths; `-oso_prefix` strips the root from them.
/// Where the object is bitcode, `with` has lld optimize it with the runtime's.
fn link(rt: &Path, with: &[OsString], root: &Path, out: &Path) -> Result<(), String> {
    // The linker owns this output, within the private workspace.
    std::fs::File::create_new(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let mut cc = Command::new("cc");
    cc.current_dir(root)
        .env("TMPDIR", root)
        .arg("program.o")
        .arg(rt)
        .args(["-lpthread", "-ldl", "-lm", "-o"])
        .arg(out)
        .args(with);
    if cfg!(target_os = "macos") {
        cc.arg(format!("-Wl,-oso_prefix,{}/", root.display()));
    }
    said(&mut cc, "cc")
}

/// Links `program.o` inside `root` with the board's runtime into an executable that needs no loader
/// and no library.
fn link_board(rt: &Path, root: &Path, out: &Path) -> Result<(), String> {
    let mut cc = Command::new("cc");
    cc.current_dir(root)
        .env("TMPDIR", root)
        .args(["-static", "-no-pie", "-nostdlib", "-nostartfiles"])
        .args(["-Wl,--gc-sections,-z,noexecstack", "program.o"])
        .arg(rt)
        .arg("-o")
        .arg(out);
    said(&mut cc, "cc")
}

/// What `cc` takes to link a shared library that has the C names of `program` and no other: the
/// runtime is this library's own, and a process may load two. C makes the world of an export that
/// takes one with functions of the runtime.
fn shared_with(program: &yan_mir::Program, root: &Path) -> Result<Vec<OsString>, String> {
    let world: &[&str] = match program.takes_world() {
        true => &yan_rt::world::SYMBOLS,
        false => &[],
    };
    let names = program
        .exports
        .iter()
        .map(|e| e.symbol.as_str())
        .chain(world.iter().copied());
    let (text, list) = if cfg!(target_os = "macos") {
        let names: String = names.map(|n| format!("_{n}\n")).collect();
        (names, "-Wl,-exported_symbols_list,exports")
    } else {
        let names: String = names.map(|n| format!("{n};")).collect();
        let text = format!("{{ global: {names} local: *; }};\n");
        (text, "-Wl,--version-script=exports,--no-undefined")
    };
    let file = root.join("exports");
    std::fs::write(&file, text).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut with: Vec<OsString> = vec!["-shared".into(), list.into()];
    // Nothing in the program names them, so the linker would leave them in the archive.
    let prefix = if cfg!(target_os = "macos") { "_" } else { "" };
    with.extend(world.iter().map(|n| format!("-Wl,-u,{prefix}{n}").into()));
    Ok(with)
}

/// Writes `program.o` and the runtime as one archive, so that C links a single file.
fn archive(rt: &Path, root: &Path, out: &Path) -> Result<(), String> {
    if cfg!(target_os = "macos") {
        let mut tool = Command::new("libtool");
        tool.current_dir(root)
            .args(["-static", "-D", "-o"])
            .arg(out)
            .arg("program.o")
            .arg(rt);
        return said(&mut tool, "libtool");
    }
    std::fs::copy(rt, out).map_err(|e| format!("{}: {e}", out.display()))?;
    let mut ar = Command::new("ar");
    // D: no times or owners, so that a build is the same twice.
    ar.current_dir(root).arg("rcsD").arg(out).arg("program.o");
    said(&mut ar, "ar")
}

/// Runs `tool`, whose name is `name`, with what it says as the error when it fails.
fn said(tool: &mut Command, name: &str) -> Result<(), String> {
    let ran = tool.output().map_err(|e| format!("{name}: {e}"))?;
    match ran.status.success() {
        true => Ok(()),
        false => Err(format!(
            "{name} failed\n{}",
            String::from_utf8_lossy(&ran.stderr)
        )),
    }
}

/// Links `program.o` inside `root` into an executable for Windows (RFC 0242 D7), with the lld beside
/// `generator` and the libraries of MinGW that lie with the runtime `rt`. Its main thread has the 8 MiB
/// of stack that Linux gives one.
fn link_windows(generator: &Path, rt: &Path, root: &Path, exe: &Path) -> Result<(), String> {
    let libraries = rt.parent().unwrap_or(Path::new("."));
    let mut lld = Command::new(generator.with_file_name("ld.lld"));
    lld.current_dir(root)
        .args(["-m", "i386pep", "-Bstatic", "--gc-sections"])
        .args(["--no-insert-timestamp", "--stack", "8388608", "-L"])
        .arg(libraries)
        .arg(libraries.join("crt2.o"))
        .arg("program.o")
        .arg(rt)
        .args(["--start-group", "-lmingw32", "-lgcc_eh", "-lgcc"])
        .args(["-lmingwex", "-lucrt", "-lkernel32", "-lntdll"])
        .args(["-luserenv", "-lws2_32", "-ldbghelp", "--end-group", "-o"])
        .arg(exe);
    said(&mut lld, "ld.lld")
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
