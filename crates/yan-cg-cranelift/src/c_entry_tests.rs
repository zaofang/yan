//! yan-rt calls drop and copy thunks and pool arms through the host's C convention, while
//! compiled code uses the tail convention, whose argument registers differ on aarch64 (#3298).
//! The address handed to yan-rt is that of a C-ABI entry that calls the tail-convention
//! function.

use std::collections::HashMap;

use cranelift_codegen::settings::{self, Configurable};
use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
use yan_db::{Database, Loaded};
use yan_mir::{Inst, Operand, Program, RtFn};

/// A closure environment and an arena slot holding heap values, a message disposed of with its
/// heap argument (`DropOldest`), and a plain `par`: four kinds of callback yan-rt runs.
const PROGRAM: &str = "class Log:
    n: int

def add(var self: Log, v: str):
    self.n += v.char_count()

def total(var self: Log) -> int:
    return self.n

def apply(f: Callable[[], str]) -> str:
    return f()

def main() uses io, nondet:
    a = \"ab\"
    f: Callable[[], str] = lambda: a + \"cd\"
    print(apply(f))
    arena = Arena()
    r = arena.alloc(a + \"ef\")
    print(r.get())
    d: Actor[Log, DropOldest] = actor.spawn(Log(n=0), capacity=1)
    actor.send(d).add(a + \"1\") else e -> print(f\"{e}\")
    actor.send(d).add(a + \"22\") else e -> print(f\"{e}\")
    print(d.total() else -1)
    par:
        print(a + \"x\")
        print(a + \"y\")
";

fn lowered() -> &'static Program {
    static P: std::sync::OnceLock<Program> = std::sync::OnceLock::new();
    P.get_or_init(lower)
}

fn lower() -> Program {
    let dir = std::env::temp_dir().join(format!("yan-c-entry-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("c.yag");
    std::fs::write(&file, PROGRAM).unwrap();
    let mut db = Database::new(false, false);
    let f = db.open(&file).unwrap();
    let Ok(Loaded::Ready(m, ..)) = yan_db::load(&db, f) else {
        panic!("the program loads")
    };
    let m = yan_opt::optimize(&file.display().to_string(), m).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    yan_mir::lower(&m).unwrap()
}

fn isa(triple: &str) -> std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa> {
    let mut flags = settings::builder();
    flags.set("opt_level", "none").unwrap();
    flags.set("preserve_frame_pointers", "true").unwrap();
    flags.set("is_pic", "true").unwrap();
    cranelift_codegen::isa::lookup_by_name(triple)
        .unwrap()
        .finish(settings::Flags::new(flags))
        .unwrap()
}

/// The functions whose address the program hands to yan-rt to call: drop thunks given to
/// `closure_alloc`, `arena_alloc` and `actor_send`, the copy thunk given to `closure_alloc`,
/// and the arms stored for `pool_run`.
fn handed_to_rt(p: &Program) -> Vec<(RtFn, Operand)> {
    let mut out = Vec::new();
    for b in p.funcs.iter().flat_map(|f| &f.blocks) {
        for i in &b.insts {
            match i {
                Inst::Rt { f, args, .. } => {
                    let at: &[usize] = match f {
                        RtFn::ClosureAlloc => &[1, 2],
                        RtFn::ArenaAlloc => &[2],
                        RtFn::ActorSend => &[5],
                        _ => continue,
                    };
                    out.extend(at.iter().map(|&i| (*f, args[i].clone())));
                }
                Inst::Copy {
                    src: src @ (Operand::Func(g) | Operand::CFunc(g)),
                    ..
                } if p.funcs[*g as usize].name.contains("$arm") => {
                    out.push((RtFn::PoolRun, src.clone()));
                }
                _ => {}
            }
        }
    }
    out
}

#[test]
fn lowering_hands_yan_rt_c_entries() {
    let p = lowered();
    let handed = handed_to_rt(p);
    for f in [
        RtFn::ClosureAlloc,
        RtFn::ArenaAlloc,
        RtFn::ActorSend,
        RtFn::PoolRun,
    ] {
        assert!(
            handed.iter().any(|(g, _)| *g == f),
            "no {f:?} in {handed:?}"
        );
    }
    for (f, o) in &handed {
        assert!(matches!(o, Operand::CFunc(_)), "{f:?} is handed {o}");
    }
    assert!(
        p.funcs.iter().any(|f| f.name == "copy"),
        "the closure's environment owns a heap capture, so it has a copy thunk"
    );
    let entries = p.c_entries();
    for (i, f) in p.funcs.iter().enumerate() {
        let callback = f.name == "drop" || f.name == "copy" || f.name.contains("$arm");
        assert_eq!(entries[i], callback, "fn{i} {}", f.name);
    }
}

/// Each C-ABI entry has the target's C convention and calls its function in the tail
/// convention; outside its entry, no code refers to a function yan-rt calls.
#[test]
fn aarch64_callbacks_are_c_abi_entries() {
    let p = lowered();
    let entries = p.c_entries();
    for (triple, c) in [
        ("aarch64-unknown-linux-gnu", "system_v"),
        ("aarch64-apple-darwin", "apple_aarch64"),
    ] {
        let (bytes, clif) = super::object_with(p, None, isa(triple), true).unwrap();
        let clif: HashMap<String, String> = clif.unwrap().into_iter().collect();
        for (i, f) in p.funcs.iter().enumerate() {
            let tail = &clif[&super::symbol(i, f)];
            assert!(head(tail).ends_with(" tail {"), "{triple}: {}", head(tail));
            let entry = clif.get(&super::c_symbol(i, f));
            assert_eq!(entry.is_some(), entries[i], "{triple}: fn{i}");
            if let Some(entry) = entry {
                assert!(
                    head(entry).ends_with(&format!(" {c} {{")),
                    "{triple}: {}",
                    head(entry)
                );
                assert!(
                    entry
                        .lines()
                        .any(|l| l.trim().starts_with("sig") && l.ends_with(" tail")),
                    "{triple}: the entry calls in the tail convention:\n{entry}"
                );
            }
        }
        if triple.ends_with("darwin") {
            only_entries_refer_to_callbacks(p, &bytes);
        }
    }
}

fn head(clif: &str) -> &str {
    clif.lines().next().unwrap_or_default()
}

/// In the Mach-O object, every relocation to a function with a C-ABI entry is that entry's call.
fn only_entries_refer_to_callbacks(p: &Program, bytes: &[u8]) {
    let file = object::read::File::parse(bytes).unwrap();
    let name = |s: &object::read::Symbol| s.name().unwrap().trim_start_matches('_').to_string();
    let callbacks: Vec<String> = p
        .c_entries()
        .iter()
        .zip(&p.funcs)
        .enumerate()
        .filter(|(_, (c, _))| **c)
        .map(|(i, (_, f))| super::symbol(i, f))
        .collect();
    let mut entry_refs = 0;
    for section in file.sections() {
        // Mach-O symbols have no size: code at `at` is the last symbol starting at or before it.
        let mut code: Vec<_> = file
            .symbols()
            .filter(|s| s.section_index() == Some(section.index()) && s.name().is_ok())
            .collect();
        code.sort_by_key(object::read::ObjectSymbol::address);

        for (at, reloc) in section.relocations() {
            let RelocationTarget::Symbol(index) = reloc.target() else {
                continue;
            };
            let target = name(&file.symbol_by_index(index).unwrap());
            if !callbacks.contains(&target) {
                continue;
            }
            // Relocation offsets count from the section, symbol addresses do not.
            let at = section.address() + at;
            let from = code
                .iter()
                .rev()
                .find(|s| s.address() <= at)
                .map(name)
                .unwrap_or_default();
            let (_, rest) = target.split_once('.').unwrap();
            assert_eq!(
                from,
                format!("yan.c.{rest}"),
                "{target} is referred to from {from}"
            );
            entry_refs += 1;
        }
    }
    assert!(entry_refs > 0, "the entries call their functions");
}
