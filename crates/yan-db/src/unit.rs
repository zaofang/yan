//! RFC 0187 D3, D4: the `src/` modules of a package elaborated once, as one unit, and each file
//! given the diagnostics on its own items; for `yan check FILE...`, the modules the named files
//! reach. A unit that stops falls back to each module's own closure, whose diagnostics are the
//! same (D2).

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;

use yan_diag::{Diagnostic, Severity};

use crate::layout::{self, Root};
use crate::{
    Db, FileIndex, Front, Loaded, PackageGraph, Scope, Settings, SourceFile, front, link_reads,
    owner, package_env_in, package_manifest, program_front,
};

/// The `src/` modules of one package, the unit its files are elaborated in.
#[salsa::interned(debug)]
pub struct Unit<'db> {
    #[returns(ref)]
    pub files: Vec<SourceFile>,
}

/// What a unit found: each file's diagnostics, in the order of the unit's files, and the modules
/// its link read, as files; and its Yan Core, its trivia and its modules' lines, from which a run
/// of one of its files takes its program.
#[derive(Clone, Debug, PartialEq)]
pub struct Found {
    pub diagnostics: Vec<Vec<Diagnostic>>,
    pub reads: Vec<SourceFile>,
    core: yan_core::ast::Module,
    table: yan_surface::TriviaTable,
    starts: Vec<(String, u32, u32)>,
}

/// The unit of `file`: the `src/` modules of its package, when `file` is one and they are two or
/// more, each known to the database; for `yan check FILE...`, those of them the named files
/// reach (D3). One module is its own closure.
pub fn unit_of(db: &dyn Db, file: SourceFile) -> Option<Unit<'_>> {
    let packages = PackageGraph::get(db).packages(db);
    let path = file.path(db);
    let located = layout::locate(packages, path)?;
    if located.root != Root::Src {
        return None;
    }
    let pkg = owner(packages, path)?;
    let index = FileIndex::get(db).by_path(db);
    let files: Vec<SourceFile> = crate::source_modules(pkg)
        .iter()
        .map(|(_, f)| index.get(f).copied())
        .collect::<Option<_>>()?;
    let files = match Scope::get(db).named(db) {
        None => files,
        Some(named) => {
            // A leaf file costs its own closure, as a run of it does.
            let reached: HashSet<SourceFile> = named
                .iter()
                .filter_map(|p| index.get(p))
                .flat_map(|&f| crate::linked_modules(db, f).iter().copied())
                .collect();
            files.into_iter().filter(|f| reached.contains(f)).collect()
        }
    };
    (files.len() > 1 && files.contains(&file)).then(|| Unit::new(db, files))
}

/// The diagnostics the unit of `file` finds on its items; `None` when it has no unit or the unit
/// stops (D4).
pub fn file_diagnostics(db: &dyn Db, file: SourceFile) -> Result<Option<Vec<Diagnostic>>, String> {
    let Some(unit) = unit_of(db, file) else {
        return Ok(None);
    };
    let Some(found) = unit_found(db, unit).as_ref().map_err(Clone::clone)? else {
        return Ok(None);
    };
    let k = unit.files(db).iter().position(|f| *f == file);
    Ok(k.map(|k| found.diagnostics[k].clone()))
}

/// What a run of `file` executes, from the unit of `file` (RFC 0187 D3): the unit's items seen
/// from `file` as the root of its closure, as its own closure lowers them (D2); `None` when it
/// has no unit, the unit holds a module `file` does not reach, the unit stops (D4) or its stage
/// 0 reflected on declarations ([`yan_elab::rooted`]), and a run elaborates its own closure. A
/// run names its root (`check_named`), so its unit is its closure.
#[salsa::tracked(returns(ref))]
pub fn unit_program(db: &dyn Db, file: SourceFile) -> Result<Option<yan_elab::Rooted>, String> {
    let Some(unit) = unit_of(db, file) else {
        return Ok(None);
    };
    // A module outside the closure may have the unit lower an item of `file`'s module for it,
    // as an instance of a generic, which the closure does not.
    let reached = crate::linked_modules(db, file);
    if !unit.files(db).iter().all(|f| reached.contains(f)) {
        return Ok(None);
    }
    let Some(found) = unit_found(db, unit).as_ref().map_err(Clone::clone)? else {
        return Ok(None);
    };
    let Some(k) = unit.files(db).iter().position(|f| *f == file) else {
        return Ok(None);
    };
    let stem = file
        .path(db)
        .file_stem()
        .map_or(String::new(), |s| s.to_string_lossy().into_owned());
    Ok(yan_elab::rooted(&found.core, &found.starts, k, &stem))
}

/// [`unit_program`] with its trivia, as [`crate::load`] gives a module's.
#[salsa::tracked(returns(ref))]
pub fn unit_loaded(db: &dyn Db, file: SourceFile) -> Result<Option<Loaded>, String> {
    let Some(rooted) = unit_program(db, file).as_ref().map_err(Clone::clone)? else {
        return Ok(None);
    };
    let Some(unit) = unit_of(db, file) else {
        return Ok(None);
    };
    let Some(found) = unit_found(db, unit).as_ref().map_err(Clone::clone)? else {
        return Ok(None);
    };
    let table = rooted.trivia(&found.core, &found.table)?;
    Ok(Some(Loaded::Ready(
        rooted.module.clone(),
        table,
        Vec::new(),
    )))
}

/// The modules of `files` the links of their checks read, in their own package or another, and
/// the E909 collisions among the modules linked with each: of a unit whose files are all among
/// `files`, as its one link read them, and of every other file, as its own link does (RFC 0187
/// D3). Each linked module is listed once.
pub fn linked_of(db: &dyn Db, files: &[SourceFile]) -> (Vec<Diagnostic>, Vec<SourceFile>) {
    let mut collisions = Vec::new();
    let mut named: Vec<SourceFile> = Vec::new();
    let mut done: HashSet<SourceFile> = HashSet::new();
    for &f in files {
        if done.contains(&f) {
            continue;
        }
        let whole = unit_of(db, f).and_then(|u| {
            let covered = u.files(db).iter().all(|g| files.contains(g));
            let found = unit_found(db, u).as_ref().ok()?.as_ref()?;
            covered.then(|| (u, found.reads.clone()))
        });
        let Some((u, reads)) = whole else {
            done.insert(f);
            collisions.extend(crate::export_collisions(db, f));
            named.extend(crate::named_modules(db, f));
            continue;
        };
        let own = u.files(db);
        done.extend(own.iter().copied());
        // Every module a file of the unit links is one the unit's link read, or one that a
        // module outside the unit, which links as its own root, reads in turn.
        let mut seen: Vec<SourceFile> = own.clone();
        let mut work: Vec<SourceFile> = Vec::new();
        for r in reads {
            if !seen.contains(&r) {
                seen.push(r);
                work.push(r);
            }
        }
        let mut k = 0;
        while k < work.len() {
            let w = work[k];
            k += 1;
            for &r in link_reads(db, w) {
                if !seen.contains(&r) {
                    seen.push(r);
                    work.push(r);
                }
            }
        }
        // E909 needs one symbol that two of them have: only then is each file's own set judged.
        if shares_a_symbol(db, &seen) {
            for &g in own {
                collisions.extend(crate::export_collisions(db, g));
            }
        }
        named.extend(work);
    }
    (collisions, named)
}

/// Whether two of `files` export the same symbol, or one exports what one calls of a C library, or
/// one has the name of what frees the result of an export.
fn shares_a_symbol(db: &dyn Db, files: &[SourceFile]) -> bool {
    let mut first: HashMap<String, SourceFile> = HashMap::new();
    let mut imported: HashSet<&str> = HashSet::new();
    for &f in files {
        let Ok(Front::Hir(h, _)) = front(db, f) else {
            continue;
        };
        imported.extend(yan_elab::imported_symbols(&h.items).into_keys());
        for (sym, _, _) in yan_elab::export_symbols(&h.items) {
            if first.entry(sym).or_insert(f) != &f {
                return true;
            }
        }
    }
    let freed = |sym: &str| yan_core::attrs::frees(sym).is_some_and(|of| first.contains_key(of));
    first
        .keys()
        .any(|sym| imported.contains(sym.as_str()) || freed(sym))
        || imported.iter().any(|sym| freed(sym))
}

/// The unit elaborated and checked once, or `None` when it stops: a module the front end stopped
/// on or refused, one the unit does not take ([`yan_elab::unit_misfit`]), a link error of any
/// module's own items or of the unit's, an elaboration that returns early or finds an error, or
/// a diagnostic at no line of a module (D4). A module that stops stops alone, under its own
/// closure, and an error found in an item is reported by its own module, which stops on it: each
/// module falls back to its own closure, which says the same of its items (D2). So does a check
/// at `--level release` or for platform `freestanding`, whose E318, E301 and E320 the checker
/// judges from the root's own `main`. Each file also
/// has what its own closure carries of its copies of the package's `ffi/` items.
#[salsa::tracked(returns(ref))]
pub(crate) fn unit_found<'db>(db: &'db dyn Db, unit: Unit<'db>) -> Result<Option<Found>, String> {
    let files = unit.files(db);
    let packages = PackageGraph::get(db).packages(db);
    let Some(pkg) = owner(packages, files[0].path(db)) else {
        return Ok(None);
    };
    if Settings::get(db).release(db) || crate::graph::freestanding(packages, files[0].path(db)) {
        return Ok(None);
    }
    if !crate::graph::stopping_refusals(packages, pkg).is_empty() {
        return Ok(None);
    }
    let names: HashMap<PathBuf, String> = crate::source_modules(pkg)
        .into_iter()
        .map(|(n, f)| (f, n))
        .collect();
    let mut modules = Vec::new();
    for &f in files {
        let (Ok(Front::Hir(h, diags)), Some(name)) = (program_front(db, f), names.get(f.path(db)))
        else {
            return Ok(None);
        };
        if crate::surface(f.path(db)).is_none() || yan_elab::unit_misfit(h).is_some() {
            return Ok(None);
        }
        // The module's own items link as they do in its own closure.
        if package_env_in(db, f, false, |env, _| {
            env.is_some_and(|env| yan_elab::own_link_stops(h, env))
        }) {
            return Ok(None);
        }
        modules.push((f, name.clone(), h, diags));
    }
    let texts: Vec<(&str, &str)> = modules
        .iter()
        .map(|(f, n, _, _)| (n.as_str(), f.text(db).as_str()))
        .collect();
    let text = yan_elab::unit_text(&texts);
    let settings = Settings::get(db);
    let own = crate::module_options(db, files[0].path(db));
    let opts = yan_elab::Options {
        strict: own.strict,
        release: settings.release(db),
        prove: settings.prove(db),
        yn: own.yn,
        ffi: own.ffi,
        untrusted: settings.untrusted(db),
        tools: settings.tools(db),
        library: own.library,
    };
    let manifest = package_manifest(packages, files[0].path(db));
    let empty = yan_hir::Module {
        header: Vec::new(),
        attrs: Vec::new(),
        doc: None,
        items: Vec::new(),
        reexports: Vec::new(),
    };
    let index = FileIndex::get(db).by_path(db);
    let linked = package_env_in(db, files[0], true, |env, visible| {
        let env = env?;
        let run = |added: &yan_elab::UnitNames| {
            let linking = yan_elab::link_unit(env, &text.starts, added);
            if !linking.unread.is_empty() {
                return None;
            }
            let reads: Vec<SourceFile> = linking
                .reads
                .iter()
                .filter_map(|used| visible.iter().find(|(n, _)| n == used))
                .filter_map(|(_, p)| index.get(p).copied())
                .collect();
            let found = linking.added();
            let elaborated =
                yan_elab::with_served_root(settings.served_root(db).as_deref(), || {
                    yan_elab::with_analysis(settings.analysis(db), || {
                        yan_elab::elaborate_linking(
                            yan_elab::UNIT,
                            &text.text,
                            &empty,
                            Some(linking),
                            opts,
                            manifest.clone(),
                        )
                    })
                });
            let found = found.take();
            Some((elaborated, reads, found))
        };
        // A name an attribute application of a module adds, which the module's own items write
        // bare, is one of its names, as in its own closure: the unit is linked again with it.
        let (elaborated, reads, added) = run(&Default::default())?;
        if added.is_empty() {
            return Some((elaborated, reads));
        }
        run(&added).map(|(elaborated, reads, _)| (elaborated, reads))
    });
    let Some((Ok((y, table, errs)), reads)) = linked else {
        return Ok(None);
    };
    if errs.iter().any(|x| x.severity == Severity::Error) {
        return Ok(None);
    }
    let mut checked =
        yan_check::check_after(yan_elab::UNIT, &text.text, &y, settings.release(db), &errs);
    crate::written_names(&y, &table, &mut checked);
    let mut out: Vec<Vec<Diagnostic>> = vec![Vec::new(); modules.len()];
    let mut later: Vec<Vec<Diagnostic>> = vec![Vec::new(); modules.len()];
    let paths: Vec<String> = modules
        .iter()
        .map(|(f, ..)| f.path(db).display().to_string())
        .collect();
    let place = |x: Diagnostic| -> Option<Option<(usize, Diagnostic)>> {
        if x.span.is_pulled() {
            // A copy of a std item, a dependency's or one of the package's `ffi/` modules is
            // reported by its own package or module; one the elaborator could not place stops.
            return (!x.module.is_empty()).then_some(None);
        }
        let k = module_at(&text.starts, x.span.line)?;
        own_lines(x, k, &text.starts, &paths).map(|x| Some((k, x)))
    };
    let files_of = crate::module_files(db, files[0]);
    // A copy of an item of another module of the package (one of its `ffi/` modules) is placed
    // below, as each module's own closure places it.
    let (copies, errs): (Vec<_>, Vec<_>) = errs
        .into_iter()
        .filter(|x| !x.follow_on)
        .partition(|x| x.span.is_pulled() && files_of.iter().any(|(m, _)| *m == x.module));
    for x in errs {
        match place(x) {
            None => return Ok(None),
            Some(Some((k, x))) => out[k].push(x),
            Some(None) => {}
        }
    }
    for x in checked {
        match place(x) {
            None => return Ok(None),
            Some(Some((k, x))) => later[k].push(x),
            Some(None) => {}
        }
    }
    for (k, (f, _, h, diags)) in modules.into_iter().enumerate() {
        let d = &mut out[k];
        // Its own closure reports a copy it makes on the copy's file, before its own items
        // (RFC 0187 D2), unless that module reaches this one or stopped in the item.
        let made: &[String] = if copies.is_empty() {
            &[]
        } else {
            crate::copied_items(db, f)
        };
        let reaches = |p: &std::path::Path| {
            index
                .get(p)
                .is_some_and(|&g| crate::linked_modules(db, g).contains(&f))
        };
        let carried = copies.iter().filter(|x| {
            made.iter().any(|n| {
                x.item == *n
                    || x.item
                        .strip_prefix(n.as_str())
                        .is_some_and(|r| r.starts_with('.'))
            })
        });
        let carried: Vec<Diagnostic> = carried
            .filter_map(|x| crate::unlink_copied(db, x.clone(), &files_of, reaches))
            .collect();
        d.splice(0..0, carried);
        d.iter_mut().for_each(|x| crate::place_labels(x, &files_of));
        d.extend(diags.iter().cloned());
        d.extend(crate::doc_lints(db, f, h)?);
        for mut x in std::mem::take(&mut later[k]) {
            crate::place_labels(&mut x, &files_of);
            d.push(x);
        }
        crate::one_cause(d);
    }
    Ok(Some(Found {
        diagnostics: out,
        reads,
        core: y,
        table,
        starts: text.starts,
    }))
}

/// The module of `starts` whose text holds the unit line `line`.
fn module_at(starts: &[(String, u32, u32)], line: u32) -> Option<usize> {
    starts
        .iter()
        .position(|(_, offset, lines)| line > *offset && line <= offset + lines)
}

/// `x`, found at the unit's lines in an item of module `k`, on that module's file and lines and
/// named as the module names its own items; `None` when a label or a fix is at no line of a
/// module.
fn own_lines(
    mut x: Diagnostic,
    k: usize,
    starts: &[(String, u32, u32)],
    paths: &[String],
) -> Option<Diagnostic> {
    let (module, offset, _) = &starts[k];
    let down = |line: u32| line - offset;
    x.file = paths[k].clone();
    x.span.line = down(x.span.line);
    x.span.end_line = x.span.end_line.saturating_sub(*offset);
    for l in x.labels.iter_mut().filter(|l| !l.span.is_pulled()) {
        let j = module_at(starts, l.span.line)?;
        l.span.line -= starts[j].1;
        l.span.end_line = l.span.end_line.saturating_sub(starts[j].1);
        l.file = if j == k {
            String::new()
        } else {
            paths[j].clone()
        };
    }
    for fix in &mut x.fixes {
        for e in fix["edits"].as_array_mut().into_iter().flatten() {
            let span = &mut e["span"];
            let line = span["line"].as_u64()? as u32;
            if module_at(starts, line) != Some(k) {
                return None;
            }
            let end = span["end_line"].as_u64()? as u32;
            span["line"] = down(line).into();
            span["end_line"] = end.saturating_sub(*offset).into();
        }
    }
    // The checker names an item under its module's path, the root's file stem, as a module's
    // own check does: `m.f` where the unit has `<unit>.m.f`.
    let stem = std::path::Path::new(&paths[k])
        .file_stem()
        .map_or(String::new(), |s| s.to_string_lossy().into_owned());
    let root = format!("{}.{module}.", yan_elab::UNIT);
    let own = |t: &str| crate::unqualified(&t.replace(&root, &format!("{stem}.")), module);
    x.item = match x.item.strip_prefix(&root) {
        Some(rest) => format!("{stem}.{}", crate::own_item(rest, module)),
        None => crate::own_item(&x.item, module),
    };
    x.message = own(&x.message);
    x.notes = x.notes.iter().map(|n| own(n)).collect();
    for c in &mut x.children {
        c.text = own(&c.text);
    }
    for l in &mut x.labels {
        l.text = own(&l.text);
    }
    Some(x)
}
