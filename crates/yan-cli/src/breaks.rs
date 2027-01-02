//! The errors that a patch of one module causes in the others (18.3 rule 5).

use std::path::{Path, PathBuf};

use yan_db::{Database, SourceFile};
use yan_diag::{Diagnostic, Severity};

/// Adds to `found` the errors that the other files of the workspace have with the module at
/// `target` as `after` and not as `before`, each with its fixes. Their own text stays, so an
/// error is known by its place. Leaves the database with `before`.
pub fn elsewhere(
    db: &mut Database,
    target: &Path,
    before: &str,
    after: &str,
    found: &mut Vec<Diagnostic>,
) -> Result<(), String> {
    let module = db.file(target, after);
    // A file that cannot be read is one before the patch and after it.
    let files: Vec<(PathBuf, SourceFile)> = yan_db::dependents(db, target)
        .into_iter()
        .filter_map(|p| db.open(&p).ok().map(|f| (p, f)))
        .collect();
    let now = errors(db, module, &files)?;
    db.file(target, before);
    if now.is_empty() {
        return Ok(());
    }
    let failing = files
        .into_iter()
        .filter(|(p, _)| now.iter().any(|d| is_of(d, p)))
        .collect::<Vec<_>>();
    let was = errors(db, module, &failing)?;
    let same =
        |a: &Diagnostic, b: &Diagnostic| (&a.code, &a.file, a.span) == (&b.code, &b.file, b.span);
    for d in now {
        if !was.iter().chain(&*found).any(|w| same(w, &d)) {
            found.push(d);
        }
    }
    Ok(())
}

/// The errors of `files` in their own text, and the exports of theirs that collide, with
/// `module` as the database has it.
fn errors(
    db: &Database,
    module: SourceFile,
    files: &[(PathBuf, SourceFile)],
) -> Result<Vec<Diagnostic>, String> {
    let mut out = Vec::new();
    for (path, f) in files {
        out.extend(
            yan_ide::errors(db, *f)?
                .into_iter()
                .filter(|d| is_of(d, path)),
        );
    }
    let linked: Vec<SourceFile> = (files.iter().map(|(_, f)| *f)).chain([module]).collect();
    let (collisions, _) = yan_db::linked_of(db, &linked);
    out.extend(
        collisions
            .into_iter()
            .filter(|d| d.severity == Severity::Error && files.iter().any(|(p, _)| is_of(d, p))),
    );
    Ok(out)
}

fn is_of(d: &Diagnostic, path: &Path) -> bool {
    Path::new(&d.file) == path
}
