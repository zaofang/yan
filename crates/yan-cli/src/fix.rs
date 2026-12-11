//! `yan fix` (18.2, R292): applies the `auto` fixes of a file's diagnostics until none is left.

use std::path::{Path, PathBuf};

use yan_diag::{Diagnostic, Span};

use crate::patch::{self, Applied, Diagnose, Guard};

/// A fix pass over one file feeds the next, since a fix can expose another.
const MAX_PASSES: usize = 8;

pub struct Fixed {
    pub applied: usize,
}

/// The text of `src` after the first `auto` fix of each diagnostic, and how many fixes were
/// applied. A fix is applied whole or not at all: it is skipped when one of its edits overlaps an
/// edit already taken (the rightmost fix wins), its search text no longer sits at the span, or
/// `allow` refuses one of its edits.
fn pass(src: &str, diags: &[Diagnostic], allow: Guard) -> (String, usize) {
    let starts: Vec<usize> = std::iter::once(0)
        .chain(src.match_indices('\n').map(|(i, _)| i + 1))
        .collect();
    // Each fix as byte ranges with their replacement; `None` when an edit does not apply.
    let mut fixes: Vec<Vec<(usize, usize, &str)>> = diags
        .iter()
        .filter_map(|d| d.fixes.iter().find(|f| f["applicability"] == "auto"))
        .filter_map(|f| {
            f["edits"]
                .as_array()?
                .iter()
                .map(|e| {
                    let span: Span = serde_json::from_value(e["span"].clone()).ok()?;
                    let search = e["search"].as_str()?;
                    let from = starts.get(span.line.saturating_sub(1) as usize)?
                        + span.col.saturating_sub(1) as usize;
                    let to = from + search.len();
                    (src.get(from..to) == Some(search)).then_some((from, to, e["text"].as_str()?))
                })
                .collect()
        })
        .collect();
    fixes.retain(|f| !f.is_empty() && f.iter().all(|e| allow(src, e.0, e.1)));
    fixes.sort_by_key(|f| std::cmp::Reverse(f.iter().map(|e| e.0).max()));
    let mut taken: Vec<(usize, usize, &str)> = Vec::new();
    let mut count = 0;
    for fix in fixes {
        let clash = |e: &(usize, usize, &str)| taken.iter().any(|t| e.0 < t.1 && t.0 < e.1);
        if fix.iter().any(clash) {
            continue;
        }
        taken.extend(fix);
        count += 1;
    }
    taken.sort_by_key(|e| std::cmp::Reverse(e.0));
    let mut text = src.to_owned();
    for (from, to, replacement) in taken {
        text.replace_range(from..to, replacement);
    }
    (text, count)
}

/// `src` as the module at `file` with the `auto` fixes that `allow` lets edit applied until none
/// is left, and how many were applied.
pub fn settle(
    file: &Path,
    src: &str,
    diagnose: Diagnose,
    allow: Guard,
) -> Result<(String, usize), String> {
    let mut after = src.to_owned();
    let mut applied = 0;
    for _ in 0..MAX_PASSES {
        let (next, n) = pass(&after, &diagnose(file, &after)?, allow);
        if n == 0 {
            break;
        }
        after = next;
        applied += n;
    }
    Ok((after, applied))
}

/// Fixes `file` until stable. Writes (and logs the patch) unless `dry_run`.
pub fn run(file: &Path, dry_run: bool, diagnose: Diagnose) -> Result<Fixed, String> {
    let before = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let (after, applied) = settle(file, &before, diagnose, &|_, _, _| true)?;
    if applied > 0 && !dry_run {
        let dir = file
            .parent()
            .filter(|d| !d.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let a = Applied {
            target: file.to_owned(),
            before: before.clone(),
            after: after.clone(),
            hashes: Vec::new(),
            fixes: applied,
        };
        patch::commit(dir, &a)?;
    }
    Ok(Fixed { applied })
}

/// Fixes each of `files` in turn, stopping at the first failure. Every file is committed on its
/// own, so the files fixed before a failure stay written and logged: they are returned with the
/// failure for the caller to report before it stops.
pub fn run_all<'f>(
    files: &'f [PathBuf],
    dry_run: bool,
    diagnose: Diagnose,
) -> (Vec<(&'f Path, Fixed)>, Result<(), String>) {
    let mut done = Vec::new();
    for file in files {
        match run(file, dry_run, diagnose) {
            Ok(r) => done.push((file.as_path(), r)),
            Err(msg) => return (done, Err(msg)),
        }
    }
    (done, Ok(()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn diag(line: u32, col: u32, search: &str, text: &str, kind: &str) -> Diagnostic {
        let span = Span {
            line,
            col,
            end_line: line,
            end_col: col + search.len() as u32,
        };
        let mut d = Diagnostic::error("E000", "m", span, "", "m");
        d.fixes.push(serde_json::json!({
            "title": "t", "applicability": kind,
            "edits": [{"span": span, "search": search, "text": text}],
        }));
        d
    }

    #[test]
    fn a_later_failure_still_reports_the_files_already_fixed() {
        let tmp = tempfile::tempdir().unwrap();
        let files: Vec<PathBuf> = ["a.yag", "b.yag"].map(|n| tmp.path().join(n)).into();
        for f in &files {
            std::fs::write(f, "a").unwrap();
        }
        let diagnose = |p: &Path, src: &str| {
            if p.ends_with("b.yag") {
                return Err("budget exhausted".to_owned());
            }
            Ok(if src == "a" {
                vec![diag(1, 1, "a", "b", "auto")]
            } else {
                Vec::new()
            })
        };
        let (done, failed) = run_all(&files, false, &diagnose);
        assert_eq!(failed, Err("budget exhausted".to_owned()));
        assert_eq!(done.len(), 1);
        assert_eq!((done[0].0, done[0].1.applied), (files[0].as_path(), 1));
        assert_eq!(std::fs::read_to_string(&files[0]).unwrap(), "b");
        assert_eq!(std::fs::read_to_string(&files[1]).unwrap(), "a");
    }

    #[test]
    fn applies_auto_fixes_right_to_left_and_skips_choices() {
        let src = "a b\nc d";
        let ds = [
            diag(1, 1, "a", "xx", "auto"),
            diag(1, 3, "b", "yy", "auto"),
            diag(2, 1, "c", "zz", "choice"),
        ];
        assert_eq!(
            pass(src, &ds, &|_, _, _| true),
            ("xx yy\nc d".to_owned(), 2)
        );
    }

    #[test]
    fn skips_stale_and_overlapping_edits() {
        let src = "abc";
        let ds = [diag(1, 1, "ab", "X", "auto"), diag(1, 2, "bc", "Y", "auto")];
        assert_eq!(pass(src, &ds, &|_, _, _| true), ("aY".to_owned(), 1));
        assert_eq!(
            pass(src, &[diag(1, 1, "zz", "X", "auto")], &|_, _, _| true),
            (src.to_owned(), 0)
        );
    }

    #[test]
    fn a_fix_with_several_edits_is_applied_whole() {
        let src = "ab ab";
        let spans = [(1, 1), (1, 4)].map(|(line, col)| Span {
            line,
            col,
            end_line: line,
            end_col: col + 2,
        });
        let mut d = Diagnostic::error("E000", "m", spans[0], "", "m");
        d.fixes.push(serde_json::json!({
            "title": "t", "applicability": "auto",
            "edits": spans.map(|s| serde_json::json!({"span": s, "search": "ab", "text": "x"})),
        }));
        assert_eq!(
            pass(src, &[d.clone()], &|_, _, _| true),
            ("x x".to_owned(), 1)
        );
        // One stale edit drops the whole fix.
        assert_eq!(
            pass("ab zz", &[d], &|_, _, _| true),
            ("ab zz".to_owned(), 0)
        );
    }

    #[test]
    fn applies_an_edit_that_spans_lines() {
        let src = "a\nb\n  c\nd";
        let span = Span {
            line: 2,
            col: 1,
            end_line: 3,
            end_col: 4,
        };
        let mut d = Diagnostic::error("E000", "m", span, "", "m");
        d.fixes.push(serde_json::json!({
            "title": "t", "applicability": "auto",
            "edits": [{"span": span, "search": "b\n  c\n", "text": ""}],
        }));
        assert_eq!(pass(src, &[d], &|_, _, _| true), ("a\nd".to_owned(), 1));
    }
}
