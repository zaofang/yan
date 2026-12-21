//! The verdicts of a package's examples in its doc index (RFC 0163): every `ex` line and doc
//! fence that `yan test` numbers, by test id, with the verdict the verdict cache holds for its
//! current code. Nothing runs; the JSON index and the agent view read them from the index.

use std::collections::BTreeMap;

use yan_ide::docs::{Check, ModuleDocs, Verdict};

use crate::test::Verdict as Run;

/// Fills `examples` of each module from `verdicts`, what `crate::test::cached` read.
pub fn mark(
    modules: &mut [ModuleDocs],
    verdicts: &BTreeMap<String, (Run, String)>,
) -> Result<(), String> {
    for m in modules {
        let src = std::fs::read_to_string(&m.file).map_err(|e| format!("{}: {e}", m.file))?;
        let checks = ids(&m.file, &src, &m.module)
            .into_iter()
            .map(|id| {
                let check = check(verdicts.get(&id).map(|(v, _)| v));
                (id, check)
            })
            .collect();
        m.examples = Some(checks);
    }
    Ok(())
}

/// The verdicts of the fences of guide page `key` (`docs/<stem>.md`), its text `page`, by test
/// id (`docs/<stem>.md#fenceK`), numbered as `yan test` numbers them (R315, R316).
pub fn guide(
    key: &str,
    page: &str,
    verdicts: &BTreeMap<String, (Run, String)>,
) -> BTreeMap<String, Check> {
    let lines: Vec<&str> = page.lines().collect();
    yan_ide::examples::fence_bodies(&lines)
        .into_iter()
        .map(|(k, _)| {
            let id = format!("{key}#fence{k}");
            let c = check(verdicts.get(&id).map(|(v, _)| v));
            (id, c)
        })
        .collect()
}

/// The test ids `yan test` gives the `ex` lines and doc fences of module `module`, the text
/// `src` of `file`: the same numbering, including fences it cannot run.
fn ids(file: &str, src: &str, module: &str) -> Vec<String> {
    let (_, exs) = crate::examples::augment(file, src, false);
    let (_, fenced, other) = crate::examples::fences(file, src, String::new(), module, None, None);
    exs.iter()
        .chain(&fenced)
        .map(|x| x.id(module))
        .chain(other.into_iter().map(|(id, _)| id))
        .collect()
}

fn check(v: Option<&Run>) -> Check {
    let (verdict, panic) = match v {
        Some(Run::Pass) => (Verdict::Pass, None),
        Some(Run::Fail(kind)) => (Verdict::Fail, Some(kind.clone())),
        Some(Run::Budget) => (Verdict::Budget, None),
        // Never cached: a test that reaches a hole is not run (R309).
        Some(Run::Incomplete(_)) | None => (Verdict::Unchecked, None),
    };
    Check { verdict, panic }
}
