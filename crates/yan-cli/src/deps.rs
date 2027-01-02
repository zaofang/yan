//! `yan add` and `yan update` (19.4, R894, R896): choose a minimum from the index, write it into
//! `package.yag`, then write `yan.lock`.

use std::ops::Range;
use std::path::Path;

use yan_diag::Diagnostic;

use crate::lock::{self, fail, identity};
use crate::registry::{self, Registries};
use crate::toolchain;

#[derive(Debug)]
pub enum Failure {
    Diag(Box<Diagnostic>),
    Msg(String),
}

impl From<String> for Failure {
    fn from(message: String) -> Self {
        Self::Msg(message)
    }
}

impl From<Box<Diagnostic>> for Failure {
    fn from(d: Box<Diagnostic>) -> Self {
        Self::Diag(d)
    }
}

pub(crate) fn parse_manifest(src: &str) -> Result<yan_hir::Module, Box<Diagnostic>> {
    let (module, diagnostics) = yan_yag::parse("package.yag", src, false);
    if let Some(d) = diagnostics
        .into_iter()
        .find(|d| d.severity == yan_diag::Severity::Error)
    {
        return Err(Box::new(d));
    }
    module.ok_or_else(|| fail("E018", yan_diag::message("E018.no_package", &[])))
}

pub(crate) fn manifest_data(
    module: &yan_hir::Module,
) -> Result<yan_elab::Manifest, Box<Diagnostic>> {
    yan_elab::manifest(module).ok_or_else(|| {
        fail(
            "E018",
            "package.yag must contain a Package with no duplicate fields".into(),
        )
    })
}

fn manifest(root: &Path) -> Result<(String, yan_elab::Manifest), Failure> {
    let src = std::fs::read_to_string(root.join("package.yag"))
        .map_err(|e| Failure::Msg(format!("cannot read package.yag: {e}")))?;
    let data = lock::checked_manifest(&src).map_err(|mut ds| Box::new(ds.remove(0)))?;
    Ok((src, data))
}

fn offset(src: &str, line: u32, col: u32) -> usize {
    src.split_inclusive('\n')
        .take((line - 1) as usize)
        .map(str::len)
        .sum::<usize>()
        + (col - 1) as usize
}

#[derive(Clone, Copy)]
enum Edit<'a> {
    Add {
        local: &'a str,
        requirement: &'a str,
    },
    Update {
        old: &'a str,
        new: &'a str,
    },
    Remove {
        name: &'a str,
    },
}

struct Entry {
    item: Range<usize>,
    comma: Option<Range<usize>>,
}

/// Use the collection's syntax children rather than expression spans, which omit grouping
/// parentheses. Trivia between entries belongs to neither edit range.
fn collection_entries(src: &str, open: usize, dict: bool) -> Result<Vec<Entry>, Failure> {
    let opener = if dict { "{" } else { "[" };
    let closer = if dict { "}" } else { "]" };
    let syntax = yan_yag::syntax(src).syntax();
    let invalid = || Failure::Msg("cannot locate dependency entries in package.yag".into());
    let node = syntax
        .descendants()
        .find(|node| {
            usize::from(node.text_range().start()) == open
                && node.first_token().is_some_and(|t| t.text() == opener)
                && node.last_token().is_some_and(|t| t.text() == closer)
        })
        .ok_or_else(invalid)?;
    let mut elements = node
        .children_with_tokens()
        .filter(|e| !e.kind().is_trivia());
    elements.next();
    let mut entries = Vec::new();
    let mut item: Option<Range<usize>> = None;
    for element in elements {
        let span = element.text_range();
        let range = usize::from(span.start())..usize::from(span.end());
        match element.as_token().map(|t| t.text()) {
            Some(text) if text == closer => {
                if let Some(item) = item {
                    entries.push(Entry { item, comma: None });
                }
                return Ok(entries);
            }
            Some(",") => entries.push(Entry {
                item: item.take().ok_or_else(invalid)?,
                comma: Some(range),
            }),
            _ => match &mut item {
                Some(item) => item.end = range.end,
                None => item = Some(range),
            },
        }
    }
    Err(invalid())
}

/// Edit only literal entries in the root package's dependency collections.
fn edit(src: &str, change: Edit<'_>) -> Result<String, Failure> {
    use yan_hir::{ArgKind, ExprKind, Lit};
    use yan_yag::str_lit;
    let module = parse_manifest(src)?;
    manifest_data(&module)?;
    let (callee, args) = yan_elab::package_call(&module)
        .ok_or_else(|| Failure::Msg("missing Package in package.yag".into()))?;
    let start = |e: &yan_hir::Expr| offset(src, e.span.line, e.span.col);
    let end = |e: &yan_hir::Expr| offset(src, e.span.end_line, e.span.end_col);
    let replace = |range: std::ops::Range<usize>, text: &str| {
        let mut out = src.to_owned();
        out.replace_range(range, text);
        out
    };
    let mut updated = Vec::new();
    for arg in args {
        let field = arg.name.as_deref().unwrap_or("");
        if field != "dependencies"
            && !(matches!(change, Edit::Update { .. })
                && matches!(field, "dev_dependencies" | "tools"))
        {
            continue;
        }
        let ArgKind::Expr(e) = &arg.kind else {
            return Err(Failure::Msg(format!("{field} must be manifest data")));
        };
        let (dict, values): (bool, Vec<_>) = match &e.kind {
            ExprKind::List(items) => (false, items.iter().collect()),
            ExprKind::Dict(items) => (true, items.iter().map(|(_, v)| v).collect()),
            _ => {
                return Err(Failure::Msg(format!(
                    "{field} must be a list or dictionary"
                )));
            }
        };
        let entries = if matches!(change, Edit::Update { .. }) {
            Vec::new()
        } else {
            let entries = collection_entries(src, start(e), dict)?;
            if entries.len() != values.len() {
                return Err(Failure::Msg(format!("cannot locate all {field} entries")));
            }
            entries
        };
        if let Edit::Add { local, requirement } = change {
            let new = if dict {
                format!("{}: {}", str_lit(local), str_lit(requirement))
            } else {
                str_lit(requirement)
            };
            let (at, prefix) = match entries.last() {
                None => (end(e), ""),
                Some(Entry {
                    comma: Some(comma), ..
                }) => (comma.end, " "),
                Some(entry) => (entry.item.end, ", "),
            };
            return Ok(replace(at..at, &format!("{prefix}{new}")));
        }
        let mut last_kept = None;
        for (i, value) in values.into_iter().enumerate() {
            let ExprKind::Lit(Lit::Str {
                value: requirement, ..
            }) = &value.kind
            else {
                return Err(Failure::Msg(format!(
                    "{field} must contain literal requirements"
                )));
            };
            match change {
                Edit::Update { old, new } if requirement == old => {
                    updated.push((start(value)..end(value), str_lit(new)));
                }
                Edit::Remove { name }
                    if requirement.split_once(' ').is_some_and(|(n, _)| n == name) =>
                {
                    let entry = &entries[i];
                    updated.push((entry.item.clone(), String::new()));
                    if let Some(comma) = &entry.comma {
                        updated.push((comma.clone(), String::new()));
                    }
                }
                _ => last_kept = Some(i),
            }
        }
        // Removing an untrailed suffix also removes the separator before it. Keep any
        // comments in that gap, including an inline comment on the last retained entry.
        if let Some(i) = last_kept
            && let Some(first_removed) = entries.get(i + 1)
            && entries.last().is_some_and(|entry| entry.comma.is_none())
            && let Some(comma) = &entries[i].comma
        {
            let end = if src[comma.end..first_removed.item.start].trim().is_empty() {
                first_removed.item.start
            } else {
                comma.end
            };
            updated.push((comma.start..end, String::new()));
        }
    }
    if let Edit::Add { local, requirement } = change {
        let after = &src[end(callee)..];
        let inside = after
            .trim_start()
            .strip_prefix('(')
            .ok_or_else(|| Failure::Msg("cannot locate opening parenthesis of Package".into()))?;
        let at = src.len() - inside.len();
        let new = format!(
            "dependencies={{{}: {}}},",
            str_lit(local),
            str_lit(requirement)
        );
        let text = if inside.starts_with('\n') {
            format!("\n    {new}")
        } else {
            format!("{new} ")
        };
        return Ok(replace(at..at, &text));
    }
    if updated.is_empty() {
        return Err(Failure::Msg(
            "requirement is not in the package's dependency fields".into(),
        ));
    }
    updated.sort_by_key(|(range, _)| std::cmp::Reverse(range.start));
    let mut out = src.to_owned();
    for (range, text) in updated {
        out.replace_range(range, &text);
    }
    Ok(out)
}

fn commit(root: &Path, original: &str, src: &str, locked: &str) -> Result<(), Failure> {
    let prepared_lock = lock::stage_lock(root, locked)?;
    let path = root.join("package.yag");
    let restore = if original == src {
        None
    } else {
        let stage = |text| {
            crate::replace_file::stage(root, &path, text)
                .map_err(|e| Failure::Msg(format!("cannot stage package.yag: {e}")))
        };
        let restore = stage(original)?;
        crate::replace_file::install(stage(src)?, &path)
            .map_err(|e| Failure::Msg(format!("cannot write package.yag: {e}")))?;
        Some(restore)
    };
    if let Err(e) = lock::install_lock(root, prepared_lock) {
        if let Some(restore) = restore {
            crate::replace_file::install(restore, &path).map_err(|err| {
                Failure::Msg(format!("{}; cannot restore package.yag: {err}", e.message))
            })?;
        }
        return Err(e.into());
    }
    Ok(())
}

fn local_name(name: &str) -> &str {
    name.rsplit('/').next().unwrap_or(name)
}

/// The toolchain a new requirement must run on: the root's `yan` requirement, or the installed
/// toolchain when it names none (R1295).
fn toolchain_bound(m: &yan_elab::Manifest) -> String {
    m.yan
        .clone()
        .filter(|y| toolchain::parse(y).is_some())
        .unwrap_or_else(|| toolchain::INSTALLED.to_owned())
}

/// The version's `yan` requirement when it is above `bound`.
fn too_new<'a>(info: &'a registry::Info, bound: &str) -> Option<&'a str> {
    let req = info.yan.as_deref()?;
    (toolchain::parse(req)? > toolchain::parse(bound)?).then_some(req)
}

/// Who adds: a human at a terminal, or an agent through the `toolchain` capability (R947).
#[derive(Clone, Copy, PartialEq)]
pub enum Caller {
    Human,
    Agent,
}

/// `yan add @org/name[@text | @=x.y.z]`: the newest version outside the cool-off window that
/// satisfies `text`, written as the requirement's minimum.
pub fn add(root: &Path, spec: &str, now: i64, caller: Caller) -> Result<String, Failure> {
    let (name, text) = match spec.strip_prefix('@').and_then(|s| s.find('@')) {
        Some(i) => (&spec[..=i], &spec[i + 2..]),
        None => (spec, ""),
    };
    let (exact, text) = text.strip_prefix('=').map_or((false, text), |t| (true, t));
    let _guard = lock::project_write_guard(root)?;
    let (src, m) = manifest(root)?;
    let registries = Registries::load(root)?;
    let index = registries.index(name)?;
    let Some(versions) = index.versions(name)? else {
        let near = index.nearest(name);
        return Err(fail(
            "E003",
            yan_diag::message(
                "E003",
                &[
                    ("name", name),
                    (
                        "nearest",
                        &if near.is_empty() {
                            "none".into()
                        } else {
                            near.join(", ")
                        },
                    ),
                ],
            ),
        )
        .into());
    };
    let want = if text.is_empty() {
        let mut newest: Option<String> = None;
        for v in versions.iter().filter(|v| !registry::is_prerelease(v)) {
            if let Some(i) = index.info(name, v)?
                && newest
                    .as_ref()
                    .is_none_or(|n| lock::parts(&i.version) > lock::parts(n))
            {
                newest = Some(i.version);
            }
        }
        newest
            .map(|v| v.split('.').next().unwrap_or("0").to_owned())
            .unwrap_or_default()
    } else {
        text.to_owned()
    };
    let cands = if exact {
        index
            .info(name, &want)?
            .filter(|i| !i.yanked)
            .into_iter()
            .collect()
    } else {
        registry::candidates(&index, name, &want, false, &[], now)?
    };
    if cands.is_empty() {
        return Err(Failure::Msg(format!(
            "no version of `{name}` satisfies `{want}` outside the 7-day cool-off"
        )));
    }
    // Versions the root's toolchain admits come first; the rest stay as a fallback (R1295).
    let bound = toolchain_bound(&m);
    let (fits, above): (Vec<_>, Vec<_>) = cands
        .into_iter()
        .partition(|i| too_new(i, &bound).is_none());
    let newest_above = above
        .first()
        .map(|n| (n.version.clone(), n.yan.clone().unwrap_or_default()));
    let cands = fits.into_iter().chain(above);
    // An agent's add is refused before resolution fetches any archive into the store (R947); the
    // final graph is checked again when the lock is prepared.
    let previous = if caller == Caller::Agent {
        lock::read_records(root)?
    } else {
        Vec::new()
    };
    // Newest first; a version whose closure breaks a ceiling is skipped for the next older one (R1033).
    let mut refused: Option<Box<Diagnostic>> = None;
    for info in cands {
        if let Some(advisory) = &info.malicious {
            return Err(lock::malicious(&index, name, &info, advisory).into());
        }
        if caller == Caller::Agent && !agent_may_add(root, &previous, name, &info) {
            return Err(fail(
                "E004",
                yan_diag::message("E004", &[("name", name), ("version", &info.version)]),
            )
            .into());
        }
        let req = format!("{name} {}", info.version);
        if m.requirements.iter().any(|r| {
            r.split_once(' ')
                .is_some_and(|(n, v)| identity(n, v) == identity(name, &info.version))
        }) {
            return Err(Failure::Msg(format!(
                "`{name}` is already required; use `yan update`"
            )));
        }
        let trial = edit(
            &src,
            Edit::Add {
                local: local_name(name),
                requirement: &req,
            },
        )?;
        let top = manifest_data(&parse_manifest(&trial)?)?;
        let gate = if caller == Caller::Agent {
            lock::Gate::Agent(name, &info.version)
        } else {
            lock::Gate::None
        };
        let plan = lock::prepare(root, &top, &registries)
            .and_then(|plan| plan.approved(root, &registries).map(|()| plan));
        let e = match plan.and_then(|plan| plan.finish(gate)) {
            Ok(locked) => {
                commit(root, &src, &trial, &locked)?;
                let note = match (too_new(&info, &bound), &newest_above) {
                    (Some(y), _) => format!(" (requires yan {y}, above {bound})"),
                    (None, Some((v, y))) if lock::parts(v) > lock::parts(&info.version) => {
                        format!(" (available: {v}, requires yan {y})")
                    }
                    _ => String::new(),
                };
                return Ok(format!("added {req}{note}"));
            }
            Err(e) => e,
        };
        if !matches!(&e.code[..], "E314" | "E005") {
            return Err(e.into());
        }
        refused.get_or_insert(e);
    }
    Err(refused.map_or_else(|| Failure::Msg("no version fits".into()), Failure::from))
}

/// Whether an agent may add `name` at `info`'s version before anything is fetched: the lock
/// already records its identity, or an approval bundle matches the index's record of it (R947).
fn agent_may_add(root: &Path, previous: &[toml::Value], name: &str, info: &registry::Info) -> bool {
    let key = identity(name, &info.version);
    previous.iter().any(|p| {
        p.get("name")
            .and_then(toml::Value::as_str)
            .zip(p.get("version").and_then(toml::Value::as_str))
            .is_some_and(|(n, v)| identity(n, v) == key)
    }) || !crate::vendor::approvals_of(root, name, info).is_empty()
}

/// `yan remove @org/name`: drop the requirement from `dependencies` and rewrite the lock.
pub fn remove(root: &Path, name: &str) -> Result<String, Failure> {
    let _guard = lock::project_write_guard(root)?;
    let (src, _) = manifest(root)?;
    let out = edit(&src, Edit::Remove { name })?;
    let top = manifest_data(&parse_manifest(&out)?)?;
    let registries = Registries::load(root)?;
    // A version that only the removed package asked for gives way to an older one.
    let locked = lock::prepare(root, &top, &registries)?;
    locked.approved(root, &registries)?;
    commit(root, &src, &out, &locked.finish(lock::Gate::None)?)?;
    Ok(format!("removed {name}"))
}

/// `yan update [@org/name]`: move each registry requirement to the newest version outside the
/// cool-off window in its major that no ceiling bars and that gains no capability without an
/// approval, unless the publisher changed (E005).
pub fn update(root: &Path, only: Option<&str>, now: i64) -> Result<Vec<String>, Failure> {
    let _guard = lock::project_write_guard(root)?;
    let (original, m) = manifest(root)?;
    let mut src = original.clone();
    let mut prepared = None;
    let registries = Registries::load(root)?;
    let mut moved = Vec::new();
    let mut seen = false;
    let mut processed = std::collections::HashSet::new();
    for r in &m.requirements {
        if !processed.insert(r) {
            continue;
        }
        let Some((name, current)) = r.split_once(' ') else {
            continue;
        };
        if only.is_some_and(|o| o != name) {
            continue;
        }
        let index = match registries.index(name) {
            Ok(index) => index,
            Err(e) if e.code == "E021" => continue,
            Err(e) => return Err(e.into()),
        };
        seen = true;
        let locked = lock::locked_registry_version(root, name, current)?
            .map(|v| index.info(name, &v))
            .transpose()?
            .flatten();
        let affected = locked.as_ref().map_or(&[][..], |l| &l.affects[..]);
        let newer: Vec<_> = registry::candidates(&index, name, current, false, affected, now)?
            .into_iter()
            .filter(|i| lock::parts(&i.version) > lock::parts(current))
            .collect();
        let base = src.clone();
        let mut held = Vec::new();
        let bound = toolchain_bound(&m);
        let (newer, above): (Vec<_>, Vec<_>) = newer
            .into_iter()
            .partition(|i| too_new(i, &bound).is_none());
        if let Some(n) = above.first() {
            let y = too_new(n, &bound).unwrap_or_default();
            held.push(format!(
                "held back: {name} {}: requires yan {y}, above {bound}",
                n.version
            ));
        }
        for info in newer {
            let new = format!("{name} {}", info.version);
            let trial = edit(&base, Edit::Update { old: r, new: &new })?;
            let top = manifest_data(&parse_manifest(&trial)?)?;
            let trial_lock = lock::prepare(root, &top, &registries)
                .and_then(|l| l.gains(root, &registries).map(|()| l));
            match trial_lock {
                Ok(locked) => prepared = Some(locked),
                Err(e) if matches!(&e.code[..], "E314" | "E005") => {
                    let (v, d) = (&info.version, &e);
                    held.push(format!("held back: {name} {v}: {}: {}", d.code, d.message));
                    continue;
                }
                Err(e) => return Err(e.into()),
            }
            src = trial;
            moved.push(format!("{name} {current} -> {}", info.version));
            if let Some(l) = locked.as_ref().filter(|l| l.yanked) {
                moved.push(format!(
                    "yanked: {name} {}: {} -> {}",
                    l.version,
                    registry::reason_line(l.yank_reason.as_deref().unwrap_or("no reason given")),
                    info.version
                ));
            }
            if index.cooling(&info, now) {
                let ids: Vec<_> = info.fixes.iter().filter(|f| affected.contains(f)).collect();
                moved.push(format!(
                    "cool-off bypassed: {name} {} fixes {}",
                    info.version,
                    ids.iter()
                        .map(|s| s.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
            break;
        }
        moved.extend(held);
    }
    if let Some(o) = only
        && !seen
    {
        return Err(Failure::Msg(format!("`{o}` is not a registry requirement")));
    }
    let locked = match prepared {
        Some(locked) => locked,
        None => lock::prepare(root, &m, &registries)?,
    };
    locked.approved(root, &registries)?;
    commit(root, &original, &src, &locked.finish(lock::Gate::None)?)?;
    Ok(moved)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dependency_goes_into_a_dict_a_list_or_a_new_field() {
        let dict =
            "package: Package = Package(name=\"@a/x\", dependencies={\"b\": \"@a/b 1.0.0\"})";
        assert!(
            edit(
                dict,
                Edit::Add {
                    local: "c",
                    requirement: "@a/c 2.0.0"
                }
            )
            .unwrap()
            .contains("{\"b\": \"@a/b 1.0.0\", \"c\": \"@a/c 2.0.0\"}")
        );
        let list = "package: Package = Package(dependencies=[\"@a/b 1.0.0\",])";
        assert!(
            edit(
                list,
                Edit::Add {
                    local: "c",
                    requirement: "@a/c 2.0.0"
                }
            )
            .unwrap()
            .contains("[\"@a/b 1.0.0\", \"@a/c 2.0.0\"]")
        );
        let none = "package: Package = Package(\n    name=\"@a/x\",\n)";
        assert!(
            edit(
                none,
                Edit::Add {
                    local: "c",
                    requirement: "@a/c 2.0.0"
                }
            )
            .unwrap()
            .contains("Package(\n    dependencies={\"c\": \"@a/c 2.0.0\"},\n    name")
        );
    }

    #[test]
    fn add_appends_after_the_complete_parenthesized_entry() {
        let dir = world("append-parenthesized");
        std::fs::write(
            dir.join("package.yag"),
            r#"package: Package = Package(dependencies=[(("@a/b 1.0.0"))])"#,
        )
        .unwrap();
        put_info(
            &dir.join("index/@a/c/@v"),
            "1.0.0",
            info("1.0.0", "2020-01-01T00:00:00Z", "pub", ""),
        );
        add(&dir, "@a/c@=1.0.0", registry::now(), Caller::Human).unwrap();
        assert_eq!(
            manifest(&dir).unwrap().1.requirements,
            ["@a/b 1.0.0", "@a/c 1.0.0"]
        );
        assert!(lock::is_locked(&dir, "@a/b"));
        assert!(lock::is_locked(&dir, "@a/c"));
    }

    #[test]
    fn remove_preserves_comments_on_retained_dependencies() {
        let src = r#"package: Package = Package(dependencies={
    "b": "@a/b 1.0.0",
    # Needed by the command.
    "c": ("@a/c 1.0.0"), # Keep this too.
})"#;
        let out = edit(src, Edit::Remove { name: "@a/b" }).unwrap();
        assert!(out.contains(
            r#"# Needed by the command.
    "c": ("@a/c 1.0.0"), # Keep this too."#
        ));
        assert_eq!(
            manifest_data(&parse_manifest(&out).unwrap())
                .unwrap()
                .requirements,
            ["@a/c 1.0.0"]
        );
    }

    #[test]
    fn remove_clears_a_complete_parenthesized_entry() {
        let dir = world("remove-parenthesized");
        std::fs::write(
            dir.join("package.yag"),
            r#"package: Package = Package(dependencies=[(("@a/b 1.0.0")),])"#,
        )
        .unwrap();
        lock::write(&dir).unwrap();
        remove(&dir, "@a/b").unwrap();
        assert!(manifest(&dir).unwrap().0.contains("dependencies=[]"));
        assert!(!lock::is_locked(&dir, "@a/b"));
    }

    #[test]
    fn dependency_writers_refuse_to_prepare_while_another_writer_holds_the_guard() {
        let dir = world("contended-writers");
        let original = manifest(&dir).unwrap().0;
        let guard = lock::project_write_guard(&dir).unwrap();
        let now = registry::now();
        for result in [
            add(&dir, "@a/b@=1.0.0", now, Caller::Human).map(drop),
            remove(&dir, "@a/b").map(drop),
            update(&dir, None, now).map(drop),
            lock::write(&dir).map(drop).map_err(Failure::from),
        ] {
            assert!(matches!(result, Err(Failure::Diag(d)) if d.code == "E020"
                && d.message.contains("another dependency command")));
        }
        assert_eq!(manifest(&dir).unwrap().0, original);
        assert!(!dir.join("yan.lock").exists());
        drop(guard);
        add(&dir, "@a/b@=1.0.0", now, Caller::Human).unwrap();
        assert_eq!(manifest(&dir).unwrap().1.requirements, ["@a/b 1.0.0"]);
        assert!(lock::is_locked(&dir, "@a/b"));
    }

    #[test]
    fn update_only_reads_locked_advisories_for_registry_records() {
        let dir = world("local-advisory");
        std::fs::create_dir(dir.join("fix")).unwrap();
        std::fs::write(
            dir.join("fix/package.yag"),
            r#"package: Package = Package(name="@a/b", version="1.2.0")"#,
        )
        .unwrap();
        std::fs::write(
            dir.join("package.yag"),
            r#"package: Package = Package(dependencies=["@a/b 1.0.0"], overrides={"@a/b 1": "fix"})"#,
        )
        .unwrap();
        lock::write(&dir).unwrap();
        let index = dir.join("index/@a/b/@v");
        std::fs::write(index.join("list"), "1.0.0\n").unwrap();
        std::fs::write(index.join("1.2.0.info"), "malformed").unwrap();
        let now = registry::now();
        assert!(update(&dir, Some("@a/b"), now).unwrap().is_empty());
        let path = dir.join("yan.lock");
        let local = std::fs::read_to_string(&path).unwrap();
        assert!(local.contains(r#"path = "fix""#));
        std::fs::write(
            &path,
            r#"format = 1
[[package]]
name = "@a/b"
version = "1.2.0"
source = "index"
digest = "sha256:abc"
"#,
        )
        .unwrap();
        assert!(
            matches!(update(&dir, Some("@a/b"), now), Err(Failure::Diag(d)) if d.code == "E017")
        );
    }

    #[test]
    fn dev_dependencies_are_not_dependencies() {
        let src = "package: Package = Package(dev_dependencies=[\"@a/b 1.0\"])";
        assert!(edit(src, Edit::Remove { name: "@a/b" }).is_err());
    }

    #[test]
    fn rejects_invalid_registry_versions_without_changing_permissions() {
        let dir = world("invalid-registry-version");
        let manifest = dir.join("package.yag");
        let original = r#"package: Package = Package(name="@a/app", capabilities=["io"], allow_ffi=["@a/app"])"#;
        std::fs::write(&manifest, original).unwrap();
        let versions = dir.join("index/@a/b/@v/list");
        std::fs::write(&versions, "1.0.0\n1.2.0 invalid\n").unwrap();
        for result in [
            add(&dir, "@a/b", registry::now(), Caller::Human).map(drop),
            add(&dir, "@a/b@=1.2.0 invalid", registry::now(), Caller::Human).map(drop),
        ] {
            assert!(matches!(result, Err(Failure::Diag(d)) if d.code == "E017"));
        }
        assert_eq!(std::fs::read_to_string(manifest).unwrap(), original);
        assert!(!dir.join("yan.lock").exists());
    }

    #[test]
    fn edits_preserve_consent_and_reject_duplicate_manifest_fields() {
        let dir = world("policy-fields");
        let manifest = dir.join("package.yag");
        let policy =
            r#"allow_ffi=["@a/app"], capabilities=["io"], exclude=["@a/b 1.1.0"], license="MIT""#;
        let original = format!("package: Package = Package({policy})");
        std::fs::write(&manifest, &original).unwrap();
        add(&dir, "@a/b@=1.0.0", registry::now(), Caller::Human).unwrap();
        assert!(std::fs::read_to_string(&manifest).unwrap().contains(policy));
        assert_eq!(
            update(&dir, None, registry::now()).unwrap(),
            ["@a/b 1.0.0 -> 1.2.0"]
        );
        let updated = std::fs::read_to_string(&manifest).unwrap();
        assert!(updated.contains(policy));
        let bad = updated.replacen("Package(", "Package(allow_ffi=[], ", 1);
        std::fs::write(&manifest, &bad).unwrap();
        assert!(
            matches!(update(&dir, None, registry::now()), Err(Failure::Diag(d)) if d.code == "E018")
        );
        assert_eq!(std::fs::read_to_string(manifest).unwrap(), bad);
    }

    #[test]
    fn rejects_transitive_publisher_change_before_writing() {
        let dir = world("transitive-publisher");
        let root = dir.join("package.yag");
        let lockfile = dir.join("yan.lock");
        let now = registry::now();
        add(&dir, "@a/c", now, Caller::Human).unwrap();
        let before = (
            std::fs::read(&root).unwrap(),
            std::fs::read(&lockfile).unwrap(),
        );
        let c = dir.join("index/@a/c/@v");
        put_info(
            &c,
            "1.1.0",
            info("1.1.0", "2020-01-01T00:00:00Z", "pub", "\"@a/b 1.3\""),
        );
        std::fs::write(c.join("list"), "1.0.0\n1.1.0\n").unwrap();
        let b = dir.join("index/@a/b/@v");
        put_info(
            &b,
            "1.3.0",
            info("1.3.0", "2020-01-01T00:00:00Z", "replacement", ""),
        );
        assert!(
            matches!(update(&dir, Some("@a/c"), now), Err(Failure::Diag(d)) if d.code == "E005" && d.message.contains("@a/b"))
        );
        assert_eq!(
            (
                std::fs::read(&root).unwrap(),
                std::fs::read(&lockfile).unwrap()
            ),
            before
        );
    }

    #[test]
    fn stale_approvals_do_not_clear_an_agent_gate_or_survive_resolution() {
        let dir = world("stale-approval");
        let now = registry::now();
        let p = dir.join("index/@a/b/@v");
        let metadata = p.join("1.2.0.info");
        let original = std::fs::read_to_string(&metadata).unwrap();
        crate::vendor::approve(&dir, "@a/b@1.2.0").unwrap();
        let replacement = crate::store::tests::zip_of(&[("README", b"updated")]);
        std::fs::write(p.join("1.2.0.zip"), &replacement).unwrap();
        let digest = crate::store::sha256(&replacement);
        let changes = [
            original.replace(&crate::store::sha256(&archive()), &digest),
            original.replace("\"pub\"", "\"new\""),
            original.replacen('{', "{\"capability_digest\":\"sha256:new\",", 1),
        ];
        for (i, changed) in changes.iter().enumerate() {
            if i == 1 {
                std::fs::write(p.join("1.2.0.zip"), archive()).unwrap();
            }
            std::fs::write(&metadata, changed).unwrap();
            assert!(
                matches!(add(&dir, "@a/b", now, Caller::Agent), Err(Failure::Diag(d)) if d.code == "E004")
            );
            assert!(!dir.join("yan.lock").exists());
        }
        let lockfile = dir.join("yan.lock");
        std::fs::write(&metadata, original).unwrap();
        add(&dir, "@a/b", now, Caller::Agent).unwrap();
        assert!(
            std::fs::read_to_string(&lockfile)
                .unwrap()
                .contains("approvals =")
        );
        std::fs::write(&metadata, &changes[2]).unwrap();
        lock::write(&dir).unwrap();
        assert!(
            !std::fs::read_to_string(lockfile)
                .unwrap()
                .contains("approvals =")
        );
    }

    /// The one archive every fixture version carries: the lock check recomputes each foreign set
    /// from it (#1485).
    fn archive() -> Vec<u8> {
        crate::store::tests::zip_of(&[("README", b"")])
    }

    /// Write `<v>.info` and the archive its digest names.
    fn put_info(dir: &std::path::Path, v: &str, body: String) {
        std::fs::write(dir.join(format!("{v}.info")), body).unwrap();
        std::fs::write(dir.join(format!("{v}.zip")), archive()).unwrap();
    }

    fn info(_version: &str, time: &str, publisher: &str, reqs: &str) -> String {
        let digest = crate::store::sha256(&archive());
        format!(
            "{{\"digest\":\"sha256:{digest}\",\"publisher\":\"{publisher}\",\"requirements\":[{reqs}],\"yanked\":false,\"time\":\"{time}\"}}"
        )
    }

    /// A workspace whose `@a` namespace maps to a directory index with `@a/b` 1.0.0, 1.2.0
    /// (old) and 1.3.0 (published in 2999), and `@a/c` 1.0.0 requiring `@a/b 1.2`.
    fn world(tag: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("yan-deps-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let at = |n: &str, v: &str, body: String| {
            let d = dir.join("index/@a").join(n).join("@v");
            std::fs::create_dir_all(&d).unwrap();
            put_info(&d, v, body);
        };
        let list = |n: &str, vs: &str| {
            std::fs::write(dir.join("index/@a").join(n).join("@v/list"), vs).unwrap();
        };
        at(
            "b",
            "1.0.0",
            info("1.0.0", "2020-01-01T00:00:00Z", "pub", ""),
        );
        at(
            "b",
            "1.2.0",
            info("1.2.0", "2020-02-01T00:00:00Z", "pub", ""),
        );
        at(
            "b",
            "1.3.0",
            info("1.3.0", "2999-01-01T00:00:00Z", "pub", ""),
        );
        list("b", "1.0.0\n1.2.0\n1.3.0\n");
        at(
            "c",
            "1.0.0",
            info("1.0.0", "2020-01-01T00:00:00Z", "pub", "\"@a/b 1.2\""),
        );
        list("c", "1.0.0\n");
        std::fs::create_dir_all(dir.join(".yan")).unwrap();
        std::fs::write(
            dir.join(".yan/config.yag"),
            "config: Config = Config(registries={\"@a\": \"index\"})\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("package.yag"),
            "package: Package = Package(name=\"@a/app\", version=\"0.1.0\")\n",
        )
        .unwrap();
        dir
    }

    #[test]
    fn lock_x_and_vendor_reject_a_newer_lock_without_using_records() {
        let dir = world("future-lock");
        let path = dir.join("yan.lock");
        std::fs::write(
            dir.join("package.yag"),
            r#"package: Package = Package(tools=["@a/b 1"])"#,
        )
        .unwrap();
        let future = "format = 2\n[[package]]\nname = \"@a/b\"\nversion = \"1.0.0\"\n";
        std::fs::write(&path, future).unwrap();
        assert_eq!(lock::write(&dir).unwrap_err().code, "E019");
        assert!(
            matches!(crate::x::resolve(&dir, "@a/b", "b"), Err(Failure::Diag(d)) if d.code == "E019")
        );
        let archive = dir.join("vendor/archives/keep.zip");
        std::fs::create_dir_all(archive.parent().unwrap()).unwrap();
        std::fs::write(&archive, b"keep").unwrap();
        assert!(matches!(crate::vendor::vendor(&dir), Err(Failure::Diag(d)) if d.code == "E019"));
        assert_eq!(std::fs::read(&archive).unwrap(), b"keep");
        assert_eq!(std::fs::read_to_string(&path).unwrap(), future);
        assert!(lock::parse_records(future).is_empty());
        let legacy = future.split_once('\n').unwrap().1;
        assert_eq!(lock::parse_records(legacy).len(), 1);
        assert_eq!(lock::checked_records(legacy).unwrap_err().code, "E020");
        std::fs::write(&path, future.replace("format = 2", "format = 0")).unwrap();
        assert_eq!(lock::read_records(&dir).unwrap().len(), 1);
    }

    #[test]
    fn malformed_replacement_metadata_keeps_the_malicious_advisory() {
        let dir = world("malicious-replacement");
        let v = dir.join("index/@a/b/@v");
        let marked = info("1.0.0", "2020-01-01T00:00:00Z", "pub", "").replace(
            r#""yanked":false"#,
            r#""malicious":true,"advisory":"YAN-1""#,
        );
        put_info(&v, "1.0.0", marked);
        std::fs::write(v.join("list"), "1.0.0\n2.0.0\n").unwrap();
        std::fs::write(v.join("2.0.0.info"), "{broken").unwrap();
        std::fs::write(
            dir.join("package.yag"),
            r#"package: Package = Package(dependencies=["@a/b 1"])"#,
        )
        .unwrap();
        let d = lock::write(&dir).unwrap_err();
        assert_eq!(d.code, "E007");
        assert!(d.message.contains("YAN-1"));
        assert!(d.message.contains("could not determine (E017:"));
    }

    #[test]
    fn a_registry_named_override_keeps_its_approvals() {
        let dir = world("registry-named-override");
        std::fs::rename(dir.join("index"), dir.join("override")).unwrap();
        std::fs::write(
            dir.join(".yan/config.yag"),
            r#"config: Config = Config(registries={"@a":"override"})"#,
        )
        .unwrap();
        crate::vendor::approve(&dir, "@a/b@1.2.0").unwrap();
        add(&dir, "@a/b", registry::now(), Caller::Agent).unwrap();
        let records = lock::read_records(&dir).unwrap();
        assert_eq!(records[0]["source"].as_str(), Some("override"));
        assert_eq!(records[0]["approvals"].as_array().unwrap().len(), 1);
        assert!(records[0].get("path").is_none());
    }

    #[test]
    fn workspace_tool_reaches_normal_dependencies_but_not_dev_dependencies() {
        let dir = world("member-tool-graph");
        std::fs::create_dir(dir.join("tool")).unwrap();
        std::fs::write(
            dir.join("package.yag"),
            r#"package: Package = Package(members=["tool"], tools=["@a/tool 1"])"#,
        )
        .unwrap();
        std::fs::write(dir.join("tool/package.yag"), r#"package: Package = Package(name="@a/tool", version="1.0.0", dependencies=["@a/b 1"], dev_dependencies=["@a/c 1"])"#).unwrap();
        lock::write(&dir).unwrap();
        let records = lock::read_records(&dir).unwrap();
        let kinds = |name| {
            records
                .iter()
                .find(|p| p["name"].as_str() == Some(name))
                .unwrap()["kinds"]
                .as_array()
                .unwrap()
                .iter()
                .map(|k| k.as_str().unwrap())
                .collect::<Vec<_>>()
        };
        assert_eq!(kinds("@a/tool"), ["tool"]);
        assert_eq!(kinds("@a/b"), ["dep", "dev", "tool"]);
        assert_eq!(kinds("@a/c"), ["dev"]);
    }

    #[test]
    fn prerelease_must_satisfy_all_subgraphs() {
        let dir = world("prerelease-conflict");
        let v = dir.join("index/@a/b/@v");
        put_info(
            &v,
            "1.0.0-rc.1",
            info("1.0.0-rc.1", "2020-01-01T00:00:00Z", "pub", ""),
        );
        std::fs::write(v.join("list"), "1.0.0-rc.1\n1.0.0\n").unwrap();
        let root = dir.join("package.yag");
        std::fs::create_dir(dir.join("member")).unwrap();
        for (dep, tool) in [("1.0.0-rc.1", "1.0.0"), ("1.0.0", "1.0.0-rc.1")] {
            std::fs::write(&root, format!(r#"package: Package = Package(name="@a/app", members=["member"], tools=["@a/b {tool}"])"#)).unwrap();
            std::fs::write(
                dir.join("member/package.yag"),
                format!(
                    r#"package: Package = Package(name="@a/member", dependencies=["@a/b {dep}"])"#
                ),
            )
            .unwrap();
            let d = lock::write(&dir).unwrap_err();
            assert_eq!(d.code, "E021");
            assert!(d.message.contains("@a/app") && d.message.contains("@a/member"));
            assert!(!dir.join("yan.lock").exists());
        }
        std::fs::write(
            &root,
            r#"package: Package = Package(tools=["@a/b 1.0.0-rc.1"])"#,
        )
        .unwrap();
        lock::write(&dir).unwrap();
        assert_eq!(
            lock::read_records(&dir).unwrap()[0]["version"].as_str(),
            Some("1.0.0-rc.1")
        );
    }

    #[test]
    fn update_restores_the_registry_after_a_local_override() {
        let dir = world("restore-registry");
        let manifest = dir.join("package.yag");
        std::fs::create_dir(dir.join("local")).unwrap();
        std::fs::write(
            dir.join("local/package.yag"),
            r#"package: Package = Package(name="@a/b", version="1.2.0")"#,
        )
        .unwrap();
        std::fs::write(&manifest, r#"package: Package = Package(dependencies=["@a/b 1.2.0"], overrides={"@a/b 1":"local"})"#).unwrap();
        lock::write(&dir).unwrap();
        assert_eq!(
            lock::read_records(&dir).unwrap()[0]["path"].as_str(),
            Some("local")
        );
        std::fs::write(
            &manifest,
            r#"package: Package = Package(dependencies=["@a/b 1.2.0"])"#,
        )
        .unwrap();
        assert!(update(&dir, None, registry::now()).unwrap().is_empty());
        let records = lock::read_records(&dir).unwrap();
        assert_eq!(records[0]["publisher"].as_str(), Some("pub"));
        assert!(records[0].get("path").is_none());
    }

    #[test]
    fn an_override_keeps_the_pinned_publisher_for_the_return_to_the_registry() {
        let dir = world("override-keeps-publisher");
        let manifest = dir.join("package.yag");
        std::fs::write(
            &manifest,
            r#"package: Package = Package(dependencies=["@a/b 1.2.0"])"#,
        )
        .unwrap();
        lock::write(&dir).unwrap();
        std::fs::create_dir(dir.join("local")).unwrap();
        std::fs::write(
            dir.join("local/package.yag"),
            r#"package: Package = Package(name="@a/b", version="1.2.0")"#,
        )
        .unwrap();
        std::fs::write(&manifest, r#"package: Package = Package(dependencies=["@a/b 1.2.0"], overrides={"@a/b 1":"local"})"#).unwrap();
        assert!(update(&dir, None, registry::now()).unwrap().is_empty());
        let records = lock::read_records(&dir).unwrap();
        assert_eq!(records[0]["path"].as_str(), Some("local"));
        assert_eq!(records[0]["publisher"].as_str(), Some("pub"));
        // The registry's publisher changes while the override is in place.
        put_info(
            &dir.join("index/@a/b/@v"),
            "1.2.0",
            info("1.2.0", "2020-02-01T00:00:00Z", "other", ""),
        );
        std::fs::write(
            &manifest,
            r#"package: Package = Package(dependencies=["@a/b 1.2.0"])"#,
        )
        .unwrap();
        assert!(
            matches!(update(&dir, None, registry::now()), Err(Failure::Diag(d)) if d.code == "E005")
        );
    }

    #[test]
    fn config_fields_are_checked_and_the_workspace_may_only_raise_the_cool_off() {
        let dir = world("config-fields");
        let write = |body: &str| {
            std::fs::write(
                dir.join(".yan/config.yag"),
                format!("config: Config = Config(registries={{\"@a\": \"index\"}}, {body})\n"),
            )
            .unwrap();
        };
        write("colour=1");
        assert_eq!(Registries::load(&dir).err().unwrap().code, "E018");
        write("min_release_age=0, trust=[\"x\"], offline=false, store=\"s\"");
        let now = registry::now();
        assert!(add(&dir, "@a/b@2", now, Caller::Human).is_err());
        assert_eq!(
            add(&dir, "@a/b", now, Caller::Human).ok().unwrap(),
            "added @a/b 1.2.0"
        );
        let dir = world("raised");
        std::fs::write(
            dir.join(".yan/config.yag"),
            "config: Config = Config(registries={\"@a\": \"index\"}, min_release_age=100000)\n",
        )
        .unwrap();
        assert!(add(&dir, "@a/b", now, Caller::Human).is_err());
    }

    #[test]
    fn lock_fields_follow_the_package_table_order_and_keep_approvals() {
        let dir = world("lock-fields");
        let p = dir.join("index/@a/b/@v/1.2.0.info");
        let body = std::fs::read_to_string(&p).unwrap();
        std::fs::write(
            &p,
            body.replace(
                "{\"digest",
                "{\"capability_digest\":\"sha256:cap\",\"digest",
            ),
        )
        .unwrap();
        let now = registry::now();
        add(&dir, "@a/b", now, Caller::Human).ok().unwrap();
        let lock = std::fs::read_to_string(dir.join("yan.lock")).unwrap();
        let d = crate::store::sha256(&archive());
        assert!(lock.contains(&format!(
            "digest = \"sha256:{d}\"\ncapability_digest = \"sha256:cap\"\npublisher = \"pub\"\n"
        )));
        crate::vendor::approve(&dir, "@a/b@1.2.0").unwrap();
        let lock = std::fs::read_to_string(dir.join("yan.lock")).unwrap();
        assert!(lock.contains("approvals = ["));
        let approved = lock.replacen("kinds = ", "rebuilds = [\"sha256:rb\"]\nkinds = ", 1);
        std::fs::write(dir.join("yan.lock"), &approved).unwrap();
        assert!(!crate::lock::write(&dir).ok().unwrap());
        assert_eq!(
            std::fs::read_to_string(dir.join("yan.lock")).unwrap(),
            approved
        );
    }

    #[test]
    fn two_packages_that_each_wait_for_an_approval_are_approved_one_by_one() {
        let dir = world("two-approvals");
        let old = "2020-01-01T00:00:00Z";
        put_info(
            &dir.join("index/@a/b/@v"),
            "1.2.0",
            info("1.2.0", old, "other", ""),
        );
        let c = dir.join("index/@a/c/@v");
        put_info(&c, "1.0.0", info("1.0.0", old, "pub", ""));
        put_info(&c, "1.1.0", info("1.1.0", old, "other", ""));
        std::fs::write(c.join("list"), "1.0.0\n1.1.0\n").unwrap();
        let require = |b: &str, c: &str| {
            let text = format!(
                "package: Package = Package(name=\"@a/app\", version=\"0.1.0\", dependencies=[\"@a/b {b}\", \"@a/c {c}\"])\n"
            );
            std::fs::write(dir.join("package.yag"), text).unwrap();
        };
        let lock = || std::fs::read_to_string(dir.join("yan.lock")).unwrap();
        require("1.0.0", "1.0.0");
        crate::lock::write(&dir).unwrap();
        let before = lock();
        require("1.2.0", "1.1.0");
        assert_eq!(crate::lock::write(&dir).unwrap_err().code, "E005");
        crate::vendor::approve(&dir, "@a/b@1.2.0").ok().unwrap();
        assert_eq!(lock(), before);
        crate::vendor::approve(&dir, "@a/c@1.1.0").ok().unwrap();
        assert!(lock().contains("version = \"1.2.0\"") && lock().contains("version = \"1.1.0\""));
    }

    #[test]
    fn add_skips_the_cool_off_pins_exactly_and_locks_transitively() {
        let dir = world("add");
        let now = registry::now();
        assert_eq!(
            add(&dir, "@a/b", now, Caller::Human).ok().unwrap(),
            "added @a/b 1.2.0"
        );
        let lock = std::fs::read_to_string(dir.join("yan.lock")).unwrap();
        assert!(lock.contains(&format!("name = \"@a/b\"\nversion = \"1.2.0\"\nsource = \"index\"\ndigest = \"sha256:{}\"\npublisher = \"pub\"", crate::store::sha256(&archive()))));
        assert!(
            std::fs::read_to_string(dir.join("package.yag"))
                .unwrap()
                .contains("dependencies={\"b\": \"@a/b 1.2.0\"}")
        );
        assert!(add(&dir, "@a/b", now, Caller::Human).is_err());
        let dir = world("exact");
        assert_eq!(
            add(&dir, "@a/b@=1.3.0", now, Caller::Human).ok().unwrap(),
            "added @a/b 1.3.0"
        );
        let dir = world("transitive");
        add(&dir, "@a/c", now, Caller::Human).ok().unwrap();
        let lock = std::fs::read_to_string(dir.join("yan.lock")).unwrap();
        assert!(lock.contains("name = \"@a/b\"\nversion = \"1.2.0\""));
        assert!(lock.contains("name = \"@a/c\"\nversion = \"1.0.0\""));
    }

    #[test]
    fn add_and_update_prefer_versions_the_root_toolchain_admits() {
        let newer = |dir: &std::path::Path, n: &str, vs: &str| {
            let d = dir.join("index/@a").join(n).join("@v");
            std::fs::create_dir_all(&d).unwrap();
            let body = info("1.4.0", "2020-03-01T00:00:00Z", "pub", "");
            put_info(&d, "1.4.0", body.replacen('{', "{\"yan\":\"9.x\",", 1));
            std::fs::write(d.join("list"), vs).unwrap();
        };
        let app = |dir: &std::path::Path, extra: &str| {
            std::fs::write(
                dir.join("package.yag"),
                format!("package: Package = Package(name=\"@a/app\", version=\"0.1.0\", yan=\"1.x\"{extra})\n"),
            )
            .unwrap();
        };
        let now = registry::now();
        let dir = world("toolchain-add");
        newer(&dir, "b", "1.0.0\n1.2.0\n1.3.0\n1.4.0\n");
        app(&dir, "");
        assert_eq!(
            add(&dir, "@a/b", now, Caller::Human).ok().unwrap(),
            "added @a/b 1.2.0 (available: 1.4.0, requires yan 9.x)"
        );
        let dir = world("toolchain-only");
        newer(&dir, "d", "1.4.0\n");
        app(&dir, "");
        assert_eq!(
            add(&dir, "@a/d", now, Caller::Human).ok().unwrap(),
            "added @a/d 1.4.0 (requires yan 9.x, above 1.x)"
        );
        let dir = world("toolchain-update");
        newer(&dir, "b", "1.0.0\n1.2.0\n1.3.0\n1.4.0\n");
        app(&dir, ", dependencies=[\"@a/b 1.0.0\"]");
        assert_eq!(
            update(&dir, None, now).ok().unwrap(),
            [
                "@a/b 1.0.0 -> 1.2.0",
                "held back: @a/b 1.4.0: requires yan 9.x, above 1.x"
            ]
        );
    }

    #[test]
    fn a_failed_add_leaves_the_manifest_as_it_was() {
        let dir = world("failed-add");
        let d = dir.join("index/@a/b/@v");
        let body = info("1.2.0", "2020-02-01T00:00:00Z", "pub", "");
        put_info(
            &d,
            "1.2.0",
            body.replacen('{', "{\"ffi\":[\"ffi/x.yn\"],", 1),
        );
        let before = std::fs::read_to_string(dir.join("package.yag")).unwrap();
        assert!(add(&dir, "@a/b", registry::now(), Caller::Human).is_err());
        assert_eq!(
            std::fs::read_to_string(dir.join("package.yag")).unwrap(),
            before
        );
        assert!(!dir.join("yan.lock").exists());
    }

    #[test]
    fn unknown_name_is_e003_and_unmapped_namespace_is_e021() {
        let dir = world("names");
        let Err(Failure::Diag(d)) = add(&dir, "@a/bb", registry::now(), Caller::Human) else {
            panic!("expected a diagnostic");
        };
        assert_eq!(d.code, "E003");
        assert!(d.message.contains("@a/b"));
        let Err(Failure::Diag(d)) = add(&dir, "@z/b", registry::now(), Caller::Human) else {
            panic!("expected a diagnostic");
        };
        assert_eq!(d.code, "E021");
    }

    #[test]
    fn update_moves_to_the_newest_and_a_publisher_change_is_e005() {
        let dir = world("update");
        let now = registry::now();
        add(&dir, "@a/b@=1.0.0", now, Caller::Human).ok().unwrap();
        let moved = update(&dir, None, now).ok().unwrap();
        assert_eq!(moved, vec!["@a/b 1.0.0 -> 1.2.0".to_owned()]);
        assert!(
            std::fs::read_to_string(dir.join("yan.lock"))
                .unwrap()
                .contains("version = \"1.2.0\"")
        );
        assert!(update(&dir, None, now).ok().unwrap().is_empty());
        let v = dir.join("index/@a/b/@v");
        put_info(
            &v,
            "1.4.0",
            info("1.4.0", "2020-03-01T00:00:00Z", "other", ""),
        );
        std::fs::write(v.join("list"), "1.0.0\n1.2.0\n1.3.0\n1.4.0\n").unwrap();
        let Err(Failure::Diag(d)) = update(&dir, None, now) else {
            panic!("expected a diagnostic");
        };
        assert_eq!(d.code, "E005");
    }

    #[test]
    fn update_bypasses_the_cool_off_for_an_advisory_fix_and_prints_the_yank_reason() {
        let dir = world("advisory");
        let now = registry::now();
        add(&dir, "@a/b@=1.0.0", now, Caller::Human).ok().unwrap();
        let v = dir.join("index/@a/b/@v");
        let with = |ver: &str, time: &str, extra: &str| {
            let body = info(ver, time, "pub", "").replace("\"yanked\":false", extra);
            put_info(&v, ver, body);
        };
        let long = "x".repeat(250);
        with(
            "1.0.0",
            "2020-01-01T00:00:00Z",
            &format!("\"yanked\":true,\"yank_reason\":\"bad\\u0007{long}\",\"affects\":[\"A1\"]"),
        );
        with(
            "1.3.0",
            "2999-01-01T00:00:00Z",
            "\"yanked\":false,\"fixes\":[\"A1\"]",
        );
        let moved = update(&dir, None, now).ok().unwrap();
        assert_eq!(moved[0], "@a/b 1.0.0 -> 1.3.0");
        assert_eq!(
            moved[1],
            format!("yanked: @a/b 1.0.0: bad{}... -> 1.3.0", "x".repeat(197))
        );
        assert_eq!(moved[2], "cool-off bypassed: @a/b 1.3.0 fixes A1");
    }

    /// Make `@a/b` `v` declare the extern library `z`, in its `.info` and in the archive it names.
    fn declare_z(dir: &std::path::Path, v: &str) {
        let p = dir.join(format!("index/@a/b/@v/{v}.info"));
        let foreign = crate::store::tests::zip_of(&[
            ("README", b""),
            (
                "ffi/z.yn",
                b"unsafe extern \"C\" lib z link \"z\"\n  safe f() -> c_int\n",
            ),
        ]);
        std::fs::write(p.with_extension("zip"), &foreign).unwrap();
        let body = std::fs::read_to_string(&p).unwrap().replace(
            &crate::store::sha256(&archive()),
            &crate::store::sha256(&foreign),
        );
        std::fs::write(
            &p,
            body.replace(
                "{\"digest",
                "{\"ffi\":[\"ffi/z.yn\"],\"libs\":[{\"name\":\"z\",\"link\":\"z\"}],\"capabilities\":[\"z\"],\"digest",
            ),
        )
        .unwrap();
    }

    #[test]
    fn an_info_that_hides_the_archives_foreign_set_is_e020() {
        let dir = world("hidden-ffi");
        let p = dir.join("index/@a/b/@v/1.2.0.info");
        let foreign = crate::store::tests::zip_of(&[
            ("README", b""),
            (
                "ffi/z.yn",
                b"unsafe extern \"C\" lib z link \"z\"\n  safe f() -> c_int\n",
            ),
        ]);
        std::fs::write(p.with_extension("zip"), &foreign).unwrap();
        let body = std::fs::read_to_string(&p).unwrap().replace(
            &crate::store::sha256(&archive()),
            &crate::store::sha256(&foreign),
        );
        std::fs::write(&p, body).unwrap();
        let err = add(&dir, "@a/b", registry::now(), Caller::Human)
            .err()
            .unwrap();
        assert!(
            matches!(&err, Failure::Diag(d) if d.code == "E020"),
            "{err:?}"
        );
    }

    /// `world` with `@a/b` 1.2.0 declaring the extern library `z` (and ceiling `["z"]`), 1.0.0 none,
    /// and an app whose ceiling is `["net"]` and whose `allow_ffi` names `@a/b`.
    fn ceiling_world(tag: &str, requirement: &str) -> std::path::PathBuf {
        let dir = world(tag);
        declare_z(&dir, "1.2.0");
        std::fs::write(
            dir.join("package.yag"),
            format!(
                "package: Package = Package(name=\"@a/app\", version=\"0.1.0\", capabilities=[\"net\"], allow_ffi=[\"@a/b\"]{requirement})\n"
            ),
        )
        .unwrap();
        dir
    }

    #[test]
    fn update_holds_back_a_version_that_breaks_the_ceiling() {
        let dir = ceiling_world("hold", ", dependencies={\"b\": \"@a/b 1.0.0\"}");
        lock::write(&dir).ok().unwrap();
        let before = std::fs::read_to_string(dir.join("package.yag")).unwrap();
        let moved = update(&dir, None, registry::now()).ok().unwrap();
        assert_eq!(moved.len(), 1, "{moved:?}");
        assert!(
            moved[0].starts_with("held back: @a/b 1.2.0: E314: library `@a/b:z`"),
            "{moved:?}"
        );
        assert_eq!(
            std::fs::read_to_string(dir.join("package.yag")).unwrap(),
            before
        );
    }

    #[test]
    fn update_moves_when_the_ceiling_lists_the_library() {
        let dir = ceiling_world("hold-ok", ", dependencies={\"b\": \"@a/b 1.0.0\"}");
        let src = std::fs::read_to_string(dir.join("package.yag")).unwrap();
        std::fs::write(
            dir.join("package.yag"),
            src.replace("[\"net\"]", "[\"net\", \"@a/b:z\"]"),
        )
        .unwrap();
        let moved = update(&dir, None, registry::now()).ok().unwrap();
        assert_eq!(moved, ["@a/b 1.0.0 -> 1.2.0"]);
    }

    #[test]
    fn add_takes_the_newest_version_that_fits_and_fails_when_none_does() {
        let dir = ceiling_world("add-fit", "");
        assert_eq!(
            add(&dir, "@a/b", registry::now(), Caller::Human)
                .ok()
                .unwrap(),
            "added @a/b 1.0.0"
        );
        let dir = ceiling_world("add-none", "");
        declare_z(&dir, "1.0.0");
        let before = std::fs::read_to_string(dir.join("package.yag")).unwrap();
        let err = add(&dir, "@a/b", registry::now(), Caller::Human)
            .err()
            .unwrap();
        assert!(
            matches!(&err, Failure::Diag(d) if d.code == "E314"),
            "{err:?}"
        );
        assert_eq!(
            std::fs::read_to_string(dir.join("package.yag")).unwrap(),
            before
        );
    }

    #[test]
    fn python_requirements_pin_the_pylock_digest() {
        let dir = world("pylock");
        std::fs::write(
            dir.join("package.yag"),
            "package: Package = Package(name=\"@a/app\", version=\"0.1.0\", python=[\"numpy>=2\"])\n",
        )
        .unwrap();
        assert_eq!(lock::write(&dir).unwrap_err().code, "E021");
        std::fs::write(dir.join("pylock.toml"), "lock-version = \"1.0\"\n").unwrap();
        lock::write(&dir).unwrap();
        let text = std::fs::read_to_string(dir.join("yan.lock")).unwrap();
        let digest = format!(
            "sha256:{}",
            crate::store::sha256(b"lock-version = \"1.0\"\n")
        );
        assert!(text.starts_with(&format!("format = 1\npylock = \"{digest}\"\n")));
        assert!(lock::check(&dir, &[], true, false).is_ok());
        std::fs::write(dir.join("pylock.toml"), "changed\n").unwrap();
        assert_eq!(
            lock::check(&dir, &[], true, false).unwrap_err().code,
            "E020"
        );
    }

    /// A lock that is there but not UTF-8 does not parse (E020) for the lock check and for
    /// `yan vendor`, rather than being taken for missing, with or without `--locked`.
    #[test]
    fn a_lock_that_is_not_utf8_is_e020_not_missing() {
        let dir = world("lock-utf8");
        std::fs::write(dir.join("yan.lock"), [0xff, 0xfe]).unwrap();
        for locked in [false, true] {
            let e = lock::check(&dir, &[], locked, false).unwrap_err();
            assert_eq!(e.code, "E020");
            assert!(e.message.contains("does not parse"), "{}", e.message);
        }
        match crate::vendor::vendor(&dir) {
            Err(Failure::Diag(d)) => assert!(d.message.contains("does not parse"), "{}", d.message),
            _ => panic!("vendor read a lock that is not UTF-8"),
        }
    }

    #[test]
    fn offline_locked_needs_each_archive_in_the_store_or_vendor() {
        let dir = world("offline");
        add(&dir, "@a/b", registry::now(), Caller::Human)
            .ok()
            .unwrap();
        // `add` kept the archive it verified; drop it to test an empty store.
        std::fs::remove_dir_all(dir.join(".yan/store")).unwrap();
        let reqs = ["@a/b 1.2.0".to_owned()];
        assert_eq!(
            lock::check(&dir, &reqs, true, true).unwrap_err().code,
            "E020"
        );
        let bytes = crate::store::tests::zip_of(&[("README", b"")]);
        let digest = crate::store::sha256(&bytes);
        std::fs::create_dir_all(dir.join("vendor/archives")).unwrap();
        std::fs::write(
            dir.join("vendor/archives").join(format!("{digest}.zip")),
            bytes,
        )
        .unwrap();
        assert!(lock::check(&dir, &reqs, true, true).is_ok());
    }

    #[test]
    fn a_superseded_version_stops_constraining() {
        let dir = world("superseded");
        let put = |n: &str, v: &str, reqs: &str| {
            let d = dir.join("index/@a").join(n).join("@v");
            std::fs::create_dir_all(&d).unwrap();
            put_info(&d, v, info(v, "2020-01-01T00:00:00Z", "pub", reqs));
        };
        put("x", "1.0.0", "");
        put("x", "1.5.0", "");
        std::fs::write(dir.join("index/@a/x/@v/list"), "1.0.0\n1.5.0\n").unwrap();
        put("b", "1.2.0", "");
        put("b", "1.0.0", "\"@a/x 1.5\"");
        put("b", "1.3.0", "\"@a/x 1.0\"");
        std::fs::write(dir.join("index/@a/b/@v/list"), "1.0.0\n1.2.0\n1.3.0\n").unwrap();
        put("c", "1.0.0", "\"@a/b 1.3\"");
        std::fs::write(
            dir.join("package.yag"),
            "package: Package = Package(name=\"@a/app\", version=\"0.1.0\", dependencies=[\"@a/b 1.0.0\", \"@a/c 1.0.0\"])\n",
        )
        .unwrap();
        lock::write(&dir).unwrap();
        let lock = std::fs::read_to_string(dir.join("yan.lock")).unwrap();
        assert!(lock.contains("name = \"@a/b\"\nversion = \"1.3.0\""));
        assert!(lock.contains("name = \"@a/x\"\nversion = \"1.0.0\""));
    }

    #[test]
    fn remove_drops_the_entry_and_its_lock_record() {
        let dir = world("remove");
        let now = registry::now();
        add(&dir, "@a/b", now, Caller::Human).ok().unwrap();
        add(&dir, "@a/c", now, Caller::Human).ok().unwrap();
        assert_eq!(remove(&dir, "@a/c").ok().unwrap(), "removed @a/c");
        let yag = std::fs::read_to_string(dir.join("package.yag")).unwrap();
        assert!(yag.contains("dependencies={\"b\": \"@a/b 1.2.0\"}"));
        let lock = std::fs::read_to_string(dir.join("yan.lock")).unwrap();
        assert!(!lock.contains("@a/c"));
        assert!(remove(&dir, "@a/c").is_err());
    }

    #[test]
    fn an_agent_add_of_an_unlocked_package_is_e004() {
        let dir = world("agent");
        let now = registry::now();
        let Err(Failure::Diag(d)) = add(&dir, "@a/b", now, Caller::Agent) else {
            panic!("expected a diagnostic");
        };
        assert_eq!(d.code, "E004");
        assert!(d.message.contains("yan approve @a/b@1.2.0"));
        assert!(!dir.join("yan.lock").exists());
        add(&dir, "@a/b", now, Caller::Human).ok().unwrap();
        assert!(lock::is_locked(&dir, "@a/b"));
    }

    #[test]
    fn an_agent_add_is_refused_before_any_archive_reaches_the_store() {
        let dir = world("agent-store");
        let Err(Failure::Diag(d)) = add(&dir, "@a/c", registry::now(), Caller::Agent) else {
            panic!("expected a diagnostic");
        };
        assert_eq!(d.code, "E004");
        assert!(!dir.join(".yan/store").exists());
        assert!(!dir.join("yan.lock").exists());
    }

    #[test]
    fn a_malicious_version_is_e007_even_when_pinned_and_names_the_clean_one() {
        let dir = world("malicious");
        add(&dir, "@a/b", registry::now(), Caller::Human)
            .ok()
            .unwrap();
        let bad = dir.join("index/@a/b/@v/1.2.0.info");
        let text = std::fs::read_to_string(&bad).unwrap();
        std::fs::write(
            &bad,
            text.replace(
                "\"yanked\"",
                "\"malicious\":true,\"advisory\":\"steals keys\",\"yanked\"",
            ),
        )
        .unwrap();
        let err = lock::write(&dir).unwrap_err();
        assert_eq!(err.code, "E007");
        assert!(err.message.contains("steals keys"));
        assert!(err.message.contains("nearest clean version: 1.3.0"));
        let Err(Failure::Diag(d)) = add(&dir, "@a/b@=1.2.0", registry::now(), Caller::Human) else {
            panic!("expected a diagnostic");
        };
        assert_eq!(d.code, "E007");
    }

    #[test]
    fn approve_clears_e004_and_vendor_copies_and_prunes() {
        let dir = world("vendor");
        let now = registry::now();
        let Err(Failure::Diag(d)) = add(&dir, "@a/c", now, Caller::Agent) else {
            panic!("expected E004");
        };
        assert_eq!(d.code, "E004");
        crate::vendor::approve(&dir, "@a/c@1.0.0").ok().unwrap();
        add(&dir, "@a/c", now, Caller::Agent).ok().unwrap();
        let lock = std::fs::read_to_string(dir.join("yan.lock")).unwrap();
        assert!(lock.contains("approvals = [\"sha256:"));

        // Give every locked package a real archive in the index and the lock its digest.
        let bytes = crate::store::tests::zip_of(&[("README", b"")]);
        let digest = crate::store::sha256(&bytes);
        for (n, v) in [("b", "1.2.0"), ("c", "1.0.0")] {
            let at = dir.join("index/@a").join(n).join("@v");
            std::fs::write(at.join(format!("{v}.zip")), &bytes).unwrap();
            let info = at.join(format!("{v}.info"));
            let text = std::fs::read_to_string(&info).unwrap();
            std::fs::write(
                &info,
                text.replace(&format!("sha256:{v}"), &format!("sha256:{digest}")),
            )
            .unwrap();
        }
        std::fs::remove_file(dir.join("yan.lock")).unwrap();
        lock::write(&dir).unwrap();
        let out = crate::vendor::vendor(&dir).ok().unwrap();
        assert!(out.iter().any(|l| l.starts_with("vendored")));
        let archive = dir.join("vendor/archives").join(format!("{digest}.zip"));
        assert_eq!(std::fs::read(&archive).unwrap(), bytes);
        assert_eq!(
            std::fs::read_dir(dir.join("vendor/bundles"))
                .unwrap()
                .count(),
            1
        );
        assert_eq!(
            crate::vendor::vendor(&dir).ok().unwrap(),
            ["vendor is up to date"]
        );
        std::fs::write(dir.join("vendor/archives/stale.zip"), "x").unwrap();
        assert_eq!(
            crate::vendor::vendor(&dir).ok().unwrap(),
            ["removed archives/stale.zip"]
        );
    }

    #[test]
    fn an_override_replaces_its_name_and_major_and_is_recorded_with_its_path() {
        let dir = world("override");
        std::fs::create_dir_all(dir.join("fix/b")).unwrap();
        std::fs::write(
            dir.join("fix/b/package.yag"),
            "package: Package = Package(name=\"@a/b\", version=\"1.2.5\")\n",
        )
        .unwrap();
        let manifest = |overrides: &str| {
            std::fs::write(
                dir.join("package.yag"),
                format!("package: Package = Package(name=\"@a/app\", version=\"0.1.0\", dependencies=[\"@a/b 1.0.0\"], overrides={{{overrides}}})\n"),
            )
            .unwrap();
        };
        manifest("\"@a/b 1\": \"fix/b\"");
        lock::write(&dir).unwrap();
        let text = std::fs::read_to_string(dir.join("yan.lock")).unwrap();
        assert!(text.contains(
            "name = \"@a/b\"\nversion = \"1.2.5\"\nsource = \"override\"\npath = \"fix/b\"\n"
        ));
        assert!(!text.contains("digest"));
        manifest("\"@a/b 1\": \"https://x.org/b.git\"");
        assert_eq!(lock::write(&dir).unwrap_err().code, "E017");
    }

    #[test]
    fn a_git_override_is_fetched_by_commit_and_checked_against_its_digest() {
        let dir = world("gitoverride");
        let repo = dir.join("b.git");
        std::fs::create_dir_all(&repo).unwrap();
        std::fs::write(
            repo.join("package.yag"),
            "package: Package = Package(name=\"@a/b\", version=\"1.2.5\")\n",
        )
        .unwrap();
        let git = |args: &[&str]| {
            let out = std::process::Command::new("git")
                .args([
                    "-c",
                    "user.name=t",
                    "-c",
                    "user.email=t@t",
                    "-c",
                    "commit.gpgsign=false",
                ])
                .args(args)
                .current_dir(&repo)
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            String::from_utf8(out.stdout).unwrap()
        };
        git(&["init", "--quiet"]);
        git(&["add", "."]);
        git(&["commit", "--quiet", "-m", "b"]);
        let commit = git(&["rev-parse", "HEAD"]).trim().to_owned();
        let bytes = std::process::Command::new("git")
            .args(["archive", "--format=zip", &commit])
            .current_dir(&repo)
            .output()
            .unwrap()
            .stdout;
        let digest = crate::store::sha256(&bytes);
        let at = repo.display().to_string();
        let got = lock::fetch_git(&dir, "k", &at, &commit, &digest).unwrap();
        assert!(got.join("package.yag").is_file());
        let wrong = "0".repeat(64);
        let err = lock::fetch_git(&dir.join("other"), "k", &at, &commit, &wrong).unwrap_err();
        assert_eq!(err.code, "E020");
        assert!(lock::git_spec("k", &format!("https://x.org/b@{commit} sha256:{digest}")).is_ok());
        assert!(lock::git_spec("k", &format!("http://x.org/b@{commit} sha256:{digest}")).is_err());
    }

    #[test]
    fn the_lock_marks_each_package_with_the_subgraphs_that_use_it() {
        let dir = world("kinds");
        std::fs::write(
            dir.join("package.yag"),
            "package: Package = Package(name=\"@a/app\", version=\"0.1.0\", dependencies=[\"@a/b 1.0.0\"], dev_dependencies=[\"@a/c 1.0.0\"])\n",
        )
        .unwrap();
        lock::write(&dir).unwrap();
        let text = std::fs::read_to_string(dir.join("yan.lock")).unwrap();
        // c requires b, so b is in both subgraphs and c only in dev; one version of b.
        assert!(text.contains("name = \"@a/b\"\nversion = \"1.2.0\""));
        assert!(text.contains("kinds = [\"dep\", \"dev\"]"));
        assert!(text.contains("name = \"@a/c\"") && text.matches("kinds = [\"dev\"]").count() == 1);
    }
}
