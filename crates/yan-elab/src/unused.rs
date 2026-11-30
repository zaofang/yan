//! The unused-item lint (RFC 0133 D2): a private item of a module that no root reaches through the
//! references item identity records (3.6), so a dead cycle is reported too.

use std::collections::{HashMap, HashSet};

use yan_core::ast::{self as y, Type};
use yan_core::hash::Hashed;
use yan_diag::{Applicability, Span};
use yan_hir as j;

use crate::Cx;

/// Placeholder until RFC 0133 is accepted and the code is numbered.
pub(crate) const UNUSED_ITEM: &str = "W8UD";

/// Warns at each unused item of `h`, lowered to `m` with item hashes `hashed`; each item's own
/// and the module's `@expect` and `@deny` then apply to its warning (18.2).
pub(crate) fn check(h: &j::Module, m: &y::Module, hashed: &[Hashed], cx: &mut Cx) {
    // An item that failed to lower has unknown references, so a module with errors is not judged.
    let failed = cx
        .diags
        .iter()
        .any(|d| d.severity == yan_diag::Severity::Error && d.span.line < crate::package::PULLED);
    if failed {
        return;
    }
    let dead = dead(h, m, hashed, cx.src);
    for it in h
        .items
        .iter()
        .filter(|it| it.span.line < crate::package::PULLED)
    {
        let group = dead.get(it.kind.name());
        let is_dead = group.is_some();
        if !is_dead && !it.decorators.iter().any(|d| d.path == ["expect"]) {
            continue;
        }
        let start = cx.diags.len();
        if let Some(group) = group {
            report(it, group, h, cx);
        }
        // An `@expect` without a code was reported with the item's other attributes.
        let _ = crate::decorators::late(it, &h.attrs, start, cx);
    }
}

/// The private items of `h` that no root reaches, by name, each with the items its fix deletes:
/// the dead items it reaches that reach it back, and the impls of any of them. None when `h` has
/// no root.
fn dead<'a>(
    h: &'a j::Module,
    m: &y::Module,
    hashed: &[Hashed],
    src: &str,
) -> HashMap<&'a str, Vec<&'a j::Item>> {
    // A module with no root is unused as a whole or a fragment checked on its own; its items are
    // not judged one by one (D2).
    if !h
        .items
        .iter()
        .any(|it| !matches!(it.kind, j::ItemKind::Impl(_)) && !is_candidate(it))
    {
        return HashMap::new();
    }
    let index: HashMap<&str, usize> = hashed
        .iter()
        .enumerate()
        .flat_map(|(i, x)| x.key.split(',').map(move |k| (k, i)))
        .collect();
    let in_decorators: Vec<&str> = h
        .items
        .iter()
        .flat_map(|it| &it.decorators)
        .map(|d| text_of(src, d.span))
        .collect();
    let candidates: HashMap<usize, &j::Item> = h
        .items
        .iter()
        .filter(|it| is_candidate(it))
        // An item whose name is not written at its name span was generated (D2).
        .filter(|it| text_of(src, it.name_span) == it.kind.name())
        .filter(|it| !in_decorators.iter().any(|d| names(d, it.kind.name())))
        .filter_map(|it| Some((*index.get(it.kind.name())?, it)))
        .collect();
    let impls: Vec<(usize, Vec<usize>)> = m
        .items
        .iter()
        .enumerate()
        .filter_map(|(i, it)| match &it.kind {
            y::ItemKind::Impl(imp) => Some((i, anchors(imp, &index, &candidates))),
            _ => None,
        })
        .collect();
    let mut live: HashSet<usize> = (0..m.items.len())
        .filter(|i| !candidates.contains_key(i) && !impls.iter().any(|(k, _)| k == i))
        .collect();
    // A name used only at stage 0 (a type function's argument, `#f(T)`) is gone from Yan Core, so
    // a candidate written as a word in a reached item's text is reached too.
    let by_name: HashMap<&str, usize> = candidates
        .iter()
        .map(|(&i, it)| (it.kind.name(), i))
        .collect();
    let lines: Vec<&str> = src.split('\n').collect();
    let starts: Vec<usize> = h
        .items
        .iter()
        .map(|it| it.span.line as usize)
        .filter(|&l| l < crate::package::PULLED as usize)
        .collect();
    let written = |i: usize| -> Vec<usize> {
        let line = m.items[i].span.line as usize;
        if line == 0 || line > lines.len() {
            return Vec::new();
        }
        let end = starts
            .iter()
            .copied()
            .filter(|&l| l > line)
            .min()
            .unwrap_or(lines.len() + 1)
            .min(lines.len() + 1);
        lines[line - 1..end - 1]
            .iter()
            .flat_map(|l| l.split(|c: char| !(c.is_alphanumeric() || c == '_')))
            .filter_map(|w| by_name.get(w).copied())
            .filter(|&k| k != i)
            .collect()
    };
    let mut stack: Vec<usize> = live.iter().copied().collect();
    loop {
        while let Some(i) = stack.pop() {
            for r in hashed[i].refs.iter().copied().chain(written(i)) {
                if live.insert(r) {
                    stack.push(r);
                }
            }
        }
        // An impl is reached by dispatch once its type is (D2).
        stack.extend(
            impls
                .iter()
                .filter(|(i, a)| !live.contains(i) && a.iter().all(|x| live.contains(x)))
                .map(|(i, _)| *i),
        );
        if stack.is_empty() {
            break;
        }
        live.extend(stack.iter().copied());
    }
    let dead: HashSet<usize> = candidates
        .keys()
        .filter(|i| !live.contains(i))
        .copied()
        .collect();
    let reach = |from: usize| {
        let mut seen = HashSet::from([from]);
        let mut stack = vec![from];
        while let Some(i) = stack.pop() {
            for &r in &hashed[i].refs {
                if dead.contains(&r) && seen.insert(r) {
                    stack.push(r);
                }
            }
        }
        seen
    };
    let at = |i: usize| {
        h.items.iter().find(|it| {
            it.span.line == m.items[i].span.line && it.span.line < crate::package::PULLED
        })
    };
    dead.iter()
        .map(|&i| {
            let ahead = reach(i);
            let mut group: Vec<usize> = ahead
                .iter()
                .copied()
                .filter(|&k| reach(k).contains(&i))
                .collect();
            let anchored: Vec<usize> = impls
                .iter()
                .filter(|(k, a)| !live.contains(k) && a.iter().any(|x| group.contains(x)))
                .map(|(k, _)| *k)
                .collect();
            group.extend(anchored);
            let items = group.into_iter().filter_map(at).collect();
            (candidates[&i].kind.name(), items)
        })
        .collect()
}

/// Whether `text` has `name` as a whole word.
fn names(text: &str, name: &str) -> bool {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .any(|w| w == name)
}

/// A private function, type, record, constant or trait written in this module, not `main`, that
/// carries no attribute but `@expect` and `@deny`. An item copied from a sibling module is judged
/// there.
fn is_candidate(it: &j::Item) -> bool {
    it.vis == j::Vis::Private
        && it.span.line < crate::package::PULLED
        && it
            .decorators
            .iter()
            .all(|d| d.path == ["expect"] || d.path == ["deny"])
        && it.kind.name() != "main"
        && matches!(
            it.kind,
            j::ItemKind::Func(_)
                | j::ItemKind::Type(_)
                | j::ItemKind::Record(_)
                | j::ItemKind::Const { .. }
                | j::ItemKind::Trait(_)
        )
}

/// The candidates an impl's type names; a reached impl reaches its trait in turn.
fn anchors(
    imp: &y::Impl,
    index: &HashMap<&str, usize>,
    candidates: &HashMap<usize, &j::Item>,
) -> Vec<usize> {
    let ty = match &imp.for_ty {
        Type::Named(n) => Some(n.path.join(".")),
        _ => None,
    };
    ty.into_iter()
        .filter_map(|k| index.get(k.as_str()).copied())
        .filter(|i| candidates.contains_key(i))
        .collect()
}

/// The warning at the item's name, with a fix that deletes the lines of each item of `group`,
/// the doc lines above it and one blank line around it.
fn report(it: &j::Item, group: &[&j::Item], h: &j::Module, cx: &mut Cx) {
    let name = it.kind.name();
    let src = cx.src;
    let lines: Vec<&str> = src.split('\n').collect();
    let mut group = group.to_vec();
    group.sort_by_key(|g| g.span.line);
    let edits: Vec<_> = group
        .iter()
        .map(|g| {
            let mut first = g.span.line as usize - 1;
            while first > 0 && lines[first - 1].trim_start().starts_with("---") {
                first -= 1;
            }
            // The line before the next item, or its doc lines.
            let mut bound = h
                .items
                .iter()
                .map(|n| n.span.line as usize - 1)
                .filter(|&n| n > g.span.line as usize - 1)
                .min()
                .unwrap_or(lines.len())
                .min(lines.len());
            while bound > first + 1 && lines[bound - 1].trim_start().starts_with("---") {
                bound -= 1;
            }
            let mut last = (g.span.end_line as usize - 1).min(bound - 1);
            // The body: indented lines, blank lines and closing brackets up to the next item.
            for (k, l) in lines.iter().enumerate().take(bound).skip(last + 1) {
                if l.starts_with([' ', '\t', '}', ')', ']']) {
                    last = k;
                } else if !l.trim().is_empty() {
                    break;
                }
            }
            if last + 1 < lines.len()
                && lines[last + 1].trim().is_empty()
                && (first == 0 || lines[first - 1].trim().is_empty())
            {
                last += 1;
            }
            let mut search = lines[first..=last].join("\n");
            if last + 1 < lines.len() {
                search.push('\n');
            }
            let span = Span {
                line: first as u32 + 1,
                col: 1,
                end_line: last as u32 + 1,
                end_col: lines[last].len() as u32 + 1,
            };
            serde_json::json!({"span": span, "search": search, "text": ""})
        })
        .collect();
    cx.warn(
        UNUSED_ITEM,
        it.name_span,
        name,
        yan_diag::message("W8UD", &[("name", name)]),
    );
    if let Some(d) = cx.diags.last_mut() {
        d.fixes.push(serde_json::json!({
            "title": yan_diag::message("W8UD.fix", &[("name", name)]),
            "applicability": Applicability::Auto,
            "edits": edits,
        }));
    }
}

/// The source text a span covers.
fn text_of(src: &str, span: Span) -> &str {
    let offset = |line: u32, col: u32| -> usize {
        src.split('\n')
            .take(line as usize - 1)
            .map(|l| l.len() + 1)
            .sum::<usize>()
            + col as usize
            - 1
    };
    let (from, to) = (
        offset(span.line, span.col),
        offset(span.end_line, span.end_col),
    );
    src.get(from.min(src.len())..to.min(src.len()))
        .unwrap_or("")
}
