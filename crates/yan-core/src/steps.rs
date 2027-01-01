//! `yan view --steps <fn>` (18.1, R265): a function of Yan Core one operation on each line, in the
//! order that they run. What a line gives to the line below alone is `$` in both, so a chain of
//! calls reads from top to bottom.

use crate::ast::{FnDef, Item, ItemKind, Module};

/// The function `name` of `m`, or the method `name` of an impl of `m` as `Type.method`.
pub fn steps(m: &Module, name: &str) -> Option<String> {
    let at = |f: &FnDef| f.path.join(".");
    let item = m.items.iter().find_map(|it| match &it.kind {
        ItemKind::Fn(f) if at(f) == name => Some(it.clone()),
        ItemKind::Impl(i) => {
            let ty = crate::type_text(&i.for_ty);
            let f = (i.fns.iter()).find(|f| format!("{ty}.{}", at(f)) == name)?;
            let mut f = f.clone();
            f.path = vec![ty, at(&f)];
            Some(Item {
                attrs: Vec::new(),
                kind: ItemKind::Fn(f),
                span: it.span,
            })
        }
        _ => None,
    })?;
    let text = crate::print(&Module {
        header: Vec::new(),
        path: m.path.clone(),
        items: vec![item],
    });
    let (_, body) = text.split_once("\n\n")?;
    Some(linked(body))
}

/// The words of a line, each with whether it may be a name: what is no text or char literal.
fn words(line: &str) -> Vec<(&str, bool)> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = Vec::new();
    let mut rest = line;
    while let Some(c) = rest.chars().next() {
        let end = if c == '"' || c == '\'' && rest[1..].contains('\'') {
            let mut escaped = false;
            let close = rest[1..].find(|x| {
                let ends = x == c && !escaped;
                escaped = x == '\\' && !escaped;
                ends
            });
            close.map_or(rest.len(), |n| n + 2)
        } else if word(c) {
            rest.find(|c| !word(c)).unwrap_or(rest.len())
        } else {
            c.len_utf8()
        };
        out.push((&rest[..end], word(c)));
        rest = &rest[end..];
    }
    out
}

fn linked(body: &str) -> String {
    let mut lines: Vec<String> = body.lines().map(str::to_owned).collect();
    let uses = |line: &str, name: &str| words(line).iter().filter(|w| **w == (name, true)).count();
    for i in 1..lines.len() {
        let above = &lines[i - 1];
        // The names that no program wrote are `_` and more.
        let Some(name) = (above.trim_start().strip_prefix("let _"))
            .and_then(|r| r.split_once(':'))
            .map(|(n, _)| format!("_{n}"))
        else {
            continue;
        };
        let here = uses(&lines[i], &name);
        let all: usize = lines.iter().map(|l| uses(l, &name)).sum();
        if here == 0 || all != here + 1 {
            continue;
        }
        lines[i - 1] = above.replacen(&format!("let {name}:"), "$:", 1);
        lines[i] = (words(&lines[i]).into_iter())
            .map(|w| if w == (name.as_str(), true) { "$" } else { w.0 })
            .collect();
    }
    lines.join("\n") + "\n"
}

#[cfg(test)]
mod tests {
    use super::*;

    const SRC: &str = "module m\n\nrecord P { x: i64 }\n\nfn f(let s: Str) -> i64 {\n    let _t1: Str = std.text.strip(let s)\n    let _t2: Str = std.text.concat(let \"_t1\", let _t1)\n    let n: i64 = std.text.len(let _t2)\n    let _t3: bool = gt_i64(let n, let 0)\n    if _t3 {\n        ret n\n    }\n    let _t4: i64 = neg_i64(let n)\n    let _t5: i64 = add_checked_i64(let _t4, let _t4)\n    let _t6: i64 = add_checked_i64(let _t5, let _t4)\n    ret _t6\n}\n\nimpl Drop for P {\n    fn drop(inout self: P) -> Unit {\n        ret ()\n    }\n}\n";

    #[test]
    fn a_line_reads_what_the_line_above_gave_it_alone() {
        let (m, d) = crate::parse("m.yir", SRC);
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let want = "fn f(let s: Str) -> i64 {\n    $: Str = std.text.strip(let s)\n    $: Str = std.text.concat(let \"_t1\", let $)\n    let n: i64 = std.text.len(let $)\n    $: bool = gt_i64(let n, let 0)\n    if $ {\n        ret n\n    }\n    let _t4: i64 = neg_i64(let n)\n    $: i64 = add_checked_i64(let _t4, let _t4)\n    $: i64 = add_checked_i64(let $, let _t4)\n    ret $\n}\n";
        assert_eq!(steps(&m, "f").as_deref(), Some(want));
        assert!(steps(&m, "P.drop").is_some_and(|s| s.starts_with("fn P.drop(")));
        assert_eq!(steps(&m, "g"), None);
    }
}
