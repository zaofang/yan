//! Broken input (18.5): an item that fails to parse keeps its bytes and the rest is formatted.

/// The name every placeholder function starts with.
pub const HOLE: &str = "yan_fmt_hole_";

/// `src` formatted with each line range of `tops` that holds a line of `errors` as written.
/// `hole(k)` is the source of placeholder function `k`, which must print as itself; `format`
/// reads and prints a source with no error. Each broken range is read as its placeholder, the
/// rest is formatted, and the printed placeholder is replaced by the range's original lines.
/// `None` when an error lies outside every range, a broken range shares a line with another
/// range, `src` names a placeholder or a placeholder does not print as itself.
pub fn keep_broken(
    src: &str,
    tops: &[(u32, u32)],
    errors: &[u32],
    hole: impl Fn(usize) -> String,
    format: impl FnOnce(&str) -> Option<String>,
) -> Option<String> {
    let mut broken = Vec::new();
    for &line in errors {
        let &r = tops.iter().find(|&&(a, b)| a <= line && line <= b)?;
        if !broken.contains(&r) {
            broken.push(r);
        }
    }
    broken.sort_unstable();
    let shares_a_line =
        |t: &(u32, u32)| !broken.contains(t) && broken.iter().any(|b| t.0 <= b.1 && b.0 <= t.1);
    if src.contains(HOLE) || tops.iter().any(shares_a_line) {
        return None;
    }
    let lines: Vec<&str> = src.split_inclusive('\n').collect();
    let original = |(a, b): (u32, u32)| lines.get(a as usize - 1..b as usize).map(<[_]>::concat);
    let mut held = String::new();
    let mut next = 0;
    for (k, &(a, b)) in broken.iter().enumerate() {
        held.extend(lines.get(next..a as usize - 1)?.iter().copied());
        held.push_str(&hole(k));
        next = b as usize;
    }
    held.extend(lines.get(next..)?.iter().copied());
    let mut out = format(&held)?;
    for (k, &r) in broken.iter().enumerate() {
        let h = hole(k);
        let at = out.find(&h)?;
        out.replace_range(at..at + h.len(), &original(r)?);
    }
    Some(out)
}
