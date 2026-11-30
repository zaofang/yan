//! Edits to the text of `package.yag` shared by `yan add`, `yan remove` and the unused-dependency
//! lint (RFC 0133 D4).

/// The byte range of the `[...]` or `{...}` after `field=`, brackets included. `dependencies` does
/// not match inside `dev_dependencies`.
pub fn field_span(src: &str, field: &str) -> Option<(usize, usize)> {
    let mut from = 0;
    while let Some(i) = src[from..].find(field) {
        let at = from + i;
        from = at + field.len();
        if src[..at]
            .chars()
            .next_back()
            .is_some_and(|c| c.is_alphanumeric() || c == '_')
        {
            continue;
        }
        let Some(rest) = src[from..].trim_start().strip_prefix('=') else {
            continue;
        };
        let start = src.len() - rest.trim_start().len();
        let open = src[start..].chars().next()?;
        let close = match open {
            '[' => ']',
            '{' => '}',
            _ => return None,
        };
        let (mut depth, mut in_str, mut escaped) = (0, false, false);
        for (j, c) in src[start..].char_indices() {
            match c {
                _ if escaped => escaped = false,
                '\\' if in_str => escaped = true,
                '"' => in_str = !in_str,
                _ if in_str => {}
                c if c == open => depth += 1,
                c if c == close => {
                    depth -= 1;
                    if depth == 0 {
                        return Some((start, start + j + 1));
                    }
                }
                _ => {}
            }
        }
        return None;
    }
    None
}

/// `src` without the entries of `field` that `drop` selects (an entry is its text between commas,
/// trimmed: `"web": "@t/http 1.2"` or `"@t/http 1.2"`), or `None` when it selects none.
pub fn without_entry(src: &str, field: &str, drop: impl Fn(&str) -> bool) -> Option<String> {
    let (start, end) = field_span(src, field)?;
    let items: Vec<&str> = src[start + 1..end - 1]
        .split(',')
        .map(str::trim)
        .filter(|i| !i.is_empty())
        .collect();
    let kept: Vec<&str> = items.iter().copied().filter(|i| !drop(i)).collect();
    (kept.len() < items.len()).then(|| {
        format!(
            "{}{}{}{}",
            &src[..=start],
            kept.join(", "),
            &src[end - 1..end],
            &src[end..]
        )
    })
}
