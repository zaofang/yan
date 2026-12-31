//! Wrapping of printed lines past the width (spec 15.4, 18.5): inside brackets one element per
//! line with a trailing comma, and method chains with one leading `.` call per line.

use super::Work;

// Count scanned and copied bytes across all candidate layouts for a single input line.
const LAYOUT_WORK: usize = 1024 * 1024;
// Bound both mutually recursive scanners and recursive layout calls.
const MAX_NESTING: usize = 64;

/// The surface a line is written in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Style {
    /// Yan Agent: `"{x}"` in a string is an expression, and `{{` a brace.
    Agent,
    /// Yan: `"\(x)"` in a string is an expression, and a method chain may break before each call.
    Yan,
}

/// A bracket group at depth 0 of a line.
struct Group {
    open: usize,
    close: usize,
    /// Byte offsets of the commas directly inside.
    commas: Vec<usize>,
    /// A `for` directly inside: a comprehension or generator, which takes no trailing comma.
    comprehension: bool,
    /// The opener touches the text before it: a call or subscript, not a grouping.
    attached: bool,
}

struct Scan {
    groups: Vec<Group>,
    /// Byte offsets of the depth-0 dots that start a method call. `m.V(...)` is a constructor.
    calls: Vec<usize>,
}

fn cols(s: &str) -> usize {
    s.chars().count()
}

/// The end of the string literal opening at `i`, past its closing quote.
fn skip_string(b: &[u8], mut i: usize, style: Style, depth: usize) -> Option<usize> {
    if depth == MAX_NESTING {
        return None;
    }
    let q = b[i];
    let triple = b.len() >= i + 3 && b[i + 1] == q && b[i + 2] == q;
    i += if triple { 3 } else { 1 };
    while i < b.len() {
        match b[i] {
            b'\\' if style == Style::Yan && b.get(i + 1) == Some(&b'(') => {
                i = skip_hole(b, i + 1, style, depth + 1)?;
            }
            b'\\' => i += 2,
            b'{' if style == Style::Agent && q == b'"' => {
                i = match b.get(i + 1) {
                    Some(b'{') => i + 2,
                    _ => skip_hole(b, i, style, depth + 1)?,
                };
            }
            c if c == q && !triple => return Some(i + 1),
            c if c == q && b.get(i + 1) == Some(&q) && b.get(i + 2) == Some(&q) => {
                return Some(i + 3);
            }
            _ => i += 1,
        }
    }
    None
}

/// The end of the interpolation whose bracket opens at `i`, past the bracket that closes it.
fn skip_hole(b: &[u8], mut i: usize, style: Style, depth: usize) -> Option<usize> {
    if depth == MAX_NESTING {
        return None;
    }
    let (open, close) = match style {
        Style::Agent => (b'{', b'}'),
        Style::Yan => (b'(', b')'),
    };
    let mut within = 0;
    while i < b.len() {
        match b[i] {
            b'"' | b'\'' => i = skip_string(b, i, style, depth + 1)?,
            c if c == open => {
                within += 1;
                i += 1;
            }
            c if c == close => {
                within -= 1;
                i += 1;
                if within == 0 {
                    return Some(i);
                }
            }
            _ => i += 1,
        }
    }
    None
}

fn word(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c >= 0x80
}

fn scan(s: &str, style: Style) -> Option<Scan> {
    let b = s.as_bytes();
    let mut out = Scan {
        groups: Vec::new(),
        calls: Vec::new(),
    };
    let mut stack: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'"' | b'\'' => {
                i = skip_string(b, i, style, 0)?;
                continue;
            }
            b'(' | b'[' | b'{' => {
                if stack.is_empty() {
                    out.groups.push(Group {
                        open: i,
                        close: 0,
                        commas: Vec::new(),
                        comprehension: false,
                        attached: i > 0
                            && (word(b[i - 1]) || matches!(b[i - 1], b')' | b']' | b'}')),
                    });
                }
                stack.push(b[i]);
            }
            b')' | b']' | b'}' => {
                let open = stack.pop()?;
                if !matches!((open, b[i]), (b'(', b')') | (b'[', b']') | (b'{', b'}')) {
                    return None;
                }
                if stack.is_empty() {
                    out.groups.last_mut()?.close = i;
                }
            }
            b',' if stack.len() == 1 => out.groups.last_mut()?.commas.push(i),
            b'f' if stack.len() == 1
                && s[i..].starts_with("for ")
                && (i == 0 || !word(b[i - 1])) =>
            {
                out.groups.last_mut()?.comprehension = true;
            }
            b'.' if stack.is_empty()
                && i > 0
                && b[i - 1] != b'.'
                && b.get(i + 1)
                    .is_some_and(|c| c.is_ascii_lowercase() || *c == b'_') =>
            {
                let mut j = i + 1;
                while j < b.len() && word(b[j]) {
                    j += 1;
                }
                if b.get(j) == Some(&b'(') {
                    out.calls.push(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    stack.is_empty().then_some(out)
}

/// `s` as lines of (indent relative to its own, text), none over `room` columns where a bracket
/// or, in Yan, a method chain allows breaking. `step` is the continuation indent.
/// If scanning or layout work cannot safely finish, preserve the original line.
pub fn wrap(s: &str, room: usize, step: usize, style: Style) -> Vec<(usize, String)> {
    wrap_with_budget(s, room, step, style, Work(LAYOUT_WORK))
}

fn wrap_with_budget(s: &str, room: usize, step: usize, style: Style, mut work: Work) -> Layout {
    wrap_inner(s, room, step, style, &mut work, 0).unwrap_or_else(|| vec![(0, s.to_owned())])
}

type Layout = Vec<(usize, String)>;

fn wrap_inner(
    s: &str,
    room: usize,
    step: usize,
    style: Style,
    work: &mut Work,
    depth: usize,
) -> Option<Layout> {
    if depth == MAX_NESTING {
        return None;
    }
    work.spend(s.len().saturating_add(1))?;
    let plain = || Some(vec![(0, s.to_owned())]);
    if cols(s) <= room || s.contains('\n') {
        return plain();
    }
    let Some(scan) = scan(s, style) else {
        return plain();
    };
    if style == Style::Yan && scan.calls.len() >= 3 {
        let mut cuts = scan.calls;
        cuts.push(s.len());
        let mut out = wrap_inner(&s[..cuts[0]], room, step, style, work, depth + 1)?;
        for w in cuts.windows(2) {
            let part = wrap_inner(
                &s[w[0]..w[1]],
                room.saturating_sub(step),
                step,
                style,
                work,
                depth + 1,
            )?;
            out.extend(part.into_iter().map(|(n, t)| (n + step, t)));
        }
        return Some(out);
    }
    let mut best = None;
    for g in scan
        .groups
        .iter()
        .filter(|g| !s[g.open + 1..g.close].trim().is_empty())
    {
        // Each alternative copies and scores text from the whole line. Charge before
        // building it, and share the remaining work with every recursive layout.
        work.spend(s.len())?;
        let out = break_group(s, g, room, step, style, work, depth + 1)?;
        let over = out.iter().filter(|(n, t)| n + cols(t) > room).count();
        let cost = (over, out.len());
        if best.as_ref().is_none_or(|(lowest, _)| cost < *lowest) {
            best = Some((cost, out));
        }
    }
    best.map(|(_, layout)| layout).or_else(plain)
}

/// `s` with the group `g` broken, one element per line.
fn break_group(
    s: &str,
    g: &Group,
    room: usize,
    step: usize,
    style: Style,
    work: &mut Work,
    depth: usize,
) -> Option<Layout> {
    let mut bounds = vec![g.open];
    bounds.extend(&g.commas);
    bounds.push(g.close);
    let trailing_comma = !g.comprehension
        && match s.as_bytes()[g.open] {
            b'(' => g.attached || !g.commas.is_empty(),
            b'[' => !g.attached,
            _ => true,
        };
    let last = bounds.len() - 2;
    let mut out = vec![(0, s[..=g.open].to_owned())];
    for (k, w) in bounds.windows(2).enumerate() {
        let elem = s[w[0] + 1..w[1]].trim();
        if elem.is_empty() {
            continue;
        }
        let comma = if k == last && !trailing_comma {
            ""
        } else {
            ","
        };
        let text = format!("{elem}{comma}");
        let part = wrap_inner(&text, room.saturating_sub(step), step, style, work, depth)?;
        out.extend(part.into_iter().map(|(n, t)| (n + step, t)));
    }
    out.extend(wrap_inner(&s[g.close..], room, step, style, work, depth)?);
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::{MAX_NESTING, Style, Work, skip_hole, skip_string, wrap, wrap_with_budget};

    fn lines(s: &str, room: usize) -> Vec<String> {
        wrap(s, room, 4, Style::Yan)
            .into_iter()
            .map(|(n, t)| format!("{}{t}", " ".repeat(n)))
            .collect()
    }

    #[test]
    fn scanner_stops_at_the_nesting_limit() {
        let literal = br#""text""#;
        let interpolation = br#"{"text"}"#;
        assert_eq!(
            skip_string(literal, 0, Style::Agent, MAX_NESTING - 1),
            Some(literal.len())
        );
        assert_eq!(skip_string(literal, 0, Style::Agent, MAX_NESTING), None);
        assert_eq!(
            skip_hole(interpolation, 0, Style::Agent, MAX_NESTING - 2),
            Some(interpolation.len())
        );
        assert_eq!(
            skip_hole(interpolation, 0, Style::Agent, MAX_NESTING - 1),
            None
        );
    }

    #[test]
    fn layout_budget_preserves_the_whole_line() {
        let line = "Left(alpha) | Right(beta)";
        assert_eq!(lines(line, 12).len(), 3);
        assert_eq!(
            wrap_with_budget(line, 12, 4, Style::Yan, Work(90)),
            [(0, line.to_owned())]
        );
    }

    #[test]
    fn short_lines_stay() {
        assert_eq!(lines("f(a, b)", 20), ["f(a, b)"]);
    }

    #[test]
    fn call_breaks_one_argument_per_line() {
        assert_eq!(
            lines("let x = f(alpha, beta, gamma)", 20),
            ["let x = f(", "    alpha,", "    beta,", "    gamma,", ")"]
        );
    }

    #[test]
    fn grouping_takes_no_comma_and_subscript_none() {
        assert_eq!(
            lines("let x = (aaaaaaaaaa + bbbbbbbbbbb)", 20),
            ["let x = (", "    aaaaaaaaaa + bbbbbbbbbbb", ")"]
        );
        assert_eq!(
            lines("let x = xs[aaaaaaaaaa, bbbbbbbbbbb]", 20),
            ["let x = xs[", "    aaaaaaaaaa,", "    bbbbbbbbbbb", "]"]
        );
    }

    #[test]
    fn comprehension_takes_no_comma() {
        assert_eq!(
            lines("let x = sum(aaaaaaaa for aaaaaaaa in bbbbbbbbb)", 20),
            [
                "let x = sum(",
                "    aaaaaaaa for aaaaaaaa in bbbbbbbbb",
                ")"
            ]
        );
    }

    #[test]
    fn chains_break_before_each_call() {
        assert_eq!(
            lines("xs.map(f).filter(g).collect()", 20),
            ["xs", "    .map(f)", "    .filter(g)", "    .collect()"]
        );
    }

    #[test]
    fn constructors_of_a_module_are_no_chain() {
        let line = "mir.Jump(_) | mir.Panic(_) | mir.Unwind(_) -> []";
        assert!(!lines(line, 20).contains(&"mir".to_owned()));
    }

    #[test]
    fn strings_are_atoms() {
        assert_eq!(lines("f(\"a, b(\")", 5), ["f(", "    \"a, b(\",", ")"]);
    }

    /// Text inside an interpolation is part of the literal around it, in both ways of writing one.
    #[test]
    fn text_inside_an_interpolation_is_no_place_to_break() {
        for (s, style) in [
            ("f(\"a \\(\", \".join(xs)) b\", c)", Style::Yan),
            ("f(\"a {\", \".join(xs)} b\", c)", Style::Agent),
        ] {
            let got: Vec<_> = wrap(s, 12, 4, style).into_iter().map(|(_, t)| t).collect();
            let literal = format!("{},", &s[2..s.len() - 4]);
            assert_eq!(got, ["f(", &literal, "c,", ")"]);
        }
        // A brace is plain text in Yan.
        assert_eq!(wrap("f(\"{\", alpha, beta)", 12, 4, Style::Yan).len(), 5);
    }
}
