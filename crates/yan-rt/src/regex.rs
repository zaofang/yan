//! std.regex kernels: one builder for the stage-0 check (E545) and the runtime, so both reject
//! the same patterns, and a cache of compiled automata by pattern text.

use std::cell::RefCell;
use std::collections::HashMap;

use regex::RegexBuilder;
pub use regex::{Captures, Regex, escape};

/// The most a compiled automaton may take (D5).
pub const SIZE_LIMIT: usize = 1 << 20;

/// Compile `pattern`; `Err` is the reason it is rejected.
pub fn build(pattern: &str) -> Result<Regex, String> {
    RegexBuilder::new(pattern)
        .size_limit(SIZE_LIMIT)
        .build()
        .map_err(|e| match e {
            regex::Error::CompiledTooBig(_) => "too large".to_owned(),
            e => {
                let last = e
                    .to_string()
                    .lines()
                    .last()
                    .unwrap_or_default()
                    .trim()
                    .to_owned();
                last.strip_prefix("error: ").unwrap_or(&last).to_owned()
            }
        })
}

/// Python's replacement syntax (`\1`, `\g<name>`, `\\`) in the crate's (`${1}`, `${name}`, `$$`).
pub fn replacement(repl: &str) -> String {
    let mut out = String::new();
    let mut cs = repl.chars().peekable();
    while let Some(c) = cs.next() {
        match c {
            '$' => out.push_str("$$"),
            '\\' => match cs.peek().copied() {
                Some(d) if d.is_ascii_digit() => {
                    let mut n = String::new();
                    while let Some(d) = cs.peek().copied().filter(char::is_ascii_digit) {
                        n.push(d);
                        cs.next();
                    }
                    out.push_str(&format!("${{{n}}}"));
                }
                Some('g') => {
                    cs.next();
                    let name: String = cs.by_ref().skip(1).take_while(|&c| c != '>').collect();
                    out.push_str(&format!("${{{name}}}"));
                }
                Some('\\') => {
                    cs.next();
                    out.push('\\');
                }
                Some('n') => {
                    cs.next();
                    out.push('\n');
                }
                _ => out.push('\\'),
            },
            c => out.push(c),
        }
    }
    out
}

#[derive(Clone, Copy)]
pub enum Anchor {
    None,
    Start,
    Both,
}

thread_local! {
    static CACHE: RefCell<HashMap<String, Regex>> = RefCell::new(HashMap::new());
}

/// `pattern`, which `build` accepted when its `Regex` was made, anchored as `a`.
pub fn compiled(pattern: &str, a: Anchor) -> Regex {
    let p = match a {
        Anchor::None => pattern.to_owned(),
        Anchor::Start => format!(r"\A(?:{pattern})"),
        Anchor::Both => format!(r"\A(?:{pattern})\z"),
    };
    CACHE.with(|c| {
        c.borrow_mut()
            .entry(p.clone())
            .or_insert_with(|| build(&p).expect("checked by compile"))
            .clone()
    })
}

/// The capturing groups of `re`, named ones included, as Python's `re.compile(p).groups` counts
/// them: group 0, the whole match, is not one.
pub fn groups(re: &Regex) -> usize {
    re.captures_len() - 1
}

/// Every match of `re` in `s`, left to right, as Python's `finditer` from 3.7: an empty match
/// right after a nonempty one is kept (`find_iter` skips it), and after an empty match the next
/// one starts further on. Where the pattern prefers an empty match to a nonempty one at the same
/// place (`a*?`, `|a`), Python takes the nonempty one there instead.
pub fn matches<'s>(re: &Regex, s: &'s str) -> Vec<Captures<'s>> {
    let mut out = Vec::new();
    let (mut at, mut after_empty) = (0, false);
    while at <= s.len() {
        let Some(c) = re.captures_at(s, at) else {
            break;
        };
        let m = c.get(0).expect("group 0");
        if after_empty && m.is_empty() && m.start() == at {
            at += s[at..].chars().next().map_or(1, char::len_utf8);
            after_empty = false;
            continue;
        }
        (at, after_empty) = (m.end(), m.is_empty());
        out.push(c);
    }
    out
}

/// As Python: captured groups are kept between the pieces, "" for one that did not take part.
pub fn split<'s>(re: &Regex, s: &'s str) -> Vec<&'s str> {
    let mut out = Vec::new();
    let mut last = 0;
    for c in matches(re, s) {
        let m = c.get(0).expect("group 0");
        out.push(&s[last..m.start()]);
        out.extend(c.iter().skip(1).map(|g| g.map_or("", |g| g.as_str())));
        last = m.end();
    }
    out.push(&s[last..]);
    out
}

/// Every match of `re` in `s` replaced by `repl` in Python's syntax.
pub fn sub(re: &Regex, repl: &str, s: &str) -> String {
    let repl = replacement(repl);
    let mut out = String::new();
    let mut last = 0;
    for c in matches(re, s) {
        let m = c.get(0).expect("group 0");
        out.push_str(&s[last..m.start()]);
        c.expand(&repl, &mut out);
        last = m.end();
    }
    out.push_str(&s[last..]);
    out
}

/// Converts nondecreasing byte offsets to character offsets in a single pass.
pub struct CharOffsets<'a> {
    subject: &'a str,
    byte: usize,
    chars: usize,
}

impl<'a> CharOffsets<'a> {
    pub fn new(subject: &'a str) -> Self {
        Self {
            subject,
            byte: 0,
            chars: 0,
        }
    }

    pub fn at(&mut self, byte: usize) -> usize {
        self.chars += self.subject[self.byte..byte].chars().count();
        self.byte = byte;
        self.chars
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn advances_over_unicode_gaps_and_empty_matches() {
        let mut offsets = CharOffsets::new("aé🦀z");
        assert_eq!(
            [0, 1, 3, 3, 7, 8].map(|b| offsets.at(b)),
            [0, 1, 2, 2, 3, 4]
        );
    }

    #[test]
    fn rejects_what_linear_time_cannot_do() {
        assert!(build(r"(a)\1").is_err());
        assert!(build(r"(?=a)").is_err());
        assert!(build("(").is_err());
        assert!(build(r"(?P<y>\d+)-(\d+)").is_ok());
    }

    #[test]
    fn split_keeps_groups() {
        let re = compiled(r"(-)|,", Anchor::None);
        assert_eq!(split(&re, "a-b,c"), ["a", "-", "b", "", "c"]);
    }

    /// CPython 3.12: `re.findall("a*", "baac")`, `re.split("x*", "axbc")` and
    /// `re.sub("x*", "-", "abxd")`.
    #[test]
    fn an_empty_match_after_a_nonempty_one_is_kept() {
        let re = compiled("a*", Anchor::None);
        let ms = matches(&re, "baac");
        let found: Vec<_> = ms.iter().map(|c| &c[0]).collect();
        assert_eq!(found, ["", "aa", "", ""]);
        let all = |s| matches(&re, s).len();
        assert_eq!((all("a"), all(""), all("é")), (2, 1, 2));
        let x = compiled("x*", Anchor::None);
        assert_eq!(split(&x, "axbc"), ["", "a", "", "b", "c", ""]);
        assert_eq!(sub(&x, "-", "abxd"), "-a-b--d-");
    }

    #[test]
    fn python_replacements() {
        assert_eq!(replacement(r"\2-\g<y> $\\"), "${2}-${y} $$\\");
    }
}
