//! std.regex kernels: one builder for the stage-0 check (E545) and the runtime, so both reject
//! the same patterns, and a cache of compiled automata by pattern text.

use crate::os::HashMap;
#[allow(unused_imports)]
use crate::os::prelude::*;
use core::cell::RefCell;

use regex::RegexBuilder;
pub use regex::{Regex, escape};
use regex_automata::Input;
use regex_automata::nfa::thompson::{self, Builder, NFA, State, Transition, pikevm::PikeVM};
use regex_automata::util::{interpolate, primitives::StateID, syntax};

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

crate::os::per_thread! {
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

/// One capturing group's text in a match.
#[derive(Clone, Copy)]
pub struct Group<'s> {
    s: &'s str,
    start: usize,
    end: usize,
}

impl<'s> Group<'s> {
    pub fn start(&self) -> usize {
        self.start
    }

    pub fn end(&self) -> usize {
        self.end
    }

    pub fn as_str(&self) -> &'s str {
        &self.s[self.start..self.end]
    }
}

/// A match: the byte span of each group, group 0 the whole match.
pub struct Captures<'s> {
    s: &'s str,
    spans: Vec<Option<(usize, usize)>>,
}

impl<'s> Captures<'s> {
    pub fn get(&self, i: usize) -> Option<Group<'s>> {
        let (start, end) = (*self.spans.get(i)?)?;
        Some(Group {
            s: self.s,
            start,
            end,
        })
    }

    pub fn iter(&self) -> impl Iterator<Item = Option<Group<'s>>> + '_ {
        (0..self.spans.len()).map(|i| self.get(i))
    }

    /// `repl`, in the crate's syntax (`replacement`), with each group in place.
    fn expand(&self, re: &Regex, repl: &str, dst: &mut String) {
        interpolate::string(
            repl,
            |i, dst| dst.push_str(self.get(i).map_or("", |g| g.as_str())),
            |name| re.capture_names().position(|n| n == Some(name)),
            dst,
        );
    }
}

/// The groups of `c`, a match of a regex in `s`.
pub fn captures<'s>(s: &'s str, c: &regex::Captures<'s>) -> Captures<'s> {
    let spans = c.iter().map(|g| g.map(|g| (g.start(), g.end()))).collect();
    Captures { s, spans }
}

crate::os::per_thread! {
    static NONEMPTY: RefCell<HashMap<String, PikeVM>> = RefCell::new(HashMap::new());
}

/// `nfa` with a flag, false until a byte is read: a match state reached with the flag false fails.
/// Each state keeps its place among its alternatives, so the automaton prefers the paths `nfa`
/// prefers, but for those that match the empty string.
fn nonempty_nfa(nfa: &NFA) -> NFA {
    let n = nfa.states().len();
    let mut b = Builder::new();
    b.set_utf8(nfa.is_utf8());
    b.set_look_matcher(nfa.look_matcher().clone());
    b.start_pattern().expect("one pattern");
    let entry: Vec<StateID> = (0..2 * n).map(|_| b.add_empty().expect("size")).collect();
    let at = |id: StateID, read: bool| entry[2 * id.as_usize() + usize::from(read)];
    let info = nfa.group_info();
    for (i, state) in nfa.states().iter().enumerate() {
        for read in [false, true] {
            let range = |t: &Transition| Transition {
                start: t.start,
                end: t.end,
                next: at(t.next, true),
            };
            let id = match state {
                State::ByteRange { trans } => b.add_range(range(trans)),
                State::Sparse(t) => b.add_sparse(t.transitions.iter().map(range).collect()),
                State::Dense(t) => {
                    let mut ts: Vec<Transition> = Vec::new();
                    for (byte, &next) in t.transitions.iter().enumerate() {
                        if next == StateID::ZERO {
                            continue;
                        }
                        let byte = byte as u8;
                        match ts.last_mut() {
                            Some(l) if l.next == at(next, true) && l.end + 1 == byte => {
                                l.end = byte
                            }
                            _ => ts.push(Transition {
                                start: byte,
                                end: byte,
                                next: at(next, true),
                            }),
                        }
                    }
                    b.add_sparse(ts)
                }
                State::Look { look, next } => b.add_look(at(*next, read), *look),
                State::Union { alternates } => {
                    b.add_union(alternates.iter().map(|&a| at(a, read)).collect())
                }
                State::BinaryUnion { alt1, alt2 } => {
                    b.add_union(vec![at(*alt1, read), at(*alt2, read)])
                }
                State::Capture {
                    next,
                    pattern_id,
                    group_index,
                    slot,
                } => {
                    let next = at(*next, read);
                    if slot.as_usize() % 2 == 0 {
                        let name = info
                            .to_name(*pattern_id, group_index.as_usize())
                            .map(Into::into);
                        b.add_capture_start(next, group_index.as_u32(), name)
                    } else {
                        b.add_capture_end(next, group_index.as_u32())
                    }
                }
                State::Fail => b.add_fail(),
                State::Match { .. } if read => b.add_match(),
                State::Match { .. } => b.add_fail(),
            }
            .expect("size");
            b.patch(at(StateID::new(i).expect("state"), read), id)
                .expect("size");
        }
    }
    let start = at(nfa.start_anchored(), false);
    b.finish_pattern(start).expect("one pattern");
    b.build(start, start).expect("built from a valid automaton")
}

/// The highest-priority nonempty match of `re` that starts at `at`, if any.
fn nonempty_at<'s>(re: &Regex, s: &'s str, at: usize) -> Option<Captures<'s>> {
    NONEMPTY.with(|c| {
        let mut c = c.borrow_mut();
        let vm = c.entry(re.as_str().to_owned()).or_insert_with(|| {
            let nfa = thompson::Compiler::new()
                .syntax(syntax::Config::new())
                .configure(thompson::Config::new().nfa_size_limit(Some(SIZE_LIMIT)))
                .build(re.as_str())
                .expect("checked by compile");
            PikeVM::new_from_nfa(nonempty_nfa(&nfa)).expect("built")
        });
        let mut caps = vm.create_captures();
        let input = Input::new(s)
            .range(at..)
            .anchored(regex_automata::Anchored::Yes);
        vm.search(&mut vm.create_cache(), &input, &mut caps);
        caps.is_match().then(|| Captures {
            s,
            spans: caps.iter().map(|g| g.map(|g| (g.start, g.end))).collect(),
        })
    })
}

/// Every match of `re` in `s`, left to right, as Python's `finditer` from 3.7: an empty match
/// right after a nonempty one is kept (`find_iter` skips it), and after an empty match the next
/// one is the first nonempty match at the same place, or the next match further on (R1468).
pub fn matches<'s>(re: &Regex, s: &'s str) -> Vec<Captures<'s>> {
    let mut out = Vec::new();
    let (mut at, mut after_empty) = (0, false);
    while at <= s.len() {
        let Some(c) = re.captures_at(s, at) else {
            break;
        };
        let m = c.get(0).expect("group 0");
        let c = if after_empty && m.is_empty() && m.start() == at {
            match nonempty_at(re, s, at) {
                Some(c) => c,
                None => {
                    at += s[at..].chars().next().map_or(1, char::len_utf8);
                    after_empty = false;
                    continue;
                }
            }
        } else {
            captures(s, &c)
        };
        let (start, end) = c.spans[0].expect("group 0");
        (at, after_empty) = (end, start == end);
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
        c.expand(re, &repl, &mut out);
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
        let found: Vec<_> = ms.iter().map(|c| c.get(0).unwrap().as_str()).collect();
        assert_eq!(found, ["", "aa", "", ""]);
        let all = |s| matches(&re, s).len();
        assert_eq!((all("a"), all(""), all("é")), (2, 1, 2));
        let x = compiled("x*", Anchor::None);
        assert_eq!(split(&x, "axbc"), ["", "a", "", "b", "c", ""]);
        assert_eq!(sub(&x, "-", "abxd"), "-a-b--d-");
    }

    /// CPython 3.13: after an empty match, the nonempty match a pattern prefers less at the same
    /// place is taken (R1468): `re.findall`, `re.sub` and `re.split` of `a*?` and `|a` on "aa",
    /// `(|a)(b?)` on "ab", `\b|x` on "x x" and `(?:|é)` on "éé".
    #[test]
    fn after_an_empty_match_a_nonempty_one_at_the_same_place_is_taken() {
        let spans = |p, s| {
            let re = compiled(p, Anchor::None);
            matches(&re, s)
                .iter()
                .map(|c| {
                    let g = c.get(0).unwrap();
                    (g.start(), g.end())
                })
                .collect::<Vec<_>>()
        };
        let aa = [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)];
        assert_eq!(spans("a*?", "aa"), aa);
        assert_eq!(spans("|a", "aa"), aa);
        assert_eq!(
            spans("(?:|é)", "éé"),
            [(0, 0), (0, 2), (2, 2), (2, 4), (4, 4)]
        );
        assert_eq!(
            spans(r"\b|x", "x x"),
            [(0, 0), (0, 1), (1, 1), (2, 2), (2, 3), (3, 3)]
        );
        assert_eq!(
            spans("a??", "aba"),
            [(0, 0), (0, 1), (1, 1), (2, 2), (2, 3), (3, 3)]
        );
        let re = compiled("(|a)(b?)", Anchor::None);
        let groups: Vec<Vec<_>> = matches(&re, "ab")
            .iter()
            .map(|c| c.iter().map(|g| g.unwrap().as_str()).collect())
            .collect();
        assert_eq!(groups, [["", "", ""], ["ab", "a", "b"], ["", "", ""]]);
        assert_eq!(split(&re, "ab"), ["", "", "", "", "a", "b", "", "", "", ""]);
        assert_eq!(sub(&compiled("a??", Anchor::None), "-", "aba"), "---b---");
        assert_eq!(
            sub(&compiled("(?P<x>|a)", Anchor::None), r"<\g<x>>", "aa"),
            "<><a><><a><>"
        );
    }

    #[test]
    fn python_replacements() {
        assert_eq!(replacement(r"\2-\g<y> $\\"), "${2}-${y} $$\\");
    }
}
