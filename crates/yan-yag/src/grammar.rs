//! The Yan Agent grammar (13.2): its EBNF, token classes and lexical rules for `yan-ebnf`.

use crate::lexer::{Tok, lex};
use crate::parser::AUGOPS;
use yan_ebnf::{Grammar, Surface, Term, Tk};

pub fn grammar() -> Grammar {
    Grammar::of(&SURFACE)
}

/// 13.2 with its checks after parsing written into the rules, for the decoder: the parser checks
/// them on the tree, and a mask has to refuse a mistake as it is written. These are the mixes that
/// require parentheses (E101) and the order of `/`, `**` and keyword patterns (E100, R428).
/// The expression rules mirror the parser's checks: no `and` beside `or`, no `%` next to `*`, `/` or `//`, no
/// bitwise operator beside a comparison, arithmetic or another bitwise operator, no `-` over `**`,
/// no conditional before a fallback `else`, and no conditional, arithmetic or bitwise right side.
pub(crate) fn decoding_grammar() -> Grammar {
    Grammar::parse(&decoding_source(), &SURFACE).expect("13.2 for decoding")
}

/// As `decoding_grammar`, deriving one f-string interpolation: an expression the parser reads
/// on its own, ended as a line.
pub(crate) fn interpolation_grammar() -> Grammar {
    let src = format!("fstrexpr = expr NEWLINE ;\n{}", decoding_source());
    Grammar::parse(&src, &SURFACE).expect("an interpolation")
}

fn decoding_source() -> String {
    let mut src = SURFACE.ebnf.to_owned();
    for (rule, with) in NO_MIXES.iter().chain(&ORDER) {
        let line = src
            .lines()
            .find(|l| l.split_whitespace().next() == Some(rule))
            .unwrap_or_else(|| panic!("yag.ebnf has no rule {rule}"))
            .to_owned();
        src = src.replacen(&line, with, 1);
    }
    let args = r#"[parg {"," parg}]"#;
    assert!(
        src.contains(args),
        "yag.ebnf has no class pattern arguments"
    );
    src.replacen(args, "[parg]", 1)
}

/// At most one `/` and one `**` in a parameter list, `/` first (`params` before a `/`, `slashed`
/// after it, `packed` after the `**`), and keyword patterns after positional ones.
const ORDER: [(&str, &str); 3] = [
    (
        "params",
        r#"params = param ["," [params]] | "/" ["," [slashed]] | pack ["," [packed]] ;
slashed = param ["," [slashed]] | pack ["," [packed]] ;
packed = param ["," [packed]] ;
pack = "**" NAME ":" type ;"#,
    ),
    (
        "param",
        r#"param = ["var" | "take" | "ghost"] (NAME | "_") ":" type ["=" expr] ;"#,
    ),
    (
        "parg",
        r#"parg = pattern ["," parg] | NAME "=" pattern {"," NAME "=" pattern} ;"#,
    ),
];

const NO_MIXES: [(&str, &str); 10] = [
    (
        "fallback",
        r#"fallback = disj ["if" disj "else" cond | "else" (NAME "->" cond | fbvalue | "return" [cond] | "fail" cond | "break" | "continue")] ;
fbvalue = neg ("and" neg {"and" neg} | "or" neg {"or" neg}) | "not" neg | arith compop arith | unary ;"#,
    ),
    (
        "disj",
        r#"disj = neg ({"and" neg} | "or" neg {"or" neg}) ;"#,
    ),
    ("conj", ""),
    ("comp", r#"comp = bitor | arith compop arith ;"#),
    (
        "bitor",
        r#"bitor = arith | unary ("|" unary {"|" unary} | "^" unary {"^" unary} | "&" unary {"&" unary} | "<<" unary {"<<" unary} | ">>" unary {">>" unary}) ;"#,
    ),
    ("bitxor", ""),
    ("bitand", ""),
    ("shift", ""),
    (
        "term",
        r#"term = unary [termany] ;
termany = "%" unary [termmod] | ("*" | "/" | "//") unary [termmul] | "@" unary [termany] ;
termmod = "%" unary [termmod] | "@" unary [termany] ;
termmul = ("*" | "/" | "//") unary [termmul] | "@" unary [termany] ;"#,
    ),
    (
        "unary",
        r#"unary = "-" (("-" | "+" | "~") unary | postfix) | ("+" | "~") unary | power ;"#,
    ),
];

static SURFACE: Surface = Surface {
    title: "Yan Agent",
    cmd: "yag",
    path: "crates/yan-yag/grammar/yag.ebnf",
    ebnf: include_str!("../grammar/yag.ebnf"),
    notes: include_str!("../grammar/yag.notes.txt"),
    lexical: concat!("\n", include_str!("../grammar/yag.lexical.gbnf")),
    lark_lexical: concat!("\n", include_str!("../grammar/yag.lexical.lark")),
    tokens,
};

const RESERVED: &[&str] = &[
    "def",
    "class",
    "return",
    "if",
    "elif",
    "else",
    "for",
    "while",
    "in",
    "not",
    "and",
    "or",
    "is",
    "break",
    "continue",
    "pass",
    "lambda",
    "assert",
    "True",
    "False",
    "None",
    "as",
    "from",
    "with",
    "pub",
    "par",
    "fail",
    "become",
    "unreachable",
    "try",
    "except",
    "finally",
    "raise",
    "global",
    "nonlocal",
    "del",
    "yield",
    "async",
    "await",
];

fn is_name(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_lowercase()) && !RESERVED.contains(&s)
}

fn is_typename(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_uppercase()) && !matches!(s, "True" | "False" | "None")
}

#[derive(Clone, Copy, PartialEq)]
enum Head {
    Def,
    Loop,
    Other,
}

/// Marks the contract words that 13.1 makes keywords: those opening a line of a body's contract region
/// (the lines before its first other statement) unless `=` or an augmented assignment follows (R462).
/// A context-free rule cannot say that a name is excluded there, so the recognizer does.
#[derive(Clone, Copy)]
pub(crate) struct Contract {
    head: Option<Head>,
    last_head: Option<Head>,
    region: &'static [&'static str],
    bol: bool,
}

impl Contract {
    pub(crate) fn new() -> Contract {
        Contract {
            head: None,
            last_head: None,
            region: &[],
            bol: true,
        }
    }

    /// Whether `t` is a contract keyword, given the token after it.
    pub(crate) fn step(&mut self, t: &Tok, next: Option<&Tok>) -> bool {
        match t {
            Tok::Newline => {
                self.last_head = self.head.take();
                self.bol = true;
                return false;
            }
            Tok::Indent => {
                self.region = match self.last_head {
                    Some(Head::Def) => &["pre", "post", "ex", "decreases", "cost"],
                    Some(Head::Loop) => &["invariant", "decreases"],
                    _ => &[],
                };
                return false;
            }
            Tok::Dedent => {
                self.region = &[];
                self.bol = true;
                return false;
            }
            _ => {}
        }
        if self.head.is_none() && !matches!(t, Tok::Name(n) if n == "pub") {
            self.head = Some(match t {
                Tok::Name(n) if n == "def" || n == "lemma" => Head::Def,
                Tok::Name(n) if n == "while" || n == "for" => Head::Loop,
                _ => Head::Other,
            });
        }
        let mut keyword = false;
        if self.bol && !self.region.is_empty() {
            let word = match t {
                Tok::Name(n) => Some(n.as_str()),
                _ => None,
            };
            let assigned = matches!(next, Some(Tok::Op(o)) if *o == "=" || AUGOPS.contains(o));
            match word {
                Some(w) if self.region.contains(&w) && !assigned => keyword = true,
                _ if matches!(t, Tok::Str { .. }) && matches!(next, Some(Tok::Newline)) => {}
                _ => self.region = &[],
            }
        }
        self.bol = false;
        keyword
    }
}

fn contract_keywords(toks: &[&Tok]) -> Vec<bool> {
    let mut c = Contract::new();
    let step = |(i, t): (usize, &&Tok)| c.step(t, toks.get(i + 1).copied());
    toks.iter().enumerate().map(step).collect()
}

fn tokens(src: &str) -> Option<Vec<Tk>> {
    let lexed = lex(src);
    if lexed.fatal {
        return None;
    }
    let toks: Vec<&Tok> = lexed
        .tokens
        .iter()
        .map(|t| &t.tok)
        .take_while(|t| !matches!(t, Tok::Eof))
        .collect();
    let keyword = contract_keywords(&toks);
    Some(
        toks.iter()
            .zip(keyword)
            .map(|(t, kw)| classify(t, kw))
            .collect(),
    )
}

pub(crate) fn classify(tok: &Tok, keyword: bool) -> Tk {
    let (lit, terms) = token_class(tok, keyword);
    Tk {
        lit: lit.map(str::to_owned),
        terms: terms.into_iter().flatten().collect(),
    }
}

/// `classify` without allocating: the literal and at most two terminal classes, `Term::Name` first.
pub(crate) fn token_class(tok: &Tok, keyword: bool) -> (Option<&str>, [Option<Term>; 2]) {
    let one = |t| (None, [Some(t), None]);
    match tok {
        Tok::Op(o) => (Some(o), [None, None]),
        Tok::Name(n) => (
            Some(n),
            [
                (is_name(n) && !keyword).then_some(Term::Name),
                is_typename(n).then_some(Term::TypeName),
            ],
        ),
        Tok::Int(_) => one(Term::Int),
        Tok::Float(_) => one(Term::Float),
        Tok::Str { prefix, .. } => one(if prefix == "b" {
            Term::Bytes
        } else {
            Term::Str
        }),
        Tok::Char(_) => one(Term::Char),
        Tok::FStr { template, .. } => one(if *template { Term::TStr } else { Term::FStr }),
        Tok::Newline => one(Term::Newline),
        Tok::Indent => one(Term::Indent),
        Tok::Dedent => one(Term::Dedent),
        _ => (None, [None, None]),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::{Path, PathBuf};

    fn files(dir: &str, ext: &str) -> Vec<PathBuf> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance")
            .join(dir);
        let mut out = Vec::new();
        let mut stack = vec![root];
        while let Some(d) = stack.pop() {
            for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
                let p = e.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().is_some_and(|x| x == ext) {
                    out.push(p);
                }
            }
        }
        out.sort();
        out
    }

    fn parses(src: &str) -> bool {
        crate::parse("t.yag", src, true)
            .1
            .iter()
            .all(|d| d.severity != yan_diag::Severity::Error)
    }

    /// Rejected only by 13.2's "mixes that require parentheses" (E101), which the grammar does
    /// not encode: `x else e -1` is a grammatical fallback whose right side needs parentheses.
    fn only_mixes(src: &str) -> bool {
        let errors: Vec<_> = crate::parse("t.yag", src, true)
            .1
            .into_iter()
            .filter(|d| d.severity == yan_diag::Severity::Error)
            .collect();
        !errors.is_empty() && errors.iter().all(|d| d.code == "E101")
    }

    fn corpus() -> Vec<(PathBuf, String)> {
        ["yag/pass", "yag/run", "golden"]
            .iter()
            .flat_map(|d| files(d, "yag"))
            .map(|p| {
                let s = std::fs::read_to_string(&p).unwrap();
                (p, s)
            })
            .filter(|(_, s)| parses(s))
            .collect()
    }

    #[test]
    fn recognizer_accepts_what_the_parser_accepts() {
        let g = grammar();
        let corpus = corpus();
        assert!(corpus.len() > 20, "{} files", corpus.len());
        let rejected: Vec<_> = corpus
            .iter()
            .filter_map(|(p, s)| {
                let at = g.check_source(s).err()?;
                let toks = lex(s).tokens;
                Some(format!(
                    "{} token {at}: {:?}",
                    p.display(),
                    toks.get(at).map(|t| (&t.tok, t.span.line))
                ))
            })
            .collect();
        assert!(rejected.is_empty(), "{rejected:#?}");
    }

    /// Token deleted, adjacent tokens swapped, or one line's indent broken, at deterministic places.
    fn mutants(src: &str, seed: usize) -> Vec<String> {
        let lines: Vec<&str> = src.lines().collect();
        let mut out = Vec::new();
        // Later lines of a token that spans lines (a triple-quoted string) are its text, not code.
        let inside: std::collections::HashSet<usize> = lex(src)
            .tokens
            .iter()
            .flat_map(|t| t.span.line as usize..t.span.end_line as usize)
            .collect();
        let code: Vec<usize> = (0..lines.len())
            .filter(|&i| {
                let t = lines[i].trim_start();
                if inside.contains(&i) {
                    return false;
                }
                // Interpolations are parsed by the parser, not by this grammar's single FSTRING token.
                !t.is_empty()
                    && !t.starts_with('#')
                    && !t.starts_with('"')
                    && !t.contains("f\"")
                    && !t.contains("t\"")
            })
            .collect();
        if code.is_empty() {
            return out;
        }
        let li = code[seed % code.len()];
        let words: Vec<&str> = lines[li].split_whitespace().collect();
        let join = |l: &str| {
            let mut v = lines.clone();
            let owned = l.to_owned();
            v[li] = &owned;
            v.join("\n") + "\n"
        };
        if words.len() > 1 {
            let k = seed % words.len();
            let mut w = words.clone();
            w.remove(k);
            out.push(join(&format!(
                "{}{}",
                &lines[li][..lines[li].len() - lines[li].trim_start().len()],
                w.join(" ")
            )));
            let k = seed % (words.len() - 1);
            let mut w = words.clone();
            w.swap(k, k + 1);
            out.push(join(&format!(
                "{}{}",
                &lines[li][..lines[li].len() - lines[li].trim_start().len()],
                w.join(" ")
            )));
        }
        out.push(join(&format!("  {}", lines[li])));
        out
    }

    #[test]
    fn recognizer_rejects_mutants_the_parser_rejects() {
        let g = grammar();
        let (mut rejected, mut disagree) = (0, Vec::new());
        for (n, (_, src)) in corpus().iter().enumerate() {
            for m in mutants(src, n * 7 + 3) {
                if parses(&m) || only_mixes(&m) {
                    continue;
                }
                if g.accepts(&m) {
                    disagree.push(m);
                } else {
                    rejected += 1;
                }
            }
        }
        assert!(rejected >= 20, "{rejected} rejected");
        assert!(
            disagree.is_empty(),
            "{} accepted:\n{}",
            disagree.len(),
            disagree.join("\n---\n")
        );
    }

    #[test]
    fn structure() {
        use yan_ebnf::checks::*;
        let g = grammar();
        no_left_recursion(&g);
        gbnf_is_closed_and_reachable(&g);
        llguidance_is_closed_and_reachable(&g);
        xgrammar_differs_from_gbnf_only_in_header_and_dot(&g);
        output_is_byte_stable(&g, &grammar());
    }

    /// 13.2 `lbody`: `invariant` and `decreases` lines open a `while` or a `for` body, before its
    /// first statement (#4451).
    const LOOP_CLAUSES: &str = "\
def f(n: int) -> int:
    i = 0
    t = 0
    while i < n:
        invariant i >= 0
        invariant i <= n
        decreases n - i
        i = i + 1
    for x in range(n):
        invariant t >= 0
        decreases n - x
        t = t + x
    return t
";

    #[test]
    fn recognizer_accepts_loop_clauses() {
        assert!(parses(LOOP_CLAUSES));
        assert_eq!(grammar().check_source(LOOP_CLAUSES), Ok(()));
    }

    /// A clause after the loop's first statement, and a clause with no expression: the parser
    /// rejects both, and so must the recognizer.
    #[test]
    fn recognizer_rejects_loop_clause_mutants() {
        let g = grammar();
        let late = LOOP_CLAUSES.replace(
            "        decreases n - i\n        i = i + 1\n",
            "        i = i + 1\n        decreases n - i\n",
        );
        let bare = LOOP_CLAUSES.replace("        decreases n - x\n", "        decreases\n");
        for m in [late, bare] {
            assert_ne!(m, LOOP_CLAUSES);
            assert!(!parses(&m), "{m}");
            assert!(g.check_source(&m).is_err(), "{m}");
        }
    }

    /// `var x = e` on a local is the lenient reader's N14 (14.4), not a 13.2 statement, so the
    /// recognizer rejects it at the name after `var` (#4451).
    #[test]
    fn recognizer_rejects_var_on_a_local() {
        let src = LOOP_CLAUSES.replace("    i = 0\n", "    var i = 0\n");
        assert_eq!(grammar().check_source(&src), Err(13));
    }

    /// 13.2 `postfix` and `place`: a subscript holds a comma list, a tuple written bare, so the
    /// type `dict[str, int]` is the index of a codec call as in an annotation (#2830).
    const COMMA_INDEX: &str = "\
def main(e: dict[tuple[int, int], int]) uses io:
    d = json.parse[dict[str, int]](\"{}\") else err -> {}
    t = e[1, 2]
    e[1, 2] = 3
    io.print(f\"{len(d)} {t}\")
";

    #[test]
    fn recognizer_accepts_a_comma_list_in_a_subscript() {
        assert!(parses(COMMA_INDEX));
        assert_eq!(grammar().check_source(COMMA_INDEX), Ok(()));
    }

    /// A trailing comma or a slice in the list: the parser rejects both, and so must the
    /// recognizer.
    #[test]
    fn recognizer_rejects_comma_list_mutants() {
        let g = grammar();
        for (from, to) in [("e[1, 2]\n", "e[1, 2,]\n"), ("e[1, 2]\n", "e[1, 2:3]\n")] {
            let m = COMMA_INDEX.replacen(from, to, 1);
            assert_ne!(m, COMMA_INDEX);
            assert!(!parses(&m), "{m}");
            assert!(g.check_source(&m).is_err(), "{m}");
        }
    }
}
