//! The Yan grammar (15.2): its EBNF, token classes and lexical rules for `yan-ebnf`.

use crate::lexer::{StrKind, Tok, lex};
use yan_ebnf::{Grammar, Surface, Term, Tk};

pub fn grammar() -> Grammar {
    Grammar::of(&SURFACE)
}

static SURFACE: Surface = Surface {
    title: "Yan",
    cmd: "yn",
    path: "crates/yan-yn/grammar/yn.ebnf",
    ebnf: include_str!("../grammar/yn.ebnf"),
    notes: include_str!("../grammar/yn.notes.txt"),
    lexical: concat!("\n", include_str!("../grammar/yn.lexical.gbnf")),
    lark_lexical: concat!("\n", include_str!("../grammar/yn.lexical.lark")),
    tokens,
};

fn tokens(src: &str) -> Option<Vec<Tk>> {
    let (lexed, diags) = lex("t.yn", src);
    if diags
        .iter()
        .any(|d| d.severity == yan_diag::Severity::Error)
    {
        return None;
    }
    Some(
        lexed
            .tokens
            .iter()
            .map(|t| &t.tok)
            .take_while(|t| !matches!(t, Tok::Eof))
            .scan(false, |after_dot, t| {
                // The parser takes a reserved word after `.` as a field name (`env.var`).
                let tk = match t {
                    Tok::Kw(k) if *after_dot => Tk {
                        lit: Some((*k).to_owned()),
                        terms: vec![Term::Name],
                    },
                    _ => classify(t),
                };
                *after_dot = matches!(t, Tok::Punct("."));
                Some(tk)
            })
            .collect(),
    )
}

fn classify(tok: &Tok) -> Tk {
    let (lit, terms) = match tok {
        Tok::Name(n) => (Some(n.clone()), vec![Term::Name]),
        Tok::TypeName(n) => (Some(n.clone()), vec![Term::TypeName]),
        Tok::Kw(k) => (Some((*k).to_owned()), vec![]),
        Tok::Punct(p) => (Some((*p).to_owned()), vec![]),
        Tok::Int(_) => (None, vec![Term::Int]),
        Tok::Float(_) => (None, vec![Term::Float]),
        Tok::UnitNum { .. } => (None, vec![Term::Unit]),
        Tok::Temporal { kind, .. } => (
            None,
            vec![match kind {
                crate::lexer::TemporalKind::Date => Term::Date,
                crate::lexer::TemporalKind::Time => Term::Time,
                crate::lexer::TemporalKind::DateTime | crate::lexer::TemporalKind::Instant => {
                    Term::Instant
                }
                crate::lexer::TemporalKind::Zoned => Term::Zoned,
            }],
        ),
        Tok::Str(s) => (
            None,
            vec![match s.kind {
                StrKind::Bytes => Term::Bytes,
                StrKind::Template => Term::TStr,
                _ => Term::Str,
            }],
        ),
        Tok::Char(_) => (None, vec![Term::Char]),
        Tok::Sign(_) => (None, vec![Term::Sign]),
        Tok::SplParen => (None, vec![Term::SplParen]),
        Tok::Newline => (None, vec![Term::Newline]),
        Tok::Indent => (None, vec![Term::Indent]),
        Tok::Dedent => (None, vec![Term::Dedent]),
        Tok::Eof => (None, vec![]),
    };
    Tk { lit, terms }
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
        crate::parse("t.yn", src)
            .1
            .iter()
            .all(|d| d.severity != yan_diag::Severity::Error)
    }

    /// Rejected only by 13.2's "mixes that require parentheses" (E101), which the grammar does
    /// not encode: `x else e -1` is a grammatical fallback whose right side needs parentheses.
    fn only_mixes(src: &str) -> bool {
        let errors: Vec<_> = crate::parse("t.yn", src)
            .1
            .into_iter()
            .filter(|d| d.severity == yan_diag::Severity::Error)
            .collect();
        !errors.is_empty() && errors.iter().all(|d| d.code == "E101")
    }

    /// Rejected only because a soft keyword starts a contract line, where the grammar reads an
    /// ordinary name (see `notes`): with another name on that line the program parses. So it is
    /// with `invariant < 3`, a comparison.
    fn only_soft_keyword(src: &str) -> bool {
        let lines: Vec<&str> = src.lines().collect();
        (0..lines.len()).any(|i| {
            let (indent, line) = lines[i].split_at(lines[i].len() - lines[i].trim_start().len());
            let Some((word, rest)) = line.split_once(' ') else {
                return false;
            };
            if !["invariant", "decreases", "pre", "post", "ex"].contains(&word) {
                return false;
            }
            let named = format!("{indent}other {rest}");
            let mut lines = lines.clone();
            lines[i] = &named;
            parses(&(lines.join("\n") + "\n"))
        })
    }

    fn corpus() -> Vec<(PathBuf, String)> {
        ["yn/pass", "yn/run", "golden"]
            .iter()
            .flat_map(|d| files(d, "yn"))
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
                let toks = lex("t.yn", s).0.tokens;
                Some(format!(
                    "{} token {at}: {:?}",
                    p.display(),
                    toks.get(at).map(|t| (&t.tok, t.span.line))
                ))
            })
            .collect();
        assert!(rejected.is_empty(), "{rejected:#?}");
    }

    #[test]
    fn recognizer_accepts_trailing_commas_in_wrapped_patterns() {
        let g = grammar();
        for p in ["Record(\n        info:,\n    )", "(a, b,)", "[a, ..rest,]"] {
            let src = format!("f(x: int) -> int =\n  match x\n    {p} -> 1\n    _ -> 0\n");
            assert!(g.check_source(&src).is_ok(), "{p}");
        }
    }

    /// Token deleted, adjacent tokens swapped, or one line's indent broken, at deterministic places.
    fn mutants(src: &str, seed: usize) -> Vec<String> {
        let lines: Vec<&str> = src.lines().collect();
        let mut out = Vec::new();
        let code: Vec<usize> = (0..lines.len())
            .filter(|&i| {
                let t = lines[i].trim_start();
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
                // Interpolations are parsed by the parser, not by this grammar (see `notes`).
                if parses(&m) || only_mixes(&m) || m.contains("\\(") {
                    continue;
                }
                if !g.accepts(&m) {
                    rejected += 1;
                } else if !only_soft_keyword(&m) {
                    disagree.push(m);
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

    /// An indented block after a fallback `else` is `blockbind`'s `dblock`: a `let` value takes
    /// it, and an assignment, expression statement, `return`, arm, expression body or `ghost let`
    /// does not (15.2, R433; #2605).
    #[test]
    fn a_fallback_block_follows_only_a_let() {
        let g = grammar();
        let head = "main() uses io, rand =\n  with rand = seeded(7)\n";
        for stmt in [
            "    let s = rand.state() else\n      return\n",
            "    let s = rand.state() else e ->\n      io.print(e)\n      return\n",
            "    let Some(s) = rand.state() else\n      return\n",
        ] {
            let src = format!("{head}{stmt}");
            assert!(parses(&src), "parser rejects:\n{src}");
            assert!(g.accepts(&src), "grammar rejects:\n{src}");
        }
        for stmt in [
            "    s = rand.state() else\n      return\n",
            "    s = rand.state() else e ->\n      return\n",
            "    rand.state() else\n      return\n",
            "    return rand.state() else\n      return\n",
            "    ghost let s = rand.state() else\n      return\n",
        ] {
            let src = format!("{head}{stmt}");
            assert!(!parses(&src), "parser accepts:\n{src}");
            assert!(!g.accepts(&src), "grammar accepts:\n{src}");
        }
        let arm = "f(x: int?) -> int =\n  match x\n    _ -> x else\n      return 0\n";
        assert!(!parses(arm) && !g.accepts(arm), "{arm}");
        let body = "f(x: int?) -> int = x else\n  return 0\n";
        assert!(!parses(body) && !g.accepts(body), "{body}");
        let issue = format!("{head}    s = rand.state() else\n      return\n");
        let diags = crate::parse("t.yn", &issue).1;
        assert!(
            diags
                .iter()
                .any(|d| d.code == "E100" && d.message.contains("belongs to a `let`")),
            "{diags:?}"
        );
        let one_line = format!("{head}    s = rand.state() else return\n");
        assert!(parses(&one_line) && g.accepts(&one_line), "{one_line}");
    }

    /// `blockbind` admits `var` and a type before a fallback block, and the check after parsing
    /// refuses them: "only let and no type" (15.2, R433). `ghost` takes `bind`, which has no
    /// block. Each is E100 at the word that breaks the rule; on one line all three are fine.
    #[test]
    fn a_fallback_block_takes_only_an_untyped_let() {
        let g = grammar();
        let head = "f() -> int fail str =\n  fail \"no\"\n\ng() -> int =\n";
        for (stmt, col, word) in [
            ("  var x = f() else\n    return 1\n  x\n", 3, "`var`"),
            (
                "  let x: int = f() else\n    return 1\n  x\n",
                10,
                "no type",
            ),
            (
                "  let x: int = f() else e ->\n    return 1\n  x\n",
                10,
                "no type",
            ),
            (
                "  ghost let x = f() else\n    return 1\n  0\n",
                3,
                "`ghost`",
            ),
        ] {
            let src = format!("{head}{stmt}");
            assert_eq!(g.accepts(&src), !stmt.contains("ghost"), "grammar:\n{src}");
            let got: Vec<_> = crate::parse("t.yn", &src)
                .1
                .into_iter()
                .map(|d| (d.code, d.span.line, d.span.col, d.message))
                .collect();
            assert_eq!(got.len(), 1, "{src}\n{got:?}");
            let (code, line, c, message) = &got[0];
            assert_eq!((code.as_str(), *line, *c), ("E100", 5, col), "{src}");
            assert!(message.contains(word), "{message}");
        }
        let both = format!("{head}  var x: int = f() else\n    return 1\n  x\n");
        let got: Vec<_> = crate::parse("t.yn", &both)
            .1
            .into_iter()
            .map(|d| (d.code, d.span.line, d.span.col))
            .collect();
        assert_eq!(got, [("E100".into(), 5, 3), ("E100".into(), 5, 10)]);
        for stmt in [
            "  var x = f() else return 1\n  x\n",
            "  let x: int = f() else return 1\n  x\n",
            "  ghost let x = f() else return 1\n  0\n",
            "  let x = f() else\n    return 1\n  x\n",
        ] {
            let src = format!("{head}{stmt}");
            assert!(parses(&src) && g.accepts(&src), "{src}");
        }
    }

    /// An indented block or a `par for` as a binding's value is `blockbind`, and `ghost` takes
    /// `bind`, which has neither (15.2, R465): a syntax refusal, E100 at `ghost` (#2620), never
    /// E017's "not supported yet". Without `ghost` the same value still parses.
    #[test]
    fn a_ghost_binding_takes_no_block_or_par_for_value() {
        let g = grammar();
        let head = "f(xs: List[int]) -> int =\n";
        for (stmt, word) in [
            ("  ghost let n =\n    xs.len()\n  0\n", "indented block"),
            (
                "  ghost let ys = par for x in xs\n    x + 1\n  0\n",
                "`par for`",
            ),
        ] {
            let src = format!("{head}{stmt}");
            assert!(!g.accepts(&src), "grammar accepts:\n{src}");
            let got: Vec<_> = crate::parse("t.yn", &src)
                .1
                .into_iter()
                .map(|d| (d.code, d.span.line, d.span.col, d.message))
                .collect();
            assert_eq!(got.len(), 1, "{src}\n{got:?}");
            let (code, line, col, message) = &got[0];
            assert_eq!((code.as_str(), *line, *col), ("E100", 2, 3), "{src}");
            assert!(message.contains(word), "{message}");
            let plain = src.replace("ghost let", "let");
            assert!(parses(&plain) && g.accepts(&plain), "{plain}");
        }
        let one_line = format!("{head}  ghost let n = xs.len()\n  0\n");
        assert!(parses(&one_line) && g.accepts(&one_line), "{one_line}");
    }

    #[test]
    fn reserved_word_after_dot_is_a_field_name() {
        let src = "main() uses env =\n  v = env.var(\"X\")\n";
        assert!(parses(src));
        assert!(grammar().accepts(src));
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
}
