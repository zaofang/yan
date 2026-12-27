//! The canonical text form of a certificate (RFC 0203 D10), for tests, forged-certificate cases
//! and dumps. One printing per certificate: the parser accepts exactly what the printer writes.
//!
//! ```text
//! cert 1
//! fn 0 {
//!   inv bb1 {
//!     %1 >= 0
//!     -%2 + len(%0) = 0
//!   }
//!   edge bb2.0 {
//!     goal 0 {
//!       combine 1 h0, 1 h9
//!       close h10
//!     }
//!   }
//!   site bb2.0 bounds {
//!     goal 0 {
//!       split %1 <= 4 {
//!         round h3
//!         close h12
//!       } else {
//!         close h11
//!       }
//!     }
//!   }
//! }
//! ```

use std::collections::BTreeMap;
use std::fmt::{self, Display, Formatter, Write};
use std::str::FromStr;

use crate::cert::{Certificate, Derivation, EdgeKey, End, FuncCert, SiteKey, SiteKind, Step};
use crate::linear::{Constraint, LinExpr, Var};
use crate::replay::MAX_SPLIT_DEPTH;

/// The version in the `cert <version>` header; a reader of another version refuses the text.
pub const VERSION: u32 = 1;

/// Why a text is not a certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    /// The 1-based line.
    pub line: usize,
    /// What is wrong there.
    pub message: String,
}

impl Display for ParseError {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for ParseError {}

impl Display for EdgeKey {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            EdgeKey::Entry => f.write_str("entry"),
            EdgeKey::Out(b, s) => write!(f, "bb{b}.{s}"),
        }
    }
}

impl Display for SiteKey {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "bb{}.{} {}", self.block, self.inst, self.kind.name())
    }
}

fn indent(f: &mut Formatter, depth: usize) -> fmt::Result {
    for _ in 0..depth {
        f.write_str("  ")?;
    }
    Ok(())
}

fn derivation(f: &mut Formatter, d: &Derivation, depth: usize) -> fmt::Result {
    for s in &d.steps {
        indent(f, depth)?;
        match s {
            Step::Combine(parts) => {
                f.write_str("combine")?;
                for (i, (k, h)) in parts.iter().enumerate() {
                    write!(f, "{} {k} h{h}", if i == 0 { "" } else { "," })?;
                }
                f.write_char('\n')?;
            }
            Step::Round(h) => writeln!(f, "round h{h}")?,
        }
    }
    indent(f, depth)?;
    match &d.end {
        End::Close(h) => writeln!(f, "close h{h}"),
        End::Split { t, c, le, gt } => {
            writeln!(f, "split {t} <= {c} {{")?;
            derivation(f, le, depth + 1)?;
            indent(f, depth)?;
            f.write_str("} else {\n")?;
            derivation(f, gt, depth + 1)?;
            indent(f, depth)?;
            f.write_str("}\n")
        }
    }
}

fn goals(f: &mut Formatter, head: &str, ds: &[Derivation]) -> fmt::Result {
    writeln!(f, "  {head} {{")?;
    for (g, d) in ds.iter().enumerate() {
        writeln!(f, "    goal {g} {{")?;
        derivation(f, d, 3)?;
        f.write_str("    }\n")?;
    }
    f.write_str("  }\n")
}

impl Display for Certificate {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        writeln!(f, "cert {VERSION}")?;
        for (id, fc) in &self.funcs {
            writeln!(f, "fn {id} {{")?;
            for (b, facts) in &fc.invariants {
                writeln!(f, "  inv bb{b} {{")?;
                for c in facts {
                    writeln!(f, "    {c}")?;
                }
                f.write_str("  }\n")?;
            }
            for (k, ds) in &fc.edges {
                goals(f, &format!("edge {k}"), ds)?;
            }
            for (k, ds) in &fc.sites {
                goals(f, &format!("site {k}"), ds)?;
            }
            f.write_str("}\n")?;
        }
        Ok(())
    }
}

type Res<T> = Result<T, ParseError>;

struct Lines<'a> {
    lines: Vec<&'a str>,
    at: usize,
}

impl<'a> Lines<'a> {
    fn err<T>(&self, message: impl Into<String>) -> Res<T> {
        Err(ParseError {
            line: self.at.max(1),
            message: message.into(),
        })
    }

    /// The next line, trimmed; an error at the end of the text.
    fn next(&mut self) -> Res<&'a str> {
        match self.lines.get(self.at) {
            Some(l) => {
                self.at += 1;
                Ok(l.trim())
            }
            None => {
                self.at = self.lines.len() + 1;
                self.err("unexpected end of text")
            }
        }
    }

    fn peek(&self) -> Option<&'a str> {
        self.lines.get(self.at).map(|l| l.trim())
    }

    fn wrap<T>(&self, r: Result<T, String>) -> Res<T> {
        r.or_else(|m| self.err(m))
    }
}

fn num<T: FromStr>(s: &str, what: &str) -> Result<T, String> {
    s.parse().map_err(|_| format!("bad {what} `{s}`"))
}

fn local(s: &str) -> Result<u32, String> {
    num(
        s.strip_prefix('%')
            .ok_or(format!("expected a local, got `{s}`"))?,
        "local",
    )
}

fn block(s: &str) -> Result<u32, String> {
    num(
        s.strip_prefix("bb")
            .ok_or(format!("expected a block, got `{s}`"))?,
        "block",
    )
}

fn hyp(s: &str) -> Result<usize, String> {
    num(
        s.strip_prefix('h')
            .ok_or(format!("expected a fact, got `{s}`"))?,
        "fact",
    )
}

fn var(s: &str) -> Result<Var, String> {
    if let Some(inner) = s.strip_prefix("len(").and_then(|r| r.strip_suffix(')')) {
        return Ok(Var::Len(local(inner)?));
    }
    if let Some(k) = s.strip_prefix('$') {
        return Ok(Var::Fresh(num(k, "variable")?));
    }
    Ok(Var::Local(local(s)?))
}

/// A magnitude, then negated if `neg`.
fn signed(mag: &str, neg: bool) -> Result<i128, String> {
    let m: u128 = num(mag, "number")?;
    let v = if neg {
        0i128.checked_sub_unsigned(m)
    } else {
        i128::try_from(m).ok()
    };
    v.ok_or(format!("`{mag}` does not fit i128"))
}

/// An expression in the printed spelling: `2*%1 - len(%0) + 3`, `-$4`, `0`.
fn expr(tokens: &[&str]) -> Result<LinExpr, String> {
    let (&first, rest) = tokens.split_first().ok_or("expected an expression")?;
    let mut items = vec![
        first
            .strip_prefix('-')
            .map_or((false, first), |t| (true, t)),
    ];
    if rest.len() % 2 != 0 {
        return Err("expected `+` or `-` between terms".into());
    }
    for pair in rest.chunks(2) {
        let neg = match pair[0] {
            "+" => false,
            "-" => true,
            t => return Err(format!("expected `+` or `-`, got `{t}`")),
        };
        items.push((neg, pair[1]));
    }
    let mut e = LinExpr::constant(0);
    for (neg, t) in items {
        let term = if t.starts_with(|c: char| c.is_ascii_digit()) && !t.contains('*') {
            LinExpr::constant(signed(t, neg)?)
        } else {
            let (k, v) = match t.split_once('*') {
                Some((k, v)) => (signed(k, neg)?, var(v)?),
                None => (if neg { -1 } else { 1 }, var(t)?),
            };
            LinExpr::new([(v, k)], 0).ok_or("coefficient overflow")?
        };
        e = e.add(&term).ok_or("coefficient overflow")?;
    }
    Ok(e)
}

fn constraint(s: &str) -> Result<Constraint, String> {
    let t: Vec<&str> = s.split_whitespace().collect();
    match t.as_slice() {
        [e @ .., op, "0"] if *op == ">=" || *op == "=" => Ok(Constraint {
            expr: expr(e)?,
            eq: *op == "=",
        }),
        _ => Err(format!("expected `<expr> >= 0` or `<expr> = 0`, got `{s}`")),
    }
}

impl FromStr for Constraint {
    type Err = String;

    fn from_str(s: &str) -> Result<Constraint, String> {
        constraint(s)
    }
}

impl FromStr for LinExpr {
    type Err = String;

    fn from_str(s: &str) -> Result<LinExpr, String> {
        expr(&s.split_whitespace().collect::<Vec<_>>())
    }
}

fn derivation_in(l: &mut Lines, depth: usize) -> Res<Derivation> {
    if depth > MAX_SPLIT_DEPTH {
        return l.err("splits nest too deep");
    }
    let mut steps = Vec::new();
    loop {
        let line = l.next()?;
        let (word, rest) = line.split_once(' ').unwrap_or((line, ""));
        match word {
            "combine" => {
                let parts = rest
                    .split(',')
                    .map(
                        |p| match p.split_whitespace().collect::<Vec<_>>().as_slice() {
                            [k, h] => Ok((
                                signed(k.trim_start_matches('-'), k.starts_with('-'))?,
                                hyp(h)?,
                            )),
                            _ => Err(format!("expected `<coefficient> h<n>`, got `{p}`")),
                        },
                    )
                    .collect::<Result<Vec<_>, String>>();
                steps.push(Step::Combine(l.wrap(parts)?));
            }
            "round" => steps.push(Step::Round(l.wrap(hyp(rest))?)),
            "close" => {
                let end = End::Close(l.wrap(hyp(rest))?);
                return Ok(Derivation { steps, end });
            }
            "split" => {
                let Some(head) = rest.strip_suffix(" {") else {
                    return l.err("expected `split <expr> <= <n> {`");
                };
                let Some((t, c)) = head.rsplit_once(" <= ") else {
                    return l.err("expected `split <expr> <= <n> {`");
                };
                let t = l.wrap(t.parse::<LinExpr>())?;
                let c = l.wrap(signed(c.trim_start_matches('-'), c.starts_with('-')))?;
                let le = derivation_in(l, depth + 1)?;
                if l.next()? != "} else {" {
                    return l.err("a split needs both branches: expected `} else {`");
                }
                let gt = derivation_in(l, depth + 1)?;
                if l.next()? != "}" {
                    return l.err("expected `}` after a split");
                }
                let end = End::Split {
                    t,
                    c,
                    le: Box::new(le),
                    gt: Box::new(gt),
                };
                return Ok(Derivation { steps, end });
            }
            _ => return l.err(format!("expected a step, got `{line}`")),
        }
    }
}

fn goals_in(l: &mut Lines) -> Res<Vec<Derivation>> {
    let mut out = Vec::new();
    loop {
        let line = l.next()?;
        if line == "}" {
            return Ok(out);
        }
        if line != format!("goal {} {{", out.len()) {
            return l.err(format!("expected `goal {} {{`, got `{line}`", out.len()));
        }
        out.push(derivation_in(l, 0)?);
        if l.next()? != "}" {
            return l.err("expected `}` after a derivation");
        }
    }
}

fn edge_key(s: &str) -> Result<EdgeKey, String> {
    if s == "entry" {
        return Ok(EdgeKey::Entry);
    }
    let (b, slot) = s.split_once('.').ok_or(format!("bad edge `{s}`"))?;
    Ok(EdgeKey::Out(block(b)?, num(slot, "slot")?))
}

fn site_key(s: &str) -> Result<SiteKey, String> {
    let (at, kind) = s.split_once(' ').ok_or(format!("bad site `{s}`"))?;
    let (b, inst) = at.split_once('.').ok_or(format!("bad site `{s}`"))?;
    Ok(SiteKey {
        block: block(b)?,
        inst: num(inst, "instruction")?,
        kind: SiteKind::from_name(kind).ok_or(format!("bad site kind `{kind}`"))?,
    })
}

/// Insert `v` at `k`, keeping keys strictly ascending as the printer writes them.
fn insert<K: Ord + Display, V>(l: &Lines, m: &mut BTreeMap<K, V>, k: K, v: V) -> Res<()> {
    if m.last_key_value().is_some_and(|(last, _)| *last >= k) {
        return l.err(format!("`{k}` is out of order or repeated"));
    }
    m.insert(k, v);
    Ok(())
}

fn func(l: &mut Lines) -> Res<FuncCert> {
    let mut fc = FuncCert::default();
    let mut section = 0;
    loop {
        let line = l.next()?;
        if line == "}" {
            return Ok(fc);
        }
        let Some(head) = line.strip_suffix(" {") else {
            return l.err(format!(
                "expected `inv`, `edge`, `site` or `}}`, got `{line}`"
            ));
        };
        let (word, rest) = head.split_once(' ').unwrap_or((head, ""));
        let order = match word {
            "inv" => 0,
            "edge" => 1,
            "site" => 2,
            _ => return l.err(format!("expected `inv`, `edge` or `site`, got `{word}`")),
        };
        if order < section {
            return l.err(format!("`{word}` after a later section"));
        }
        section = order;
        match word {
            "inv" => {
                let b = l.wrap(block(rest))?;
                let mut facts = Vec::new();
                loop {
                    let line = l.next()?;
                    if line == "}" {
                        break;
                    }
                    facts.push(l.wrap(constraint(line))?);
                }
                insert(l, &mut fc.invariants, b, facts)?;
            }
            "edge" => {
                let k = l.wrap(edge_key(rest))?;
                let ds = goals_in(l)?;
                insert(l, &mut fc.edges, k, ds)?;
            }
            _ => {
                let k = l.wrap(site_key(rest))?;
                let ds = goals_in(l)?;
                insert(l, &mut fc.sites, k, ds)?;
            }
        }
    }
}

impl Certificate {
    /// Read the canonical text of a certificate. Any other spelling of the same certificate is
    /// refused, so that print and parse are inverse.
    pub fn parse(text: &str) -> Result<Certificate, ParseError> {
        let mut l = Lines {
            lines: text.lines().collect(),
            at: 0,
        };
        if l.next()? != format!("cert {VERSION}") {
            return l.err(format!("expected the header `cert {VERSION}`"));
        }
        let mut cert = Certificate::default();
        while let Some(line) = l.peek() {
            l.next()?;
            let id = line
                .strip_prefix("fn ")
                .and_then(|r| r.strip_suffix(" {"))
                .map(|n| num::<u32>(n, "function"));
            let id = match id {
                Some(r) => l.wrap(r)?,
                None => return l.err(format!("expected `fn <id> {{`, got `{line}`")),
            };
            let fc = func(&mut l)?;
            insert(&l, &mut cert.funcs, id, fc)?;
        }
        let printed = cert.to_string();
        if let Some(n) = printed.lines().zip(text.lines()).position(|(a, b)| a != b) {
            return Err(ParseError {
                line: n + 1,
                message: format!(
                    "not the canonical spelling: expected `{}`",
                    printed.lines().nth(n).unwrap_or_default()
                ),
            });
        }
        if printed.len() != text.len() {
            return Err(ParseError {
                line: printed.lines().count() + 1,
                message: "not the canonical spelling: the text must end with one newline".into(),
            });
        }
        Ok(cert)
    }
}

impl FromStr for Certificate {
    type Err = ParseError;

    fn from_str(s: &str) -> Result<Certificate, ParseError> {
        Certificate::parse(s)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE: &str = "cert 1
fn 0 {
  inv bb1 {
    %1 >= 0
    -%2 + len(%0) = 0
  }
  inv bb3 {
    -1 >= 0
  }
  edge entry {
    goal 0 {
      close h0
    }
  }
  edge bb2.0 {
    goal 0 {
      combine 1 h0, -2 h9
      round h10
      close h11
    }
    goal 1 {
      split 2*%1 - $3 <= -170141183460469231731687303715884105728 {
        close h12
      } else {
        split len(%0) <= 0 {
          close h13
        } else {
          close h13
        }
      }
    }
  }
  site bb2.0 bounds {
    goal 0 {
      close h0
    }
  }
  site bb2.1 div_overflow {
    goal 0 {
      close h0
    }
  }
}
fn 3 {
}
";

    #[test]
    fn print_parse_round_trip() {
        let c = Certificate::parse(SAMPLE).expect("parses");
        assert_eq!(c.to_string(), SAMPLE);
        assert_eq!(c.funcs.len(), 2);
        let d = &c.funcs[&0].edges[&EdgeKey::Out(2, 0)][1];
        assert!(matches!(&d.end, End::Split { c, .. } if *c == i128::MIN));
    }

    #[test]
    fn other_spellings_are_refused() {
        for (from, to) in [
            ("    %1 >= 0", "    1*%1 >= 0"),
            ("    %1 >= 0", "    %1 + 0 >= 0"),
            ("    %1 >= 0", "    %1  >= 0"),
            ("    -%2 + len(%0) = 0", "    len(%0) - %2 = 0"),
            ("fn 3 {", "fn 03 {"),
        ] {
            let t = SAMPLE.replacen(from, to, 1);
            let e = Certificate::parse(&t).expect_err(&t);
            assert!(e.message.contains("canonical"), "{e}");
        }
        assert!(Certificate::parse(SAMPLE.trim_end()).is_err());
        assert!(Certificate::parse(&format!("{SAMPLE}\n")).is_err());
    }

    #[test]
    fn malformed_texts_are_refused_with_a_line() {
        let missing_else = SAMPLE.replacen(
            "        close h12\n      } else {\n",
            "        close h12\n      }\n      {\n",
            1,
        );
        let cases = [
            ("cert 2\n".to_string(), 1),
            (SAMPLE.replacen("goal 1 {", "goal 2 {", 1), 21),
            (missing_else, 24),
            (SAMPLE.replacen("fn 3 {", "fn 0 {", 1), 45),
            (
                SAMPLE.replacen("site bb2.1 div_overflow", "site bb2.0 bounds", 1),
                42,
            ),
            (SAMPLE.replacen("div_overflow", "overflows", 1), 38),
            (
                SAMPLE.replacen(
                    "close h0\n    }\n  }\n  edge bb2.0",
                    "\n    }\n  }\n  edge bb2.0",
                    1,
                ),
                12,
            ),
            (
                SAMPLE.replacen("combine 1 h0, -2 h9", "combine 1 h0 -2 h9", 1),
                17,
            ),
            (SAMPLE.replacen("    %1 >= 0", "    %1 > 0", 1), 4),
            (
                SAMPLE.replacen(
                    "-17014118346046923173168730371588410572",
                    "-27014118346046923173168730371588410572",
                    1,
                ),
                22,
            ),
            (SAMPLE.replacen("$3", "$x", 1), 22),
        ];
        for (t, line) in cases {
            let e = Certificate::parse(&t).expect_err(&t);
            assert_eq!(e.line, line, "{e}\n{t}");
        }
        let mut deep = String::from("cert 1\nfn 0 {\n  edge entry {\n    goal 0 {\n");
        for _ in 0..=MAX_SPLIT_DEPTH + 1 {
            deep.push_str("split %0 <= 0 {\n");
        }
        let e = Certificate::parse(&deep).expect_err("too deep");
        assert!(e.message.contains("deep"), "{e}");
    }

    /// A small deterministic generator (no dependency): random certificates print, parse back to
    /// the same value and print the same text.
    #[test]
    fn random_certificates_round_trip() {
        let mut seed: u64 = 0x2545_f491_4f6c_dd1d;
        let mut next = move |n: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % n
        };
        let coef = |r: u64, k: u64| -> i128 {
            match k % 4 {
                0 => i128::MAX - r as i128,
                1 => i128::MIN + r as i128,
                _ => r as i128 - 50,
            }
        };
        for _ in 0..300 {
            let mut terms = Vec::new();
            for _ in 0..next(4) {
                let v = match next(3) {
                    0 => Var::Local(next(9) as u32),
                    1 => Var::Len(next(9) as u32),
                    _ => Var::Fresh(next(9) as u32),
                };
                terms.push((v, coef(next(100), next(9))));
            }
            let e = LinExpr::new(terms, coef(next(100), next(9))).unwrap_or_default();
            let fact = Constraint {
                expr: e.clone(),
                eq: next(2) == 0,
            };
            let leaf = |h: u64| Derivation {
                steps: vec![Step::Round(h as usize)],
                end: End::Close(h as usize + 1),
            };
            let t = LinExpr::new(e.terms().iter().copied(), 0).unwrap();
            let end = if t.terms().is_empty() {
                End::Close(next(30) as usize)
            } else {
                End::Split {
                    t,
                    c: coef(next(100), next(9)),
                    le: Box::new(leaf(next(30))),
                    gt: Box::new(leaf(next(30))),
                }
            };
            let d = Derivation {
                steps: vec![Step::Combine(vec![(coef(next(100), next(9)), 3), (-1, 0)])],
                end,
            };
            let mut fc = FuncCert::default();
            fc.invariants.insert(next(5) as u32, vec![fact]);
            fc.edges.insert(
                EdgeKey::Out(next(5) as u32, next(3) as u32),
                vec![d.clone()],
            );
            fc.sites.insert(
                SiteKey {
                    block: next(5) as u32,
                    inst: next(5) as u32,
                    kind: SiteKind::DivZero,
                },
                vec![d.clone(), d],
            );
            let mut c = Certificate::default();
            c.funcs.insert(next(4) as u32, fc);
            let text = c.to_string();
            let back = Certificate::parse(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
            assert_eq!(back, c);
            assert_eq!(back.to_string(), text);
        }
    }
}
