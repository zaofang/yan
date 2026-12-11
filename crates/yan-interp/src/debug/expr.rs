//! Debugger expressions (R306): a pure fragment of Yan Agent expressions evaluated over recorded
//! values. Evaluation reads the frame's variables and nothing else; it calls no program function
//! and binds no capability, so it cannot change the run it inspects.
//!
//! ```text
//! expr    = or
//! or      = and ("or" and)*
//! and     = not ("and" not)*
//! not     = "not" not | cmp
//! cmp     = sum (("==" | "!=" | "<" | "<=" | ">" | ">=") sum)?
//! sum     = product (("+" | "-") product)*
//! product = unary (("*" | "/" | "//" | "%") unary)*
//! unary   = "-" unary | postfix
//! postfix = primary ("." name | "." int | "[" expr "]")*
//! primary = int | float | string | True | False | None | name | "len(" expr ")" | "(" expr ")"
//! ```

use std::rc::Rc;

use crate::{Key, Value};
use yan_core::escape::{BadEscape, Escaped, Surface, escape};

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Expr {
    Lit(Value),
    Name(String),
    Field(Box<Expr>, String),
    Index(Box<Expr>, Box<Expr>),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Len(Box<Expr>),
    Bin(&'static str, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Int(i128),
    Float(f64),
    Str(String),
    Name(String),
    Sym(&'static str),
}

const SYMS: [&str; 18] = [
    "==", "!=", "<=", ">=", "//", "<", ">", "+", "-", "*", "/", "%", ".", "[", "]", "(", ")", ",",
];

fn lex(s: &str) -> Result<Vec<Tok>, String> {
    let cs: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut out = Vec::new();
    while i < cs.len() {
        let c = cs[i];
        if c.is_whitespace() {
            i += 1;
        } else if c.is_ascii_digit() {
            let start = i;
            while i < cs.len() && (cs[i].is_ascii_digit() || cs[i] == '_') {
                i += 1;
            }
            let float = i + 1 < cs.len() && cs[i] == '.' && cs[i + 1].is_ascii_digit();
            if float {
                i += 1;
                while i < cs.len() && cs[i].is_ascii_digit() {
                    i += 1;
                }
            }
            let text: String = cs[start..i].iter().filter(|c| **c != '_').collect();
            out.push(if float {
                Tok::Float(text.parse().map_err(|_| format!("bad number `{text}`"))?)
            } else {
                Tok::Int(text.parse().map_err(|_| format!("bad number `{text}`"))?)
            });
        } else if c.is_alphabetic() || c == '_' {
            let start = i;
            while i < cs.len() && (cs[i].is_alphanumeric() || cs[i] == '_') {
                i += 1;
            }
            out.push(Tok::Name(cs[start..i].iter().collect()));
        } else if c == '"' || c == '\'' {
            let mut text = String::new();
            i += 1;
            loop {
                match cs.get(i) {
                    None => return Err("unterminated string".into()),
                    Some(&q) if q == c => break,
                    Some('\\') => {
                        // The escapes of a Yan Agent string (13.1); a backslash before the line
                        // end cannot occur in one line.
                        let rest: String = cs[i + 1..].iter().collect();
                        if rest.is_empty() {
                            return Err("unterminated string".into());
                        }
                        let len = match escape(&rest, Surface::Agent, false) {
                            Ok((Escaped::Char(e), len)) => {
                                text.push(e);
                                len
                            }
                            Ok((Escaped::Continuation, len)) => len,
                            Err(BadEscape::Truncated) => return Err("unterminated string".into()),
                            Err(e) => return Err(e.message(&rest)),
                        };
                        i += 1 + rest[..len].chars().count();
                        continue;
                    }
                    Some(&ch) => text.push(ch),
                }
                i += 1;
            }
            i += 1;
            out.push(Tok::Str(text));
        } else {
            let rest: String = cs[i..].iter().take(2).collect();
            match SYMS.iter().find(|s| rest.starts_with(**s)) {
                Some(s) => {
                    out.push(Tok::Sym(s));
                    i += s.len();
                }
                None => return Err(format!("unexpected `{c}`")),
            }
        }
    }
    Ok(out)
}

struct Parser {
    toks: Vec<Tok>,
    at: usize,
    depth: usize,
}

const MAX_NESTING: usize = 128;

impl Parser {
    fn nested(&mut self, f: fn(&mut Self) -> Result<Expr, String>) -> Result<Expr, String> {
        check_nesting(self.depth + 1)?;
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
    }

    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.at)
    }

    fn eat(&mut self, s: &str) -> bool {
        let hit = match self.peek() {
            Some(Tok::Sym(x)) => *x == s,
            Some(Tok::Name(x)) => x == s,
            _ => false,
        };
        if hit {
            self.at += 1;
        }
        hit
    }

    fn expect(&mut self, s: &str) -> Result<(), String> {
        if self.eat(s) {
            Ok(())
        } else {
            Err(format!("expected `{s}`"))
        }
    }

    fn or(&mut self) -> Result<Expr, String> {
        let mut e = self.and()?;
        let mut chain = self.depth;
        while self.eat("or") {
            chain += 1;
            check_nesting(chain)?;
            e = Expr::Bin("or", Box::new(e), Box::new(self.and()?));
        }
        Ok(e)
    }

    fn and(&mut self) -> Result<Expr, String> {
        let mut e = self.not()?;
        let mut chain = self.depth;
        while self.eat("and") {
            chain += 1;
            check_nesting(chain)?;
            e = Expr::Bin("and", Box::new(e), Box::new(self.not()?));
        }
        Ok(e)
    }

    fn not(&mut self) -> Result<Expr, String> {
        if self.eat("not") {
            return Ok(Expr::Not(Box::new(self.nested(Self::not)?)));
        }
        self.cmp()
    }

    fn cmp(&mut self) -> Result<Expr, String> {
        let e = self.sum()?;
        for op in ["==", "!=", "<=", ">=", "<", ">"] {
            if self.eat(op) {
                return Ok(Expr::Bin(op, Box::new(e), Box::new(self.sum()?)));
            }
        }
        Ok(e)
    }

    fn sum(&mut self) -> Result<Expr, String> {
        let mut e = self.product()?;
        let mut chain = self.depth;
        loop {
            let op = if self.eat("+") {
                "+"
            } else if self.eat("-") {
                "-"
            } else {
                return Ok(e);
            };
            chain += 1;
            check_nesting(chain)?;
            e = Expr::Bin(op, Box::new(e), Box::new(self.product()?));
        }
    }

    fn product(&mut self) -> Result<Expr, String> {
        let mut e = self.unary()?;
        let mut chain = self.depth;
        loop {
            let op = ["*", "//", "/", "%"].into_iter().find(|op| self.eat(op));
            let Some(op) = op else { return Ok(e) };
            chain += 1;
            check_nesting(chain)?;
            e = Expr::Bin(op, Box::new(e), Box::new(self.unary()?));
        }
    }

    fn unary(&mut self) -> Result<Expr, String> {
        if self.eat("-") {
            return Ok(Expr::Neg(Box::new(self.nested(Self::unary)?)));
        }
        self.postfix()
    }

    fn postfix(&mut self) -> Result<Expr, String> {
        let mut e = self.primary()?;
        let mut chain = self.depth;
        loop {
            chain += 1;
            check_nesting(chain)?;
            if self.eat(".") {
                match self.toks.get(self.at).cloned() {
                    Some(Tok::Name(n)) => e = Expr::Field(Box::new(e), n),
                    Some(Tok::Int(i)) => e = Expr::Field(Box::new(e), i.to_string()),
                    _ => return Err("expected a field after `.`".into()),
                }
                self.at += 1;
            } else if self.eat("[") {
                let i = self.nested(Self::or)?;
                self.expect("]")?;
                e = Expr::Index(Box::new(e), Box::new(i));
            } else {
                return Ok(e);
            }
        }
    }

    fn primary(&mut self) -> Result<Expr, String> {
        let t = self.toks.get(self.at).cloned();
        self.at += 1;
        Ok(match t {
            Some(Tok::Int(i)) => Expr::Lit(Value::Int(i)),
            Some(Tok::Float(f)) => Expr::Lit(Value::Float(f)),
            Some(Tok::Str(s)) => Expr::Lit(Value::Str(s.into())),
            Some(Tok::Name(n)) => match n.as_str() {
                "True" | "true" => Expr::Lit(Value::Bool(true)),
                "False" | "false" => Expr::Lit(Value::Bool(false)),
                "None" => Expr::Lit(Value::Unit),
                _ if self.eat("(") => {
                    if n != "len" {
                        return Err(format!(
                            "not supported yet: calling `{n}` in a debugger expression; only `len` is evaluated (R306)"
                        ));
                    }
                    let a = self.nested(Self::or)?;
                    self.expect(")")?;
                    Expr::Len(Box::new(a))
                }
                _ => Expr::Name(n),
            },
            Some(Tok::Sym("(")) => {
                let e = self.nested(Self::or)?;
                self.expect(")")?;
                e
            }
            Some(t) => return Err(format!("unexpected {t:?}")),
            None => return Err("expected an expression".into()),
        })
    }
}

fn check_nesting(depth: usize) -> Result<(), String> {
    if depth > MAX_NESTING {
        return Err("debugger expression nesting limit exceeded".into());
    }
    Ok(())
}

/// A bound on the heap `parse` holds for a source of `len` bytes, to charge before parsing.
/// Each token and each node takes at least one source byte, so per byte: its char, a token
/// slot (twice over for the buffer's growth), a boxed node, the text a token, a node, a
/// literal and an escape's lookahead copy hold, and a share of a literal's `Rc` header (a
/// literal spans at least its two quotes).
pub(super) fn parse_bytes(len: usize) -> usize {
    let per = std::mem::size_of::<char>()
        + 2 * std::mem::size_of::<Tok>()
        + std::mem::size_of::<Expr>()
        + 4
        + std::mem::size_of::<usize>();
    len.saturating_mul(per)
}

/// Parse a debugger expression.
pub(crate) fn parse(s: &str) -> Result<Expr, String> {
    let mut p = Parser {
        toks: lex(s)?,
        at: 0,
        depth: 0,
    };
    let e = p.or()?;
    match p.peek() {
        None => Ok(e),
        Some(t) => Err(format!("unexpected {t:?} after the expression")),
    }
}

/// The variables `e` reads, each once, in order.
pub(crate) fn names(e: &Expr, out: &mut Vec<String>) {
    match e {
        Expr::Lit(_) => {}
        Expr::Name(n) => {
            if !out.contains(n) {
                out.push(n.clone());
            }
        }
        Expr::Field(a, _) | Expr::Neg(a) | Expr::Not(a) | Expr::Len(a) => names(a, out),
        Expr::Index(a, b) | Expr::Bin(_, a, b) => {
            names(a, out);
            names(b, out);
        }
    }
}

pub(super) const HEAP_LIMIT: &str = "the debugger query exceeded its heap allowance";

pub(super) fn charge(left: &mut usize, n: usize) -> Result<(), String> {
    crate::value_storage::take(left, n, 1).map_err(|_| HEAP_LIMIT.to_owned())
}

fn copy(v: &Value, left: &mut usize) -> Result<Value, String> {
    crate::value_storage::value(v, left, false).map_err(|_| HEAP_LIMIT.to_owned())?;
    Ok(v.clone())
}

/// Evaluate `e`, reading variables through `var`.
pub(crate) fn eval<'a>(
    e: &Expr,
    var: &dyn Fn(&str) -> Option<&'a Value>,
    left: &mut usize,
) -> Result<Value, String> {
    Ok(match e {
        Expr::Lit(v) => copy(v, left)?,
        Expr::Name(n) => copy(
            var(n).ok_or_else(|| format!("`{n}` has no value here"))?,
            left,
        )?,
        Expr::Field(a, f) => {
            let v = eval(a, var, left)?;
            if matches!(v, Value::Secret(_)) {
                charge(left, 32)?;
                Value::Str("***".into())
            } else {
                copy(field(&v, f).ok_or_else(|| format!("no field `{f}`"))?, left)?
            }
        }
        Expr::Index(a, i) => index(&eval(a, var, left)?, &eval(i, var, left)?, left)?,
        Expr::Neg(a) => match eval(a, var, left)? {
            Value::Int(n) => Value::Int(n.checked_neg().ok_or("overflow")?),
            Value::Float(x) => Value::Float(-x),
            Value::F32(x) => Value::F32(-x),
            v => return Err(format!("cannot negate {}", kind(&v))),
        },
        Expr::Not(a) => match eval(a, var, left)? {
            Value::Bool(b) => Value::Bool(!b),
            v => return Err(format!("`not` of {}", kind(&v))),
        },
        Expr::Len(a) => Value::Int(match eval(a, var, left)? {
            Value::List(xs) | Value::Tuple(xs) => xs.len(),
            Value::Str(s) => s.chars().count(),
            Value::Dict(d) => d.len(),
            Value::Set(s) => s.len(),
            Value::Deque(d, _) => d.len(),
            Value::Bytes(b) => b.len(),
            Value::ByteArray(b) => b.len(),
            v => return Err(format!("`len` of {}", kind(&v))),
        } as i128),
        Expr::Bin(op @ ("and" | "or"), a, b) => {
            let Value::Bool(x) = eval(a, var, left)? else {
                return Err(format!("`{op}` of a value that is not a bool"));
            };
            if (*op == "and") != x {
                return Ok(Value::Bool(x));
            }
            match eval(b, var, left)? {
                Value::Bool(y) => Value::Bool(y),
                _ => return Err(format!("`{op}` of a value that is not a bool")),
            }
        }
        Expr::Bin(op, a, b) => binary(op, eval(a, var, left)?, eval(b, var, left)?, left)?,
    })
}

fn kind(v: &Value) -> &'static str {
    match v {
        Value::Int(_) => "an int",
        Value::Float(_) => "a float",
        Value::F32(_) => "a float32",
        Value::U128(_) => "a uint128",
        Value::Bool(_) => "a bool",
        Value::Str(_) => "a str",
        Value::List(_) => "a list",
        Value::Data { .. } => "a record",
        _ => "this value",
    }
}

fn field<'a>(v: &'a Value, f: &str) -> Option<&'a Value> {
    match v {
        Value::Data { fields, .. } => fields.iter().find(|(n, _)| &**n == f).map(|(_, v)| v),
        Value::Tuple(xs) => xs.get(f.parse::<usize>().ok()?),
        _ => None,
    }
}

fn index(v: &Value, i: &Value, left: &mut usize) -> Result<Value, String> {
    let at = |len: usize| -> Result<usize, String> {
        let Value::Int(n) = i else {
            return Err("an index that is not an int".into());
        };
        let k = if *n < 0 { *n + len as i128 } else { *n };
        usize::try_from(k)
            .ok()
            .filter(|k| *k < len)
            .ok_or_else(|| format!("index {n} is out of range for length {len}"))
    };
    Ok(match v {
        Value::List(xs) | Value::Tuple(xs) => copy(&xs[at(xs.len())?], left)?,
        Value::Str(s) => {
            let i = at(s.chars().count())?;
            Value::Char(s.chars().nth(i).expect("checked index"))
        }
        Value::Dict(d) => {
            let key = Key(copy(i, left)?);
            copy(d.get(&key).ok_or("no such key")?, left)?
        }
        v => return Err(format!("cannot index {}", kind(v))),
    })
}

fn binary(op: &str, a: Value, b: Value, left: &mut usize) -> Result<Value, String> {
    use Value::*;
    let float = |v: &Value| match v {
        Int(n) => Some(*n as f64),
        Float(x) => Some(*x),
        F32(x) => Some(f64::from(*x)),
        _ => None,
    };
    let ord = |o: std::cmp::Ordering| -> Value {
        Bool(match op {
            "<" => o.is_lt(),
            "<=" => o.is_le(),
            ">" => o.is_gt(),
            _ => o.is_ge(),
        })
    };
    Ok(match (op, &a, &b) {
        ("==", ..) => Bool(a == b || float(&a).zip(float(&b)).is_some_and(|(x, y)| x == y)),
        ("!=", ..) => Bool(!(a == b || float(&a).zip(float(&b)).is_some_and(|(x, y)| x == y))),
        ("<" | "<=" | ">" | ">=", Int(x), Int(y)) => ord(x.cmp(y)),
        ("<" | "<=" | ">" | ">=", Str(x), Str(y)) => ord(x.cmp(y)),
        ("<" | "<=" | ">" | ">=", ..) => match float(&a).zip(float(&b)) {
            // The IEEE 754 5.11 predicates (7.7, RFC 0169 D1): any comparison with NaN is false.
            Some((x, y)) => Bool(match op {
                "<" => x < y,
                "<=" => x <= y,
                ">" => x > y,
                _ => x >= y,
            }),
            None => return Err(format!("cannot compare {} and {}", kind(&a), kind(&b))),
        },
        ("+", Str(x), Str(y)) => {
            let n = x.len().saturating_add(y.len());
            charge(
                left,
                n.saturating_mul(2)
                    .saturating_add(2 * std::mem::size_of::<usize>()),
            )?;
            let mut out = String::with_capacity(n);
            out.push_str(x);
            out.push_str(y);
            Str(Rc::from(out))
        }
        ("+", List(x), List(y)) => {
            let n = x.len().saturating_add(y.len());
            charge(left, n.saturating_mul(std::mem::size_of::<Value>()))?;
            let mut out = Vec::with_capacity(n);
            for v in x.iter().chain(y) {
                out.push(copy(v, left)?);
            }
            List(out)
        }
        (_, Int(x), Int(y)) => {
            let r = match op {
                "+" => x.checked_add(*y),
                "-" => x.checked_sub(*y),
                "*" => x.checked_mul(*y),
                "//" if *y != 0 => yan_rt::num::floor_div(*x, *y),
                "%" if *y != 0 => Some(yan_rt::num::floor_mod(*x, *y)),
                // Correctly rounded (3.4): never through two binary64 conversions.
                "/" if *y != 0 => return Ok(Float(yan_rt::num::div_i128(*x, *y))),
                _ => return Err("division by zero".into()),
            };
            Int(r.ok_or("overflow")?)
        }
        // `f32` values stay binary32, each result rounded once (#2892 item 2); an `int`, as a
        // literal beside them is, is that `f32`, rounded once from its value (#2894 item 10).
        (_, F32(_), F32(_) | Int(_)) | (_, Int(_), F32(_)) => {
            let single = |v: &Value| match v {
                F32(x) => *x,
                Int(n) => *n as f32,
                _ => unreachable!("matched above"),
            };
            match yan_rt::num::f32_arith(op_name(op), single(&a), single(&b)) {
                Some(r) => F32(r),
                None => return Err(floored(op, "float32")),
            }
        }
        // Yan widens no float implicitly: binary32 beside binary64 is refused, as in the
        // language, rather than computed in binary64 (#2894 item 10).
        (_, F32(_), Float(_)) | (_, Float(_), F32(_)) => {
            let ty = |v: &Value| {
                if matches!(v, F32(_)) {
                    "float32"
                } else {
                    "float"
                }
            };
            let (tx, ty) = (ty(&a), ty(&b));
            return Err(yan_diag::message(
                "E201.between",
                &[("op", op), ("tx", tx), ("ty", ty)],
            ));
        }
        // Each result is the canonical NaN where it is a NaN (R1387).
        _ => match float(&a).zip(float(&b)) {
            Some((x, y)) => match yan_rt::nan::arith(op_name(op), x, y) {
                Some(r) => Float(r),
                None => return Err(floored(op, "float")),
            },
            None => return Err(format!("`{op}` of {} and {}", kind(&a), kind(&b))),
        },
    })
}

/// `%` and `//` are integer operations: on floats the language refuses them (R1391) and names
/// the `math` function that gives the floored result.
fn floored(op: &str, t: &str) -> String {
    let f = if op == "//" { "floor_div" } else { "floor_mod" };
    yan_diag::message("E201.floored", &[("op", op), ("t", t), ("f", f)])
}

/// The intrinsic name of arithmetic operator `op`, as [`yan_rt::num::f32_arith`] takes it.
fn op_name(op: &str) -> &str {
    match op {
        "+" => "add",
        "-" => "sub",
        "*" => "mul",
        "/" => "div",
        _ => op,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(s: &str) -> Result<Value, String> {
        let xs = Value::List(vec![Value::Int(3), Value::Int(4)]);
        let x = Value::Int(7);
        eval(
            &parse(s)?,
            &|n| match n {
                "x" => Some(&x),
                "xs" => Some(&xs),
                _ => None,
            },
            &mut { usize::MAX },
        )
    }

    #[test]
    fn evaluates_arithmetic_comparison_and_projection() {
        assert_eq!(run("x * 2 + 1"), Ok(Value::Int(15)));
        assert_eq!(run("-7 // 2"), Ok(Value::Int(-4)));
        assert_eq!(run("-7 % 2"), Ok(Value::Int(1)));
        assert_eq!(run("xs[-1] == 4 and len(xs) > 1"), Ok(Value::Bool(true)));
        assert_eq!(run("x / 2"), Ok(Value::Float(3.5)));
        assert_eq!(run("'a' + \"b\""), Ok(Value::Str("ab".into())));
        assert_eq!(
            run(r#""a\tb\x41\u{e9}""#),
            Ok(Value::Str("a\tbA\u{e9}".into()))
        );
        assert!(run(r#""\q""#).unwrap_err().contains("unknown escape"));
        assert!(run(r#""\012""#).unwrap_err().contains("octal"));
    }

    /// `f32` arithmetic stays binary32 with an int beside it; binary32 beside binary64 and a
    /// floored operator on floats are refused, as in the language; a NaN result is canonical
    /// (#2894 item 10).
    #[test]
    fn float_widths_do_not_mix() {
        let at = |a: Value, op: &str, b: Value| binary(op, a, b, &mut { usize::MAX });
        let tenth = Value::F32(0.1);
        assert_eq!(at(tenth.clone(), "+", Value::Int(1)), Ok(Value::F32(1.1)));
        assert_eq!(at(Value::Int(1), "-", tenth.clone()), Ok(Value::F32(0.9)));
        let mixed = at(tenth.clone(), "+", Value::Float(0.1)).unwrap_err();
        assert!(
            mixed.contains("float32") && mixed.contains("`float`"),
            "{mixed}"
        );
        let floor = at(Value::Float(7.0), "//", Value::Float(2.0)).unwrap_err();
        assert!(floor.contains("math.floor_div"), "{floor}");
        let rem = at(tenth, "%", Value::Int(2)).unwrap_err();
        assert!(rem.contains("math.floor_mod"), "{rem}");
        let nan = at(
            Value::Float(f64::INFINITY),
            "-",
            Value::Float(f64::INFINITY),
        );
        assert!(matches!(nan, Ok(Value::Float(x)) if x.to_bits() == yan_rt::nan::F64_BITS));
        let big = (1i128 << 62) + 1;
        assert_eq!(
            at(Value::Int(big), "/", Value::Int(3)),
            Ok(Value::Float(yan_rt::num::div_i128(big, 3)))
        );
    }

    #[test]
    fn refuses_calls_and_reports_unknown_names() {
        assert!(run("f(x)").unwrap_err().starts_with("not supported yet"));
        assert_eq!(run("y"), Err("`y` has no value here".into()));
        assert!(run("xs[2]").unwrap_err().contains("out of range"));
        let mut ns = Vec::new();
        names(&parse("xs[x] + x").unwrap(), &mut ns);
        assert_eq!(ns, ["xs", "x"]);
    }
}

#[cfg(test)]
#[test]
fn parser_caps_expression_nesting() {
    assert!(parse("len((x[0]))").is_ok());
    let input = format!(
        "{}x{}",
        "(".repeat(MAX_NESTING + 1),
        ")".repeat(MAX_NESTING + 1)
    );
    assert!(matches!(parse(&input), Err(e) if e.contains("nesting limit")));
}

#[cfg(test)]
#[test]
fn hidden_expression_intermediates_consume_heap() {
    let text = Value::Str("a".repeat(100).into());
    let lookup = |_: &str| Some(&text);
    let e = parse("len(s + s + s)").unwrap();
    assert_eq!(eval(&e, &lookup, &mut 350), Err(HEAP_LIMIT.into()));
    assert_eq!(eval(&e, &lookup, &mut 2048), Ok(Value::Int(300)));
}
