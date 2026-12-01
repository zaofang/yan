//! Symbol names (18.7, RFC 0143): `_Y0`, the package, the item path, an optional instance mark and
//! 64 bits of the item's salted hash (3.6). The hash makes a symbol unique and stable for one
//! toolchain; the path only makes it readable, so generic arguments are never spelled out.
//!
//! ```text
//! symbol  = "_Y0" "P" ident segment+ ["I"] "h" hex16
//! segment = ident | "T" ident | "G" kind decimal "_"      kind: c closure, g generator, s shim
//! ident   = decimal ["_"] plain | "e" decimal ["_"] escaped
//! ```
//!
//! `plain` is bytes in `[A-Za-z0-9_]`; `escaped` writes every other byte as `_` and two lowercase
//! hex digits, and `_` itself as `_5f`. The `_` after the length is written when the text starts
//! with a digit or `_`.

use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Segment {
    Name(String),
    /// The trait of a trait impl, after the impl's self type.
    Trait(String),
    /// A compiler-generated item: `'c'` closure, `'g'` generator, `'s'` shim, with its index.
    Generated(char, u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Symbol {
    /// The package name as its manifest spells it, `main` for a file run without a package.
    pub package: String,
    pub path: Vec<Segment>,
    /// A monomorphized instance; its hash covers the stage-0 arguments.
    pub instance: bool,
    pub hash: u64,
}

const KINDS: [(char, &str); 3] = [('c', "closure"), ('g', "generator"), ('s', "shim")];

fn plain(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn ident(out: &mut String, text: &str) {
    let escaped = text.bytes().any(|b| !plain(b));
    let body = if escaped {
        out.push('e');
        text.bytes()
            .map(|b| {
                if b.is_ascii_alphanumeric() {
                    (b as char).to_string()
                } else {
                    format!("_{b:02x}")
                }
            })
            .collect()
    } else {
        text.to_owned()
    };
    out.push_str(&body.len().to_string());
    if body.starts_with(|c: char| c.is_ascii_digit() || c == '_') {
        out.push('_');
    }
    out.push_str(&body);
}

pub fn mangle(s: &Symbol) -> String {
    let mut out = String::from("_Y0P");
    ident(&mut out, &s.package);
    for seg in &s.path {
        match seg {
            Segment::Name(n) => ident(&mut out, n),
            Segment::Trait(t) => {
                out.push('T');
                ident(&mut out, t);
            }
            Segment::Generated(k, i) => out.push_str(&format!("G{k}{i}_")),
        }
    }
    if s.instance {
        out.push('I');
    }
    out.push_str(&format!("h{:016x}", s.hash));
    out
}

struct Reader<'a> {
    s: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn peek(&self) -> Option<u8> {
        self.s.get(self.at).copied()
    }

    fn eat(&mut self, b: u8) -> bool {
        let hit = self.peek() == Some(b);
        self.at += usize::from(hit);
        hit
    }

    fn decimal(&mut self) -> Option<usize> {
        let start = self.at;
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.at += 1;
        }
        std::str::from_utf8(&self.s[start..self.at])
            .ok()?
            .parse()
            .ok()
    }

    fn ident(&mut self) -> Option<String> {
        let escaped = self.eat(b'e');
        let len = self.decimal()?;
        self.eat(b'_');
        let body = self.s.get(self.at..self.at + len)?;
        self.at += len;
        if !body.iter().all(|&b| plain(b)) {
            return None;
        }
        if !escaped {
            return String::from_utf8(body.to_vec()).ok();
        }
        let mut out = Vec::new();
        let mut i = 0;
        while i < body.len() {
            if body[i] == b'_' {
                let hex = std::str::from_utf8(body.get(i + 1..i + 3)?).ok()?;
                out.push(u8::from_str_radix(hex, 16).ok()?);
                i += 3;
            } else {
                out.push(body[i]);
                i += 1;
            }
        }
        String::from_utf8(out).ok()
    }
}

/// The symbol at the start of `s` and the number of bytes it takes, or `None` when `s` does not
/// start with a well-formed symbol.
pub fn demangle_prefix(s: &str) -> Option<(Symbol, usize)> {
    let mut r = Reader {
        s: s.strip_prefix("_Y0P")?.as_bytes(),
        at: 0,
    };
    let package = r.ident()?;
    let mut path = Vec::new();
    let instance = loop {
        match r.peek()? {
            b'0'..=b'9' | b'e' => path.push(Segment::Name(r.ident()?)),
            b'T' => {
                r.at += 1;
                path.push(Segment::Trait(r.ident()?));
            }
            b'G' => {
                r.at += 1;
                let kind = r.peek().map(char::from)?;
                KINDS.iter().find(|(k, _)| *k == kind)?;
                r.at += 1;
                let index = r.decimal()?.try_into().ok()?;
                r.eat(b'_').then_some(())?;
                path.push(Segment::Generated(kind, index));
            }
            b'I' => {
                r.at += 1;
                break true;
            }
            b'h' => break false,
            _ => return None,
        }
    };
    if path.is_empty() || !r.eat(b'h') {
        return None;
    }
    let hex = r.s.get(r.at..r.at + 16)?;
    if !hex.iter().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return None;
    }
    let hash = u64::from_str_radix(std::str::from_utf8(hex).ok()?, 16).ok()?;
    let len = 4 + r.at + 16;
    let sym = Symbol {
        package,
        path,
        instance,
        hash,
    };
    Some((sym, len))
}

pub fn demangle(s: &str) -> Option<Symbol> {
    demangle_prefix(s).and_then(|(sym, len)| (len == s.len()).then_some(sym))
}

/// Every symbol in `text` replaced by its demangled form; anything else is kept as it is.
pub fn demangle_text(text: &str, hash: bool) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find("_Y0P") {
        out.push_str(&rest[..at]);
        rest = &rest[at..];
        let found = demangle_prefix(rest).filter(|(_, len)| {
            !rest[*len..].starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
        });
        match found {
            Some((sym, len)) => {
                out.push_str(&if hash {
                    sym.with_hash()
                } else {
                    sym.to_string()
                });
                rest = &rest[len..];
            }
            None => {
                out.push_str("_Y0P");
                rest = &rest[4..];
            }
        }
    }
    out.push_str(rest);
    out
}

impl Symbol {
    pub fn with_hash(&self) -> String {
        let mark = if self.instance { "instance " } else { "" };
        format!("{self} [{mark}h{:016x}]", self.hash)
    }
}

/// `@acme/http:client.Point[Show].show.{closure 0}`: the package, then the path in Yan's spelling.
impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:", self.package)?;
        for (i, seg) in self.path.iter().enumerate() {
            match seg {
                Segment::Trait(t) => write!(f, "[{t}]")?,
                _ if i > 0 => f.write_str(".")?,
                _ => {}
            }
            match seg {
                Segment::Name(n) => f.write_str(n)?,
                Segment::Trait(_) => {}
                Segment::Generated(k, n) => {
                    let name = KINDS.iter().find(|(c, _)| c == k).map_or("?", |(_, n)| n);
                    write!(f, "{{{name} {n}}}")?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sym(package: &str, path: Vec<Segment>, instance: bool) -> Symbol {
        Symbol {
            package: package.into(),
            path,
            instance,
            hash: 0x0123_4567_89ab_cdef,
        }
    }

    fn name(n: &str) -> Segment {
        Segment::Name(n.into())
    }

    #[test]
    fn plain_path() {
        let s = sym("demo", vec![name("util"), name("sum")], false);
        assert_eq!(mangle(&s), "_Y0P4demo4util3sumh0123456789abcdef");
        assert_eq!(s.to_string(), "demo:util.sum");
    }

    #[test]
    fn scoped_package_and_leading_underscore() {
        let s = sym("@acme/http", vec![name("client"), name("_retry")], false);
        assert_eq!(
            mangle(&s),
            "_Y0Pe14__40acme_2fhttp6client6__retryh0123456789abcdef"
        );
        assert_eq!(s.to_string(), "@acme/http:client._retry");
    }

    #[test]
    fn trait_impl_closure_and_instance() {
        let s = sym(
            "demo",
            vec![
                name("geo"),
                name("Point"),
                Segment::Trait("Show".into()),
                name("show"),
                Segment::Generated('c', 0),
            ],
            true,
        );
        assert_eq!(
            mangle(&s),
            "_Y0P4demo3geo5PointT4Show4showGc0_Ih0123456789abcdef"
        );
        assert_eq!(s.to_string(), "demo:geo.Point[Show].show.{closure 0}");
        assert_eq!(
            s.with_hash(),
            "demo:geo.Point[Show].show.{closure 0} [instance h0123456789abcdef]"
        );
    }

    #[test]
    fn round_trips() {
        for s in [
            sym("main", vec![name("f")], false),
            sym("@x.org/a-b_c", vec![name("m"), name("x1")], true),
            sym("p9", vec![Segment::Generated('g', 12), name("next")], false),
        ] {
            assert_eq!(demangle(&mangle(&s)), Some(s));
        }
    }

    #[test]
    fn malformed_is_none() {
        for bad in [
            "_Y0P4demoh0123456789abcdef",
            "_Y0P4demo3sumh0123",
            "_Y0P4demo3sumh0123456789ABCDEF",
            "_Y0P4demo3sumGx0_h0123456789abcdef",
            "_Y1P4demo3sumh0123456789abcdef",
        ] {
            assert_eq!(demangle(bad), None, "{bad}");
        }
    }

    #[test]
    fn text_keeps_everything_else() {
        let t = "at _Y0P4demo3sumh0123456789abcdef+0x10 and _Y0Pnot one";
        assert_eq!(demangle_text(t, false), "at demo:sum+0x10 and _Y0Pnot one");
    }
}
