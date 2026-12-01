// Zero-copy lexer: tokens borrow the input text.
use std::collections::HashMap;
use std::io::Read;

const P: i64 = 1_000_000_007;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Ident,
    Num,
    Punct,
}

struct Token<'a> {
    kind: Kind,
    text: &'a str,
}

struct Lexer<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> Iterator for Lexer<'a> {
    type Item = Token<'a>;
    fn next(&mut self) -> Option<Token<'a>> {
        let b = self.src.as_bytes();
        while self.pos < b.len() && (b[self.pos] == b' ' || b[self.pos] == b'\n') {
            self.pos += 1;
        }
        if self.pos >= b.len() {
            return None;
        }
        let start = self.pos;
        let c = b[start];
        let kind = if c.is_ascii_digit() {
            while self.pos < b.len() && b[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            Kind::Num
        } else if c.is_ascii_lowercase() || c == b'_' {
            while self.pos < b.len() && (b[self.pos].is_ascii_alphanumeric() || b[self.pos] == b'_') {
                self.pos += 1;
            }
            Kind::Ident
        } else {
            self.pos += 1;
            Kind::Punct
        };
        Some(Token { kind, text: &self.src[start..self.pos] })
    }
}

fn main() {
    let mut src = String::new();
    std::io::stdin().read_to_string(&mut src).unwrap();
    let toks: Vec<Token> = Lexer { src: &src, pos: 0 }.collect();
    let (mut idents, mut nums, mut puncts, mut numsum, mut h) = (0i64, 0i64, 0i64, 0i64, 0i64);
    let mut seen: HashMap<&str, i64> = HashMap::new();
    for t in &toks {
        match t.kind {
            Kind::Ident => {
                idents += 1;
                *seen.entry(t.text).or_insert(0) += 1;
            }
            Kind::Num => {
                nums += 1;
                numsum += t.text.parse::<i64>().unwrap();
            }
            Kind::Punct => puncts += 1,
        }
        for c in t.text.bytes() {
            h = (h * 31 + c as i64) % P;
        }
        h = (h * 31 + 7) % P;
    }
    let mut best = ("", 0i64);
    for (k, v) in &seen {
        if *v > best.1 || (*v == best.1 && *k < best.0) {
            best = (k, *v);
        }
    }
    println!("tokens {} idents {} nums {} puncts {}", toks.len(), idents, nums, puncts);
    println!("distinct {} top {} {}", seen.len(), best.0, best.1);
    println!("numsum {} hash {}", numsum, h);
}
