//! A service that answers one JSON request a line: an order is added to its user's account, or an account is read.
use std::io::{BufWriter, Read, Write};

#[cfg(fold)]
#[path = "../fold.rs"]
mod fold;
#[cfg(fold)]
use fold::HashMap;
#[cfg(not(fold))]
use std::collections::HashMap;

#[allow(dead_code)]
struct Item {
    sku: String,
    qty: i64,
    price: f64,
}

struct Request {
    id: i64,
    op: String,
    user: String,
    items: Vec<Item>,
}

#[derive(Default, Clone, Copy)]
struct Account {
    orders: i64,
    units: i64,
    cents: i64,
}

/// Reads one JSON value; `None` is a syntax error or a value of another type.
struct Reader<'a> {
    s: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn space(&mut self) {
        while self.at < self.s.len() && matches!(self.s[self.at], b' ' | b'\t' | b'\n' | b'\r') {
            self.at += 1;
        }
    }

    fn eat(&mut self, c: u8) -> Option<()> {
        self.space();
        (self.s.get(self.at) == Some(&c)).then(|| self.at += 1)
    }

    fn string(&mut self) -> Option<String> {
        self.eat(b'"')?;
        let mut out = Vec::new();
        loop {
            let from = self.at;
            while !matches!(self.s.get(self.at)?, b'"' | b'\\' | 0..0x20) {
                self.at += 1;
            }
            out.extend_from_slice(&self.s[from..self.at]);
            self.at += 1;
            match self.s[self.at - 1] {
                b'"' => return String::from_utf8(out).ok(),
                b'\\' => {
                    let c = *self.s.get(self.at)?;
                    self.at += 1;
                    match c {
                        b'"' | b'\\' | b'/' => out.push(c),
                        b'b' => out.push(8),
                        b'f' => out.push(12),
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        b'u' => {
                            let high = self.unit()?;
                            let c = if (0xD800..0xDC00).contains(&high) {
                                if self.s.get(self.at..self.at + 2)? != b"\\u" {
                                    return None;
                                }
                                self.at += 2;
                                0x10000 + ((high - 0xD800) << 10) + self.unit()?.checked_sub(0xDC00)?
                            } else {
                                high
                            };
                            out.extend_from_slice(char::from_u32(c)?.encode_utf8(&mut [0; 4]).as_bytes());
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
    }

    fn unit(&mut self) -> Option<u32> {
        let digits = std::str::from_utf8(self.s.get(self.at..self.at + 4)?).ok()?;
        self.at += 4;
        u32::from_str_radix(digits, 16).ok()
    }

    fn number(&mut self) -> Option<&str> {
        self.space();
        let from = self.at;
        while self.at < self.s.len() && matches!(self.s[self.at], b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9') {
            self.at += 1;
        }
        std::str::from_utf8(&self.s[from..self.at]).ok()
    }

    /// Calls `field` with each key of an object.
    fn object(&mut self, mut field: impl FnMut(&mut Self, &str) -> Option<()>) -> Option<()> {
        self.eat(b'{')?;
        if self.eat(b'}').is_some() {
            return Some(());
        }
        loop {
            let key = self.string()?;
            self.eat(b':')?;
            field(self, &key)?;
            if self.eat(b'}').is_some() {
                return Some(());
            }
            self.eat(b',')?;
        }
    }

    fn item(&mut self) -> Option<Item> {
        let (mut sku, mut qty, mut price) = (None, None, None);
        self.object(|r, key| {
            match key {
                "sku" => sku = Some(r.string()?),
                "qty" => qty = Some(r.number()?.parse().ok()?),
                "price" => price = Some(r.number()?.parse().ok()?),
                _ => return None,
            }
            Some(())
        })?;
        Some(Item { sku: sku?, qty: qty?, price: price? })
    }

    fn items(&mut self) -> Option<Vec<Item>> {
        let mut out = Vec::new();
        self.eat(b'[')?;
        if self.eat(b']').is_some() {
            return Some(out);
        }
        loop {
            out.push(self.item()?);
            if self.eat(b']').is_some() {
                return Some(out);
            }
            self.eat(b',')?;
        }
    }

    fn request(&mut self) -> Option<Request> {
        let (mut id, mut op, mut user, mut items) = (None, None, None, None);
        self.object(|r, key| {
            match key {
                "id" => id = Some(r.number()?.parse().ok()?),
                "op" => op = Some(r.string()?),
                "user" => user = Some(r.string()?),
                "items" => items = Some(r.items()?),
                _ => return None,
            }
            Some(())
        })?;
        self.space();
        if self.at < self.s.len() {
            return None;
        }
        Some(Request { id: id?, op: op?, user: user?, items: items? })
    }
}

fn quoted(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c < ' ' => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn answer(r: &Request, accounts: &mut HashMap<String, Account>) -> String {
    if r.op == "add" {
        let (mut units, mut cents) = (0, 0);
        for item in &r.items {
            units += item.qty;
            cents += item.qty * (item.price * 100.0).round() as i64;
        }
        let a = accounts.entry(r.user.clone()).or_default();
        a.orders += 1;
        a.units += units;
        a.cents += cents;
    }
    let found = accounts.get(&r.user).copied();
    let a = found.unwrap_or_default();
    let mut out = format!("{{\"id\":{},\"ok\":{},\"user\":", r.id, found.is_some());
    quoted(&mut out, &r.user);
    out.push_str(&format!(",\"orders\":{},\"units\":{},\"cents\":{}}}", a.orders, a.units, a.cents));
    out
}

fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let mut out = BufWriter::new(std::io::stdout().lock());
    let mut accounts: HashMap<String, Account> = HashMap::default();
    for line in text.lines() {
        match (Reader { s: line.as_bytes(), at: 0 }).request() {
            Some(r) => writeln!(out, "{}", answer(&r, &mut accounts)).unwrap(),
            None => writeln!(out, "{{\"error\":\"bad request\"}}").unwrap(),
        }
    }
}
