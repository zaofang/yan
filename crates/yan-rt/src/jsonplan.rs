//! `json.parse[T]` and `json.dump[T]` of native code, straight between the text and the slots of a value
//! (R874 to R877). The schema of a type is read once in a process, into a [`Plan`].
//!
//! The reader gives up on a document that has no value of the type, and on the few shapes it does not know,
//! and `crate::jsonslots` then reads the document from its start: that reader says what is wrong with a
//! document and where, for native code as for the machine.

use crate::abi::{List, leak, leak_list};
use crate::elem::Stored;
use crate::json::{self, Json};
use crate::jsonslots::{get, ignores, inner, items, tag, text, wire};
use crate::map::{Map, yan_rt_map_find, yan_rt_map_free, yan_rt_map_push};
#[allow(unused_imports)]
use crate::os::prelude::*;
use crate::os::{HashMap, Mutex};
use alloc::borrow::Cow;

/// The levels of arrays and objects a document may have.
const DEPTH: usize = 128;

/// How a type is read and written.
enum Type {
    Bool,
    Int,
    Float,
    Str,
    Char,
    Opt(Box<Type>),
    List(Box<Type>, Stored),
    /// A dict with text keys: its values' type and slots.
    Dict(Box<Type>, usize),
    Tuple(Vec<(Type, usize)>),
    /// A record or a sum, by its place in [`Plan::defs`].
    Named(usize),
    /// A shape that only `crate::jsonslots` knows.
    Other,
}

struct Field {
    key: Key,
    /// `"key":`, as the writer puts it.
    written: String,
    of: Type,
    /// The slots before it in its record or variant, and its own.
    at: usize,
    width: usize,
    /// Whether it may be missing: a field without a default, whose value is a `None` then.
    optional: bool,
}

/// A name that an object has in quotes as it stands, or `None` for one that has to be escaped there, which only the
/// other reader knows.
struct Key(Option<String>);

impl Key {
    fn of(name: &str) -> Key {
        let plain = !name.contains(|c: char| c == '"' || c == '\\' || c < ' ');
        Key(plain.then(|| name.to_owned()))
    }
}

struct Variant {
    wire: String,
    fields: Vec<Field>,
}

enum Def {
    Rec(Vec<Field>),
    Sum {
        tag: Key,
        /// `"tag":`, as the writer puts it.
        written: String,
        variants: Vec<Variant>,
    },
    Other,
}

/// What a schema says.
pub(crate) struct Plan {
    root: Type,
    width: usize,
    defs: Vec<Def>,
}

impl Plan {
    /// The plan of `schema`, which the process keeps: a program has as many as it has types it parses.
    pub(crate) fn of(schema: &str) -> &'static Plan {
        static PLANS: Mutex<Option<HashMap<String, &'static Plan>>> = Mutex::new(None);
        type Last = [Option<(&'static str, &'static Plan)>; 8];
        crate::os::per_thread! {
            static LAST: core::cell::Cell<Last> = const { core::cell::Cell::new([None; 8]) };
        }
        let mut last = LAST.get();
        // A schema is most often a constant of the program, at one address.
        let at = (schema.as_ptr() as usize >> 3) % last.len();
        if let Some((s, plan)) = last[at]
            && s == schema
        {
            return plan;
        }
        let (s, plan) = crate::bound::host(|| {
            let mut plans = PLANS.lock().expect("not poisoned");
            let plans = plans.get_or_insert_with(HashMap::new);
            if let Some((s, plan)) = plans.get_key_value(schema) {
                // SAFETY: an entry is never taken out, and its text does not move with the map.
                return (unsafe { &*(s.as_str() as *const str) }, *plan);
            }
            let plan: &'static Plan = Box::leak(Box::new(Plan::read(schema)));
            plans.insert(schema.to_owned(), plan);
            let (s, _) = plans.get_key_value(schema).expect("the new entry");
            // SAFETY: as above.
            (unsafe { &*(s.as_str() as *const str) }, plan)
        });
        last[at] = Some((s, plan));
        LAST.set(last);
        plan
    }

    fn read(schema: &str) -> Plan {
        let schema = json::parse(schema, DEPTH).expect("the elaborator's schema");
        let names: Vec<&str> = match get(&schema, "defs") {
            Some(Json::Object(defs)) => defs.iter().map(|(n, _)| n.as_str()).collect(),
            _ => Vec::new(),
        };
        let reader = Schema {
            widths: crate::jsonslots::Cx::new(&schema),
            names,
        };
        let root = get(&schema, "root").unwrap_or(&Json::Null);
        Plan {
            width: reader.widths.width(root),
            root: reader.of(root),
            defs: (reader.names.iter()).map(|n| reader.def(n)).collect(),
        }
    }

    /// The slots of a value of the type.
    pub(crate) fn width(&self) -> usize {
        self.width
    }
}

struct Schema<'a> {
    widths: crate::jsonslots::Cx<'a>,
    names: Vec<&'a str>,
}

impl Schema<'_> {
    fn of(&self, t: &Json) -> Type {
        let (k, v) = match t {
            Json::Str(n) => {
                return match n.as_str() {
                    "bool" => Type::Bool,
                    "int" => Type::Int,
                    "float" => Type::Float,
                    "str" => Type::Str,
                    "char" => Type::Char,
                    _ => Type::Other,
                };
            }
            Json::Object(o) if !o.is_empty() => &o[0],
            _ => return Type::Other,
        };
        match k.as_str() {
            "opt" => Type::Opt(Box::new(self.of(v))),
            "list" => {
                let of = Stored::new(self.widths.width(v), text(get(t, "at")));
                Type::List(Box::new(self.of(v)), of)
            }
            "dict" => match items(v) {
                [Json::Str(k), v] if k == "str" => {
                    Type::Dict(Box::new(self.of(v)), self.widths.width(v))
                }
                _ => Type::Other,
            },
            "tuple" => {
                let parts = items(v).iter();
                Type::Tuple(parts.map(|t| (self.of(t), self.widths.width(t))).collect())
            }
            "named" => {
                let n = text(Some(v));
                if let Some(t) = inner(self.widths.def(n)) {
                    return self.of(t);
                }
                let at = self.names.iter().position(|x| *x == n);
                at.map_or(Type::Other, Type::Named)
            }
            _ => Type::Other,
        }
    }

    fn def(&self, name: &str) -> Def {
        let def = self.widths.def(name);
        if ignores(def) || inner(def).is_some() {
            return Def::Other;
        }
        if let Some(rec) = get(def, "rec") {
            return self.fields(rec).map_or(Def::Other, Def::Rec);
        }
        let variants = get(def, "sum").map_or(&[][..], items).iter().map(|v| {
            let fs = get(v, "fs").unwrap_or(&Json::Null);
            let fields = self.fields(fs)?;
            let apart = items(fs).iter().all(|f| wire(f) != tag(def));
            let wire = wire(v).to_owned();
            apart.then_some(Variant { wire, fields })
        });
        variants
            .collect::<Option<_>>()
            .map_or(Def::Other, |variants| Def::Sum {
                tag: Key::of(tag(def)),
                written: json::quoted(tag(def)) + ":",
                variants,
            })
    }

    /// The fields that `decl` declares, or `None` with more than [`Seen`] counts.
    fn fields(&self, decl: &Json) -> Option<Vec<Field>> {
        let mut at = 0;
        let fields = items(decl).iter().map(|f| {
            let t = get(f, "t").unwrap_or(&Json::Null);
            let width = self.widths.width(t);
            let field = Field {
                written: json::quoted(wire(f)) + ":",
                key: Key::of(wire(f)),
                // A default is a value of the schema's, which `crate::jsonslots` decodes.
                optional: get(t, "opt").is_some() && get(f, "d").is_none(),
                of: self.of(t),
                at,
                width,
            };
            at += width;
            field
        });
        let fields: Vec<_> = fields.collect();
        (fields.len() <= Seen::BITS as usize).then_some(fields)
    }
}

/// The fields of a record that a document has given, a bit each.
type Seen = u64;

/// A document being read.
struct Reader<'a> {
    s: &'a str,
    at: usize,
    plan: &'a Plan,
    /// The slots of the value, then those of the elements of each open list.
    slots: Vec<u64>,
    /// The blocks made so far, which the value owns once it is whole.
    made: Vec<Block>,
}

enum Block {
    Str(*mut String),
    List(*mut List),
    Map(*mut Map),
}

/// The slots of the value of `plan`'s type that `s` is, or `None` when it is none or the plan has a shape
/// that [`Type::Other`] stands for.
pub(crate) fn parse(s: &str, plan: &Plan) -> Option<Vec<u64>> {
    let mut r = Reader {
        s,
        at: 0,
        plan,
        slots: Vec::with_capacity(plan.width + 32),
        made: Vec::with_capacity(16),
    };
    r.slots.resize(plan.width, 0);
    let done = r.value(&plan.root, 0, 0).is_some() && r.peek().is_none();
    if done {
        return Some(r.slots);
    }
    for b in r.made {
        // SAFETY: each block was made here and nothing else has it.
        unsafe {
            match b {
                Block::Str(s) => crate::abi::yan_rt_str_free(s),
                Block::List(l) => crate::abi::yan_rt_list_free(l),
                Block::Map(m) => yan_rt_map_free(m),
            }
        }
    }
    None
}

impl Reader<'_> {
    /// The next byte that is no space.
    #[inline]
    fn peek(&mut self) -> Option<u8> {
        let s = self.s.as_bytes();
        while let Some(&c) = s.get(self.at) {
            if !matches!(c, b' ' | b'\n' | b'\t' | b'\r') {
                return Some(c);
            }
            self.at += 1;
        }
        None
    }

    #[inline]
    fn eat(&mut self, c: u8) -> bool {
        let is = self.peek() == Some(c);
        self.at += usize::from(is);
        is
    }

    fn word(&mut self, w: &str) -> bool {
        self.peek();
        let is = self.s.as_bytes()[self.at..].starts_with(w.as_bytes());
        self.at += if is { w.len() } else { 0 };
        is
    }

    /// Reads a value of type `t` into the slots from `to` on, which are zero.
    fn value(&mut self, t: &Type, to: usize, depth: usize) -> Option<()> {
        match t {
            Type::Bool => {
                let yes = self.word("true");
                if !yes && !self.word("false") {
                    return None;
                }
                self.slots[to] = u64::from(yes);
            }
            Type::Int => self.slots[to] = self.int()? as u64,
            Type::Float => self.slots[to] = self.float()?.to_bits(),
            Type::Str => {
                let s = leak(self.string()?.into_owned());
                self.made.push(Block::Str(s));
                self.slots[to] = s as u64;
            }
            Type::Char => {
                let s = self.string()?;
                let mut cs = s.chars();
                let c = cs.next()?;
                if cs.next().is_some() {
                    return None;
                }
                self.slots[to] = u64::from(c);
            }
            Type::Opt(t) => {
                if self.word("null") {
                    self.slots[to] = 1;
                } else {
                    self.value(t, to + 1, depth)?;
                }
            }
            Type::List(t, of) => {
                let from = self.slots.len();
                let stride = of.slots.max(1);
                self.each(b'[', b']', depth, |r, depth| {
                    let at = r.slots.len();
                    r.slots.resize(at + stride, 0);
                    r.value(t, at, depth)
                })?;
                let l = leak_list(List::of(*of, self.slots[from..].to_vec()));
                self.slots.truncate(from);
                self.made.push(Block::List(l));
                self.slots[to] = l as u64;
            }
            Type::Dict(t, width) => {
                let m = Map::new("s", 1, *width);
                self.made.push(Block::Map(m));
                self.slots[to] = m as u64;
                self.each(b'{', b'}', depth, |r, depth| {
                    let key = leak(r.string()?.into_owned());
                    r.made.push(Block::Str(key));
                    let key = key as u64;
                    // SAFETY: `m` and `key` are live, and only this reader has them.
                    if !r.eat(b':') || !unsafe { yan_rt_map_find(m, &key) }.is_null() {
                        return None;
                    }
                    let at = r.slots.len();
                    r.slots.resize(at + width, 0);
                    r.value(t, at, depth)?;
                    // SAFETY: as above, and the new entry has room for `width` slots.
                    unsafe {
                        let v = yan_rt_map_push(m, &key);
                        core::ptr::copy_nonoverlapping(r.slots[at..].as_ptr(), v, *width);
                    }
                    r.slots.truncate(at);
                    Some(())
                })?;
            }
            Type::Tuple(ts) => {
                let mut ts = ts.iter();
                let mut at = to;
                self.each(b'[', b']', depth, |r, depth| {
                    let (t, width) = ts.next()?;
                    r.value(t, at, depth)?;
                    at += width;
                    Some(())
                })?;
                if ts.next().is_some() {
                    return None;
                }
            }
            Type::Named(n) => match &self.plan.defs[*n] {
                Def::Rec(fields) => {
                    let mut seen = 0;
                    self.each(b'{', b'}', depth, |r, depth| {
                        r.member(fields, &mut seen, to, depth)
                    })?;
                    self.missing(fields, seen, to)?;
                }
                Def::Sum { tag, variants, .. } => {
                    let mut chosen = None;
                    self.each(b'{', b'}', depth, |r, depth| {
                        let Some((fields, seen, to)) = &mut chosen else {
                            // A tag that is not first is left to the other reader.
                            if !r.key(tag) {
                                return None;
                            }
                            let name = r.string()?;
                            let k = variants.iter().position(|v| *v.wire == *name)?;
                            let skip = variants[..k].iter().map(|v| width(&v.fields));
                            let at = to + 1 + skip.sum::<usize>();
                            r.slots[to] = k as u64;
                            chosen = Some((&variants[k].fields, 0, at));
                            return Some(());
                        };
                        r.member(fields, seen, *to, depth)
                    })?;
                    let (fields, seen, to) = chosen?;
                    self.missing(fields, seen, to)?;
                }
                Def::Other => return None,
            },
            Type::Other => return None,
        }
        Some(())
    }

    /// Reads what `open` and `close` hold, one `item` at a time with commas between.
    #[inline]
    fn each(
        &mut self,
        open: u8,
        close: u8,
        depth: usize,
        mut item: impl FnMut(&mut Self, usize) -> Option<()>,
    ) -> Option<()> {
        if depth == DEPTH || !self.eat(open) {
            return None;
        }
        if self.eat(close) {
            return Some(());
        }
        loop {
            item(self, depth + 1)?;
            if self.eat(close) {
                return Some(());
            }
            if !self.eat(b',') {
                return None;
            }
        }
    }

    /// Takes `"key":`, if that is next as it stands, and nothing otherwise.
    #[inline]
    fn key(&mut self, key: &Key) -> bool {
        let Some(key) = &key.0 else { return false };
        if self.peek() != Some(b'"') {
            return false;
        }
        let from = self.at;
        let rest = &self.s.as_bytes()[from + 1..];
        if !rest.starts_with(key.as_bytes()) || rest.get(key.len()) != Some(&b'"') {
            return false;
        }
        self.at += key.len() + 2;
        let is = self.eat(b':');
        if !is {
            self.at = from;
        }
        is
    }

    /// Reads a member into its field, most often the one after the last; each field comes once.
    #[inline]
    fn member(&mut self, fields: &[Field], seen: &mut Seen, to: usize, depth: usize) -> Option<()> {
        let next = (Seen::BITS - seen.leading_zeros()) as usize;
        let i = match fields.get(next) {
            Some(f) if self.key(&f.key) => next,
            _ => fields.iter().position(|f| self.key(&f.key))?,
        };
        let f = &fields[i];
        if *seen >> i & 1 == 1 {
            return None;
        }
        *seen |= 1 << i;
        self.value(&f.of, to + f.at, depth)
    }

    /// Gives the fields that no member named their `None`.
    fn missing(&mut self, fields: &[Field], seen: Seen, to: usize) -> Option<()> {
        if seen.count_ones() as usize == fields.len() {
            return Some(());
        }
        for (i, f) in fields.iter().enumerate() {
            if seen >> i & 1 == 0 {
                if !f.optional {
                    return None;
                }
                self.slots[to + f.at] = 1;
            }
        }
        Some(())
    }

    #[inline]
    fn string(&mut self) -> Option<Cow<'_, str>> {
        if !self.eat(b'"') {
            return None;
        }
        let s = self.s.as_bytes();
        let from = self.at;
        while !matches!(s.get(self.at)?, b'"' | b'\\' | 0..0x20) {
            self.at += 1;
        }
        if s[self.at] == b'"' {
            self.at += 1;
            return Some(Cow::Borrowed(&self.s[from..self.at - 1]));
        }
        let (text, end) = json::string_at(self.s, from - 1)?;
        self.at = end;
        Some(Cow::Owned(text))
    }

    fn int(&mut self) -> Option<i64> {
        let text = self.number()?;
        text.parse().ok()
    }

    fn float(&mut self) -> Option<f64> {
        let text = self.number()?;
        if text.bytes().any(|c| matches!(c, b'.' | b'e' | b'E')) {
            return text.parse().ok().filter(|x: &f64| x.is_finite());
        }
        let n: i64 = text.parse().ok()?;
        (n.unsigned_abs() <= 1 << 53).then_some(n as f64)
    }

    /// The text of a number of the grammar of json.
    #[inline]
    fn number(&mut self) -> Option<&str> {
        self.peek()?;
        let s = self.s.as_bytes();
        let from = self.at;
        let digits = |mut at: usize| {
            let from = at;
            while s.get(at).is_some_and(u8::is_ascii_digit) {
                at += 1;
            }
            (at > from).then_some(at)
        };
        let first = from + usize::from(s[from] == b'-');
        let mut at = digits(first)?;
        if s[first] == b'0' && at > first + 1 {
            return None;
        }
        if s.get(at) == Some(&b'.') {
            at = digits(at + 1)?;
        }
        if matches!(s.get(at), Some(b'e' | b'E')) {
            at = digits(at + 1 + usize::from(matches!(s.get(at + 1), Some(b'+' | b'-'))))?;
        }
        self.at = at;
        Some(&self.s[from..at])
    }
}

/// The slots of `fields`.
fn width(fields: &[Field]) -> usize {
    fields.last().map_or(0, |f| f.at + f.width)
}

/// The json text of the value in `w`, or `None` when it has none or the plan does not know its type.
///
/// # Safety
/// `w` holds a value of `plan`'s type, whose blocks are live.
pub(crate) unsafe fn dump(w: &[u64], plan: &Plan) -> Option<String> {
    let mut out = String::with_capacity(256);
    // SAFETY: forwarded.
    unsafe { plan.write(&plan.root, w, &mut out) }?;
    out.shrink_to_fit();
    Some(out)
}

impl Plan {
    /// # Safety
    /// As [`dump`], for a value of type `t`.
    unsafe fn write(&self, t: &Type, w: &[u64], out: &mut String) -> Option<()> {
        match t {
            Type::Bool => out.push_str(if w[0] as u8 == 0 { "false" } else { "true" }),
            Type::Int => json::write_int(w[0] as i64, out),
            Type::Float => {
                let x = f64::from_bits(w[0]);
                if !x.is_finite() {
                    return None;
                }
                json::write_float(x, out);
            }
            // SAFETY: a `Str` slot holds a live block.
            Type::Str => json::write_str(unsafe { &*(w[0] as *const String) }, out),
            Type::Char => {
                json::write_str(char::from_u32(w[0] as u32)?.encode_utf8(&mut [0; 4]), out)
            }
            Type::Opt(_) if w[0] == 1 => out.push_str("null"),
            // SAFETY: the payload of a `Some`.
            Type::Opt(t) => unsafe { self.write(t, &w[1..], out) }?,
            Type::List(t, of) => {
                // SAFETY: a list slot holds a live block.
                let slots = unsafe { &*(w[0] as *const List) }.slots();
                let n = of.slots;
                out.push('[');
                for (i, x) in slots.chunks(n.max(1)).enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    // SAFETY: an element of the list.
                    unsafe { self.write(t, &x[..n], out) }?;
                }
                out.push(']');
            }
            Type::Dict(t, width) => {
                // SAFETY: a dict slot holds a live block.
                let slots = unsafe { &*(w[0] as *const Map) }.slots();
                out.push('{');
                for (i, e) in slots.chunks(1 + width).enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    // SAFETY: the key and the value of an entry.
                    unsafe {
                        json::write_str(&*(e[0] as *const String), out);
                        out.push(':');
                        self.write(t, &e[1..], out)?;
                    }
                }
                out.push('}');
            }
            Type::Tuple(ts) => {
                let mut at = 0;
                out.push('[');
                for (i, (t, width)) in ts.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    // SAFETY: a part of the tuple.
                    unsafe { self.write(t, &w[at..at + width], out) }?;
                    at += width;
                }
                out.push(']');
            }
            Type::Named(n) => match &self.defs[*n] {
                Def::Rec(fields) => {
                    out.push('{');
                    // SAFETY: the record's fields.
                    unsafe { self.write_fields(fields, w, false, out) }?;
                }
                Def::Sum {
                    written, variants, ..
                } => {
                    let v = variants.get(w[0] as usize)?;
                    let skip = variants[..w[0] as usize].iter().map(|v| width(&v.fields));
                    let at = 1 + skip.sum::<usize>();
                    out.push('{');
                    out.push_str(written);
                    json::write_str(&v.wire, out);
                    // SAFETY: the fields of the variant the value is.
                    unsafe { self.write_fields(&v.fields, &w[at..], true, out) }?;
                }
                Def::Other => return None,
            },
            Type::Other => return None,
        }
        Some(())
    }

    /// The members of `fields` and the end of their object; `more` when it has a member already.
    ///
    /// # Safety
    /// As [`Plan::write`], for the fields from `w` on.
    unsafe fn write_fields(
        &self,
        fields: &[Field],
        w: &[u64],
        more: bool,
        out: &mut String,
    ) -> Option<()> {
        for (i, f) in fields.iter().enumerate() {
            if i > 0 || more {
                out.push(',');
            }
            out.push_str(&f.written);
            // SAFETY: the caller's contract.
            unsafe { self.write(&f.of, &w[f.at..f.at + f.width], out) }?;
        }
        out.push('}');
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const DEFS: &str = r#""defs":{
        "P":{"rec":[{"n":"a","t":"int"},{"n":"b","w":"B \"b","t":{"opt":"str"}},{"n":"c","t":"float"}]},
        "S":{"sum":[{"n":"X","fs":[{"n":"x","t":"int"}]},{"n":"Y","w":"why","fs":[{"n":"p","t":{"named":"P"}},{"n":"y","t":{"opt":"bool"}}]}]},
        "T":{"rec":[{"n":"kids","t":{"list":{"named":"T"}}},{"n":"n","t":"int"}]},
        "N":{"new":true,"rec":[{"n":"v","t":{"list":"int"}}]},
        "D":{"rec":[{"n":"d","t":{"opt":"int"},"d":5}]}}"#;

    /// A document the plan reads has the value the other reader finds in it, and is written back alike by
    /// both; one it gives up on is `None`.
    fn read(root: &str, doc: &str) -> Option<String> {
        let schema = format!("{{\"root\":{root},{DEFS}}}");
        let plan = Plan::of(&schema);
        let slow = crate::jsonslots::parse(doc, &schema);
        let v = parse(doc, plan)?;
        assert_eq!(slow[0], crate::jsonslots::Slot::Word(0), "{doc}");
        assert_eq!(slow.len(), 1 + v.len() + crate::jsonslots::ERROR_WIDTH);
        let mut made = vec![0; slow.len()];
        // SAFETY: `made` has room for the slots, and both values live through the calls.
        unsafe {
            crate::abi::store_slots(made.as_mut_ptr(), slow);
            let text = dump(&v, plan);
            assert_eq!(text, crate::jsonslots::dump(&v, &schema), "{doc}");
            assert_eq!(text, dump(&made[1..=v.len()], plan), "{doc}");
            text
        }
    }

    #[test]
    fn a_document_reads_as_the_other_reader_reads_it() {
        for (root, doc, want) in [
            (r#""int""#, " -12 ", "-12"),
            (r#""int""#, "-9223372036854775808", "-9223372036854775808"),
            (r#""bool""#, "true", "true"),
            (r#""float""#, "-0.0", "-0.0"),
            (r#""float""#, "1e3", "1000.0"),
            (r#""float""#, "3", "3.0"),
            (r#""float""#, "0.1e-7", "1e-8"),
            (r#""char""#, r#""\u00e9""#, "\"é\""),
            (r#""str""#, r#""a\n\u0001\"é""#, r#""a\n\u0001\"é""#),
            (r#"{"opt":"int"}"#, "null", "null"),
            (r#"{"list":{"opt":"int"}}"#, "[1, null ,3]", "[1,null,3]"),
            (r#"{"list":{"tuple":[]}}"#, "[[],[]]", "[[],[]]"),
            (r#"{"list":"str"}"#, "[]", "[]"),
            (
                r#"{"tuple":["int",{"list":"str"}]}"#,
                r#"[1,["a"]]"#,
                r#"[1,["a"]]"#,
            ),
            (
                r#"{"dict":["str",{"list":"int"}]}"#,
                r#"{"b":[1],"a":[]}"#,
                r#"{"b":[1],"a":[]}"#,
            ),
            (r#"{"named":"N"}"#, "[1]", "[1]"),
            (
                r#"{"named":"P"}"#,
                r#"{"c":1,"a":2}"#,
                r#"{"a":2,"B \"b":null,"c":1.0}"#,
            ),
            (
                r#"{"named":"S"}"#,
                r#"{"tag":"X","x":1}"#,
                r#"{"tag":"X","x":1}"#,
            ),
            (
                r#"{"named":"S"}"#,
                r#"{"tag":"why","p":{"a":1,"c":2.5}}"#,
                r#"{"tag":"why","p":{"a":1,"B \"b":null,"c":2.5},"y":null}"#,
            ),
            (
                r#"{"named":"T"}"#,
                r#"{"kids":[{"kids":[],"n":1},{"n":2,"kids":[]}],"n":3}"#,
                r#"{"kids":[{"kids":[],"n":1},{"kids":[],"n":2}],"n":3}"#,
            ),
        ] {
            assert_eq!(read(root, doc).as_deref(), Some(want), "{doc}");
        }
    }

    #[test]
    fn what_is_wrong_or_unknown_is_left_to_the_other_reader() {
        let deep = "[".repeat(129) + &"]".repeat(129);
        let p = r#"{"named":"P"}"#;
        for (root, doc) in [
            (r#""int""#, ""),
            (r#""int""#, "1.0"),
            (r#""int""#, "01"),
            (r#""int""#, "-"),
            (r#""int""#, "9223372036854775808"),
            (r#""int""#, "1 2"),
            (r#""float""#, "1."),
            (r#""float""#, "1e999"),
            (r#""float""#, "9007199254740993"),
            (r#""char""#, r#""ab""#),
            (r#""str""#, "\"a"),
            (r#""str""#, "\"a\nb\""),
            (r#""str""#, r#""\ud800""#),
            (r#"{"list":"int"}"#, "[1,]"),
            (r#"{"list":"int"}"#, "[1"),
            (r#"{"list":"str"}"#, r#"["a",1]"#),
            (r#"{"list":"int"}"#, &deep),
            (r#"{"tuple":["int"]}"#, "[1,2]"),
            (r#"{"tuple":["int"]}"#, "[]"),
            (r#"{"dict":["str","int"]}"#, r#"{"a":1,"a":2}"#),
            (p, r#"{"a":1}"#),
            (p, r#"{"a":1,"c":1,"a":1}"#),
            (p, r#"{"a":1,"c":1,"z":1}"#),
            (p, r#"{"a":1,"c":1"#),
            (r#"{"named":"S"}"#, r#"{"x":1}"#),
            (r#"{"named":"S"}"#, r#"{"tag":"Z"}"#),
            (r#"{"named":"S"}"#, "{}"),
            // A name without its colon, and one that is no name as it stands.
            (p, r#"{"a" "c":1}"#),
            (p, r#"{"a":1,"c" "c":2}"#),
            (p, r#"{"a":1,"B "b":null,"c":1}"#),
            (r#"{"named":"S"}"#, r#"{"tag" "tag":"X","x":1}"#),
        ] {
            assert_eq!(read(root, doc), None, "{doc}");
            let schema = format!("{{\"root\":{root},{DEFS}}}");
            let slow = crate::jsonslots::parse(doc, &schema);
            assert_eq!(slow[0], crate::jsonslots::Slot::Word(1), "{doc}");
        }
        // Values of the type that only the other reader knows: an escaped key, a default, a late tag.
        for (root, doc) in [
            (p, r#"{"\u0061":1,"c":1}"#),
            (r#"{"named":"D"}"#, "{}"),
            (r#"{"named":"S"}"#, r#"{"x":1,"tag":"X"}"#),
            (r#"{"list":{"dict":["int","int"]}}"#, "[[[1,2]]]"),
        ] {
            assert_eq!(read(root, doc), None, "{doc}");
            let schema = format!("{{\"root\":{root},{DEFS}}}");
            let slow = crate::jsonslots::parse(doc, &schema);
            assert_eq!(slow[0], crate::jsonslots::Slot::Word(0), "{doc}");
        }
    }

    /// Documents near to good ones, each with some bytes taken out, put in or moved, are read by the plan only as the
    /// other reader reads them.
    #[test]
    fn a_document_with_faults_reads_as_the_other_reader_reads_it() {
        let docs = [
            (r#"{"named":"P"}"#, r#"{"c":1,"a":2}"#),
            (r#"{"named":"P"}"#, r#"{"a":1,"B \"b":null,"c":2.5}"#),
            (
                r#"{"named":"S"}"#,
                r#"{"tag":"why","p":{"a":1,"c":2.5},"y":null}"#,
            ),
            (r#"{"named":"T"}"#, r#"{"kids":[{"kids":[],"n":1}],"n":3}"#),
            (r#"{"dict":["str",{"list":"int"}]}"#, r#"{"b":[1],"a":[]}"#),
            (r#"{"list":{"opt":"float"}}"#, r#"[1, null ,-3.5e2]"#),
        ];
        let bits = [
            "\"", ",", ":", "{", "}", "[", "]", "\\", " ", "0", "1", "-", ".", "e", "null",
            "\"a\":", "\"a\" ", "\"c\":1", "\"tag\"", "\\u0061", "\u{e9}",
        ];
        let mut x = 88172645463325252u64;
        let mut roll = |n: usize| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x % n as u64) as usize
        };
        for n in 0..30_000 {
            let (root, doc) = docs[n % docs.len()];
            let mut doc: Vec<char> = doc.chars().collect();
            for _ in 0..=roll(3) {
                let at = roll(doc.len() + 1);
                let end = (at + roll(4)).min(doc.len());
                match roll(3) {
                    0 => drop(doc.drain(at..end)),
                    1 => drop(doc.splice(at..at, bits[roll(bits.len())].chars())),
                    _ => {
                        let part: Vec<char> = doc.drain(at..end).collect();
                        let to = roll(doc.len() + 1);
                        doc.splice(to..to, part);
                    }
                }
            }
            read(root, &doc.iter().collect::<String>());
        }
    }
}
