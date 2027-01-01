//! `json.parse[T]` and `json.dump[T]` over native slots (17.3, R874 to R877): the same schema
//! and rules as `yan-interp/src/jsonwire.rs`, on the slot layout of `yan-mir`'s shapes. A value
//! is its slots in order; a record is its fields, a sum is a tag then every variant's fields,
//! `Option` is a sum of `Some` (tag 0) and `None`, a tuple is its parts.

use crate::elem::Stored;
use crate::json::{self, Json, Pos, Reason};
#[allow(unused_imports)]
use crate::os::prelude::*;
use crate::wireslots::{Heap, Raw};

/// The tag key of a sum's object, `@wire(tag: ...)` or `tag` (R886).
pub(crate) fn tag(def: &Json) -> &str {
    match get(def, "tag") {
        Some(Json::Str(s)) => s,
        _ => "tag",
    }
}

/// Whether the type has `@wire(unknown: "ignore")` (R886).
pub(crate) fn ignores(def: &Json) -> bool {
    matches!(get(def, "unk"), Some(Json::Bool(true)))
}

/// The type of the one field of a newtype, whose value stands for it (R875).
pub(crate) fn inner(def: &Json) -> Option<&Json> {
    match get(def, "new") {
        Some(Json::Bool(true)) => items(get(def, "rec")?).first().and_then(|f| get(f, "t")),
        _ => None,
    }
}

/// A slot before its blocks exist, so a failed decode leaks nothing.
#[derive(Debug, PartialEq)]
pub enum Slot {
    Word(u64),
    Str(String),
    /// A list of elements stored so, as their images.
    List(Stored, Vec<Slot>),
    /// A dict with keys encoded by `schema` (`crate::map`), as key and value slots in order.
    Map {
        schema: String,
        kw: usize,
        vw: usize,
        entries: Vec<(Vec<Slot>, Vec<Slot>)>,
    },
}

impl Slot {
    /// A list of `n` elements whose slots are `elems`. One of no slots has an image of one word
    /// (`List::stride`), so that the images count the elements.
    pub(crate) fn list(of: Stored, n: usize, mut elems: Vec<Slot>) -> Slot {
        if of.slots == 0 {
            elems.extend((0..n).map(|_| Slot::Word(0)));
        }
        Slot::List(of, elems)
    }
}

type Fail = (usize, Reason);
type D = Result<(), Fail>;

pub(crate) fn get<'a>(o: &'a Json, k: &str) -> Option<&'a Json> {
    match o {
        Json::Object(fs) => get_in(fs, k),
        _ => None,
    }
}

fn get_in<'a>(fs: &'a [(String, Json)], k: &str) -> Option<&'a Json> {
    fs.iter().find(|(n, _)| n == k).map(|(_, v)| v)
}

pub(crate) fn items(j: &Json) -> &[Json] {
    match j {
        Json::Array(xs) => xs,
        _ => &[],
    }
}

pub(crate) fn text(j: Option<&Json>) -> &str {
    match j {
        Some(Json::Str(s)) => s,
        _ => "",
    }
}

/// The key or tag value a field or variant has on the wire.
pub(crate) fn wire(d: &Json) -> &str {
    match get(d, "w") {
        Some(Json::Str(s)) => s,
        _ => text(get(d, "n")),
    }
}

/// Encode decoded key slots before allocating any native or checked Core blocks.
fn encode_key(layout: &crate::map::Layout, slots: &[Slot]) -> Vec<u8> {
    struct Decoded<'a>(&'a [Slot]);

    impl crate::map::Blocks for Decoded<'_> {
        type Err = core::convert::Infallible;

        fn text(&self, word: u64) -> Result<alloc::borrow::Cow<'_, str>, Self::Err> {
            let Slot::Str(s) = &self.0[word as usize] else {
                unreachable!("a text slot")
            };
            Ok(alloc::borrow::Cow::Borrowed(s))
        }

        fn bytes(&self, _: u64) -> Result<alloc::borrow::Cow<'_, [u8]>, Self::Err> {
            unreachable!("the supported decoded key layouts have no byte blocks")
        }
    }

    let words = slots
        .iter()
        .enumerate()
        .map(|(i, s)| match s {
            Slot::Word(w) => *w,
            Slot::Str(_) => i as u64,
            _ => unreachable!("a key slot"),
        })
        .collect::<Vec<_>>();
    let Ok(encoded) = layout.encode(&words, &Decoded(slots));
    encoded
}

/// All maps in a decoded value have distinct keys under native lookup equality.
pub fn unique_map_keys(slots: &[Slot]) -> bool {
    slots.iter().all(|s| match s {
        Slot::Map {
            schema, entries, ..
        } => {
            let layout = crate::map::Layout::parse(schema);
            let mut index = crate::map::KeyIndex::default();
            entries
                .iter()
                .all(|(k, v)| index.push(encode_key(&layout, k)).is_some() && unique_map_keys(v))
        }
        Slot::List(_, xs) => unique_map_keys(xs),
        _ => true,
    })
}

fn kind(j: &Json) -> &'static str {
    match j {
        Json::Null => "null",
        Json::Bool(_) => "bool",
        Json::Int(_) => "int",
        Json::Float(_) => "float",
        Json::Str(_) => "str",
        Json::Array(_) => "array",
        Json::Object(_) => "object",
    }
}

fn expected(t: &Json) -> String {
    match t {
        Json::Str(s) => s.clone(),
        Json::Object(o) => match o.first() {
            Some((k, Json::Str(n))) if k == "named" => n.clone(),
            Some((k, Json::Array(kv))) if k == "dict" && kv[0] == Json::Str("str".into()) => {
                "object".into()
            }
            // A dict of any other key is an array of `[key, value]` pairs (R875).
            Some((k, _)) => match k.as_str() {
                "opt" | "list" | "set" | "tuple" | "dict" => "array".into(),
                k => k.into(),
            },
            None => String::new(),
        },
        _ => String::new(),
    }
}

fn kid(p: &Pos, i: usize) -> &Pos {
    p.kids.get(i).unwrap_or(p)
}

pub(crate) struct Cx<'a> {
    defs: &'a Json,
}

impl<'a> Cx<'a> {
    pub(crate) fn new(schema: &'a Json) -> Self {
        Cx {
            defs: get(schema, "defs").unwrap_or(&Json::Null),
        }
    }

    pub(crate) fn def(&self, n: &str) -> &Json {
        get(self.defs, n).unwrap_or(&Json::Null)
    }

    /// The slots of a value of type `t`.
    pub(crate) fn width(&self, t: &Json) -> usize {
        match t {
            Json::Str(_) => 1,
            Json::Object(o) => match o.first() {
                Some((k, v)) => match k.as_str() {
                    "opt" => 1 + self.width(v),
                    "tuple" => items(v).iter().map(|t| self.width(t)).sum(),
                    "named" => {
                        let def = self.def(text(Some(v)));
                        if let Some(rec) = get(def, "rec") {
                            self.fields_width(rec)
                        } else {
                            let vs = get(def, "sum").map_or(&[][..], items);
                            1 + vs
                                .iter()
                                .map(|v| self.fields_width(get(v, "fs").unwrap_or(&Json::Null)))
                                .sum::<usize>()
                        }
                    }
                    _ => 1,
                },
                None => 0,
            },
            _ => 0,
        }
    }

    /// The `crate::map` key schema of type `t`, if it can be a native dict key.
    fn key_schema(&self, t: &Json, out: &mut String) -> Option<()> {
        let fields = |me: &Self, fs: &Json, out: &mut String| {
            items(fs)
                .iter()
                .try_for_each(|f| me.key_schema(get(f, "t")?, out))
        };
        match t {
            Json::Str(n) => out.push_str(match n.as_str() {
                "bool" => "b",
                "int" => "i64",
                "float" => "f",
                "str" => "s",
                "char" => "c",
                _ => return None,
            }),
            Json::Object(o) => {
                let (k, v) = o.first()?;
                match k.as_str() {
                    "opt" => {
                        out.push_str("<Some|");
                        self.key_schema(v, out)?;
                        out.push_str(";None|;>");
                    }
                    "tuple" => {
                        out.push('(');
                        for t in items(v) {
                            self.key_schema(t, out)?;
                        }
                        out.push(')');
                    }
                    "named" => {
                        let n = text(Some(v));
                        let def = self.def(n);
                        if let Some(rec) = get(def, "rec") {
                            out.push('{');
                            out.push_str(n);
                            out.push('|');
                            fields(self, rec, out)?;
                            out.push('}');
                        } else {
                            out.push('<');
                            for v in get(def, "sum").map_or(&[][..], items) {
                                out.push_str(text(get(v, "n")));
                                out.push('|');
                                fields(self, get(v, "fs").unwrap_or(&Json::Null), out)?;
                                out.push(';');
                            }
                            out.push('>');
                        }
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
        Some(())
    }

    fn fields_width(&self, fs: &Json) -> usize {
        items(fs)
            .iter()
            .map(|f| self.width(get(f, "t").unwrap_or(&Json::Null)))
            .sum()
    }

    fn mismatch(&self, path: &str, t: &Json, j: &Json, p: &Pos) -> Fail {
        (
            p.at,
            Reason::Mismatch {
                path: path.into(),
                expected: expected(t),
                found: kind(j).into(),
            },
        )
    }

    fn decode(&self, t: &Json, j: &Json, p: &Pos, path: &str, out: &mut Vec<Slot>) -> D {
        let bad = || self.mismatch(path, t, j, p);
        let invalid = |msg: &str| {
            (
                p.at,
                Reason::Invalid {
                    path: path.into(),
                    msg: msg.into(),
                },
            )
        };
        match t {
            Json::Str(n) => match (n.as_str(), j) {
                ("bool", Json::Bool(b)) => out.push(Slot::Word(u64::from(*b))),
                ("int", Json::Int(i)) => out.push(Slot::Word(*i as u64)),
                ("float", Json::Float(f)) => out.push(Slot::Word(f.to_bits())),
                ("float", Json::Int(i)) if i.unsigned_abs() <= 1 << 53 => {
                    out.push(Slot::Word((*i as f64).to_bits()));
                }
                ("float", Json::Int(_)) => return Err((p.at, Reason::Range)),
                ("str", Json::Str(s)) => out.push(Slot::Str(s.clone())),
                ("char", Json::Str(s)) if s.chars().count() == 1 => {
                    out.push(Slot::Word(s.chars().next().map_or(0, u64::from)));
                }
                ("char", Json::Str(_)) => return Err(invalid("expected one character")),
                _ => return Err(bad()),
            },
            Json::Object(o) => {
                let (k, v) = o.first().expect("a schema");
                match (k.as_str(), v, j) {
                    ("opt", _, Json::Null) => {
                        out.push(Slot::Word(1));
                        out.extend((0..self.width(v)).map(|_| Slot::Word(0)));
                    }
                    ("opt", t, _) => {
                        out.push(Slot::Word(0));
                        self.decode(t, j, p, path, out)?;
                    }
                    ("list", t, Json::Array(xs)) => {
                        let mut elems = Vec::new();
                        for (i, x) in xs.iter().enumerate() {
                            self.decode(t, x, kid(p, i), &format!("{path}[{i}]"), &mut elems)?;
                        }
                        let at = text(get_in(o, "at"));
                        let of = Stored::new(self.width(t), at);
                        out.push(Slot::list(of, xs.len(), elems));
                    }
                    ("set", t, Json::Array(xs)) => {
                        let mut schema = String::new();
                        if self.key_schema(t, &mut schema).is_none() {
                            return Err(invalid("a key type native code cannot hash yet"));
                        }
                        let layout = crate::map::Layout::parse(&schema);
                        let mut index = crate::map::KeyIndex::default();
                        let mut entries: Vec<(Vec<Slot>, Vec<Slot>)> = Vec::new();
                        for (i, x) in xs.iter().enumerate() {
                            let (here, mut k) = (format!("{path}[{i}]"), Vec::new());
                            self.decode(t, x, kid(p, i), &here, &mut k)?;
                            if index.push(encode_key(&layout, &k)).is_none() {
                                return Err((
                                    kid(p, i).at,
                                    Reason::Invalid {
                                        path: here,
                                        msg: "duplicate element".into(),
                                    },
                                ));
                            }
                            entries.push((k, Vec::new()));
                        }
                        // A native set is a map whose values have no slots.
                        out.push(Slot::Map {
                            schema,
                            kw: self.width(t),
                            vw: 0,
                            entries,
                        });
                    }
                    ("dict", kv, _) => {
                        let [kt, vt] = items(kv) else {
                            return Err(bad());
                        };
                        let mut schema = String::new();
                        if self.key_schema(kt, &mut schema).is_none() {
                            return Err(invalid("a key type native code cannot hash yet"));
                        }
                        let mut entries: Vec<(Vec<Slot>, Vec<Slot>)> = Vec::new();
                        match (kt, j) {
                            (Json::Str(k), Json::Object(fs)) if k == "str" => {
                                for (i, (name, x)) in fs.iter().enumerate() {
                                    let mut v = Vec::new();
                                    self.decode(
                                        vt,
                                        x,
                                        kid(p, i),
                                        &format!("{path}.{name}"),
                                        &mut v,
                                    )?;
                                    let k = vec![Slot::Str(name.clone())];
                                    // parse_pos already rejects duplicate object members.
                                    entries.push((k, v));
                                }
                            }
                            (Json::Str(k), _) if k == "str" => return Err(bad()),
                            (_, Json::Array(xs)) => {
                                let layout = crate::map::Layout::parse(&schema);
                                let mut index = crate::map::KeyIndex::default();
                                for (i, x) in xs.iter().enumerate() {
                                    let here = format!("{path}[{i}]");
                                    let q = kid(p, i);
                                    let pair = match x {
                                        Json::Array(pair) if pair.len() == 2 => pair,
                                        _ => {
                                            return Err((
                                                q.at,
                                                Reason::Mismatch {
                                                    path: here,
                                                    expected: "array".into(),
                                                    found: kind(x).into(),
                                                },
                                            ));
                                        }
                                    };
                                    let (mut k, mut v) = (Vec::new(), Vec::new());
                                    self.decode(
                                        kt,
                                        &pair[0],
                                        kid(q, 0),
                                        &format!("{here}[0]"),
                                        &mut k,
                                    )?;
                                    self.decode(
                                        vt,
                                        &pair[1],
                                        kid(q, 1),
                                        &format!("{here}[1]"),
                                        &mut v,
                                    )?;
                                    if index.push(encode_key(&layout, &k)).is_none() {
                                        return Err((
                                            q.at,
                                            Reason::Invalid {
                                                path: here,
                                                msg: "duplicate key".into(),
                                            },
                                        ));
                                    }
                                    entries.push((k, v));
                                }
                            }
                            _ => return Err(bad()),
                        }
                        out.push(Slot::Map {
                            schema,
                            kw: self.width(kt),
                            vw: self.width(vt),
                            entries,
                        });
                    }
                    ("tuple", ts, Json::Array(xs)) => {
                        let ts = items(ts);
                        if ts.len() != xs.len() {
                            return Err(bad());
                        }
                        for (i, (t, x)) in ts.iter().zip(xs).enumerate() {
                            self.decode(t, x, kid(p, i), &format!("{path}[{i}]"), out)?;
                        }
                    }
                    ("named", Json::Str(n), _) => self.named(n, t, j, p, path, out)?,
                    _ => return Err(bad()),
                }
            }
            _ => return Err(bad()),
        }
        Ok(())
    }

    fn named(&self, n: &str, t: &Json, j: &Json, p: &Pos, path: &str, out: &mut Vec<Slot>) -> D {
        let def = self.def(n);
        if let Some(t) = inner(def) {
            return self.decode(t, j, p, path, out);
        }
        let Json::Object(fs) = j else {
            return Err(self.mismatch(path, t, j, p));
        };
        if let Some(rec) = get(def, "rec") {
            return self.fields(rec, fs, p, path, None, ignores(def), out);
        }
        let vs = get(def, "sum").map_or(&[][..], items);
        let names = || vs.iter().map(wire).collect::<Vec<_>>().join("|");
        let key = tag(def);
        let Some(i) = fs.iter().position(|(k, _)| k == key) else {
            return Err((
                p.at,
                Reason::Missing {
                    path: path.into(),
                    field: key.into(),
                },
            ));
        };
        let tag_path = format!("{path}.{key}");
        let Json::Str(tag) = &fs[i].1 else {
            return Err((
                kid(p, i).at,
                Reason::Mismatch {
                    path: tag_path,
                    expected: "str".into(),
                    found: kind(&fs[i].1).into(),
                },
            ));
        };
        let Some(chosen) = vs.iter().position(|v| wire(v) == tag.as_str()) else {
            return Err((
                kid(p, i).at,
                Reason::Mismatch {
                    path: tag_path,
                    expected: names(),
                    found: tag.clone(),
                },
            ));
        };
        out.push(Slot::Word(chosen as u64));
        for (k, v) in vs.iter().enumerate() {
            let decl = get(v, "fs").unwrap_or(&Json::Null);
            if k == chosen {
                self.fields(decl, fs, p, path, Some(i), ignores(def), out)?;
            } else {
                out.extend((0..self.fields_width(decl)).map(|_| Slot::Word(0)));
            }
        }
        Ok(())
    }

    /// The members of `fs` against the declared fields `decl`; `skip` is the tag member.
    #[allow(clippy::too_many_arguments)]
    fn fields(
        &self,
        decl: &Json,
        fs: &[(String, Json)],
        p: &Pos,
        path: &str,
        skip: Option<usize>,
        ignore: bool,
        out: &mut Vec<Slot>,
    ) -> D {
        let decl = items(decl);
        for (i, (k, _)) in fs.iter().enumerate() {
            if !ignore && Some(i) != skip && !decl.iter().any(|f| wire(f) == k.as_str()) {
                return Err((
                    kid(p, i).at,
                    Reason::Unknown {
                        path: path.into(),
                        field: k.clone(),
                    },
                ));
            }
        }
        for f in decl {
            let key = wire(f);
            let t = get(f, "t").unwrap_or(&Json::Null);
            let here = format!("{path}.{key}");
            match fs.iter().position(|(k, _)| k == key) {
                Some(i) => self.decode(t, &fs[i].1, kid(p, i), &here, out)?,
                None if get(f, "d").is_some() => {
                    let d = get(f, "d").unwrap_or(&Json::Null);
                    let at = Pos {
                        at: p.at,
                        kids: vec![],
                    };
                    self.decode(t, d, &at, &here, out)?;
                }
                None if get(t, "opt").is_some() => {
                    out.push(Slot::Word(1));
                    out.extend((0..self.width(t) - 1).map(|_| Slot::Word(0)));
                }
                None => {
                    return Err((
                        p.at,
                        Reason::Missing {
                            path: path.into(),
                            field: key.into(),
                        },
                    ));
                }
            }
        }
        Ok(())
    }

    /// Reads a value of type `t` from `w`, which is exactly its slots.
    fn encode<H: Heap>(&self, h: &H, t: &Json, w: &[u64]) -> Result<Json, Enc<H::Err>> {
        Ok(match t {
            Json::Str(n) => match n.as_str() {
                "bool" => Json::Bool(w[0] & 0xff != 0),
                "int" => Json::Int(w[0] as i64),
                "float" if f64::from_bits(w[0]).is_finite() => Json::Float(f64::from_bits(w[0])),
                "str" => Json::Str(h.text(w[0]).map_err(Enc::Heap)?),
                "char" => Json::Str(char::from_u32(w[0] as u32).ok_or(Enc::No)?.to_string()),
                _ => return Err(Enc::No),
            },
            Json::Object(o) => {
                let (k, t) = o.first().ok_or(Enc::No)?;
                match k.as_str() {
                    "opt" if w[0] == 1 => Json::Null,
                    "opt" => self.encode(h, t, &w[1..])?,
                    "list" => {
                        let data = h.list(w[0]).map_err(Enc::Heap)?;
                        let n = self.width(t);
                        Json::Array(
                            data.chunks(n.max(1))
                                .map(|x| self.encode(h, t, &x[..n]))
                                .collect::<Result<_, _>>()?,
                        )
                    }
                    "set" => {
                        let data = h.map(w[0]).map_err(Enc::Heap)?;
                        let n = self.width(t);
                        Json::Array(
                            data.chunks(n.max(1))
                                .map(|x| self.encode(h, t, &x[..n]))
                                .collect::<Result<_, _>>()?,
                        )
                    }
                    "dict" => {
                        let [kt, vt] = items(t) else {
                            return Err(Enc::No);
                        };
                        let (kw, vw) = (self.width(kt), self.width(vt));
                        let data = h.map(w[0]).map_err(Enc::Heap)?;
                        let entries = data.chunks((kw + vw).max(1)).map(|e| {
                            Ok((
                                self.encode(h, kt, &e[..kw])?,
                                self.encode(h, vt, &e[kw..kw + vw])?,
                            ))
                        });
                        if *kt == Json::Str("str".into()) {
                            Json::Object(
                                entries
                                    .map(|e| match e? {
                                        (Json::Str(k), v) => Ok((k, v)),
                                        _ => Err(Enc::No),
                                    })
                                    .collect::<Result<_, _>>()?,
                            )
                        } else {
                            Json::Array(
                                entries
                                    .map(|e| e.map(|(k, v)| Json::Array(vec![k, v])))
                                    .collect::<Result<_, _>>()?,
                            )
                        }
                    }
                    "tuple" => {
                        let mut at = 0;
                        let mut out = Vec::new();
                        for t in items(t) {
                            let n = self.width(t);
                            out.push(self.encode(h, t, &w[at..at + n])?);
                            at += n;
                        }
                        Json::Array(out)
                    }
                    "named" => {
                        let def = self.def(text(Some(t)));
                        if let Some(t) = inner(def) {
                            return self.encode(h, t, w);
                        }
                        let mut out = Vec::new();
                        let (decl, mut at) = if let Some(rec) = get(def, "rec") {
                            (rec, 0)
                        } else {
                            let vs = get(def, "sum").map_or(&[][..], items);
                            let chosen = w[0] as usize;
                            let mut at = 1;
                            for v in &vs[..chosen] {
                                at += self.fields_width(get(v, "fs").unwrap_or(&Json::Null));
                            }
                            let v = vs.get(chosen).ok_or(Enc::No)?;
                            out.push((tag(def).to_owned(), Json::Str(wire(v).into())));
                            (get(v, "fs").unwrap_or(&Json::Null), at)
                        };
                        for f in items(decl) {
                            let t = get(f, "t").unwrap_or(&Json::Null);
                            let n = self.width(t);
                            out.push((wire(f).to_owned(), self.encode(h, t, &w[at..at + n])?));
                            at += n;
                        }
                        Json::Object(out)
                    }
                    _ => return Err(Enc::No),
                }
            }
            _ => return Err(Enc::No),
        })
    }
}

/// Why a value has no json form: the type cannot be encoded, or the heap could not be read.
enum Enc<E> {
    No,
    Heap(E),
}

pub(crate) fn word(x: usize) -> Slot {
    Slot::Word(x as u64)
}

/// Number of Str payload slots of each error-reason variant, in ABI tag order.
pub const REASON_STRINGS: &[usize] = &[1, 0, 1, 0, 3, 2, 2, 2];

/// A `JsonError`: line, column, then the `JsonReason` as a tag and every variant's fields.
fn error(src: &str, at: usize, reason: Reason) -> Vec<Slot> {
    let (line, col) = json::line_col(src, at);
    let mut r: Vec<Slot> = Vec::new();
    let null = || Slot::Word(0);
    let (tag, pick): (usize, Vec<Slot>) = match reason {
        Reason::Syntax(m) => (0, vec![Slot::Str(m)]),
        Reason::Depth => (1, vec![]),
        Reason::Duplicate(k) => (2, vec![Slot::Str(k)]),
        Reason::Range => (3, vec![]),
        Reason::Mismatch {
            path,
            expected,
            found,
        } => (
            4,
            vec![Slot::Str(path), Slot::Str(expected), Slot::Str(found)],
        ),
        Reason::Missing { path, field } => (5, vec![Slot::Str(path), Slot::Str(field)]),
        Reason::Unknown { path, field } => (6, vec![Slot::Str(path), Slot::Str(field)]),
        Reason::Invalid { path, msg } => (7, vec![Slot::Str(path), Slot::Str(msg)]),
    };
    // Field counts of Syntax, Depth, Duplicate, Range, Mismatch, Missing, Unknown, Invalid, the
    // variants of the std `JsonReason`.
    let mut pick = pick.into_iter();
    r.push(word(line));
    r.push(word(col));
    r.push(word(tag));
    for (i, n) in REASON_STRINGS.iter().copied().enumerate() {
        for _ in 0..n {
            r.push(if i == tag {
                pick.next().unwrap_or_else(null)
            } else {
                null()
            });
        }
    }
    r
}

/// The slots of a `JsonError`.
pub(crate) const ERROR_WIDTH: usize = 14;

/// The slots of `Result[T, JsonError]` for parsing `src` against `schema`.
pub fn parse(src: &str, schema: &str) -> Vec<Slot> {
    let sc = json::parse(schema, 128).expect("the elaborator's schema");
    let cx = Cx::new(&sc);
    let root = get(&sc, "root").unwrap_or(&Json::Null);
    let ok_width = cx.width(root);
    let failed = |slots: Vec<Slot>| {
        let mut out = vec![Slot::Word(1)];
        out.extend((0..ok_width).map(|_| Slot::Word(0)));
        out.extend(slots);
        out
    };
    let (j, pos) = match json::parse_pos(src, 128) {
        Ok(x) => x,
        Err(e) => return failed(syntax_error(&e)),
    };
    let mut value = vec![Slot::Word(0)];
    match cx.decode(root, &j, &pos, "$", &mut value) {
        Ok(()) => {
            // Ok is tag 0; the Err slots stay zero.
            value.extend((0..ERROR_WIDTH).map(|_| Slot::Word(0)));
            value
        }
        Err((at, reason)) => failed(error(src, at, reason)),
    }
}

/// The slots of a `std.json.Value` (R569): its tag, then the fields of `Bool`, `Int`, `Float`,
/// `Str`, `Array` and `Object` in order.
pub const VALUE_WIDTH: usize = 7;
/// How a `list[Value]` holds one, as `yan-mir`'s layout query gives it.
pub const VALUE_ELEM: &str = "16 0u1 1u1?1=1 8i8?2=2 8u8?3=3 8u8?4=4 8u8?5=5 8u8?6=6";

fn value_slots(j: Json) -> Vec<Slot> {
    let (tag, field) = match j {
        Json::Null => (0, None),
        Json::Bool(b) => (1, Some(Slot::Word(u64::from(b)))),
        Json::Int(i) => (2, Some(Slot::Word(i as u64))),
        Json::Float(f) => (3, Some(Slot::Word(f.to_bits()))),
        Json::Str(s) => (4, Some(Slot::Str(s))),
        Json::Array(xs) => (
            5,
            Some(Slot::List(
                Stored::new(VALUE_WIDTH, VALUE_ELEM),
                xs.into_iter().flat_map(value_slots).collect(),
            )),
        ),
        Json::Object(fs) => (
            6,
            Some(Slot::Map {
                schema: "s".into(),
                kw: 1,
                vw: VALUE_WIDTH,
                entries: fs
                    .into_iter()
                    .map(|(k, v)| (vec![Slot::Str(k)], value_slots(v)))
                    .collect(),
            }),
        ),
    };
    let mut out: Vec<Slot> = (0..VALUE_WIDTH).map(|_| Slot::Word(0)).collect();
    out[0] = word(tag);
    if let Some(f) = field {
        out[tag] = f;
    }
    out
}

/// The slots of `Result[T, JsonError]` for `ok`, the slots of a `T` that takes `ok_width`.
fn result(ok_width: usize, ok: Result<Vec<Slot>, json::JsonError>) -> Vec<Slot> {
    let mut out = Vec::new();
    match ok {
        Ok(v) => {
            out.push(Slot::Word(0));
            out.extend(v);
            out.extend((0..ERROR_WIDTH).map(|_| Slot::Word(0)));
        }
        Err(e) => {
            out.push(Slot::Word(1));
            out.extend((0..ok_width).map(|_| Slot::Word(0)));
            out.extend(syntax_error(&e));
        }
    }
    out
}

/// The slots of `Result[Value, JsonError]` for `json.parse_value(src, max_depth)` (R571).
pub fn parse_value(src: &str, max_depth: usize) -> Vec<Slot> {
    result(VALUE_WIDTH, json::parse(src, max_depth).map(value_slots))
}

/// The slots of `Result[float, JsonError]` for `json.parse_float(src, max_depth)` (R575).
pub fn parse_float(src: &str, max_depth: usize) -> Vec<Slot> {
    let ok = json::parse_float(src, max_depth).map(|f| vec![Slot::Word(f.to_bits())]);
    result(1, ok)
}

fn value_json<H: Heap>(h: &H, w: &[u64]) -> Result<Json, H::Err> {
    Ok(match w[0] {
        0 => Json::Null,
        1 => Json::Bool(w[1] & 0xff != 0),
        2 => Json::Int(w[2] as i64),
        3 => Json::Float(f64::from_bits(w[3])),
        4 => Json::Str(h.text(w[4])?),
        5 => Json::Array(
            h.list(w[5])?
                .chunks(VALUE_WIDTH)
                .map(|x| value_json(h, x))
                .collect::<Result<_, _>>()?,
        ),
        _ => Json::Object(
            h.map(w[6])?
                .chunks(1 + VALUE_WIDTH)
                .map(|e| Ok((h.text(e[0])?, value_json(h, &e[1..])?)))
                .collect::<Result<_, _>>()?,
        ),
    })
}

/// `json.dump_value(v, indent)` of the `Value` in `w` (R572).
pub fn dump_value_in<H: Heap>(
    h: &H,
    w: &[u64],
    indent: Option<usize>,
) -> Result<Result<String, json::DumpError>, H::Err> {
    Ok(json::dump(&value_json(h, w)?, indent))
}

/// [`dump_value_in`] over native blocks.
///
/// # Safety
/// `w` holds a `Value`'s slots; the chosen variant's blocks are live.
pub unsafe fn dump_value(w: &[u64], indent: Option<usize>) -> Result<String, json::DumpError> {
    match dump_value_in(&Raw, w, indent) {
        Ok(s) => s,
        Err(never) => match never {},
    }
}

fn syntax_error(e: &json::JsonError) -> Vec<Slot> {
    let mut slots = error("", 0, e.reason.clone());
    slots[0] = word(e.line);
    slots[1] = word(e.col);
    slots
}

/// The json text of the value in `w` against `schema`, or `None` when it has no json form
/// (a non-finite float), reading blocks through `h`.
pub fn dump_in<H: Heap>(h: &H, w: &[u64], schema: &str) -> Result<Option<String>, H::Err> {
    let sc = json::parse(schema, 128).expect("the elaborator's schema");
    let cx = Cx::new(&sc);
    let Some(root) = get(&sc, "root") else {
        return Ok(None);
    };
    match cx.encode(h, root, w) {
        Ok(j) => Ok(json::dump(&j, None).ok()),
        Err(Enc::No) => Ok(None),
        Err(Enc::Heap(e)) => Err(e),
    }
}

/// [`dump_in`] over native blocks.
///
/// # Safety
/// `w` holds the slots of the schema's root type; its `Str`, `List` and `Map` slots point to
/// live blocks.
pub unsafe fn dump(w: &[u64], schema: &str) -> Option<String> {
    match dump_in(&Raw, w, schema) {
        Ok(s) => s,
        Err(never) => match never {},
    }
}

/// The slot count of the schema's root type.
pub fn root_width(schema: &str) -> usize {
    let sc = json::parse(schema, 128).expect("the elaborator's schema");
    let cx = Cx::new(&sc);
    cx.width(get(&sc, "root").unwrap_or(&Json::Null))
}

/// `line L, col C: reason` (R573) for the 14 slots of a `JsonError`, reading blocks through `h`.
pub fn show_error_in<H: Heap>(h: &H, w: &[u64]) -> Result<String, H::Err> {
    let st = |i: usize| h.text(w[i]);
    let reason = match w[2] {
        0 => st(3)?,
        1 => "nesting exceeds max_depth".into(),
        2 => format!("duplicate key {:?}", st(4)?),
        4 => format!("{}: expected {}, found {}", st(5)?, st(6)?, st(7)?),
        5 => format!("{}: missing field {:?}", st(8)?, st(9)?),
        6 => format!("{}: unknown field {:?}", st(10)?, st(11)?),
        7 => format!("{}: {}", st(12)?, st(13)?),
        _ => "number out of range".into(),
    };
    Ok(format!(
        "line {}, col {}: {reason}",
        w[0] as i64, w[1] as i64
    ))
}

/// [`show_error_in`] over native blocks.
///
/// # Safety
/// The `Str` slots of the chosen variant point to live blocks.
pub unsafe fn show_error(w: &[u64]) -> String {
    match show_error_in(&Raw, w) {
        Ok(s) => s,
        Err(never) => match never {},
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SCHEMA: &str = r#"{"root":{"named":"P"},"defs":{"P":{"rec":[{"n":"a","t":"int"},{"n":"b","t":{"opt":"str"}}]}}}"#;

    #[test]
    fn typed_dictionaries_keep_order_and_compare_canonical_keys() {
        let sc = r#"{"root":{"dict":["float","int"]}}"#;
        let ok = parse("[[2.0,1],[1.0,2]]", sc);
        assert!(matches!(&ok[1], Slot::Map { entries, .. }
            if entries[0].0 == [Slot::Word(2.0f64.to_bits())]));
        assert_eq!(parse("[[0.0,1],[-0.0,2]]", sc)[0], Slot::Word(1));

        let sc = r#"{"root":{"dict":["str","int"]}}"#;
        let ok = parse(r#"{"b":1,"a":2}"#, sc);
        assert!(matches!(&ok[1], Slot::Map { entries, .. }
            if entries[0].0 == [Slot::Str("b".into())]));
    }

    #[test]
    fn empty_record_and_tuple_keys_are_duplicates_not_panics() {
        let sc = r#"{"root":{"dict":[{"named":"E"},"int"]},"defs":{"E":{"rec":[]}}}"#;
        assert!(
            matches!(&parse("[[{},1]]", sc)[1], Slot::Map { entries, .. }
            if entries.len() == 1 && entries[0].0.is_empty())
        );
        let dup = parse("[[{},1],[{},2]]", sc);
        assert_eq!(dup[0], Slot::Word(1), "a duplicate key is a parse error");
        let sc = r#"{"root":{"dict":[{"tuple":[]},"int"]}}"#;
        assert_eq!(parse("[[[],1],[[],2]]", sc)[0], Slot::Word(1));
    }

    #[test]
    fn parse_lays_out_a_result() {
        let r = parse(r#"{"a":7}"#, SCHEMA);
        // Ok tag, a, b's tag and payload, then 14 zero Err slots
        assert_eq!(r.len(), 1 + 3 + 14);
        assert!(matches!(r[0], Slot::Word(0)));
        assert!(matches!(r[1], Slot::Word(7)));
        assert!(matches!(r[2], Slot::Word(1)));
    }

    #[test]
    fn parse_failure_is_an_err_with_a_position() {
        let r = parse(r#"{"a":"x"}"#, SCHEMA);
        assert!(matches!(r[0], Slot::Word(1)));
        assert!(matches!(r[4], Slot::Word(1)), "line");
        assert!(matches!(r[5], Slot::Word(6)), "col");
    }

    #[test]
    fn dump_reads_the_slots() {
        let name = Box::into_raw(Box::new("hi".to_owned()));
        let w = [5, 0, name as u64];
        // SAFETY: `w` holds a `P` and `name` is live.
        let out = unsafe { dump(&w, SCHEMA) };
        // SAFETY: reclaimed once.
        drop(unsafe { Box::from_raw(name) });
        assert_eq!(out.as_deref(), Some(r#"{"a":5,"b":"hi"}"#));
    }

    #[test]
    fn a_sum_reads_its_tag_key_and_the_type_can_ignore_unknown_members() {
        let schema = r#"{"root":{"named":"S"},"defs":{"S":{"sum":[{"n":"A","w":"a","fs":[{"n":"x","t":"int"}]}],"tag":"kind","unk":true}}}"#;
        let r = parse(r#"{"kind":"a","x":1,"y":2}"#, schema);
        assert!(matches!(r[0], Slot::Word(0)), "{}", r.len());
        let r = parse(r#"{"tag":"a","x":1}"#, schema);
        assert!(matches!(r[0], Slot::Word(1)));
    }
}
