//! `StrView` (4.5): a run of a `str`'s bytes, shared with the `str` it borrows
//! (`Value::StrView`), so making and slicing one copies no char.

use std::rc::Rc;

use yan_rt::strindex;
use yan_std::registry::{Id, id::*};

use super::Value;
use super::bind::Bind;

/// The bytes a `StrView` borrows: `len` of `s` from `start`, both on char boundaries. Two are
/// equal when their bytes are, wherever they start.
#[derive(Clone, Debug)]
pub(crate) struct Text {
    pub(crate) s: Rc<str>,
    pub(crate) start: usize,
    pub(crate) len: usize,
}

impl Text {
    /// The borrowed chars.
    pub(crate) fn as_str(&self) -> &str {
        &self.s[self.start..self.start + self.len]
    }
}

impl PartialEq for Text {
    fn eq(&self, o: &Self) -> bool {
        self.as_str() == o.as_str()
    }
}

fn str_int(a: &[Value]) -> crate::R<(&Rc<str>, i64)> {
    match a {
        [Value::Str(s), Value::Int(n), ..] => Ok((s, i64::try_from(*n).unwrap_or(i64::MIN))),
        _ => crate::unsupported(format!("a `str` and an `int` in {a:?}")),
    }
}

/// The `bounds` panic when `op` refuses byte index `i` of `s` (RFC 0175 D3, R796).
fn refused<T>(s: &str, i: i64, op: strindex::Op) -> crate::R<T> {
    crate::panic_fields(
        "bounds",
        strindex::refusal(s, i, op),
        vec![
            ("index", crate::Operand::Int(i.into())),
            ("length", crate::Operand::Int(s.len() as i128)),
        ],
    )
}

fn index(v: Option<i64>) -> Value {
    crate::native::opt(v.map(|n| Value::Int(n.into())))
}

/// `find` (`rfind` when `last`) of the `str` or `StrView` `a[0]` and the `str` `a[1]`, counted
/// from its first byte.
fn find(a: &[Value], last: bool) -> crate::R<Value> {
    let (v, p) = match a {
        [Value::Str(s), Value::Str(p)] => (&**s, p),
        [Value::StrView(t), Value::Str(p)] => (t.as_str(), p),
        _ => return crate::unsupported(format!("`find` of {a:?}")),
    };
    let i = if last { v.rfind(&**p) } else { v.find(&**p) };
    Ok(index(i.map(|i| i as i64)))
}

fn view(a: &Value) -> crate::R<&Text> {
    match a {
        Value::StrView(t) => Ok(t),
        v => crate::unsupported(format!("a `StrView` of {v:?}")),
    }
}

pub(crate) const BINDS: &[(Id, Bind)] = &[
    // `StrIndex` (RFC 0175) is its byte offset, an `Int`.
    (
        STD_TEXT_START,
        Bind::Plain(|a| match &a[0] {
            Value::Str(_) => Ok(Value::Int(0)),
            v => crate::unsupported(format!("`start` of {v:?}")),
        }),
    ),
    (
        STD_TEXT_END,
        Bind::Plain(|a| match &a[0] {
            Value::Str(s) => Ok(Value::Int(s.len() as i128)),
            v => crate::unsupported(format!("`end` of {v:?}")),
        }),
    ),
    (
        STD_TEXT_AFTER,
        Bind::Plain(|a| {
            let (s, n) = str_int(a)?;
            match strindex::after(s, n) {
                Some(m) => Ok(Value::Int(m.into())),
                None => refused(s, n, strindex::Op::After),
            }
        }),
    ),
    (
        STD_TEXT_BEFORE,
        Bind::Plain(|a| {
            let (s, n) = str_int(a)?;
            match strindex::before(s, n) {
                Some(m) => Ok(Value::Int(m.into())),
                None => refused(s, n, strindex::Op::Before),
            }
        }),
    ),
    (
        STD_TEXT_INDEX_AT_BYTE,
        Bind::Plain(|a| {
            let (s, n) = str_int(a)?;
            Ok(index(strindex::at_byte(s, n)))
        }),
    ),
    (
        STD_TEXT_INDEX_AT_CHAR,
        Bind::Plain(|a| {
            let (s, k) = str_int(a)?;
            Ok(index(strindex::at_char(s, k)))
        }),
    ),
    (STD_TEXT_FIND, Bind::Plain(|a| find(a, false))),
    (STD_TEXT_RFIND, Bind::Plain(|a| find(a, true))),
    (STD_STR_SLICES_FIND, Bind::Plain(|a| find(a, false))),
    (STD_STR_SLICES_RFIND, Bind::Plain(|a| find(a, true))),
    (
        STD_TEXT_BYTE_OFFSET,
        Bind::Plain(|a| match &a[0] {
            Value::Int(n) => Ok(Value::Int(*n)),
            v => crate::unsupported(format!("`byte_offset` of {v:?}")),
        }),
    ),
    (
        STD_TEXT_CHAR_AT_INDEX,
        Bind::Plain(|a| {
            let (s, n) = str_int(a)?;
            match strindex::char_at(s, n) {
                Some(c) => Ok(Value::Char(c)),
                None => refused(s, n, strindex::Op::At),
            }
        }),
    ),
    (
        STD_TEXT_IS_CHAR_BOUNDARY,
        Bind::Plain(|a| {
            let (s, n) = str_int(a)?;
            Ok(Value::Bool(strindex::at_byte(s, n).is_some()))
        }),
    ),
    (
        STD_TEXT_SLICE_BYTES,
        Bind::Plain(|a| match a {
            [Value::Str(s), Value::Int(i), Value::Int(j)] => {
                let wide = |n: i128| i64::try_from(n).unwrap_or(i64::MIN);
                let (i, j) = (wide(*i), wide(*j));
                match strindex::bytes(s, i, j) {
                    Ok(len) => Ok(Value::StrView(Text {
                        s: s.clone(),
                        start: i as usize,
                        len: len as usize,
                    })),
                    Err((e, op)) => refused(s, e, op),
                }
            }
            _ => crate::unsupported(format!("`slice_bytes` of {a:?}")),
        }),
    ),
    (
        STD_TEXT_VIEW,
        Bind::Plain(|a| match &a[0] {
            Value::Str(s) => Ok(Value::StrView(Text {
                s: s.clone(),
                start: 0,
                len: s.len(),
            })),
            v => crate::unsupported(format!("a `StrView` of {v:?}")),
        }),
    ),
    (
        STD_TEXT_OF_VIEW,
        Bind::Plain(|a| Ok(Value::Str(view(&a[0])?.as_str().into()))),
    ),
    (
        STD_STR_SLICES_CHAR_COUNT,
        Bind::Plain(|a| {
            Ok(Value::Int(
                yan_rt::strview::count(view(&a[0])?.as_str()).into(),
            ))
        }),
    ),
    (
        STD_STR_SLICES_BYTE_LEN,
        Bind::Plain(|a| Ok(Value::Int(view(&a[0])?.len as i128))),
    ),
    (
        STD_STR_SLICES_SLICE_BYTES,
        Bind::Plain(|a| match a {
            [v, Value::Int(i), Value::Int(j)] => {
                let t = view(v)?;
                let wide = |n: i128| i64::try_from(n).unwrap_or(i64::MIN);
                let (i, j) = (wide(*i), wide(*j));
                match strindex::bytes(t.as_str(), i, j) {
                    Ok(len) => Ok(Value::StrView(Text {
                        s: t.s.clone(),
                        start: t.start + i as usize,
                        len: len as usize,
                    })),
                    Err((e, op)) => refused(t.as_str(), e, op),
                }
            }
            _ => crate::unsupported(format!("`slice_bytes` of {a:?}")),
        }),
    ),
    // The bounds count chars and clamp as `s[a:b]`'s do (R286); the new view is the bytes of
    // the chars they pick.
    (
        STD_STR_SLICES_SLICE_CLAMPED,
        Bind::Plain(|a| {
            let int = |v: &Value| match v {
                Value::Data { fields, .. } => match fields.first() {
                    Some((_, Value::Int(i))) => Some(*i),
                    _ => None,
                },
                _ => None,
            };
            let t = view(&a[0])?;
            let v = t.as_str();
            let n = yan_rt::strview::count(v) as usize;
            let (from, k) = yan_rt::list::slice_run(n, int(&a[1]), int(&a[2]));
            let b0 = yan_rt::strview::byte_of(v, from as i64) as usize;
            let b1 = yan_rt::strview::byte_of(v, (from + k) as i64) as usize;
            Ok(Value::StrView(Text {
                s: t.s.clone(),
                start: t.start + b0,
                len: b1 - b0,
            }))
        }),
    ),
];
