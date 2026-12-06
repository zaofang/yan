//! `StrView` (4.5): a run of a `str`'s bytes, shared with the `str` it borrows
//! (`Value::StrView`), so making and slicing one copies no char.

use std::rc::Rc;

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

fn view(a: &Value) -> crate::R<&Text> {
    match a {
        Value::StrView(t) => Ok(t),
        v => crate::unsupported(format!("a `StrView` of {v:?}")),
    }
}

pub(crate) const BINDS: &[(Id, Bind)] = &[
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
