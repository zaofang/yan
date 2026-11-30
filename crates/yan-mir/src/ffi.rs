//! Extern functions (12.1) that both backends can call: integer, `f64`, `Ptr[T]` and `CStr`
//! parameters, integer, `f64` and `Ptr[T]` results, bound to the symbol of the declaring block's
//! library.

use std::collections::HashMap;

use yan_core::ast as y;
use yan_rt::ffi::{FLOATS, INTS};

use crate::IntTy;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Scalar {
    Int(IntTy),
    F64,
    /// `Ptr[T]` (12.3): the address crosses; a returned pointer has no provenance (6.6).
    Ptr,
    /// `CStr` (12.3), a parameter only: a NUL-terminated copy of the text lives for the call.
    CStr,
}

impl Scalar {
    /// Passed in an integer register.
    pub fn is_int_class(self) -> bool {
        !matches!(self, Scalar::F64)
    }
}

/// When an `@errno` or `@last_error` call failed (RFC 0135 D1, D2).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Fails {
    /// `@errno(v)`: the result is `v`.
    When(i64),
    /// `@errno(null)`: the result is NULL.
    Null,
    /// `@errno`: the slot, cleared before the call, is set after it.
    Set,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Check {
    pub fails: Fails,
    /// `GetLastError`, not `errno`.
    pub last_error: bool,
}

#[derive(Clone, Debug)]
pub struct ExternFn {
    pub link: String,
    /// The C symbol: the declared name, without the module path that a package link qualifies a
    /// copied declaration with (`ffi.c.abs` binds `abs`).
    pub symbol: String,
    pub params: Vec<Scalar>,
    /// `None` for a function with no result.
    pub ret: Option<Scalar>,
    /// The error slot the call reads; such a call fails with `SysError`.
    pub check: Option<Check>,
}

impl ExternFn {
    /// The result type code of `yan_rt::ffi::call`; 0 for no result or a full-width one.
    pub fn kind(&self) -> u8 {
        match self.ret {
            Some(Scalar::Int(t)) => yan_rt::ffi::int_kind(t.bits, t.signed),
            _ => 0,
        }
    }

    /// The `check` bits of `yan_rt::ffi::call`.
    pub fn check_bits(&self) -> i64 {
        use yan_rt::ffi::{CLEAR, LAST_ERROR, SAVE};
        self.check.map_or(0, |c| {
            SAVE | if c.fails == Fails::Set { CLEAR } else { 0 }
                | if c.last_error { LAST_ERROR } else { 0 }
        })
    }

    /// The integer-register slots that hold a `CStr` argument.
    pub fn cstr_mask(&self) -> u32 {
        let ints = self.params.iter().filter(|p| p.is_int_class());
        ints.enumerate()
            .filter(|(_, p)| **p == Scalar::CStr)
            .fold(0, |m, (i, _)| m | 1 << i)
    }
}

fn scalar(t: &y::Type) -> Result<Scalar, String> {
    if let y::Type::Named(n) = t
        && let [name] = n.path.as_slice()
    {
        match (name.as_str(), n.args.as_slice()) {
            ("Ptr", [_]) => return Ok(Scalar::Ptr),
            ("CStr", []) => return Ok(Scalar::CStr),
            _ if !n.args.is_empty() => {
                return Err(format!("extern type `{}`", yan_core::type_text(t)));
            }
            _ => {}
        }
        let int = |bits, signed| Ok(Scalar::Int(IntTy { bits, signed }));
        match name.as_str() {
            "i8" => return int(8, true),
            "i16" => return int(16, true),
            "i32" => return int(32, true),
            "i64" | "int" => return int(64, true),
            "u8" => return int(8, false),
            "u16" => return int(16, false),
            "u32" => return int(32, false),
            "u64" => return int(64, false),
            "f64" | "float" => return Ok(Scalar::F64),
            _ => {}
        }
    }
    Err(format!("extern type `{}`", yan_core::type_text(t)))
}

/// The callable externs of `m` by name, or why one cannot be called yet on either backend.
pub fn collect(m: &y::Module) -> HashMap<String, Result<ExternFn, String>> {
    let mut out = HashMap::new();
    for it in &m.items {
        let y::ItemKind::Extern(x) = &it.kind else {
            continue;
        };
        for xi in &x.items {
            let y::XItem::Fn {
                attrs,
                name,
                params,
                variadic,
                ret,
                ..
            } = xi
            else {
                continue;
            };
            let symbol = name.rsplit('.').next().unwrap_or(name);
            let f = signature(x, symbol, params, *variadic, ret).and_then(|mut f| {
                f.check = check(attrs)?;
                Ok(f)
            });
            out.insert(name.clone(), f);
        }
    }
    out
}

/// The `@errno` or `@last_error` marker among `attrs`, which elaboration checked (D6).
fn check(attrs: &[y::Attr]) -> Result<Option<Check>, String> {
    let Some(a) = attrs
        .iter()
        .find(|a| a.name == "errno" || a.name == "last_error")
    else {
        return Ok(None);
    };
    let fails = match a.args.as_deref() {
        None | Some([]) => Fails::Set,
        Some([y::AttrArg { name: None, value }]) => match value {
            y::ConstVal::Lit(y::Literal::Int(v)) => Fails::When(
                crate::lower::parse_int(v)?
                    .try_into()
                    .map_err(|_| format!("`@{}({v})`", a.name))?,
            ),
            y::ConstVal::Path { path, fields: None } if path == &["null"] => Fails::Null,
            _ => return Err(format!("a malformed `@{}`", a.name)),
        },
        Some(_) => return Err(format!("a malformed `@{}`", a.name)),
    };
    Ok(Some(Check {
        fails,
        last_error: a.name == "last_error",
    }))
}

fn signature(
    x: &y::Extern,
    symbol: &str,
    params: &[y::XParam],
    variadic: bool,
    ret: &y::Type,
) -> Result<ExternFn, String> {
    if variadic {
        return Err("a variadic extern call".into());
    }
    let ps = params
        .iter()
        .map(|p| match p {
            y::XParam::Value { ty, .. } => scalar(ty),
            y::XParam::Callback { .. } => Err("an extern callback".into()),
        })
        .collect::<Result<Vec<_>, _>>()?;
    if ps.iter().filter(|p| p.is_int_class()).count() > INTS
        || ps.iter().filter(|p| matches!(p, Scalar::F64)).count() > FLOATS
    {
        return Err("an extern call with this many arguments".into());
    }
    let ret = match ret {
        y::Type::Named(n) if n.path == ["Unit"] => None,
        t => match scalar(t)? {
            Scalar::CStr => return Err("a `CStr` result".into()),
            s => Some(s),
        },
    };
    Ok(ExternFn {
        link: x.link.clone().unwrap_or_else(|| x.lib.clone()),
        symbol: symbol.to_owned(),
        params: ps,
        ret,
        check: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_copied_declaration_binds_its_declared_symbol() {
        let src = "module m\n\nunsafe extern \"C\" lib libc link \"c\" {\n    unsafe fn abs(x: i32) -> i32\n}\n";
        let (m, d) = yan_core::parse("m.yir", src);
        let mut m = m.unwrap_or_else(|| panic!("{d:?}"));
        let own = collect(&m);
        let abs = own["abs"].as_ref().expect("callable");
        assert_eq!((abs.symbol.as_str(), abs.link.as_str()), ("abs", "c"));
        // The package linker names a copy from module `ffi.c` by its qualified name.
        let y::ItemKind::Extern(x) = &mut m.items[0].kind else {
            panic!("an extern block");
        };
        let y::XItem::Fn { name, .. } = &mut x.items[0] else {
            panic!("an extern function");
        };
        *name = "ffi.c.abs".into();
        let copied = collect(&m);
        let abs = copied["ffi.c.abs"].as_ref().expect("callable");
        assert_eq!((abs.symbol.as_str(), abs.link.as_str()), ("abs", "c"));
    }
}
