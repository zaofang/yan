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

#[derive(Clone, Debug)]
pub struct ExternFn {
    pub link: String,
    /// The C symbol: the declared name, without the module path that a package link qualifies a
    /// copied declaration with (`ffi.c.abs` binds `abs`).
    pub symbol: String,
    pub params: Vec<Scalar>,
    /// `None` for a function with no result.
    pub ret: Option<Scalar>,
}

impl ExternFn {
    /// The result type code of `yan_rt::ffi::call`; 0 for no result or a full-width one.
    pub fn kind(&self) -> u8 {
        match self.ret {
            Some(Scalar::Int(t)) => yan_rt::ffi::int_kind(t.bits, t.signed),
            _ => 0,
        }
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

/// The callable externs of `m` by name, or why one cannot be called yet.
pub fn collect(m: &y::Module) -> HashMap<String, Result<ExternFn, String>> {
    let mut out = HashMap::new();
    for it in &m.items {
        let y::ItemKind::Extern(x) = &it.kind else {
            continue;
        };
        for xi in &x.items {
            let y::XItem::Fn {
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
            out.insert(
                name.clone(),
                signature(x, symbol, params, *variadic, ret)
                    .map_err(|m| format!("{m} in native code")),
            );
        }
    }
    out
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
