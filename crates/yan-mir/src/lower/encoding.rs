//! `std.encoding` operations that fail with an `EncodingError` (R579 to R585).

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// `ok` computes the success value once `bad` (-1, else the fault index) says it is valid.
    fn encoding_result(
        &mut self,
        dst: &Var,
        bad: Operand,
        reason: &str,
        ok: impl FnOnce(&mut Self) -> Operand,
    ) -> R<()> {
        let ds = dst.shape.clone();
        let Some((_, _, fs)) = ds.variant("Err") else {
            return unsupported("a fallible `std.encoding` call without a `Result`");
        };
        // The error is the fault index then `reason`'s slots, as the std declares it:
        // `EncodingError { at: i64, reason: EncodingReason }`, `reason` a sum with this variant.
        // A module's own `EncodingError` or `EncodingReason` of another layout is refused, never
        // lowered into slots it does not have (#4102).
        let [(_, Shape::Rec(_, fields))] = fs.as_slice() else {
            return unsupported("an `EncodingError` of this shape");
        };
        let [(at, Shape::Scalar(at_ty)), (r, reason_shape)] = fields.as_slice() else {
            return unsupported("an `EncodingError` of this shape");
        };
        if at != "at" || *at_ty != I64 || r != "reason" {
            return unsupported("an `EncodingError` of this shape");
        }
        if !(reason_shape.variant(reason)).is_some_and(|(_, _, fs)| fs.is_empty()) {
            return unsupported(format!(
                "an `EncodingError` whose reason has no variant `{reason}`"
            ));
        }
        let faulty = self.scalar_op(ScalarOp::Ge, I64, vec![bad.clone(), Operand::Int(0)]);
        let (err, good) = self.branch(faulty);
        let join = self.block_new();
        let locals = dst.locals.clone();
        self.cur = err;
        let mut payload = vec![bad];
        payload.extend(Self::variant_value(reason_shape, reason, vec![]));
        self.copy_to(&locals, Self::variant_value(&ds, "Err", payload));
        self.goto(join);
        self.cur = good;
        let v = ok(self);
        self.copy_to(&locals, Self::variant_value(&ds, "Ok", vec![v]));
        self.goto(join);
        Ok(())
    }

    /// The `Result` shape of a fallible call that returns `ok`.
    pub(super) fn encoding_shape(&mut self, ok: Shape) -> R<Shape> {
        let e = self.shape(&y::Type::Named(y::Named {
            path: vec!["EncodingError".into()],
            args: Vec::new(),
        }))?;
        Ok(result(ok, e))
    }

    pub(super) fn encoding_call(
        &mut self,
        id: registry::Id,
        c: &y::Call,
        dst: Option<Var>,
    ) -> R<()> {
        let name = c.path.join(".");
        let args = Self::value_args(c)?;
        let (Some(dst), [(_, a), rest @ ..]) = (dst, args.as_slice()) else {
            return unsupported(format!("call of `{name}`"));
        };
        let x = self.scalar1(a)?;
        match id {
            id::STD_ENCODING_BASE64_DECODE => {
                let [(_, url)] = rest else {
                    return unsupported(format!("call of `{name}`"));
                };
                let url = self.scalar1(url)?;
                let bad = self.rt(RtFn::Base64Check, I64, vec![x.clone(), url.clone()]);
                self.encoding_result(&dst, bad, "Base64", |me| {
                    me.rt(RtFn::Base64Decode, Ty::Ptr, vec![x, url])
                })
            }
            id::STD_PRELUDE_CHR => {
                let bad = self.rt(RtFn::ChrCheck, I64, vec![x.clone()]);
                self.encoding_result(&dst, bad, "Scalar", |_| x)
            }
            id::STD_ENCODING_DECODE_UTF8 => {
                let bad = self.rt(RtFn::Utf8Check, I64, vec![x.clone()]);
                self.encoding_result(&dst, bad, "Utf8", |me| {
                    me.rt(RtFn::BytesLossy, Ty::Ptr, vec![x])
                })
            }
            _ => {
                let bad = self.rt(RtFn::HexCheck, I64, vec![x.clone()]);
                self.encoding_result(&dst, bad, "Hex", |me| {
                    me.rt(RtFn::HexDecode, Ty::Ptr, vec![x])
                })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    /// `chr`'s `Result` lowered with `decls` as the module's `EncodingError` and the types it
    /// names.
    fn lowered(decls: &str) -> Result<(), String> {
        let src = format!(
            "module t\n{decls}\nfn main(cap io: Io) -> Unit {{\n    \
             let _t1: Result[char, EncodingError] = try std.prelude.chr(let 65)\n    \
             match _t1 {{\n        Ok {{ value: c }} => {{\n            \
             let s: Str = std.fmt.show[char](let c)\n            std.io.print(cap io, let s)\n            \
             ret ()\n        }}\n        Err {{ error: e }} => {{\n            ret ()\n        }}\n    }}\n}}\n"
        );
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        crate::lower(&m.expect("parses")).map(|_| ())
    }

    /// #4102: a module's own `EncodingError` or `EncodingReason` of another layout than the
    /// std's is refused, never lowered into a variant or slots it lacks; the std's lowers.
    #[test]
    fn a_foreign_encoding_error_is_refused() {
        let std = "pub record EncodingError { pub at: i64, pub reason: EncodingReason }\n\
                   pub sum EncodingReason { Utf8, Hex, Base64, Scalar }";
        assert_eq!(lowered(std), Ok(()));
        let no_scalar = "pub record EncodingError { pub at: i64, pub reason: EncodingReason }\n\
                         pub sum EncodingReason { Custom }";
        let foreign = "pub record EncodingError { pub at: i64, pub reason: Foo }\n\
                       pub sum Foo { A, B }";
        let scalar = "pub record EncodingError { pub at: i64, pub reason: i64 }";
        for decls in [no_scalar, foreign, scalar] {
            assert_eq!(
                lowered(decls),
                Err(
                    "an `EncodingError` whose reason has no variant `Scalar` in native code".into()
                )
            );
        }
        let shapes = [
            "pub record EncodingError { pub reason: EncodingReason, pub at: i64 }\n\
             pub sum EncodingReason { Utf8, Hex, Base64, Scalar }",
            "pub record EncodingError { pub at: i64, pub reason: EncodingReason, pub n: i64 }\n\
             pub sum EncodingReason { Utf8, Hex, Base64, Scalar }",
            "pub record EncodingError { pub at: Str, pub reason: EncodingReason }\n\
             pub sum EncodingReason { Utf8, Hex, Base64, Scalar }",
            "pub sum EncodingError { Scalar }",
        ];
        for decls in shapes {
            assert_eq!(
                lowered(decls),
                Err("an `EncodingError` of this shape in native code".into()),
                "{decls}"
            );
        }
    }
}
