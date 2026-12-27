//! `StrIndex` (RFC 0175) in native code: its byte offset, one `i64`. The runtime checks every
//! index it makes or moves against the `Str`'s char boundaries (`yan_rt::strindex`).

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// Lowers the std calls that make, move or read a `StrIndex`, and `slice_bytes`; false for
    /// any other call.
    pub(super) fn str_index_call(
        &mut self,
        id: registry::Id,
        c: &y::Call,
        dst: Option<&Var>,
    ) -> R<bool> {
        if ![
            id::STD_TEXT_START,
            id::STD_TEXT_END,
            id::STD_TEXT_AFTER,
            id::STD_TEXT_BEFORE,
            id::STD_TEXT_INDEX_AT_BYTE,
            id::STD_TEXT_INDEX_AT_CHAR,
            id::STD_TEXT_BYTE_OFFSET,
            id::STD_TEXT_IS_CHAR_BOUNDARY,
            id::STD_TEXT_SLICE_BYTES,
            id::STD_TEXT_CHAR_AT_INDEX,
            id::STD_TEXT_FIND,
            id::STD_TEXT_RFIND,
        ]
        .contains(&id)
        {
            return Ok(false);
        }
        let args = Self::value_args(c)?;
        let mut v = Vec::new();
        for (_, a) in &args {
            v.push(self.atom_any(a)?.0.remove(0));
        }
        let out = match id {
            id::STD_TEXT_START => vec![Operand::Int(0)],
            id::STD_TEXT_END => vec![self.rt(RtFn::ByteLen, I64, vec![v[0].clone()])],
            id::STD_TEXT_AFTER => vec![self.rt(RtFn::StrAfter, I64, v)],
            id::STD_TEXT_BEFORE => vec![self.rt(RtFn::StrBefore, I64, v)],
            id::STD_TEXT_BYTE_OFFSET => vec![v[0].clone()],
            id::STD_TEXT_CHAR_AT_INDEX => vec![self.rt(RtFn::StrCharAtIndex, I64, v)],
            id::STD_TEXT_IS_CHAR_BOUNDARY => {
                let r = self.rt(RtFn::StrIndexAtByte, I64, v);
                vec![self.scalar_op(ScalarOp::Ge, I64, vec![r, Operand::Int(0)])]
            }
            id::STD_TEXT_SLICE_BYTES => {
                let len = self.rt(RtFn::StrBytes, I64, v.clone());
                vec![v[0].clone(), v[1].clone(), len]
            }
            // A `str` is the view of all its bytes.
            id::STD_TEXT_FIND | id::STD_TEXT_RFIND => {
                let n = self.rt(RtFn::ByteLen, I64, vec![v[0].clone()]);
                let a = vec![v[0].clone(), Operand::Int(0), n, v[1].clone()];
                self.find_call(id == id::STD_TEXT_RFIND, a, dst);
                return Ok(true);
            }
            _ => {
                let f = if id == id::STD_TEXT_INDEX_AT_BYTE {
                    RtFn::StrIndexAtByte
                } else {
                    RtFn::StrIndexAtChar
                };
                let r = self.rt(f, I64, v);
                self.index_or_none(r, dst);
                return Ok(true);
            }
        };
        if let Some(d) = dst {
            self.copy_to(&d.locals.clone(), out);
        }
        Ok(true)
    }

    /// `find` (`rfind` when `last`) of the view `(Str, start, len)` and the part in `a`, as the
    /// `StrIndex | None` in `dst`.
    pub(super) fn find_call(&mut self, last: bool, a: Vec<Operand>, dst: Option<&Var>) {
        let f = if last { RtFn::StrRfind } else { RtFn::StrFind };
        let r = self.rt(f, I64, a);
        self.index_or_none(r, dst);
    }

    /// The byte offset `r`, -1 for none, as the `StrIndex | None` in `dst`.
    fn index_or_none(&mut self, r: Operand, dst: Option<&Var>) {
        let Some(d) = dst else {
            return;
        };
        let (ds, locals) = (d.shape.clone(), d.locals.clone());
        let missing = self.scalar_op(ScalarOp::Lt, I64, vec![r.clone(), Operand::Int(0)]);
        let (none, some) = self.branch(missing);
        let join = self.block_new();
        self.cur = none;
        self.copy_to(&locals, Self::variant_value(&ds, "None", vec![]));
        self.goto(join);
        self.cur = some;
        self.copy_to(&locals, Self::variant_value(&ds, "Some", vec![r]));
        self.goto(join);
    }
}
