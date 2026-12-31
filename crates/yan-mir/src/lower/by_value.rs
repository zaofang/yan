//! Extern calls whose arguments the compiler places itself: with a record that crosses to or from C
//! by value (12.5, RFC 0083 D8), whose bytes go where
//! `crate::ffi::abi` places them in a block of words that `yan_rt::ffi::record` loads the
//! registers and the stack from, and where C leaves the result.

use super::*;
use crate::ffi::abi::{Arg, Back, Piece};
use crate::ffi::{ByValue, ExternFn, Scalar};
use yan_rt::ffi::record::{FLOATS_AT, STACK_AT, code};
use yan_rt::ffi::views::Elem;

/// The result of an extern call as C left it: a register, or cells of memory.
pub(super) enum Raw {
    Reg(Operand),
    Memory(Operand, Vec<Cell>),
}

impl Fn<'_, '_> {
    /// Zeroed words in memory, `f64`s where `float` says, and their address.
    fn words(&mut self, n: usize, float: impl std::ops::Fn(usize) -> bool) -> Operand {
        let word = |i| {
            let (ty, zero) = match float(i) {
                true => (Ty::F64, Operand::F64(0.0)),
                false => (I64, Operand::Int(0)),
            };
            let dst = self.local(ty);
            self.emit(Inst::Copy { dst, src: zero });
            (dst, Cell::word(i as u32))
        };
        let slots: Vec<_> = (0..n).map(word).collect();
        let (dst, local) = (self.local(I64), slots[0].0);
        self.pinned.push(Pin {
            size: 8 * n as u32,
            slots,
        });
        self.emit(Inst::AddrOf { dst, local });
        Operand::Local(dst)
    }

    /// Makes the call of `ext`, whose scalars lie in `scalars` as in the block and whose records
    /// are `records`, with the first three arguments `head` of every extern call.
    pub(super) fn call_by_value(
        &mut self,
        ext: &ExternFn,
        by: &ByValue,
        head: Vec<Operand>,
        scalars: Vec<Operand>,
        records: Vec<Vec<Operand>>,
    ) -> (Local, Raw) {
        let block = self.words(by.places.words(), |i| {
            (FLOATS_AT..STACK_AT - 1).contains(&i)
        });
        let set = |me: &mut Self, word: usize, src: Operand| {
            let (ptr, at) = (block.clone(), Cell::word(word as u32));
            me.emit(Inst::Store { ptr, at, src });
        };
        for (i, v) in scalars.into_iter().enumerate() {
            if !matches!(v, Operand::Int(0)) {
                set(self, i, v);
            }
        }
        let args = by.places.args.iter().zip(&ext.params);
        let args = args.filter(|(_, p)| **p == Scalar::Record).map(|(a, _)| a);
        for ((a, e), v) in args.zip(&by.params).zip(records) {
            match a {
                Arg::Pieces(ps) => self.store(&block, cells(e, Some(ps)).into_iter(), v),
                Arg::Address(at) => {
                    let copy = self.words(e.size.div_ceil(8), |_| false);
                    self.store(&copy, cells(e, None).into_iter(), v);
                    set(self, at.word(), copy);
                }
                Arg::At(_) => unreachable!("a record is no scalar"),
            }
        }
        let memory = by
            .places
            .result_at()
            .zip(by.ret.as_ref())
            .map(|(at, (e, _))| {
                let p = self.words(e.size.div_ceil(8), |_| false);
                set(self, at, p.clone());
                p
            });
        let size = by.ret.as_ref().map_or(0, |(e, _)| e.size);
        let words = Operand::Int(by.places.words() as i128);
        let returns = Operand::Int(code(by.places.returns, size, ext.stack_cstrs()).into());
        let r = self.local(I64);
        self.emit(Inst::Rt {
            dst: Some(r),
            f: RtFn::FfiCallRecord,
            args: [head, vec![block.clone(), words, returns]].concat(),
        });
        let raw = match (&by.ret, &by.places.record, memory) {
            (Some((e, _)), _, Some(p)) => Raw::Memory(p, cells(e, None)),
            (Some((e, _)), Some(Back::Pieces(ps)), None) => Raw::Memory(block, cells(e, Some(ps))),
            _ if ext.ret == Some(Scalar::F64) => {
                let dst = self.local(Ty::F64);
                let at = Cell::word(FLOATS_AT as u32);
                self.emit(Inst::Load {
                    dst,
                    ptr: block,
                    at,
                });
                Raw::Reg(Operand::Local(dst))
            }
            _ => Raw::Reg(Operand::Local(r)),
        };
        (r, raw)
    }

    /// What each argument `args` of a C variadic past its parameters crosses as (12.3).
    pub(super) fn further(&mut self, args: &[(y::Conv, &y::Atom)], name: &str) -> R<Vec<Scalar>> {
        let one = |(_, a): &(y::Conv, &y::Atom)| {
            Ok(match self.atom_any(a)?.1 {
                Shape::Scalar(Ty::Int(t)) => Scalar::Int(t),
                Shape::Scalar(Ty::F64) => Scalar::F64,
                Shape::Ptr => Scalar::Ptr,
                Shape::Str => Scalar::CStr,
                Shape::Sum(_, vs)
                    if (vs.iter()).any(|(_, fs)| matches!(&fs[..], [(_, Shape::Ptr)])) =>
                {
                    Scalar::NullablePtr
                }
                _ => return unsupported(format!("this argument of the variadic `{name}`")),
            })
        };
        args.iter().map(one).collect()
    }

    /// The slots of an argument that crosses as the record `e`.
    pub(super) fn record_arg(&mut self, a: &y::Atom, e: &Elem, name: &str) -> R<Vec<Operand>> {
        let (v, shape) = self.atom_any(a)?;
        match super::extern_call::lies_as_c(&self.types.layouts.mem(&shape), e) {
            true => Ok(v),
            false => unsupported(format!("a record argument of `{name}` of this shape")),
        }
    }

    /// The value of shape `s` that C returned as `ret`.
    pub(super) fn c_result(&mut self, ret: Option<Scalar>, raw: Raw, s: &Shape) -> Vec<Operand> {
        match raw {
            Raw::Reg(r) => self.c_value(ret, r, s),
            Raw::Memory(p, cells) => self.load(&p, cells.into_iter(), s),
        }
    }
}

/// The cells of the slots of a record laid out as `e`: in a block when `pieces` says where its
/// words are there, else in memory of its own.
fn cells(e: &Elem, pieces: Option<&Vec<Piece>>) -> Vec<Cell> {
    let mut fields: Vec<_> = e.fields.iter().collect();
    fields.sort_by_key(|f| f.word);
    let cell = |f: &yan_rt::ffi::views::Field| {
        let base = pieces.map_or(f.offset / 8, |ps| ps[f.offset / 8].loc.word());
        let (offset, size) = (8 * base + f.offset % 8, f.c.size());
        let align = (0..4)
            .map(|k| size >> k)
            .find(|a| offset.is_multiple_of(*a));
        Cell {
            offset: offset as u32,
            size: size as u8,
            align: align.expect("1 divides it") as u8,
        }
    };
    fields.into_iter().map(cell).collect()
}
