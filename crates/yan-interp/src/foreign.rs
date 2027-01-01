//! Calls of foreign functions (12.1): the arguments become the words of the registers and the stack
//! that `yan_mir::ffi` places them in, as native code does, and the result a value.

use yan_core::target::Target;
use yan_mir::IntTy;
use yan_mir::ffi::{ExternFn, Fails, Nest, Scalar, abi};
use yan_rt::ffi::record::{FLOATS_AT, STACK_AT};
use yan_rt::ffi::{FLOATS, INTS, views};

use crate::ffi_views::{enum_int, enum_value, to_words, word_value};
use crate::mutview::Lists;
use crate::ptr::PtrVal;
use crate::{R, Stop, Value, panic, unsupported};

/// Calls `e`, which the program names `name`, with `args`, through `yan_rt::ffi`; a call that reads
/// the error slot fails with `SysError` (RFC 0135 D1). What C writes through a `MutView` argument
/// goes to the list it borrows in `lists` (12.5).
pub(crate) fn call(
    e: &ExternFn,
    name: &str,
    lists: &mut Lists<'_>,
    args: &[Value],
) -> R<Result<Value, Value>> {
    let t = Target::current();
    if !t.is_host() {
        return unsupported(format!(
            "a call of `{name}`: this machine has no C library of `{}`",
            t.name
        ));
    }
    let further: Option<Vec<_>> = args.iter().skip(e.args()).map(further).collect();
    let further = further.ok_or_else(|| Stop::Unsupported(format!("argument of `{name}`")))?;
    let e = &e.further(&further).map_err(Stop::Unsupported)?;
    if args.len() != e.args() {
        return unsupported(format!("call of `{name}` with these arguments"));
    }
    let argument = || Stop::Unsupported(format!("argument of `{name}`"));
    // The integer registers, the floating ones, and past `STACK_AT` the stack.
    let by_value = e.by_value.as_ref();
    let mut block = vec![0u64; STACK_AT + by_value.map_or(0, |b| b.places.stack)];
    // What the block points to: C strings and the records that cross by address.
    let mut strings = Vec::new();
    let mut memory: Vec<Vec<u64>> = Vec::new();
    let mut enums = e.enums.iter();
    let mut layouts = by_value.iter().flat_map(|b| &b.params);
    // The argument of each view, by integer slot.
    let mut views: Vec<(usize, &Value)> = Vec::new();
    let mut at = 0;
    for (k, (p, i)) in e.params.iter().zip(e.words()).enumerate() {
        if let Scalar::Count(_) = p {
            continue;
        }
        let a = &args[at];
        at += 1;
        block[i] = match (a, p) {
            (Value::View(_) | Value::MutView(_), Scalar::View(_)) => {
                views.push((i, a));
                continue;
            }
            (v, Scalar::Record) => {
                let (by, elem) = by_value.zip(layouts.next()).expect("one for each record");
                let bytes = views::pack(elem, &to_words(elem, v).ok_or_else(argument)?);
                match &by.places.args[k] {
                    abi::Arg::Address(l) => {
                        block[l.word()] = bytes.as_ptr() as u64;
                        memory.push(bytes);
                    }
                    abi::Arg::Pieces(ps) => {
                        for p in ps {
                            block[p.loc.word()] = bytes[p.offset / 8];
                        }
                    }
                    abi::Arg::At(_) => unreachable!("a record is no scalar"),
                }
                continue;
            }
            (Value::Int(n), Scalar::Int(_)) => *n as u64,
            (v, Scalar::Enum(_)) => {
                let variants = enums.next().expect("one for each C enum");
                enum_int(variants, v).ok_or_else(argument)? as u64
            }
            (Value::Ptr(q), Scalar::Ptr) => q.addr,
            (Value::Data { fields, .. }, Scalar::NullablePtr) => match fields.first() {
                Some((_, Value::Ptr(q))) => q.addr,
                _ => 0,
            },
            (Value::Bool(b), Scalar::Bool) => u64::from(*b),
            (Value::Str(s), Scalar::CStr) => {
                strings.push(yan_rt::ffi::c_string(s).map_err(Stop::Unsupported)?);
                strings.last().expect("just pushed").as_ptr() as u64
            }
            (Value::Float(x), Scalar::F64) => x.to_bits(),
            _ => return Err(argument()),
        }
    }
    let ints = std::array::from_fn(|i| block[i] as i64);
    let run = |ints: [i64; INTS]| {
        for (d, v) in block.iter_mut().zip(ints) {
            *d = v as u64;
        }
        run(e, block)
    };
    let (r, value) = match &e.plan {
        Some(plan) => match crate::ffi_views::call(&e.symbol, plan, ints, &views, lists, run)? {
            Ok(r) => r,
            Err(refused) => return panic(refused.kind()),
        },
        None => run(ints).map_err(Stop::Unsupported)?,
    };
    drop((strings, memory));
    let failed = match e.check.map(|c| c.fails) {
        None => false,
        Some(Fails::When(v)) => r == v,
        Some(Fails::Null) => r == 0,
        Some(Fails::Set) => yan_rt::ffi::last_code() != 0,
    };
    Ok(if failed {
        Err(Value::Data {
            name: crate::std_origin::name("ffi", "SysError"),
            fields: vec![(
                "code".into(),
                Value::Int(i128::from(yan_rt::ffi::last_code())),
            )],
        })
    } else {
        Ok(value)
    })
}

/// What an argument of a C variadic past its parameters crosses as (12.3).
fn further(v: &Value) -> Option<Scalar> {
    Some(match v {
        Value::Int(_) => Scalar::Int(IntTy {
            bits: 64,
            signed: true,
        }),
        Value::Float(_) => Scalar::F64,
        Value::Ptr(_) => Scalar::Ptr,
        Value::Str(_) => Scalar::CStr,
        Value::Data { .. } => Scalar::NullablePtr,
        _ => return None,
    })
}

/// Calls `e` with the registers and stack in `block`: the first integer register and the result.
fn run(e: &ExternFn, mut block: Vec<u64>) -> Result<(i64, Value), String> {
    let check = e.check_bits();
    let Some(by) = &e.by_value else {
        let ints: [i64; INTS] = std::array::from_fn(|i| block[i] as i64);
        let floats: [f64; FLOATS] = std::array::from_fn(|i| f64::from_bits(block[FLOATS_AT + i]));
        if e.ret == Some(Scalar::F64) {
            let x = yan_rt::ffi::call_f64(&e.link, &e.symbol, check, ints, floats)?;
            return Ok((0, Value::Float(x)));
        }
        let r = yan_rt::ffi::call(&e.link, &e.symbol, e.kind(), check, ints, floats)?;
        return Ok((r, scalar(e, r)));
    };
    let size = by.ret.as_ref().map_or(0, |(e, _)| e.size);
    let mut result = vec![0u64; size.div_ceil(8)];
    if let Some(at) = by.places.result_at() {
        block[at] = result.as_mut_ptr() as u64;
    }
    let returns = (by.places.returns, size);
    let r = yan_rt::ffi::record::call(&e.link, &e.symbol, e.kind(), check, &mut block, returns)?;
    let Some((elem, nest)) = &by.ret else {
        let r = match e.ret {
            Some(Scalar::F64) => block[FLOATS_AT] as i64,
            _ => r,
        };
        return Ok((r, scalar(e, r)));
    };
    if let Some(abi::Back::Pieces(ps)) = &by.places.record {
        for p in ps {
            result[p.offset / 8] = block[p.loc.word()];
        }
    }
    let mut words = vec![0; elem.words];
    views::unpack(elem, &mut result, &mut words);
    let mut fields = elem.fields.iter();
    Ok((
        r,
        record(nest, &mut || {
            let f = fields.next().expect("a scalar for each leaf");
            word_value(f, words[f.word])
        }),
    ))
}

/// A value of the record `n` whose scalars `next` gives in order.
fn record(n: &Nest, next: &mut impl FnMut() -> Value) -> Value {
    let field = |(name, inner): &(String, Option<Nest>)| {
        let v = match inner {
            Some(n) => record(n, next),
            None => next(),
        };
        (name.as_str().into(), v)
    };
    Value::Data {
        name: n.name.as_str().into(),
        fields: n.fields.iter().map(field).collect(),
    }
}

/// The value of the raw result `r` of a call of `e`; an `f64`'s bits.
fn scalar(e: &ExternFn, r: i64) -> Value {
    let pointer = |r: i64| {
        Value::Ptr(PtrVal {
            addr: r as u64,
            prov: None,
        })
    };
    match e.ret {
        Some(Scalar::Int(t)) if !t.signed && t.bits == 64 => Value::Int(i128::from(r as u64)),
        Some(Scalar::Int(_)) => Value::Int(i128::from(r)),
        Some(Scalar::Enum(t)) => {
            let n = match t.signed {
                true => r.into(),
                false => (r as u64).into(),
            };
            enum_value(e.enums.last().expect("that of the result"), n)
        }
        Some(Scalar::Bool) => Value::Bool(r != 0),
        Some(Scalar::F64) => Value::Float(f64::from_bits(r as u64)),
        Some(Scalar::Ptr) => pointer(r),
        Some(Scalar::NullablePtr) if r == 0 => crate::native::none(),
        Some(Scalar::NullablePtr) => crate::native::some(pointer(r)),
        _ => Value::Unit,
    }
}
