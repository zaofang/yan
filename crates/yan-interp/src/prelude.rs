//! The std functions elaborated Yan Agent calls (paths per R475), bound by registry id (R561).

use std::cmp::Ordering;
use std::mem;

use yan_rt::{fmt, list, num, text};
use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::order::relate;
use super::std_origin::is;
use super::{R, Value, panic, panic_with, slice_out_of_range, unsupported};
use Value::*;

macro_rules! f {
    ($id:ident, |$a:ident| { $($pat:pat => $e:expr),+ $(,)? }) => {
        (
            $id,
            Bind::Plain(|$a| {
                Ok(match &mut *$a {
                    $($pat => $e,)+
                    #[allow(unreachable_patterns)]
                    _ => return bad_args($id),
                })
            }),
        )
    };
}

/// `abs[T](i)` for a fixed-width integer type `T` the interpreter holds as an `Int` (#4571):
/// an unsigned value is its own magnitude (#2946); a signed one's magnitude, or `Err` when it is
/// outside `T`, as at `T`'s minimum, which has no absolute value in `T` (3.4). `None` when `T`
/// names no such type, as a type parameter does.
fn abs_at(i: i128, t: &str) -> Option<Result<i128, ()>> {
    let (lo, hi) = super::int_range(t)?;
    if lo == 0 {
        return Some(Ok(i));
    }
    Some(i.checked_abs().filter(|m| *m <= hi).ok_or(()))
}

/// A repetition count: 0 or less is 0; one too large to allocate panics with kind `alloc`.
fn count(n: i128) -> R<usize> {
    usize::try_from(n.max(0)).or_else(|_| panic("alloc"))
}

fn s(x: String) -> Value {
    Str(x.into())
}

/// Checks a new text of `count` pieces of `width` bytes against `remaining`: the `String` built
/// and its copy into `Rc<str>` (with the `Rc` header) are both live at the peak.
pub(crate) fn text_allocation(count: usize, width: usize, remaining: usize) -> R<usize> {
    let header = 2 * mem::size_of::<usize>();
    crate::allocation(count, width, remaining.saturating_sub(header) / 2)
}

/// `x` then `y` in one allocation of their exact length, the size the heap check before the
/// call budgets (`Vm::check_allocation`); `format!` would grow a buffer past it.
fn concat(x: &str, y: &str) -> String {
    let mut text = String::with_capacity(x.len() + y.len());
    text.push_str(x);
    text.push_str(y);
    text
}

pub(super) static BINDS: &[(Id, Bind)] = &[
    f!(STD_FMT_SHOW, |a| { [v] => s(show(v, false)) }),
    f!(STD_FMT_SHOW_FIXED, |a| { [Float(x), Int(p)] => s(yan_rt::fmt::float_fixed(*x, count(*p)?)) }),
    f!(STD_FMT_SHOW_FLOAT, |a| {
        [Float(x), Int(p), Int(f)] => s(yan_rt::fmt::float_form(*x, *p as i64, *f as i64))
    }),
    f!(STD_TEXT_CONCAT, |a| { [Str(x), Str(y)] => s(concat(x, y)) }),
    // A count of 0 or less repeats nothing (R660).
    (
        STD_TEXT_REPEAT,
        Bind::Cap(|it, a| match a {
            [Str(x), Int(n)] => {
                let n = count(*n)?;
                text_allocation(x.len(), n, it.remaining_heap())?;
                Ok(s(x.repeat(n)))
            }
            _ => bad_args(STD_TEXT_REPEAT),
        }),
    ),
    f!(STD_TEXT_BYTE_LEN, |a| { [Str(x)] => Int(x.len() as i128) }),
    f!(STD_TEXT_CHAR_COUNT, |a| { [Str(x)] => Int(x.chars().count() as i128) }),
    f!(STD_TEXT_CHAR_AT, |a| {
        [Str(x), Int(i)] => match usize::try_from(*i).ok().and_then(|i| x.chars().nth(i)) {
            Some(c) => Char(c),
            None => return crate::out_of_range(*i, x.chars().count()),
        }
    }),
    f!(STD_TEXT_SLICE_CLAMPED, |a| {
        [Str(x), start, stop, step] => {
            let int = |v: &Value| match v {
                Data { fields, .. } => match fields.first() {
                    Some((_, Int(i))) => Some(*i),
                    _ => None,
                },
                _ => None,
            };
            let step = int(step).unwrap_or(1);
            if step == 0 {
                return panic("value");
            }
            let cs: Vec<char> = x.chars().collect();
            s(list::slice_indices(cs.len(), int(start), int(stop), step).map(|k| cs[k]).collect())
        }
    }),
    f!(STD_TEXT_INT_OF, |a| {
        [Str(x)] => match text::parse_int(x.trim()) {
            Some(i) => Int(i),
            None => return panic_with("conversion", yan_rt::panic_text::int_literal(x)),
        }
    }),
    f!(STD_TEXT_FLOAT_OF, |a| {
        [Str(x)] => match text::parse_float(x.trim()) {
            Some(f) => Float(f),
            None => return panic_with("conversion", yan_rt::panic_text::float_literal(x)),
        }
    }),
    f!(STD_TEXT_GRAPHEME_COUNT, |a| { [Str(x)] => Int(text::grapheme_count(x) as i128) }),
    f!(STD_TEXT_UPPER, |a| { [Str(x)] => s(x.to_uppercase()) }),
    f!(STD_TEXT_LOWER, |a| { [Str(x)] => s(x.to_lowercase()) }),
    f!(STD_TEXT_COUNT, |a| { [Str(x), Str(p)] => Int(x.matches(&**p).count() as i128) }),
    f!(STD_TEXT_ISDIGIT, |a| { [Str(x)] => Bool(!x.is_empty() && x.chars().all(|c| c.is_ascii_digit())) }),
    f!(STD_TEXT_ISALPHA, |a| { [Str(x)] => Bool(!x.is_empty() && x.chars().all(char::is_alphabetic)) }),
    f!(STD_TEXT_ISALNUM, |a| { [Str(x)] => Bool(!x.is_empty() && x.chars().all(char::is_alphanumeric)) }),
    f!(STD_TEXT_ISUPPER, |a| {
        [Str(x)] => Bool(x.chars().any(char::is_uppercase) && !x.chars().any(char::is_lowercase))
    }),
    f!(STD_TEXT_ISLOWER, |a| {
        [Str(x)] => Bool(x.chars().any(char::is_lowercase) && !x.chars().any(char::is_uppercase))
    }),
    f!(STD_TEXT_ISSPACE, |a| { [Str(x)] => Bool(!x.is_empty() && x.chars().all(char::is_whitespace)) }),
    f!(STD_TEXT_IS_DIGIT, |a| { [Char(c)] => Bool(c.is_ascii_digit()) }),
    f!(STD_TEXT_IS_ALPHA, |a| { [Char(c)] => Bool(c.is_alphabetic()) }),
    f!(STD_TEXT_IS_ALNUM, |a| { [Char(c)] => Bool(c.is_alphanumeric()) }),
    f!(STD_TEXT_IS_UPPER, |a| { [Char(c)] => Bool(c.is_uppercase()) }),
    f!(STD_TEXT_IS_LOWER, |a| { [Char(c)] => Bool(c.is_lowercase()) }),
    f!(STD_TEXT_IS_SPACE, |a| { [Char(c)] => Bool(c.is_whitespace()) }),
    f!(STD_TEXT_STRIP, |a| { [Str(x)] => s(x.trim().to_owned()) }),
    f!(STD_TEXT_STARTSWITH, |a| { [Str(x), Str(p)] => Bool(x.starts_with(&**p)) }),
    f!(STD_TEXT_ENDSWITH, |a| { [Str(x), Str(p)] => Bool(x.ends_with(&**p)) }),
    f!(STD_TEXT_CONTAINS, |a| {
        [Str(x), Str(p)] => Bool(x.contains(&**p)),
        [Str(x), Char(c)] => Bool(x.contains(*c))
    }),
    f!(STD_TEXT_REPLACE, |a| { [Str(x), Str(p), Str(q)] => s(x.replace(&**p, q)) }),
    f!(STD_TEXT_SPLIT, |a| {
        [Str(x), Data { fields, .. }] => List(match fields.first() {
            Some((_, Str(sep))) => x.split(&**sep).map(|p| Str(p.into())).collect(),
            _ => text::split_whitespace(x).map(|p| Str(p.into())).collect(),
        })
    }),
    f!(STD_TEXT_JOIN, |a| {
        [Str(sep), List(xs)] => {
            let parts: Vec<&str> = xs
                .iter()
                .filter_map(|x| match x {
                    Str(s) => Some(&**s),
                    _ => None,
                })
                .collect();
            s(parts.join(sep))
        }
    }),
    f!(STD_LIST_APPEND, |a| {
        [List(xs), v] => {
            xs.push(mem::replace(v, Unit));
            Unit
        }
    }),
    f!(STD_LIST_POP, |a| {
        [List(xs)] => match xs.pop() {
            Some(v) => v,
            None => return panic("bounds.pop_list"),
        }
    }),
    f!(STD_LIST_CONCAT, |a| {
        [List(x), List(y)] => List(x.iter().chain(y.iter()).cloned().collect())
    }),
    (
        STD_LIST_REPEAT,
        Bind::Cap(|it, a| match a {
            [List(x), Int(n)] => {
                let n = count(*n)?;
                if n == 0 || x.is_empty() {
                    return Ok(List(Vec::new()));
                }
                let mut left = it.remaining_heap();
                let bytes = crate::value_storage::slice(x, &mut left)?;
                let capacity = crate::allocation(x.len(), n, isize::MAX as usize)?;
                crate::allocation(bytes, n, it.remaining_heap())?;
                let mut result = Vec::with_capacity(capacity);
                for _ in 0..n {
                    result.extend(x.iter().cloned());
                }
                Ok(List(result))
            }
            _ => bad_args(STD_LIST_REPEAT),
        }),
    ),
    f!(STD_LIST_CONTAINS, |a| { [List(xs), v] => Bool(xs.contains(v)) }),
    f!(STD_LIST_INSERT, |a| {
        [List(xs), Int(i), v] => {
            xs.insert(list::insert_at(*i, xs.len()), mem::replace(v, Unit));
            Unit
        }
    }),
    f!(STD_LIST_REVERSE, |a| {
        [List(xs)] => {
            xs.reverse();
            Unit
        }
    }),
    f!(STD_LIST_SLICE_CLAMPED, |a| {
        [List(xs), start, stop, step] => {
            let int = |v: &Value| match v {
                Data { fields, .. } => match fields.first() {
                    Some((_, Int(i))) => Some(*i),
                    _ => None,
                },
                _ => None,
            };
            let step = int(step).unwrap_or(1);
            if step == 0 {
                return panic("value");
            }
            List(
                list::slice_indices(xs.len(), int(start), int(stop), step)
                    .map(|k| xs[k].clone())
                    .collect(),
            )
        }
    }),
    f!(STD_LIST_SLICE_EXACT, |a| {
        [List(xs), Int(i), Int(j)] => match (usize::try_from(*i), usize::try_from(*j)) {
            (Ok(i), Ok(j)) if i <= j && j <= xs.len() => List(xs[i..j].to_vec()),
            _ => return slice_out_of_range(*i, *j, xs.len()),
        }
    }),
    f!(STD_LIST_VIEW, |a| {
        [List(xs)] => {
            let n = xs.len();
            View(crate::Run {
                items: std::rc::Rc::new(mem::take(xs)),
                start: 0,
                len: n,
            })
        }
    }),
    f!(STD_LIST_OF_VIEW, |a| {
        [View(run)] => List(run.elems().to_vec())
    }),
    f!(STD_SLICES_LEN, |a| { [View(run)] => Int(run.len as i128) }),
    f!(STD_SLICES_SLICE_EXACT, |a| {
        [View(run), Int(i), Int(j)] => match (usize::try_from(*i), usize::try_from(*j)) {
            (Ok(i), Ok(j)) if i <= j && j <= run.len => View(crate::Run {
                items: run.items.clone(),
                start: run.start + i,
                len: j - i,
            }),
            _ => return slice_out_of_range(*i, *j, run.len),
        }
    }),
    f!(STD_SLICES_SLICE_CLAMPED, |a| {
        [View(run), lo, hi] => {
            let int = |v: &Value| match v {
                Data { fields, .. } => match fields.first() {
                    Some((_, Int(i))) => Some(*i),
                    _ => None,
                },
                _ => None,
            };
            let (from, n) = list::slice_run(run.len, int(lo), int(hi));
            View(crate::Run {
                items: run.items.clone(),
                start: run.start + from,
                len: n,
            })
        }
    }),
    f!(STD_PRELUDE_INT, |a| {
        [Float(x)] => match num::trunc_i64(*x) {
            Some(i) => Int(i.into()),
            None => return panic(num::FLOAT_TO_INT),
        }
    }),
    f!(STD_PRELUDE_ORD, |a| { [Char(c)] => Int(u32::from(*c).into()) }),
    f!(STD_PRELUDE_FLOAT, |a| { [Int(i)] => Float(*i as f64) }),
    f!(STD_PRELUDE_ROUND, |a| {
        [Float(x)] => match num::round_i64(*x) {
            Some(i) => Int(i.into()),
            None => return panic(num::FLOAT_TO_INT),
        }
    }),
    f!(STD_PRELUDE_ABS, |a| {
        // At the type the call names (#4571).
        [Int(i), Str(t)] => match abs_at(*i, t) {
            Some(Ok(v)) => Int(v),
            Some(Err(())) => return panic("overflow"),
            None => {
                return unsupported(format!(
                    "`std.prelude.abs[{t}]` of an integer: the interpreter runs one code for \
                     every instance of a type parameter, so it does not know the width of `{t}` \
                     (`--opt` runs each instance)"
                ));
            }
        },
        // Only `u128` holds a `U128`.
        [U128(u), Str(_)] => U128(*u),
        [Float(x), Str(_)] => Float(x.abs()),
        [Int(i)] => match i64::try_from(*i).ok().and_then(i64::checked_abs) {
            Some(v) => Int(v.into()),
            None => return panic("overflow"),
        },
        [Float(x)] => Float(x.abs()),
    }),
    f!(STD_PRELUDE_SUM_FLOAT, |a| { [List(xs)] => super::iter::sum_float(xs.clone()) }),
    (
        STD_PRELUDE_TOTAL_CMP,
        Bind::Plain(|a| match a {
            [x, y] => super::order::total_cmp(x, y),
            _ => bad_args(STD_PRELUDE_TOTAL_CMP),
        }),
    ),
    f!(STD_CMP_EQ, |a| { [x, y] => Bool(x == y) }),
    f!(STD_CMP_NE, |a| { [x, y] => Bool(x != y) }),
    (
        STD_CMP_LT,
        Bind::Plain(|a| match a {
            [x, y] => relate(x, y, Ordering::is_lt),
            _ => bad_args(STD_CMP_LT),
        }),
    ),
    (
        STD_CMP_LE,
        Bind::Plain(|a| match a {
            [x, y] => relate(x, y, Ordering::is_le),
            _ => bad_args(STD_CMP_LE),
        }),
    ),
    (
        STD_CMP_GT,
        Bind::Plain(|a| match a {
            [x, y] => relate(x, y, Ordering::is_gt),
            _ => bad_args(STD_CMP_GT),
        }),
    ),
    (
        STD_CMP_GE,
        Bind::Plain(|a| match a {
            [x, y] => relate(x, y, Ordering::is_ge),
            _ => bad_args(STD_CMP_GE),
        }),
    ),
];

/// CPython's `str` of a value at the top level and `repr` inside containers (SQ20).
pub(super) fn show(v: &Value, nested: bool) -> String {
    use Value::*;
    let join = |xs: &[Value]| {
        xs.iter()
            .map(|x| show(x, true))
            .collect::<Vec<_>>()
            .join(", ")
    };
    match v {
        Unit => "None".into(),
        Bool(b) => if *b { "True" } else { "False" }.into(),
        Int(i) => i.to_string(),
        U128(u) => u.to_string(),
        Float(f) => fmt::float_repr(*f),
        F32(f) => fmt::float32_repr(*f),
        Char(c) if nested => fmt::repr(&c.to_string()),
        Char(c) => c.to_string(),
        Str(s) if nested => fmt::repr(s),
        Str(s) => s.to_string(),
        Tuple(xs) if xs.len() == 1 => format!("({},)", show(&xs[0], true)),
        Tuple(xs) => format!("({})", join(xs)),
        List(xs) => format!("[{}]", join(xs)),
        View(run) => format!("[{}]", join(run.elems())),
        // A `StrView` shows as the `str` of its chars.
        StrView(t) => show(&Str(t.as_str().into()), nested),
        // A `MutView` reaches `show` as its `View` (`std.mut_slices.view`), which reads the
        // borrowed list; one inside another value has nothing here to read (#2446 gap).
        MutView { len, .. } => format!("MutView(len={len})"),
        Dict(d) => {
            let kvs: Vec<String> = d
                .iter()
                .map(|(k, v)| format!("{}: {}", show(&k.0, true), show(v, true)))
                .collect();
            format!("{{{}}}", kvs.join(", "))
        }
        Deque(d, m) => {
            let xs: Vec<Value> = d.iter().cloned().collect();
            match m {
                Some(m) => format!("deque([{}], maxlen={m})", join(&xs)),
                None => format!("deque([{}])", join(&xs)),
            }
        }
        Heap(h) => format!("heap([{}])", join(&super::collections::ascending(h))),
        SortedMap(m) => {
            let kvs: Vec<String> = m
                .iter()
                .map(|(k, v)| format!("{}: {}", show(k, true), show(v, true)))
                .collect();
            format!("sorted_dict({{{}}})", kvs.join(", "))
        }
        SortedSet(s) if s.is_empty() => "sorted_set()".into(),
        SortedSet(s) => format!("sorted_set({{{}}})", join(s)),
        Set(s) if s.is_empty() => "set()".into(),
        Set(s) => {
            let xs: Vec<String> = s.iter().map(|x| show(&x.0, true)).collect();
            format!("{{{}}}", xs.join(", "))
        }
        BigInt(b) => b.to_string(),
        Data { name, fields } if name == "Some" && fields.len() == 1 => show(&fields[0].1, nested),
        Data { name, fields } if name == "None" && fields.is_empty() => "None".into(),
        // A std record shows as std declares, by its origin, never by its name alone: a
        // module's own `EncodingError` is an ordinary record (#4188).
        Data { name, fields } if is(name, "encoding", "EncodingError") => {
            super::encoding::show_error(fields)
        }
        Data { name, fields } if is(name, "ffi", "SysError") && fields.len() == 1 => {
            format!("os error {}", show(&fields[0].1, false))
        }
        Data { name, fields } if is(name, "json", "JsonError") => super::json::show_error(fields),
        Data { name, fields } if is(name, "csv", "CsvError") => super::csvwire::show_error(fields),
        Data { name, fields } if is(name, "time", "TimeError") => super::time::show_error(fields),
        Data { name, fields } if is(name, "proc", "ProcError") => super::proc::show_error(fields),
        Data { name, fields } if is(name, "net", "NetError") => super::net::show_error(fields),
        Data { name, fields } if is(name, "cli", "CliError") => super::cli::show_error(fields),
        Data { name, fields } if name == super::proc::COMMAND => super::proc::show_command(fields),
        Data { name, .. } if is(name, "time", "ZonedDateTime") => super::civil::show_zoned(v),
        Data { name, fields } => {
            let packed = match &fields[..] {
                [(_, word)] => super::order::bit_fields(name, word),
                _ => None,
            };
            let fs: Vec<String> = match packed {
                Some(bits) => bits.iter().map(|(n, x)| format!("{n}={x}")).collect(),
                None => (fields.iter())
                    .map(|(n, x)| format!("{n}={}", show(x, true)))
                    .collect(),
            };
            // A std copy shows by its std type's bare name.
            format!("{}({})", super::std_origin::shown(name), fs.join(", "))
        }
        Net(k, id) => show(&crate::data(k.name(), "id", Int(*id as i128)), nested),
        Seeded { .. } => "<capability rand>".into(),
        Cap(n) => format!("<capability {n}>"),
        Closure(_) => "<function>".into(),
        Type(t) => yan_core::type_text(&t.ty),
        Iter(_) => "<iter>".into(),
        Bytes(b) => super::encoding::repr(b),
        Secret(_) => "Secret(***)".into(),
        Path(_) | WindowsPath(_) => super::path::text(v).to_owned(),
        Duration(n) => super::time::show_duration(*n),
        Instant(n) => super::time::show_instant(*n),
        Mono(n) => format!("MonoInstant({n})"),
        PlainDate(d) => super::civil::show_date(*d),
        PlainTime(t) => super::civil::show_time(*t),
        PlainDateTime(dt) => super::civil::show_datetime(*dt),
        Period(p) => super::civil::show_period(p),
        Zone(z) => z.id().to_owned(),
        ByteArray(b) => format!("bytearray({})", super::encoding::repr(b)),
        Ptr(p) => yan_rt::fmt::ptr_text(p.addr),
        Arena(_) => "Arena".into(),
        Dyn(_, v) => show(v, nested),
    }
}

#[cfg(test)]
#[test]
fn repeat_uses_the_same_heap_guard_for_text_and_lists() {
    let mut out = std::io::sink();
    let mut it = super::Interp::new(&mut out);
    it.limits = Some((
        crate::Limits {
            heap: 16 + 2 * mem::size_of::<usize>(),
            ..crate::Limits::default()
        },
        0,
        0,
        yan_rt::heap::live(),
    ));
    let repeat = |it: &mut super::Interp, id, mut a: [Value; 2]| {
        let Some(Bind::Cap(f)) = crate::bind::get(id) else {
            panic!("expected a budget-aware bind")
        };
        f(it, &mut a)
    };
    assert_eq!(
        repeat(&mut it, STD_TEXT_REPEAT, [Str("ab".into()), Int(4)]).unwrap(),
        Str("abababab".into())
    );
    for (id, v) in [
        (STD_TEXT_REPEAT, Str("ab".into())),
        (STD_LIST_REPEAT, List(vec![Int(1)])),
    ] {
        assert!(matches!(
            repeat(&mut it, id, [v, Int(5)]),
            Err(crate::Stop::Limit("heap"))
        ));
    }
}

/// Concatenation allocates exactly the length the heap check budgets, also when the left
/// operand is the longer.
#[cfg(test)]
#[test]
fn concat_allocates_its_exact_length() {
    let text = concat("abcdefghi", "j");
    assert_eq!(text, "abcdefghij");
    assert_eq!(text.capacity(), 10);
    assert_eq!(concat("", "").capacity(), 0);
}
