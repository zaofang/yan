//! Native code builds `map`, `filter`, `take_while` and `drop_while` over a list's `iter` in full
//! at the call (`iter.rs`), where the interpreter calls the closure once per element as the
//! iterator is pulled (17.3, `yan-interp/src/iter.rs`). The two orders agree only when a call of
//! the closure can be neither seen nor missed: no capability, no `fail`, no panic and no
//! divergence. Any other closure would run its effects early, run ones the interpreter never
//! runs (an iterator pulled by `next`, `any`, `find`, `take` or a `break`, or not at all), or
//! panic where the interpreter would not have yet, so native code refuses the adapter until
//! iterators are lazy there (#1091, #4647). Pipelines from `iter.count`, `repeat`, `once` and
//! `empty` are lazy already (`pipe.rs`) and are not checked.
//!
//! A closure passes only when its literal is bound in the function being lowered and its body
//! is total by construction: bindings, tuple and `Option`/`Result` constructors, field
//! projections, branches, forward jumps to its join points, and calls of the scalar intrinsics
//! that cannot panic. Anything else, a call of a function or of a closure value, a capability
//! argument, checked arithmetic, an index, a loop, a drop, `assert` or `fail`, refuses it.

use std::collections::HashMap;

use super::*;

/// The closure literals bound by `let` in the function being lowered, by name, through plain
/// moves and copies of a whole binding and as the value of a `Some` (`accumulate`'s step). A
/// name bound more than once, in two branches say, is never known.
#[derive(Default)]
pub(super) struct Literals<'m>(HashMap<String, Option<&'m y::Closure>>);

impl<'m> Literals<'m> {
    /// Note what the `let` of `n` binds. A `var` may be assigned another closure later, so it is
    /// never known.
    pub(super) fn note(&mut self, n: &str, mutable: bool, rhs: &'m y::Rhs) {
        let found = match rhs {
            _ if mutable => None,
            y::Rhs::Closure(c) => Some(&**c),
            y::Rhs::Atom(y::Atom::Name(m, _)) => self.get(m),
            y::Rhs::Move(p) | y::Rhs::Copy(p) if p.projs.is_empty() => self.get(&p.root),
            y::Rhs::Ctor(y::Ctor::Named { path, fields, .. }) if path.as_slice() == ["Some"] => {
                match fields.as_slice() {
                    [(_, y::Atom::Name(m, _))] => self.get(m),
                    _ => None,
                }
            }
            _ => None,
        };
        let again = self.0.contains_key(n);
        self.0.insert(n.to_owned(), found.filter(|_| !again));
    }

    fn get(&self, n: &str) -> Option<&'m y::Closure> {
        self.0.get(n).copied().flatten()
    }
}

/// The adapters native code evaluates at the call, whose closure the interpreter calls lazily.
pub(super) const EAGER: &[registry::Id] = &[
    id::STD_ITER_OPS_MAP,
    id::STD_ITER_OPS_FILTER,
    id::STD_ITER_OPS_TAKE_WHILE,
    id::STD_ITER_OPS_DROP_WHILE,
];

impl<'m> Fn<'_, 'm> {
    /// Refuse the eager adapter `name` unless its closure `f` is known to be pure and total.
    pub(super) fn eager_closure(&self, name: &str, f: &y::Atom) -> R<()> {
        let known = match f {
            y::Atom::Name(n, _) => self.closures.get(n),
            y::Atom::Lit(..) => None,
        };
        if known.is_some_and(pure_total) {
            return Ok(());
        }
        unsupported(format!(
            "a closure that may have an effect or panic passed to the lazy `{name}`"
        ))
    }

    /// `accumulate(xs, f)` combines the running value eagerly too: `f` is checked as an
    /// adapter's closure, and its default `+` is total only on floats; an integer `+` overflows,
    /// and on any other type it panics with `value` (R936).
    pub(super) fn eager_accumulate(&self, f: &y::Atom, e: &Shape) -> R<()> {
        const NAME: &str = "std.itertools.accumulate";
        match f {
            y::Atom::Name(n, _) if n == "None" => {
                if *e == Shape::Scalar(Ty::F64) {
                    return Ok(());
                }
                unsupported(format!("a default `+` that may panic in the lazy `{NAME}`"))
            }
            _ => self.eager_closure(NAME, f),
        }
    }
}

/// Whether a call of `c` can have no effect, failure, panic or divergence.
pub(super) fn pure_total(c: &y::Closure) -> bool {
    c.fail.is_none()
        && matches!(&c.uses, None | Some(y::CapSet::None))
        && block(&c.body, &mut Vec::new())
}

/// `jps` are the join points a jump may reach: those declared before it in an enclosing block,
/// never the one whose body holds it, so every jump goes forward.
fn block(b: &y::Block, jps: &mut Vec<String>) -> bool {
    let depth = jps.len();
    let ok = b.stmts.iter().all(|s| stmt(&s.kind, jps));
    jps.truncate(depth);
    ok
}

fn stmt(k: &y::StmtKind, jps: &mut Vec<String>) -> bool {
    use y::StmtKind as K;
    match k {
        K::Let { rhs, .. } | K::Rhs(rhs) => value(rhs),
        K::Assign { place, rhs, .. } => fields_only(place) && value(rhs),
        K::If { then, els, .. } => block(then, jps) && els.as_ref().is_none_or(|e| block(e, jps)),
        K::Match { arms, .. } => arms.iter().all(|(_, b)| block(b, jps)),
        K::Jp { name, body, .. } => {
            let ok = block(body, jps);
            jps.push(name.clone());
            ok
        }
        K::Jump { name, .. } => jps.contains(name),
        K::Ret(_) | K::Reuse { .. } => true,
        _ => false,
    }
}

fn value(r: &y::Rhs) -> bool {
    match r {
        y::Rhs::Atom(_) | y::Rhs::Rest { .. } | y::Rhs::Closure(_) => true,
        y::Rhs::Widen { place, .. }
        | y::Rhs::Proj(place)
        | y::Rhs::Copy(place)
        | y::Rhs::Move(place) => fields_only(place),
        y::Rhs::Ctor(y::Ctor::Tuple(_)) => true,
        y::Rhs::Ctor(y::Ctor::Named { path, .. }) => {
            matches!(path.as_slice(), [v] if ["Some", "None", "Ok", "Err"].contains(&v.as_str()))
        }
        y::Rhs::Call(c) => total_intrinsic(c),
        _ => false,
    }
}

/// A place reached through fields only: an index can be out of range.
fn fields_only(p: &y::Place) -> bool {
    p.projs.iter().all(|q| matches!(q, y::Proj::Field(..)))
}

/// A call of a scalar intrinsic (`intrinsics.toml`) that no operand makes panic: comparisons,
/// bitwise and bit-counting ops, IEEE arithmetic, `bool` logic, wrapping and saturating
/// conversions. Checked arithmetic, division, `mod`, shifts and checked conversions can panic.
fn total_intrinsic(c: &y::Call) -> bool {
    let [name] = c.path.as_slice() else {
        return false;
    };
    if c.args.iter().any(|a| matches!(a, y::Arg::Cap(..))) {
        return false;
    }
    if let Some((kind, ..)) = yan_std::intrinsics::conversion(name) {
        return kind != "checked_as";
    }
    if yan_std::intrinsics::lookup(name).is_none() {
        return false;
    }
    let Some((op, ty)) = name.rsplit_once('_') else {
        return false;
    };
    const ORDER: &[&str] = &["eq", "ne", "lt", "le", "gt", "ge"];
    const BITS: &[&str] = &[
        "and",
        "or",
        "xor",
        "not",
        "count_ones",
        "count_zeros",
        "leading_zeros",
        "trailing_zeros",
        "bit_width",
        "is_power_of_two",
        "swap_bytes",
        "reverse_bits",
        "to_f64",
    ];
    match ty {
        "f32" | "f64" => ORDER.contains(&op) || ["neg", "add", "sub", "mul", "div"].contains(&op),
        "bool" => ORDER.contains(&op) || BITS.contains(&op),
        "bigint" => {
            ORDER.contains(&op) || ["add", "sub", "mul", "and", "or", "xor", "not"].contains(&op)
        }
        t if yan_std::intrinsics::is_int(t) => ORDER.contains(&op) || BITS.contains(&op),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::super::refusal::lower_located;

    /// `main` maps `xs` through `f`, bound to the closure literal whose body is `body`.
    fn mapped(body: &str) -> String {
        format!(
            "module t\n\nfn show(cap io: Io, let x: i64) -> i64 {{\n    \
             let s: Str = std.fmt.show[i64](let x)\n    std.io.print(cap io, let s)\n    ret x\n}}\n\n\
             pub fn main(cap io: Io) -> Unit {{\n    var l: List[i64] = std.list.new[i64]()\n    \
             std.list.append[i64](inout l, sink 1)\n    let xs: List[i64] = move l\n    \
             let it: Iter[i64] = std.list.iter[i64](let xs)\n    \
             let f: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {{\n{body}\n    }}\n    \
             let m: Iter[i64] = std.iter.ops.map[i64, i64](sink it, let f)\n    \
             let ys: List[i64] = std.iter.ops.collect[i64](let m)\n    ret ()\n}}\n"
        )
    }

    fn lowered(src: &str) -> Result<(), String> {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}\n{src}");
        let m = m.unwrap();
        lower_located(&m, &m, Default::default())
            .map(|_| ())
            .map_err(|r| r.what)
    }

    const REFUSED: &str = "a closure that may have an effect or panic passed to the lazy \
                           `std.iter.ops.map` in native code";

    /// A closure with an effect would run it for every element before the first pull (#4647).
    #[test]
    fn an_effectful_closure_of_a_lazy_adapter_is_refused() {
        let body = "        let r: i64 = show(cap io, let v)\n        ret r";
        assert_eq!(lowered(&mapped(body)), Err(REFUSED.into()));
    }

    /// Checked arithmetic, division and `mod` can panic at an element the interpreter has not
    /// pulled yet.
    #[test]
    fn a_closure_that_may_panic_is_refused() {
        for body in [
            "        let r: i64 = add_checked_i64(let v, let 1)\n        ret r",
            "        let r: i64 = floordiv_i64(let 10, let v)\n        ret r",
            "        let r: i64 = mod_i64(let v, let 2)\n        ret r",
        ] {
            assert_eq!(lowered(&mapped(body)), Err(REFUSED.into()), "{body}");
        }
    }

    /// A closure is known only through a `let` that binds it once: a `var` may be assigned
    /// another, and a name bound twice may hold either.
    #[test]
    fn a_closure_bound_by_var_or_twice_is_not_known() {
        let total = "        let b: bool = gt_i64(let v, let 2)\n        ret v";
        let src = mapped(total);
        let var = src.replace("let f: Fn", "var f: Fn");
        assert_eq!(lowered(&var), Err(REFUSED.into()));
        let line = "    let m: Iter[i64]";
        let twice = src.replace(
            line,
            &format!("    let f: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {{\n{total}\n    }}\n{line}"),
        );
        assert_eq!(lowered(&twice), Err(REFUSED.into()));
        assert_eq!(lowered(&src), Ok(()));
    }

    /// `accumulate`'s default integer `+` can overflow at an element not pulled yet; on floats
    /// it is total.
    #[test]
    fn accumulate_refuses_an_integer_default_step() {
        let src = |t: &str, x: &str| {
            format!(
                "module t\n\npub fn main() -> Unit {{\n    var l: List[{t}] = std.list.new[{t}]()\n    \
                 std.list.append[{t}](inout l, sink {x})\n    let xs: List[{t}] = move l\n    \
                 let a: Iter[{t}] = std.itertools.accumulate[{t}](let xs, let None, let None)\n    \
                 let ys: List[{t}] = std.iter.ops.collect[{t}](let a)\n    ret ()\n}}\n"
            )
        };
        assert_eq!(
            lowered(&src("i64", "1")),
            Err(
                "a default `+` that may panic in the lazy `std.itertools.accumulate` in \
                 native code"
                    .into()
            )
        );
        assert_eq!(lowered(&src("f64", "1.5")), Ok(()));
    }

    /// A closure that can have no effect and cannot panic runs eagerly with the same result.
    #[test]
    fn a_pure_total_closure_lowers() {
        let body = "        let b: bool = gt_i64(let v, let 2)\n        \
                    jp k(sink r: i64) {\n            ret r\n        }\n        \
                    if b {\n            let w: i64 = xor_i64(let v, let 1)\n            \
                    jump k(w)\n        } else {\n            jump k(v)\n        }";
        assert_eq!(lowered(&mapped(body)), Ok(()));
    }
}
