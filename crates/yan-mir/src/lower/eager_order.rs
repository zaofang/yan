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
//! A closure passes when its literal is bound in the function being lowered and its body is
//! total by construction: bindings, tuple and `Option`/`Result` constructors, field
//! projections, branches, forward jumps to its join points, and calls of the scalar intrinsics
//! that cannot panic. A call of a function or of a closure value, a capability argument, checked
//! arithmetic, an index, a loop, a drop, `assert` or `fail` does not.
//!
//! Any other closure passes only in a chain drained at once (`Literals::scan`): each stage's
//! iterator goes straight into the next statement, which is the next stage or a consumer that
//! pulls every item (`collect`, `count`, `sum`, `fold`, `min`, `max`, `set`, `dict`,
//! `sorted`), and at most one call of the chain may have an effect or panic. Pulling then calls
//! the closures of that one stage on every item, in order, at the consumer, which is what the
//! eager build does there. Two such stages would interleave item by item; a `for` loop, `next`,
//! `any`, `all`, `find`, `take`, `zip` or a downstream `take_while` stops or interleaves; and an
//! iterator kept past a statement runs its closures later; all of these stay refused.

use std::collections::{HashMap, HashSet};

use super::*;

/// The closure literals bound by `let` in the function being lowered, by name, through plain
/// moves and copies of a whole binding and as the value of a `Some` (`accumulate`'s step). A
/// name bound more than once, in two branches say, is never known.
///
/// `drained` holds the eager adapter calls of the blocks lowered so far whose iterator is drained
/// at once ([`Literals::scan`]).
#[derive(Default)]
pub(super) struct Literals<'m>(
    HashMap<String, Option<&'m y::Closure>>,
    HashSet<*const y::Call>,
);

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

    /// Note the eager adapter calls of `b` whose order no program can see although a closure of
    /// the chain is not known to be total: the chain from the call is drained by the statement
    /// that follows each stage, and at most one of its stages may have an effect or panic. An
    /// eager build then runs the same closure calls, in the same order, at the same point as the
    /// interpreter's pulls (see [`chain_cost`]).
    pub(super) fn scan(&mut self, b: &'m y::Block) {
        let mut local = Literals(self.0.clone(), HashSet::new());
        for (i, s) in b.stmts.iter().enumerate() {
            let (y::StmtKind::Let { rhs, .. } | y::StmtKind::Rhs(rhs)) = &s.kind else {
                continue;
            };
            if let y::Rhs::Call(c) = rhs
                && stage(c).is_some_and(|k| k.head)
                && chain_cost(&b.stmts, i, &local, true).is_some_and(|n| n <= 1)
            {
                self.1.insert(c as *const y::Call);
            }
            if let y::StmtKind::Let {
                mutable,
                pat: y::Pat::Bind(n),
                rhs,
                ..
            } = &s.kind
            {
                local.note(n, *mutable, rhs);
            }
        }
    }

    /// Whether the call `c` is a stage of a chain [`Literals::scan`] found drained at once.
    pub(super) fn drained(&self, c: &y::Call) -> bool {
        self.1.contains(&(c as *const y::Call))
    }
}

/// A call that takes an iterator first and is a stage of a chain or its consumer.
struct Stage {
    /// It may start a checked chain: an eager adapter or `accumulate`.
    head: bool,
    /// It pulls every item of its source, so the stages before it run on every item.
    drains: bool,
    /// It returns an iterator the next statement may take on.
    passes: bool,
}

fn stage(c: &y::Call) -> Option<Stage> {
    let id = registry::id(&c.path.join("."))?;
    let (head, drains, passes) = match id {
        // `take_while` stops pulling at its first `false`: only the stages after it run on all.
        id::STD_ITER_OPS_TAKE_WHILE | id::STD_ITERTOOLS_ACCUMULATE => (true, false, true),
        id::STD_ITER_OPS_MAP | id::STD_ITER_OPS_FILTER | id::STD_ITER_OPS_DROP_WHILE => {
            (true, true, true)
        }
        id::STD_ITER_OPS_ENUMERATE => (false, true, true),
        id::STD_ITER_OPS_COLLECT
        | id::STD_ITER_OPS_COUNT
        | id::STD_ITER_OPS_SUM
        | id::STD_ITER_OPS_SUM_FLOAT
        | id::STD_ITER_OPS_FOLD
        | id::STD_ITER_OPS_MIN
        | id::STD_ITER_OPS_MAX
        | id::STD_ITER_OPS_MIN_NONEMPTY
        | id::STD_ITER_OPS_MAX_NONEMPTY
        | id::STD_PRELUDE_SET
        | id::STD_PRELUDE_DICT
        | id::STD_PRELUDE_SORTED => (false, true, false),
        _ => return None,
    };
    Some(Stage {
        head,
        drains,
        passes,
    })
}

/// The number of calls in the chain from statement `i` whose closure or operation may have an
/// effect or panic, when the chain is drained at once: each stage's iterator is the first
/// argument of the next statement, with only closure literals made in between (they run
/// nothing), and the last stage is a consumer that pulls every item. `None` otherwise: a `for`
/// loop (`done` and `current`), `next`, `any`, `all`, `find`, `take`, `zip`, a downstream
/// `take_while`, an iterator kept for later or passed on, or any other statement in between.
/// The interpreter interleaves two such calls item by item where native code runs them stage
/// by stage, so a caller allows at most one.
fn chain_cost(ss: &[y::Stmt], i: usize, local: &Literals, first: bool) -> Option<u32> {
    let (y::StmtKind::Let { rhs, .. } | y::StmtKind::Rhs(rhs)) = &ss[i].kind else {
        return None;
    };
    let y::Rhs::Call(c) = rhs else {
        return None;
    };
    let k = stage(c)?;
    if !first && !k.drains {
        return None;
    }
    let cost = call_cost(c, local)?;
    if !k.passes {
        return Some(cost);
    }
    let y::StmtKind::Let {
        pat: y::Pat::Bind(n),
        ..
    } = &ss[i].kind
    else {
        return None;
    };
    let mut j = i + 1;
    let mut local = Literals(local.0.clone(), HashSet::new());
    while let Some(y::StmtKind::Let {
        mutable,
        pat: y::Pat::Bind(m),
        rhs: rhs @ y::Rhs::Closure(clo),
        ..
    }) = ss.get(j).map(|s| &s.kind)
    {
        if clo.captures.iter().any(|(_, x, _)| x == n) {
            return None;
        }
        local.note(m, *mutable, rhs);
        j += 1;
    }
    let (y::StmtKind::Let {
        rhs: y::Rhs::Call(next),
        ..
    }
    | y::StmtKind::Rhs(y::Rhs::Call(next))) = &ss.get(j)?.kind
    else {
        return None;
    };
    let named = |a: &y::Arg| matches!(a, y::Arg::Value(_, y::Atom::Name(x, _), _) if x == n);
    if !next.args.first().is_some_and(named) || next.args.iter().skip(1).any(named) {
        return None;
    }
    Some(cost + chain_cost(ss, j, &local, false)?)
}

/// 0 when the call's own closure or operation is pure and total, 1 when it may have an effect or
/// panic; `None` when it cannot be told.
fn call_cost(c: &y::Call, local: &Literals) -> Option<u32> {
    let id = registry::id(&c.path.join("."))?;
    let arg = |k: usize| match c
        .args
        .iter()
        .filter(|a| matches!(a, y::Arg::Value(..)))
        .nth(k)
    {
        Some(y::Arg::Value(_, a, _)) => Some(a),
        _ => None,
    };
    let closure = |k: usize| -> Option<u32> {
        let total = match arg(k)? {
            y::Atom::Name(n, _) if n == "None" => true,
            y::Atom::Name(n, _) => local.get(n).is_some_and(pure_total),
            y::Atom::Lit(..) => false,
        };
        Some(u32::from(!total))
    };
    let float = matches!(c.targs.first(), Some(y::TArg::Type(y::Type::Named(t))) if t.path.as_slice() == ["f64"]);
    match id {
        id::STD_ITER_OPS_MAP
        | id::STD_ITER_OPS_FILTER
        | id::STD_ITER_OPS_TAKE_WHILE
        | id::STD_ITER_OPS_DROP_WHILE
        | id::STD_ITER_OPS_MIN
        | id::STD_ITER_OPS_MAX
        | id::STD_ITER_OPS_MIN_NONEMPTY
        | id::STD_ITER_OPS_MAX_NONEMPTY
        | id::STD_PRELUDE_SORTED => closure(1),
        id::STD_ITER_OPS_FOLD => closure(2),
        // The default `+` is total on floats only; an integer sum overflows.
        id::STD_ITERTOOLS_ACCUMULATE => match arg(1)? {
            y::Atom::Name(n, _) if n == "None" => Some(u32::from(!float)),
            _ => closure(1),
        },
        id::STD_ITER_OPS_SUM => Some(u32::from(!float)),
        _ => Some(0),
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
    pub(super) fn eager_closure(&self, name: &str, c: &y::Call, f: &y::Atom) -> R<()> {
        let known = match f {
            y::Atom::Name(n, _) => self.closures.get(n),
            y::Atom::Lit(..) => None,
        };
        if known.is_some_and(pure_total) || self.closures.drained(c) {
            return Ok(());
        }
        unsupported(format!(
            "a closure that may have an effect or panic passed to the lazy `{name}`"
        ))
    }

    /// `accumulate(xs, f)` combines the running value eagerly too: `f` is checked as an
    /// adapter's closure, and its default `+` is total only on floats; an integer `+` overflows,
    /// and on any other type it panics with `value` (R936).
    pub(super) fn eager_accumulate(&self, c: &y::Call, f: &y::Atom, e: &Shape) -> R<()> {
        const NAME: &str = "std.itertools.accumulate";
        match f {
            y::Atom::Name(n, _) if n == "None" => {
                if *e == Shape::Scalar(Ty::F64) || self.closures.drained(c) {
                    return Ok(());
                }
                unsupported(format!("a default `+` that may panic in the lazy `{NAME}`"))
            }
            _ => self.eager_closure(NAME, c, f),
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
        y::Rhs::Atom(_) | y::Rhs::Closure(_) => true,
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

    /// `main` maps `xs` through `f`, the closure literal whose body is `body`, into `m`, and
    /// then runs `tail`.
    fn chain(body: &str, tail: &str) -> String {
        format!(
            "module t\n\nfn show(cap io: Io, let x: i64) -> i64 {{\n    \
             let s: Str = std.fmt.show[i64](let x)\n    std.io.print(cap io, let s)\n    ret x\n}}\n\n\
             pub fn main(cap io: Io) -> Unit {{\n    var l: List[i64] = std.list.new[i64]()\n    \
             std.list.append[i64](inout l, sink 1)\n    let xs: List[i64] = move l\n    \
             let it: Iter[i64] = std.list.iter[i64](let xs)\n    \
             let f: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {{\n{body}\n    }}\n    \
             let m: Iter[i64] = std.iter.ops.map[i64, i64](sink it, let f)\n{tail}    ret ()\n}}\n"
        )
    }

    /// `m` pulled once by `next`, which never drains it.
    const NEXT: &str = "    let o: Option[i64] = std.iter.ops.next[i64](let m)\n";
    /// `m` drained at once by `collect`.
    const COLLECT: &str = "    let ys: List[i64] = std.iter.ops.collect[i64](let m)\n";

    fn mapped(body: &str) -> String {
        chain(body, NEXT)
    }

    fn lowered(src: &str) -> Result<(), String> {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}\n{src}");
        let m = m.unwrap();
        lower_located(&m, &m, Default::default(), crate::Made::Program)
            .map(|_| ())
            .map_err(|r| r.what)
    }

    const REFUSED: &str = "a closure that may have an effect or panic passed to the lazy \
                           `std.iter.ops.map` in native code";
    const EFFECT: &str = "        let r: i64 = show(cap io, let v)\n        ret r";
    const PANICS: &str = "        let r: i64 = add_checked_i64(let v, let 1)\n        ret r";
    const TOTAL: &str = "        let b: bool = gt_i64(let v, let 2)\n        ret v";

    /// A closure with an effect would run it for every element before the first pull (#4647).
    #[test]
    fn an_effectful_closure_of_a_lazy_adapter_is_refused() {
        assert_eq!(lowered(&mapped(EFFECT)), Err(REFUSED.into()));
    }

    /// Checked arithmetic, division and `mod` can panic at an element the interpreter has not
    /// pulled yet.
    #[test]
    fn a_closure_that_may_panic_is_refused() {
        for body in [
            PANICS,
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
        let src = mapped(TOTAL);
        let var = src.replace("let f: Fn", "var f: Fn");
        assert_eq!(lowered(&var), Err(REFUSED.into()));
        let line = "    let m: Iter[i64]";
        let twice = src.replace(
            line,
            &format!("    let f: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {{\n{TOTAL}\n    }}\n{line}"),
        );
        assert_eq!(lowered(&twice), Err(REFUSED.into()));
        assert_eq!(lowered(&src), Ok(()));
    }

    /// G5's `luhn` shape: a chain drained by the very next statement runs the same closure calls
    /// in the same order eagerly, with an effect or a panic in one stage (#4647).
    #[test]
    fn a_chain_drained_at_once_lowers() {
        for body in [EFFECT, PANICS] {
            assert_eq!(lowered(&chain(body, COLLECT)), Ok(()), "{body}");
            for tail in [
                "    let n: i64 = std.iter.ops.count[i64](let m)\n",
                "    let s: Set[i64] = std.prelude.set[i64](let m)\n",
                // A total stage after it, with its closure made in between.
                "    let g: Fn(let i64) -> bool = fn [](let v: i64) -> bool {\n        \
                 let b: bool = gt_i64(let v, let 0)\n        ret b\n    }\n    \
                 let k: Iter[i64] = std.iter.ops.filter[i64](sink m, let g)\n    \
                 let ys: List[i64] = std.iter.ops.collect[i64](let k)\n",
            ] {
                assert_eq!(lowered(&chain(body, tail)), Ok(()), "{body}\n{tail}");
            }
        }
    }

    /// `for` (`done` and `current`), `next`, a short-circuiting consumer, a downstream
    /// `take_while`, any other statement between a stage and its consumer, and a second stage
    /// that may have an effect or panic (an integer `sum` overflows) keep the refusal.
    #[test]
    fn a_chain_not_drained_at_once_is_refused() {
        let pred = |e: &str| {
            format!(
                "    let g: Fn(let i64) -> bool = fn [](let v: i64) -> bool {{\n        \
                 let r: i64 = {e}\n        let b: bool = gt_i64(let r, let 0)\n        ret b\n    }}\n"
            )
        };
        let total = pred("v");
        let effect = pred("show(cap io, let v)");
        for tail in [
            NEXT.to_owned(),
            "    let d: bool = std.iter.ops.done[i64](let m)\n".to_owned(),
            format!("{total}    let a: bool = std.iter.ops.any[i64](let m, let g)\n"),
            format!(
                "{total}    let k: Iter[i64] = std.iter.ops.take_while[i64](sink m, let g)\n    \
                 let ys: List[i64] = std.iter.ops.collect[i64](let k)\n"
            ),
            format!("    let w: i64 = show(cap io, let 0)\n{COLLECT}"),
            format!(
                "{effect}    let k: Iter[i64] = std.iter.ops.filter[i64](sink m, let g)\n    \
                 let ys: List[i64] = std.iter.ops.collect[i64](let k)\n"
            ),
            "    let s: i64 = std.iter.ops.sum[i64](let m)\n".to_owned(),
        ] {
            assert_eq!(
                lowered(&chain(PANICS, &tail)),
                Err(REFUSED.into()),
                "{tail}"
            );
        }
        // With a total `map`, an effectful `filter` drained at once is the chain's one stage.
        let tail = format!(
            "{effect}    let k: Iter[i64] = std.iter.ops.filter[i64](sink m, let g)\n    \
             let ys: List[i64] = std.iter.ops.collect[i64](let k)\n"
        );
        assert_eq!(lowered(&chain(TOTAL, &tail)), Ok(()));
    }

    /// `accumulate`'s default integer `+` can overflow at an element not pulled yet; on floats
    /// it is total, and drained at once it is the chain's one stage.
    #[test]
    fn accumulate_refuses_an_integer_default_step() {
        let src = |t: &str, x: &str, tail: &str| {
            format!(
                "module t\n\npub fn main() -> Unit {{\n    var l: List[{t}] = std.list.new[{t}]()\n    \
                 std.list.append[{t}](inout l, sink {x})\n    let xs: List[{t}] = move l\n    \
                 let a: Iter[{t}] = std.itertools.accumulate[{t}](let xs, let None, let None)\n\
                 {tail}    ret ()\n}}\n"
            )
        };
        let next = |t: &str| format!("    let o: Option[{t}] = std.iter.ops.next[{t}](let a)\n");
        assert_eq!(
            lowered(&src("i64", "1", &next("i64"))),
            Err(
                "a default `+` that may panic in the lazy `std.itertools.accumulate` in \
                 native code"
                    .into()
            )
        );
        assert_eq!(lowered(&src("f64", "1.5", &next("f64"))), Ok(()));
        let collect = "    let ys: List[i64] = std.iter.ops.collect[i64](let a)\n";
        assert_eq!(lowered(&src("i64", "1", collect)), Ok(()));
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
