//! The calls of a function's contracts (8.4). A clause reads the function's values and never
//! consumes them (E429, R1518); its arguments follow their parameters' conventions as a body
//! call's do (R1479); an `ensures` reads the parameters it names at each normal return, so one
//! moved before that return is E401 (R1519). An `old_p` snapshot is a copy of `p` on entry
//! (R1419), so a `p` whose copy could be consumed twice has none (E428, R1523, R1524).

use std::collections::HashSet;

use yan_core::ast::*;
use yan_diag::Span;

use crate::{Cx, Kind};

/// The expressions of one contract clause.
fn exprs(c: &Contract) -> Vec<&Expr> {
    match c {
        Contract::Requires(e) | Contract::Ensures(e) | Contract::Example(e, _) => vec![e],
        Contract::Decreases(es) => es.iter().collect(),
        Contract::Cost { steps, alloc } => steps.iter().chain(alloc).collect(),
    }
}

/// The names an expression reads, each with its span.
fn names(e: &Expr) -> Vec<(&Name, Span)> {
    match e {
        Expr::Atom(Atom::Name(n, sp)) => vec![(n, *sp)],
        Expr::Atom(Atom::Lit(..)) => Vec::new(),
        Expr::Call(c) => (c.args.iter())
            .filter_map(|a| match a {
                Arg::Value(_, Atom::Name(n, sp), _) => Some((n, *sp)),
                Arg::Place(p, _) => Some((&p.root, p.root_span)),
                _ => None,
            })
            .collect(),
    }
}

/// The names a clause's call reads, its callee first when that is a single name: a local closure,
/// `out` or a snapshot.
fn reads(e: &Expr) -> impl Iterator<Item = (&Name, Span)> {
    let callee = match e {
        Expr::Call(c) if c.path.len() == 1 => Some((&c.path[0], c.span)),
        _ => None,
    };
    callee.into_iter().chain(names(e))
}

impl Cx<'_, '_> {
    /// The calls of a function's contracts, checked before its body. A clause has no effect: it
    /// passes no capability but `alloc` and nothing inout ([`Cx::clause_reads`]). It passes no
    /// value of a type that is not copy `sink` (E429), and each argument's convention is its
    /// parameter's (R1479). An example calls the function on values of its own, so it passes
    /// capabilities, and of the rest it keeps only that what it passes inout is a mutable place
    /// (E403, #3812): not `out`, nor a parameter, one that starts with `_` included (#3843).
    pub(crate) fn contracts(&mut self, contracts: &[Contract]) {
        self.snapshots(contracts);
        for c in contracts {
            let result = matches!(c, Contract::Ensures(_));
            let example = matches!(c, Contract::Example(..));
            for e in exprs(c) {
                let Expr::Call(call) = e else { continue };
                // A clause's callee is held to R1530 as a body call's is.
                self.linear_args(call);
                if !example {
                    self.clause_reads(e);
                    self.clause_changes(e);
                }
                for a in &call.args {
                    match a {
                        Arg::Cap(n, at) => self.cap_in_scope(n, *at),
                        Arg::Value(Conv::Inout, Atom::Name(n, sp), _)
                        | Arg::Place(
                            Place {
                                root: n,
                                root_span: sp,
                                ..
                            },
                            _,
                        ) if n != "out" && self.names_nothing(n) => self.cannot_find(n, *sp),
                        _ => {}
                    }
                }
                let mut consumed = !example && self.once_call(call, result);
                for a in &call.args {
                    match a {
                        Arg::Value(Conv::Inout, Atom::Name(n, sp), _) if example => {
                            if self.lends_immutable(n) {
                                self.not_mutable(n, *sp);
                            }
                        }
                        Arg::Value(Conv::Sink, Atom::Name(n, sp), _)
                            if !example && !self.clause_value_is_copy(n, result) =>
                        {
                            consumed = true;
                            let msg =
                                yan_diag::message("E429.contract_sink", &[("n", &n.to_string())]);
                            self.err("E429", *sp, msg);
                        }
                        _ => {}
                    }
                }
                if !example
                    && !consumed
                    && let Some(params) = self.clause_params(call)
                {
                    self.conventions(call, params);
                }
            }
        }
        // R1519: the parameters an `ensures` names, outside `out` and `old_p`, read at each
        // normal return of the body.
        let reads: Vec<_> = (contracts.iter())
            .filter(|c| matches!(c, Contract::Ensures(_)))
            .flat_map(exprs)
            .flat_map(names)
            .filter_map(|(n, sp)| {
                let b = self.env.get(n)?;
                matches!(b.kind, Kind::Param(_)).then_some((b.id, sp))
            })
            .collect();
        self.post_reads = reads;
    }

    /// A clause of a function or a loop reads and has no effect, since a build mode decides whether
    /// it runs (8.5): a capability other than `alloc` is E621, and so is a place passed `inout`, a
    /// mutable one included (8.4). A name that names nothing is E200 for the caller to report.
    pub(crate) fn clause_reads(&mut self, e: &Expr) {
        let Expr::Call(c) = e else { return };
        for a in &c.args {
            let (n, at) = match a {
                Arg::Cap(n, at) => {
                    let alloc = |t: &Type| matches!(t, Type::Named(p) if p.path == ["Alloc"]);
                    let held = self.env.get(n).filter(|b| b.kind == Kind::Cap);
                    if held.is_some_and(|b| b.ty.as_ref().is_some_and(|t| !alloc(t))) {
                        let msg = yan_diag::message("E621.capability", &[("n", &n.to_string())]);
                        self.err("E621", *at, msg);
                    }
                    continue;
                }
                Arg::Value(Conv::Inout, Atom::Name(n, _), at) => (n, *at),
                Arg::Place(p, at) => (&p.root, *at),
                Arg::Value(..) => continue,
            };
            if n == "out" || !self.names_nothing(n) {
                let msg = yan_diag::message("E621.inout", &[("n", &n.to_string())]);
                self.err("E621", at, msg);
            }
        }
    }

    /// E428: an `ensures` that names `old_p` has the function copy `p` on entry (R1419),
    /// whatever `p`'s convention. So `p` has no snapshot when a copy of it is E428 (R1483,
    /// R1523), or when it is a `once` closure, which may own a `@linear` value the callee cannot
    /// see and which a clause may not call (R1524). Reported once, at the first `old_p`.
    fn snapshots(&mut self, contracts: &[Contract]) {
        let mut seen = HashSet::new();
        let ensures = (contracts.iter()).filter(|c| matches!(c, Contract::Ensures(_)));
        for (n, sp) in ensures.flat_map(exprs).flat_map(reads) {
            let Some(p) = n.strip_prefix("old_") else {
                continue;
            };
            if self.env.contains_key(n) || !seen.insert(n.clone()) {
                continue;
            }
            let p = p.to_owned();
            let param = self
                .env
                .get(&p)
                .filter(|b| matches!(b.kind, Kind::Param(_)));
            let once = param.is_some_and(|b| b.ty.as_ref().is_some_and(crate::is_once_fn));
            if param.is_some() && (once || self.copies_linear(&p)) {
                let msg = yan_diag::message("E428.snapshot", &[("n", &n.to_string()), ("p", &p)]);
                self.err("E428", sp, msg);
            }
        }
    }

    /// E429 (R1518): a clause that calls a `once` parameter, or the result `out` of `once`
    /// function type in an `ensures`, consumes it, as a call of a `once` value does (R815).
    fn once_call(&mut self, c: &Call, ensures: bool) -> bool {
        let [n] = c.path.as_slice() else {
            return false;
        };
        let ty = match self.env.get(n) {
            Some(b) => b.ty.as_ref(),
            None if ensures && n == "out" => Some(&self.def.ret),
            None => None,
        };
        if !ty.is_some_and(crate::is_once_fn) {
            return false;
        }
        let msg = yan_diag::message("E429.contract_once_call", &[("n", &n.to_string())]);
        self.err("E429", c.span, msg);
        true
    }

    /// At a `ret` of the function's own body, not of a closure in it, the `ensures` read the
    /// parameters they name (R1519), before the return moves its value out.
    pub(crate) fn post_reads_at_return(&mut self) {
        if !self.flow.in_fn_body() {
            return;
        }
        for (id, sp) in self.post_reads.clone() {
            self.flow.read(id, &[], sp);
        }
    }

    /// Whether the value a clause names `n` is copy (4.2 rule 2): a parameter, the result
    /// `out` or the entry snapshot `old_p` of a parameter `p` in an `ensures`. A name whose
    /// type is unknown is not.
    fn clause_value_is_copy(&self, n: &Name, ensures: bool) -> bool {
        if let Some(b) = self.env.get(n) {
            return self.is_copy(b.ty.as_ref());
        }
        if ensures && n == "out" {
            return self.is_copy(Some(&self.def.ret));
        }
        if ensures
            && let Some(p) = n.strip_prefix("old_")
            && let Some(b) = self.env.get(p)
        {
            return self.is_copy(b.ty.as_ref());
        }
        false
    }

    /// The conventions of the parameters a clause's call passes its arguments to, lined up with
    /// them as [`Self::conventions`] takes them: a local closure's, a module function's or a std
    /// intrinsic's, as [`Self::call`] resolves the callee. `None` when the callee is none of
    /// these or the arity differs, which the clause's other checks report.
    fn clause_params(&self, c: &Call) -> Option<Vec<Option<(String, Conv)>>> {
        let name = c.path.join(".");
        if c.path.len() == 1
            && let Some(b) = self.env.get(&name)
        {
            let Some(Type::Fn(ft)) = &b.ty else {
                return None;
            };
            return (c.args.len() == ft.params.len()).then(|| {
                (ft.params.iter().enumerate())
                    .map(|(k, (cv, _))| Some((format!("parameter {}", k + 1), *cv)))
                    .collect()
            });
        }
        if let Some((_, f)) = self.g.function(&name) {
            return (c.args.len() == f.params.len()).then(|| {
                (f.params.iter())
                    .map(|p| match p {
                        Param::Value { conv, name, .. } => {
                            Some((format!("parameter `{name}`"), *conv))
                        }
                        Param::Cap { .. } => None,
                    })
                    .collect()
            });
        }
        let id = yan_std::registry::id(&name)?;
        Some(self.std_params(c, id))
    }

    /// A std intrinsic's parameter conventions, lined up with the call's arguments; `None` is a
    /// capability parameter, which Core passes `cap` (`registry::Mode::Cap`). The registry
    /// includes the receiver of a capability method, which Core may leave out of the call's
    /// arguments (E301, `cap_arg`).
    pub(crate) fn std_params(
        &self,
        c: &Call,
        id: yan_std::registry::Id,
    ) -> Vec<Option<(String, Conv)>> {
        let receiver = yan_std::registry::entry(id).capability.is_some()
            && !matches!(c.args.first(), Some(Arg::Cap(..)));
        match yan_std::registry::param_modes(id) {
            Some(ps) => ps
                .into_iter()
                .skip(usize::from(receiver))
                .map(|(n, mode)| {
                    let conv = match mode {
                        yan_std::registry::Mode::Let => Conv::Let,
                        yan_std::registry::Mode::Var => Conv::Inout,
                        yan_std::registry::Mode::Take => Conv::Sink,
                        yan_std::registry::Mode::Cap => return None,
                    };
                    Some((format!("parameter `{n}`"), conv))
                })
                .collect(),
            None => (1..=c.args.len())
                .map(|k| Some((format!("parameter {k}"), Conv::Let)))
                .collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    fn codes(body: &str) -> Vec<(String, u32, u32)> {
        let src = format!("module t\n{body}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        crate::check("t.yir", &src, &m.unwrap())
            .into_iter()
            .map(|d| (d.code, d.span.line, d.span.col))
            .collect()
    }

    const LISTS: &str = "fn eat(sink xs: List[i64]) -> i64 {
    let n: i64 = std.list.len[i64](let xs)
    ret n
}
fn some(let xs: List[i64]) -> bool {
    let n: i64 = std.list.len[i64](let xs)
    let r: bool = gt_i64(let n, let 0)
    ret r
}
";

    /// A snapshot, the result and a parameter whose type is not copy go `sink` nowhere in a
    /// clause (R1518, #4286); a copy type does, as in `decreases h(sink n)`.
    #[test]
    fn a_clause_passes_no_owned_value_sink() {
        let src = format!(
            "{LISTS}fn f(sink xs: List[i64]) -> List[i64]
    requires some(let xs)
    ensures eat(sink old_xs)
    ensures eat(sink out)
{{
    ret xs
}}
fn small(sink n: i64) -> bool {{
    let r: bool = lt_i64(let n, let 9)
    ret r
}}
fn g(let n: i64) -> i64 requires small(sink n) {{
    ret n
}}
"
        );
        let got: Vec<_> = codes(&src).into_iter().map(|(c, l, _)| (c, l)).collect();
        assert_eq!(got, [("E429".into(), 13), ("E429".into(), 14)]);
    }

    /// An `ensures` reads its parameters at each normal return: after the move on one path
    /// it is E401, a failing path reads nothing, and neither does a closure's `ret` (R1519).
    #[test]
    fn ensures_reads_its_parameters_at_each_return_only() {
        let src = format!(
            "{LISTS}fn f(sink xs: List[i64], let b: bool) -> i64 ensures some(let xs) {{
    if b {{
        let n: i64 = eat(sink xs)
        let k: Fn() -> i64 = fn []() -> i64 {{
            ret 0
        }}
        let z: i64 = k()
        ret n
    }}
    ret 1
}}
"
        );
        assert_eq!(codes(&src), [("E401".into(), 11, 63)]);
        let closure_only = format!(
            "{LISTS}fn f(sink xs: List[i64]) -> i64 ensures some(let xs) {{
    let k: once Fn() -> i64 = once fn [sink xs]() -> i64 {{
        let n: i64 = eat(sink xs)
        ret n
    }}
    unreachable
}}
"
        );
        let got = codes(&closure_only);
        assert!(got.is_empty(), "{got:?}");
    }

    const HANDLE: &str = "@linear
record H { fd: i64 }
@linear
record P { h: H, n: i64 }
fn seen(let h: H) -> bool {
    ret true
}
fn whole(let p: P) -> bool {
    ret true
}
fn called(let f: once Fn() -> bool) -> bool {
    ret true
}
";

    /// An `old_p` snapshot copies `p` on entry, so a `@linear` `p`, whatever its convention, a
    /// `@linear` record and a `once` closure have none; a plain closure and a copy type do
    /// (R1523, R1524). It is reported once, at its first `old_p`.
    #[test]
    fn a_snapshot_is_a_copy() {
        let src = format!(
            "{HANDLE}fn a(sink h: H) -> i64 ensures seen(let old_h) ensures seen(let old_h) {{
    unreachable
}}
fn b(let h: H) -> i64 ensures seen(let old_h) {{
    ret 0
}}
fn c(inout h: H) -> i64 ensures seen(let old_h) {{
    ret 0
}}
fn d(sink p: P) -> i64 ensures whole(let old_p) {{
    unreachable
}}
fn e(sink f: once Fn() -> bool) -> i64 ensures called(let old_f) {{
    unreachable
}}
fn g(sink f: once Fn() -> bool) -> i64 ensures old_f() {{
    unreachable
}}
fn k(sink f: Fn() -> bool, sink n: i64) -> i64 ensures f() ensures eq_i64(let old_n, let n) {{
    ret 0
}}
"
        );
        let got: Vec<_> = codes(&src).into_iter().map(|(c, l, _)| (c, l)).collect();
        let want = [15, 18, 21, 24, 27, 30].map(|l| ("E428".to_owned(), l));
        assert_eq!(got, want);
    }

    /// A clause passes no capability but `alloc` and nothing inout, in a loop too. An example runs
    /// the function, so it passes what the function takes (#3608).
    #[test]
    fn a_clause_has_no_effect() {
        let src = "fn noisy(cap io: Io, let n: i64) -> bool {
    std.io.print(cap io, let \"effect\")
    ret true
}
fn made(cap alloc: Alloc, let n: i64) -> bool {
    ret true
}
fn bump(inout n: i64) -> bool {
    n = 0
    ret true
}
fn f(cap io: Io, cap alloc: Alloc, inout n: i64) -> i64
    requires noisy(cap io, let n)
    requires made(cap alloc, let n)
    ensures bump(inout n)
    example f(cap io, cap alloc, inout n)
{
    var k: i64 = 3
    loop 'l
        invariant noisy(cap io, let 1)
        invariant bump(inout k)
        decreases 1
    {
        break 'l
    }
    ret 0
}
";
        let want = [14, 16, 21, 22];
        let got: Vec<_> = codes(src).into_iter().map(|(c, l, _)| (c, l)).collect();
        assert_eq!(got, want.map(|l| ("E621".to_owned(), l)));
    }

    /// A clause and an example pass only capabilities that the function has (7.2), as its body does.
    #[test]
    fn a_clause_passes_a_capability_in_scope() {
        let src = "fn noisy(cap io: Io, let n: i64) -> bool {
    ret true
}
fn f(let n: i64) -> i64
    requires noisy(cap io, let n)
    ensures noisy(cap n, let n)
    example f(cap io, let n)
{
    loop 'l
        invariant noisy(cap io, let n)
    {
        break 'l
    }
    ret 0
}
";
        let got: Vec<_> = codes(src).into_iter().map(|(c, l, _)| (c, l)).collect();
        assert_eq!(got, [6, 7, 8, 11].map(|l| ("E301".to_owned(), l)));
    }

    /// A place that names nothing is one error in each clause and example.
    #[test]
    fn an_unknown_place_in_a_clause_is_reported_once() {
        let src = "fn bump(inout n: i64) -> bool {
    ret true
}
fn f(inout n: i64) -> i64
    requires bump(inout x)
    ensures bump(inout y)
    example f(inout z)
{
    loop 'l
        invariant bump(inout w)
    {
        break 'l
    }
    ret 0
}
";
        let got: Vec<_> = codes(src).into_iter().map(|(c, l, _)| (c, l)).collect();
        assert_eq!(got, [6, 7, 8, 11].map(|l| ("E200".to_owned(), l)));
    }

    /// A clause that calls a `once` parameter, or a `once` result, consumes it (R815, R1518).
    #[test]
    fn a_clause_calls_no_once_value() {
        let src = "fn f(sink g: once Fn() -> bool) -> i64 requires g() {
    let b: bool = g()
    ret 0
}
fn mk() -> once Fn() -> bool ensures out() {
    unreachable
}
fn h(let g: Fn() -> bool) -> i64 requires g() {
    ret 0
}
";
        assert_eq!(codes(src), [("E429".into(), 2, 49), ("E429".into(), 6, 38)]);
    }
}
