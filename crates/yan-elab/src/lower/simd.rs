//! `Vec[N, S]` and `std.simd` (11.3, RFC 0264): `N` lanes of one scalar type.
//!
//! In Yan Core a vector is the tuple of its lanes, and each operation is the scalar one on every
//! lane, in lane order. So each engine runs it with no case of its own, and a release build makes
//! vector instructions of it, as LLVM does of any straight run of equal scalar operations.

use super::*;
use j::ExprKind as E;

/// The lane counts that a vector can have.
const LANES: [usize; 6] = [2, 4, 8, 16, 32, 64];

/// `Vec[n, elem]`, or `None` where that is no vector type.
pub(crate) fn vector(n: &str, elem: Ty) -> Option<Ty> {
    let n: usize = n.replace('_', "").parse().ok()?;
    let scalar = match &elem {
        Ty::Int | Ty::Float | Ty::Bool => true,
        Ty::Fixed(s) => !matches!(*s, "i128" | "u128") && !s.starts_with("bf"),
        _ => false,
    };
    (LANES.contains(&n) && scalar).then(|| of(n, elem))
}

fn of(n: usize, elem: Ty) -> Ty {
    Ty::Coll("Vec", vec![Ty::Nat(n.to_string()), elem])
}

/// The lanes of a vector type and their type.
pub(crate) fn parts(t: &Ty) -> Option<(usize, &Ty)> {
    match t {
        Ty::Coll("Vec", ts) => match ts.as_slice() {
            [Ty::Nat(n), s] => Some((n.parse().ok()?, s)),
            _ => None,
        },
        _ => None,
    }
}

/// The tuple that holds a vector.
pub(crate) fn stored(t: &Ty) -> Option<Ty> {
    let (n, s) = parts(t)?;
    Some(Ty::Tuple(vec![s.clone(); n]))
}

/// A vector bound to a name, as its lanes are read.
#[derive(Clone)]
struct Lanes {
    name: String,
    n: usize,
    elem: Ty,
}

fn expr(kind: E, span: Span) -> j::Expr {
    j::Expr {
        kind,
        span,
        paren: false,
    }
}

fn int(k: usize, at: Span) -> j::Expr {
    expr(E::Lit(j::Lit::Int(k.to_string())), at)
}

fn arg(e: j::Expr) -> j::Arg {
    j::Arg {
        name: None,
        span: e.span,
        kind: j::ArgKind::Expr(e),
    }
}

impl Lanes {
    fn lane(&self, k: usize, at: Span) -> j::Expr {
        let v = expr(E::Name(self.name.clone()), at);
        expr(E::Index(Box::new(v), Box::new(int(k, at))), at)
    }

    fn all(&self, at: Span) -> Vec<j::Expr> {
        (0..self.n).map(|k| self.lane(k, at)).collect()
    }

    fn ty(&self) -> Ty {
        of(self.n, self.elem.clone())
    }
}

/// `f` over the pairs of `xs`, then over the pairs of the results, until one is left: the fixed
/// tree of 9.3, which a vector reduction computes.
fn tree(mut xs: Vec<j::Expr>, f: &dyn Fn(j::Expr, j::Expr) -> j::Expr) -> j::Expr {
    while xs.len() > 1 {
        let mut next = Vec::with_capacity(xs.len().div_ceil(2));
        let mut it = xs.into_iter();
        while let Some(a) = it.next() {
            next.push(match it.next() {
                Some(b) => f(a, b),
                None => a,
            });
        }
        xs = next;
    }
    xs.remove(0)
}

impl Lower<'_, '_, '_> {
    fn lanes(&mut self, a: Atom, t: &Ty, at: Span) -> Option<Lanes> {
        let (n, elem) = parts(t)?;
        let elem = elem.clone();
        let name = match a {
            Atom::Name(n, _) => n,
            a => {
                let n = self.fresh("t");
                self.bind(&n, false, t, Rhs::Atom(a), at, at);
                n
            }
        };
        Some(Lanes { name, n, elem })
    }

    /// The vector of the lanes `xs`, of type `elem` each.
    fn vector_of(&mut self, xs: Vec<j::Expr>, elem: &Ty) -> R<(Rhs, Ty)> {
        let n = xs.len();
        let mut atoms = Vec::new();
        for x in &xs {
            let (a, t) = self.atom(x, Some(elem))?;
            self.expect(&t, elem, x.span);
            atoms.push(a);
        }
        Ok((Rhs::Ctor(y::Ctor::Tuple(atoms)), of(n, elem.clone())))
    }

    /// `[a, b, c, d]` where a vector is expected.
    pub(super) fn vector_literal(&mut self, xs: &[j::Expr], want: &Ty, at: Span) -> R<(Rhs, Ty)> {
        let (n, elem) = parts(want).expect("a vector type");
        let elem = elem.clone();
        if xs.len() != n {
            let (t, xs) = (self.ty_text(want), xs.len().to_string());
            let msg = yan_diag::message("E201.vector_lanes", &[("t", &t), ("n", &xs)]);
            self.err("E201", at, msg);
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err));
        }
        self.vector_of(xs.to_vec(), &elem)
    }

    /// `x op w` on vectors, lane by lane, or `None` where neither side is one.
    pub(super) fn vector_op(
        &mut self,
        op: &str,
        (x, tx): (&Atom, &Ty),
        (w, tw): (&Atom, &Ty),
        at: Span,
    ) -> Option<R<(Rhs, Ty)>> {
        if tx != tw {
            return None;
        }
        let a = self.lanes(x.clone(), tx, at)?;
        let b = self.lanes(w.clone(), tw, at)?;
        let bits = match op {
            "&" => Some("and_bool"),
            "|" => Some("or_bool"),
            "^" => Some("ne_bool"),
            _ => None,
        };
        if a.elem == Ty::Bool {
            let f = bits?;
            return Some(self.each_bool(f, &[&a, &b], at));
        }
        let xs = (a.all(at).into_iter().zip(b.all(at)))
            .map(|(l, r)| {
                let op = binary(op)?;
                Some(expr(E::Binary(op, Box::new(l), Box::new(r)), at))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(self.vector_of(xs, &a.elem))
    }

    /// The vector of `f` on the lanes of `xs`, for a `bool` operation of Yan Core that no operator
    /// of Yan is without a branch.
    fn each_bool(&mut self, f: &str, xs: &[&Lanes], at: Span) -> R<(Rhs, Ty)> {
        let n = xs[0].n;
        let mut out = Vec::new();
        for k in 0..n {
            let mut args = Vec::new();
            for v in xs {
                args.push(let_arg(self.atom(&v.lane(k, at), None)?.0));
            }
            out.push(self.tmp(&Ty::Bool, Rhs::Call(call(f, vec![], args, at)), at));
        }
        Ok((Rhs::Ctor(y::Ctor::Tuple(out)), of(n, Ty::Bool)))
    }

    /// `-v` and `~v`.
    pub(super) fn vector_unary(
        &mut self,
        op: &'static str,
        a: &Atom,
        t: &Ty,
        at: Span,
    ) -> Option<R<(Rhs, Ty)>> {
        let v = self.lanes(a.clone(), t, at)?;
        match (op, &v.elem) {
            ("~", Ty::Bool) => return Some(self.each_bool("not_bool", &[&v], at)),
            (_, Ty::Bool) => return None,
            _ => {}
        }
        let xs = v.all(at).into_iter();
        let xs = xs.map(|x| expr(E::Unary(op, Box::new(x)), at)).collect();
        Some(self.vector_of(xs, &v.elem))
    }

    /// Whether every lane of the `bool` vector `v` is `True`, or one is where `any`.
    fn reduce_bool(&mut self, v: &Lanes, any: bool, at: Span) -> R<(Rhs, Ty)> {
        let f = if any { "or_bool" } else { "and_bool" };
        let mut xs = Vec::new();
        for x in v.all(at) {
            xs.push(self.atom(&x, None)?.0);
        }
        while xs.len() > 1 {
            let pairs: Vec<_> = xs.chunks(2).map(<[Atom]>::to_vec).collect();
            xs = (pairs.into_iter())
                .map(|p| {
                    let args = p.into_iter().map(let_arg).collect();
                    self.tmp(&Ty::Bool, Rhs::Call(call(f, vec![], args, at)), at)
                })
                .collect();
        }
        Ok((Rhs::Atom(xs.remove(0)), Ty::Bool))
    }

    /// `v == w` and `v != w`: one `bool`, whether all lanes are equal.
    pub(super) fn vector_equal(
        &mut self,
        op: &str,
        (x, tx): (&Atom, &Ty),
        (w, tw): (&Atom, &Ty),
        at: Span,
    ) -> Option<R<(Rhs, Ty)>> {
        if tx != tw || !matches!(op, "==" | "!=") {
            return None;
        }
        let a = self.lanes(x.clone(), tx, at)?;
        let b = self.lanes(w.clone(), tw, at)?;
        let eq = self.compared(op_name(op), &a, &b, at);
        Some(eq.and_then(|m| self.reduce_bool(&m, op == "!=", at)))
    }

    /// The `bool` vector of `a op b`, bound to a name.
    fn compared(&mut self, op: &'static str, a: &Lanes, b: &Lanes, at: Span) -> R<Lanes> {
        let xs = (a.all(at).into_iter().zip(b.all(at)))
            .map(|(l, r)| expr(E::Compare(op, Box::new(l), Box::new(r)), at))
            .collect();
        let (r, t) = self.vector_of(xs, &Ty::Bool)?;
        let m = self.tmp(&t, r, at);
        Ok(self.lanes(m, &t, at).expect("a vector"))
    }

    /// `simd.f(args)` where the call is expected to give `want`.
    pub(super) fn simd_call(
        &mut self,
        f: &str,
        args: &[j::Arg],
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let bad = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None);
        let arity = match f {
            "splat" => 1,
            "load" => 2,
            "store" => 3,
            _ => {
                let msg = yan_diag::message("E200.no_simd_function", &[("n", f)]);
                self.err("E200", at, msg);
                return Ok(bad);
            }
        };
        let mut xs = Vec::new();
        for (k, a) in args.iter().enumerate() {
            match &a.kind {
                j::ArgKind::Expr(e) if (f, k) != ("store", 0) => xs.push(e),
                j::ArgKind::Ref(e) if (f, k) == ("store", 0) => xs.push(e),
                j::ArgKind::Expr(_) => {
                    let msg = yan_diag::message("E404", &[("name", "xs")]);
                    self.err("E404", a.span, msg);
                    return Ok(bad);
                }
                _ => {
                    let msg = yan_diag::message("E405", &[("name", "xs")]);
                    self.err("E405", a.span, msg);
                    return Ok(bad);
                }
            }
        }
        if xs.len() != arity {
            let msg = yan_diag::message("E202.expected_arguments", &[("ps", &arity.to_string())]);
            self.err("E202", at, msg);
            return Ok(bad);
        }
        if f == "store" {
            return self.vector_store(xs[0], xs[1], xs[2], at);
        }
        let want = match want {
            Some(Ty::Option(w)) => Some(&**w),
            w => w,
        };
        let Some((n, elem)) = want.and_then(parts) else {
            if want != Some(&Ty::Err) {
                let msg = yan_diag::message("E241.annotate_vector", &[("n", f)]);
                self.err("E241", at, msg);
            }
            return Ok(bad);
        };
        let elem = elem.clone();
        let lanes = if f == "splat" {
            let (a, t) = self.atom(xs[0], Some(&elem))?;
            self.expect(&t, &elem, xs[0].span);
            let x = self.named(a, &t, at);
            vec![x; n]
        } else {
            let source = self.source(xs[0])?;
            let from = self.reusable_as(xs[1], Some(&Ty::Int))?;
            self.reaches(&source, &from, n, at)?;
            (0..n).map(|k| element(&source, &from, k, at)).collect()
        };
        let (r, t) = self.vector_of(lanes, &elem)?;
        Ok((r, t, None))
    }

    fn named(&mut self, a: Atom, t: &Ty, at: Span) -> j::Expr {
        let n = self.fresh("t");
        self.bind(&n, false, t, Rhs::Atom(a), at, at);
        expr(E::Name(n), at)
    }

    /// The list or view `e`, as a place that is read more than once: each index in it is
    /// evaluated here, once.
    fn source(&mut self, e: &j::Expr) -> R<j::Expr> {
        match &e.kind {
            E::Name(_) => Ok(e.clone()),
            E::Attr(b, f, sp) => {
                let b = self.source(b)?;
                Ok(expr(E::Attr(Box::new(b), f.clone(), *sp), e.span))
            }
            E::Index(b, k) => {
                let (b, k) = (self.source(b)?, self.reusable(k)?);
                Ok(expr(E::Index(Box::new(b), Box::new(k)), e.span))
            }
            _ => self.reusable(e),
        }
    }

    /// Reads the last of the `n` elements of `xs` from `from`: the one bounds check that the others
    /// follow from, once the first has its own.
    fn reaches(&mut self, xs: &j::Expr, from: &j::Expr, n: usize, at: Span) -> R<()> {
        self.atom(&element(xs, from, n - 1, at), None)?;
        Ok(())
    }

    fn vector_store(
        &mut self,
        xs: &j::Expr,
        from: &j::Expr,
        v: &j::Expr,
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let unit = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Unit, None);
        let xs = &self.source(xs)?;
        let from = self.reusable_as(from, Some(&Ty::Int))?;
        let (a, t) = self.atom(v, None)?;
        if t == Ty::Err {
            return Ok(unit);
        }
        let Some(v) = self.lanes(a, &t, at) else {
            let msg = yan_diag::message("E201.stores_no_vector", &[("t", &self.ty_text(&t))]);
            self.err("E201", v.span, msg);
            return Ok(unit);
        };
        // Nothing is written unless all of it is.
        self.reaches(xs, &from, v.n, at)?;
        self.atom(&element(xs, &from, 0, at), None)?;
        for k in 0..v.n {
            self.stmt(&j::Stmt {
                kind: j::StmtKind::Assign {
                    target: element(xs, &from, k, at),
                    ty: None,
                    value: v.lane(k, at),
                },
                span: at,
            })?;
        }
        Ok(unit)
    }

    /// `v.m(args)` on a vector, or `None` where `v` is none or the method is one of every value.
    pub(super) fn vector_method(
        &mut self,
        b: &j::Expr,
        m: &str,
        args: &[j::Arg],
        at: Span,
    ) -> R<Option<(Rhs, Ty, Option<Ty>)>> {
        if !self.g.simd.get() || m == "copy" {
            return Ok(None);
        }
        let t = self.ty_of_local(b).or_else(|| self.probe(b));
        if t.as_ref().and_then(parts).is_none() {
            return Ok(None);
        }
        let (a, t) = self.atom(b, None)?;
        let Some(v) = self.lanes(a, &t, b.span) else {
            return Ok(None);
        };
        let mut xs = Vec::new();
        for a in args {
            let j::ArgKind::Expr(e) = &a.kind else {
                let msg = yan_diag::message("E405", &[("name", "w")]);
                self.err("E405", a.span, msg);
                return Ok(Some((
                    Rhs::Atom(Atom::Lit(Literal::Unit, at)),
                    Ty::Err,
                    None,
                )));
            };
            xs.push(e);
        }
        let r = self.vector_member(&v, m, &xs, at)?;
        Ok(Some(match r {
            Some((r, t)) => (r, t, None),
            None => {
                let (t, n) = (self.ty_text(&t), xs.len().to_string());
                let msg =
                    yan_diag::message("E200.no_vector_method", &[("t", &t), ("m", m), ("n", &n)]);
                self.err("E200", at, msg);
                (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None)
            }
        }))
    }

    fn vector_member(
        &mut self,
        v: &Lanes,
        m: &str,
        args: &[&j::Expr],
        at: Span,
    ) -> R<Option<(Rhs, Ty)>> {
        let mask = v.elem == Ty::Bool;
        let prelude = |f: &str, a: j::Expr, b: j::Expr| {
            let f = expr(E::Name(f.to_owned()), at);
            expr(E::Call(Box::new(f), vec![arg(a), arg(b)]), at)
        };
        Ok(Some(match (m, args) {
            ("eq" | "ne" | "lt" | "le" | "gt" | "ge", [w]) if !mask || matches!(m, "eq" | "ne") => {
                let w = self.other(w, &v.ty())?;
                let c = self.compared(op_name(m), v, &w, at)?;
                (Rhs::Atom(Atom::Name(c.name.clone(), at)), c.ty())
            }
            ("min" | "max", [w]) if !mask => {
                let w = self.other(w, &v.ty())?;
                let xs = (v.all(at).into_iter().zip(w.all(at)))
                    .map(|(a, b)| prelude(m, a, b))
                    .collect();
                self.vector_of(xs, &v.elem)?
            }
            ("abs", []) if !mask => {
                let f = expr(E::Name("abs".to_owned()), at);
                let xs = (v.all(at).into_iter())
                    .map(|a| expr(E::Call(Box::new(f.clone()), vec![arg(a)]), at))
                    .collect();
                self.vector_of(xs, &v.elem)?
            }
            // Exact, and checked once, as the sum of a list is (R1409).
            ("reduce_sum", []) if is_integer(&v.elem) => {
                let of = v.elem.scalar().expect("an integer");
                let wide = match &v.elem {
                    Ty::Fixed(n) if !n.ends_with("64") => "i64",
                    _ => "i128",
                };
                let f = |a, b| expr(E::Binary("+", Box::new(a), Box::new(b)), at);
                let xs = v.all(at).into_iter().map(|x| checked(wide, x, at));
                let sum = checked(of, tree(xs.collect(), &f), at);
                self.rhs(&sum, Some(&v.elem.clone()))?
            }
            ("reduce_sum" | "reduce_product", []) if !mask => {
                let op = if m == "reduce_sum" { "+" } else { "*" };
                let f = |a, b| expr(E::Binary(op, Box::new(a), Box::new(b)), at);
                self.rhs(&tree(v.all(at), &f), Some(&v.elem.clone()))?
            }
            ("reduce_min" | "reduce_max", []) if !mask => {
                let f = |a, b| prelude(&m["reduce_".len()..], a, b);
                self.rhs(&tree(v.all(at), &f), Some(&v.elem.clone()))?
            }
            ("any" | "all", []) if mask => self.reduce_bool(v, m == "any", at)?,
            ("select", [a, b]) if mask => {
                let (x, t) = self.atom(a, None)?;
                let Some(x) = self.lanes(x, &t, at).filter(|x| x.n == v.n) else {
                    return Ok(None);
                };
                let y = self.other(b, &x.ty())?;
                let xs = (0..v.n)
                    .map(|k| {
                        let kind = E::Cond {
                            then: Box::new(x.lane(k, at)),
                            cond: Box::new(v.lane(k, at)),
                            els: Box::new(y.lane(k, at)),
                        };
                        expr(kind, at)
                    })
                    .collect();
                self.vector_of(xs, &x.elem)?
            }
            ("shuffle", [list]) => {
                let E::List(ks) = &list.kind else {
                    let msg = yan_diag::message("E201.shuffle_literal", &[]);
                    self.err("E201", list.span, msg);
                    return Ok(Some((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err)));
                };
                let mut xs = Vec::new();
                for k in ks {
                    match lane_of(k, v.n) {
                        Some(k) => xs.push(v.lane(k, at)),
                        None => {
                            self.no_lane(v, k.span);
                            return Ok(Some((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err)));
                        }
                    }
                }
                if !LANES.contains(&xs.len()) {
                    let msg = yan_diag::message("E201.lane_count", &[("n", &xs.len().to_string())]);
                    self.err("E201", list.span, msg);
                    return Ok(Some((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err)));
                }
                self.vector_of(xs, &v.elem)?
            }
            ("join", [w]) if LANES.contains(&(2 * v.n)) => {
                let w = self.other(w, &v.ty())?;
                let mut xs = v.all(at);
                xs.extend(w.all(at));
                self.vector_of(xs, &v.elem)?
            }
            ("with_lane", [k, x]) => {
                let Some(k) = lane_of(k, v.n) else {
                    self.no_lane(v, k.span);
                    return Ok(Some((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err)));
                };
                let mut xs = v.all(at);
                xs[k] = (*x).clone();
                self.vector_of(xs, &v.elem)?
            }
            _ => return Ok(None),
        }))
    }

    fn no_lane(&mut self, v: &Lanes, at: Span) {
        let (t, n) = (self.ty_text(&v.ty()), v.n.to_string());
        let msg = yan_diag::message("E201.indexed_literal_below", &[("t", &t), ("ts", &n)]);
        self.err("E201", at, msg);
    }

    /// The operand `e`, a vector of type `t`. Where it is none, which is reported, the lanes are
    /// those of a value that no lane of is read right.
    fn other(&mut self, e: &j::Expr, t: &Ty) -> R<Lanes> {
        let (a, et) = self.atom(e, Some(t))?;
        self.expect(&et, t, e.span);
        if et != *t {
            let zero = Atom::Lit(Literal::Unit, e.span);
            let n = parts(t).expect("a vector type").0;
            let zeros = Rhs::Ctor(y::Ctor::Tuple(vec![zero; n]));
            let a = self.tmp(t, zeros, e.span);
            return Ok(self.lanes(a, t, e.span).expect("a vector"));
        }
        Ok(self.lanes(a, t, e.span).expect("a vector"))
    }
}

/// The element of `xs` at `from + k`.
fn element(xs: &j::Expr, from: &j::Expr, k: usize, at: Span) -> j::Expr {
    let i = match k {
        0 => from.clone(),
        k => expr(
            E::Binary("+", Box::new(from.clone()), Box::new(int(k, at))),
            at,
        ),
    };
    expr(E::Index(Box::new(xs.clone()), Box::new(i)), at)
}

/// `checked_as[to](x)`.
fn checked(to: &str, x: j::Expr, at: Span) -> j::Expr {
    let f = expr(E::Name("checked_as".to_owned()), at);
    let to = expr(E::Name(to.to_owned()), at);
    let f = expr(E::Index(Box::new(f), Box::new(to)), at);
    expr(E::Call(Box::new(f), vec![arg(x)]), at)
}

/// The literal lane `k` below `n`.
fn lane_of(k: &j::Expr, n: usize) -> Option<usize> {
    let E::Lit(j::Lit::Int(s)) = &k.kind else {
        return None;
    };
    s.parse().ok().filter(|k| *k < n)
}

/// A binary operator that vectors have.
fn binary(op: &str) -> Option<&'static str> {
    ["+", "-", "*", "/", "//", "%", "&", "|", "^"]
        .into_iter()
        .find(|o| *o == op)
}

fn op_name(m: &str) -> &'static str {
    match m {
        "eq" | "==" => "==",
        "ne" | "!=" => "!=",
        "lt" => "<",
        "le" => "<=",
        "gt" => ">",
        _ => ">=",
    }
}
