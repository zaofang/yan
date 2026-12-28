use super::*;

use std::collections::HashSet;
use yan_core::budget::Work;

/// The variant a pattern names: a constructor pattern's, or a bare name among `variants`, the
/// module's variants with fields or without (`yan_core::bindings::variants`). Such a bare name
/// tests for that variant whatever the scrutinee's type, as every other pass reads it (R1558,
/// `yan_core::bindings::names_variant`); any other bare name binds.
fn ctor_name<'p>(p: &'p y::Pat, variants: &HashSet<y::Name>) -> Option<&'p str> {
    match p {
        y::Pat::Ctor { path, .. } => path.last().map(String::as_str),
        y::Pat::Bind(n) if variants.contains(n) => Some(n),
        _ => None,
    }
}

/// Whether `p` matches no value of shape `s`: it names a variant `s` does not have. A pattern
/// over a type parameter takes any pattern (R1558), so at an instance whose type has no such
/// variant the test fails, as the interpreter's does, and its row takes no value (#4520).
fn never(p: &y::Pat, s: &Shape, variants: &HashSet<y::Name>) -> bool {
    let Some(name) = ctor_name(p, variants) else {
        return false;
    };
    match s {
        Shape::Boxed(k) => never(p, k.get(), variants),
        Shape::Sum(..) => s.variant(name).is_none(),
        // A record pattern names the record; a variant's name is no record's.
        Shape::Rec(r, _) => variants.contains(name) && r.rsplit('.').next() != Some(name),
        _ => variants.contains(name),
    }
}

fn pattern_limit<T>() -> R<T> {
    unsupported("pattern decision exceeding its work budget")
}

/// Walk alternatives using one scratch row. Only completed rows are copied.
/// A bare name binds unless it names a variant, and a row with a part that can match no value of
/// its column ([`never`]) is dropped.
fn normalize<'p>(
    rows: Vec<Row<'p>>,
    cols: &[Occ],
    variants: &HashSet<y::Name>,
    work: &mut Work,
) -> R<Vec<Row<'p>>> {
    fn count(p: &y::Pat) -> usize {
        match p {
            y::Pat::Or(ps) => ps.iter().map(count).fold(0, usize::saturating_add),
            _ => 1,
        }
    }
    fn expand<'p>(
        row: &mut Row<'p>,
        cols: &[Occ],
        variants: &HashSet<y::Name>,
        mut i: usize,
        out: &mut Vec<Row<'p>>,
    ) {
        let old_binds = row.binds.len();
        while let Some(c) = cols.get(i) {
            match row.pats[i] {
                y::Pat::Or(ps) => {
                    let original = row.pats[i];
                    for p in ps {
                        row.pats[i] = p;
                        expand(row, cols, variants, i, out);
                    }
                    row.pats[i] = original;
                    row.binds.truncate(old_binds);
                    return;
                }
                y::Pat::Bind(n) if !variants.contains(n) => {
                    row.binds.push((n, c.clone()));
                }
                _ => {}
            }
            i += 1;
        }
        if !(row.pats.iter().zip(cols)).any(|(p, c)| never(p, &c.shape, variants)) {
            let mut result = row.clone();
            for p in &mut result.pats {
                if let y::Pat::Bind(n) = p
                    && !variants.contains(n)
                {
                    *p = &WILD;
                }
            }
            out.push(result);
        }
        row.binds.truncate(old_binds);
    }
    let mut out = Vec::new();
    for mut row in rows {
        let alternatives = row
            .pats
            .iter()
            .map(|p| count(p))
            .fold(1, usize::saturating_mul);
        if !work.product(
            alternatives.max(1),
            cols.len().saturating_add(row.binds.len()).max(1),
        ) {
            return pattern_limit();
        }
        expand(&mut row, cols, variants, 0, &mut out);
    }
    Ok(out)
}

struct Decision<'a> {
    leaves: &'a mut [Vec<Leaf>],
    work: Work,
}

impl<'a, 'm> Fn<'a, 'm> {
    /// Test `v` against `p`, binding names, and continue in `fail` when it does not match.
    pub(super) fn pat(&mut self, p: &y::Pat, v: &[Operand], s: &Shape, fail: BlockId) -> R<()> {
        let test = |me: &mut Self, ok: Operand| {
            let next = me.block_new();
            me.finish(Term::Branch {
                cond: ok,
                then: next,
                els: fail,
            });
            me.cur = next;
        };
        match (p, s) {
            (y::Pat::Wild, _) => {}
            _ if never(p, s, self.types.ctors.variants()) => {
                self.finish(Term::Jump(fail));
                self.cur = self.block_new();
            }
            (_, Shape::Boxed(k)) => {
                let x = self.unbox(k, &v[0]);
                self.pat(p, &x, k.get(), fail)?;
            }
            // A bare name of a variant `s` has tests for it, as `n { .. }` does (R1558).
            (y::Pat::Bind(n), Shape::Sum(..)) if self.types.ctors.variants().contains(n) => {
                let (tag, ..) = s.variant(n).expect("not `never`");
                let ok = self.scalar_op(ScalarOp::Eq, I64, vec![v[0].clone(), Operand::Int(tag)]);
                test(self, ok);
            }
            (y::Pat::Bind(n), _) => {
                let var = self.var(s.clone());
                self.copy_to(&var.locals.clone(), v.to_vec());
                self.names.insert(n.clone(), var);
            }
            // An integer literal against an `int128` or `uint128` compares both words (#2937).
            (y::Pat::Lit(l), Shape::Rec(..)) if let Some(ws) = time::wide_lit(l, s)? => {
                for (i, (w, t)) in ws.into_iter().zip([I64, time::U64]).enumerate() {
                    let ok = self.scalar_op(ScalarOp::Eq, t, vec![v[i].clone(), w]);
                    test(self, ok);
                }
            }
            // A literal of another type than the column's fails, and `()` at `Unit` holds (#4545).
            (y::Pat::Lit(l), _) if let Some(holds) = lit_pat::decided(l, s) => {
                if !holds {
                    self.finish(Term::Jump(fail));
                    self.cur = self.block_new();
                }
            }
            (y::Pat::Lit(l), _) => {
                let (o, _) = self.literal(l)?;
                let ok = match s {
                    Shape::Str => self.rt(RtFn::StrEq, Ty::Bool, vec![v[0].clone(), o]),
                    Shape::Scalar(t @ (Ty::Int(_) | Ty::Bool)) => {
                        let d = self.local(Ty::Bool);
                        self.emit(Inst::Scalar {
                            dst: Some(d),
                            op: ScalarOp::Eq,
                            ty: *t,
                            args: vec![v[0].clone(), o],
                        });
                        Operand::Local(d)
                    }
                    _ => return unsupported("this literal pattern"),
                };
                test(self, ok);
            }
            (y::Pat::Range(lo, hi), Shape::Scalar(t @ Ty::Int(_))) => {
                let (lo, _) = self.literal(lo)?;
                let (hi, _) = self.literal(hi)?;
                for (op, bound) in [(ScalarOp::Ge, lo), (ScalarOp::Le, hi)] {
                    let ok = self.scalar_op(op, *t, vec![v[0].clone(), bound]);
                    test(self, ok);
                }
            }
            (y::Pat::Tuple(ps), Shape::Tuple(ss)) if ps.len() == ss.len() => {
                let mut at = 0;
                for (p, e) in ps.iter().zip(ss) {
                    let w = e.width();
                    self.pat(p, &v[at..at + w], e, fail)?;
                    at += w;
                }
            }
            (y::Pat::Ctor { path, fields }, Shape::Rec(..) | Shape::Sum(..)) => {
                let name = path.last().expect("named");
                let (start, fs) = match s {
                    Shape::Sum(..) => {
                        let Some((tag, at, fs)) = s.variant(name) else {
                            return unsupported(format!("pattern `{name}`"));
                        };
                        let ok = self.scalar_op(
                            ScalarOp::Eq,
                            I64,
                            vec![v[0].clone(), Operand::Int(tag)],
                        );
                        test(self, ok);
                        (at, fs.to_vec())
                    }
                    Shape::Rec(_, fs) => (0, fs.clone()),
                    _ => unreachable!("matched"),
                };
                for (n, sub) in fields.iter().flat_map(|(fs, _)| fs) {
                    let mut at = start;
                    let Some((_, fsh)) = fs.iter().find(|(f, sh)| {
                        if f == n {
                            return true;
                        }
                        at += sh.width();
                        false
                    }) else {
                        return unsupported(format!("field `{n}`"));
                    };
                    let w = fsh.width();
                    self.pat(sub, &v[at..at + w], fsh, fail)?;
                }
            }
            (y::Pat::Or(ps), _) => {
                let ok = self.block_new();
                for p in ps {
                    let next = self.block_new();
                    let before = self.names.len();
                    self.pat(p, v, s, next)?;
                    if self.names.len() != before {
                        return unsupported("an or-pattern that binds");
                    }
                    self.finish(Term::Jump(ok));
                    self.cur = next;
                }
                self.finish(Term::Jump(fail));
                self.cur = ok;
            }
            _ => return unsupported("this pattern"),
        }
        Ok(())
    }

    /// Lower the clause matrix `rows` over `cols` to a decision tree (Maranget, "Compiling
    /// pattern matching to good decision trees", ML 2008), which tests each part of the
    /// scrutinee at most once on any path. A leaf copies its row's bindings into the arm's
    /// variables, and every arm body is lowered once.
    pub(super) fn tree(
        &mut self,
        v: &[Operand],
        cols: Vec<Occ>,
        rows: Vec<Row<'m>>,
        leaves: &mut [Vec<Leaf>],
    ) -> R<()> {
        self.decide(
            v,
            cols,
            rows,
            &mut Decision {
                leaves,
                work: Work::new(1_000_000),
            },
        )
    }

    fn decide(
        &mut self,
        v: &[Operand],
        mut cols: Vec<Occ>,
        rows: Vec<Row<'m>>,
        decision: &mut Decision<'_>,
    ) -> R<()> {
        let mut rows = normalize(rows, &cols, self.types.ctors.variants(), &mut decision.work)?;
        let Some(first) = rows.first() else {
            self.finish(Term::Panic("unreachable"));
            return Ok(());
        };
        let refutable = |p: &y::Pat| !matches!(p, y::Pat::Wild);
        // The needed column of the first row with the longest refutable prefix (heuristic p).
        let Some(col) = (0..cols.len())
            .filter(|&c| refutable(first.pats[c]))
            .max_by_key(|&c| {
                let n = rows.iter().take_while(|r| refutable(r.pats[c])).count();
                (n, std::cmp::Reverse(c))
            })
        else {
            let first = rows.swap_remove(0);
            return self.leaf(v, &first, decision.leaves);
        };
        let occ = cols[col].clone();
        match &occ.shape {
            // An `int128` or `uint128` is two words but one value: its literal patterns test
            // both words at once below (#2937). A module's own record of the name is a record.
            s if matches!(self.types.built_in(s), Some("i128" | "u128")) => {
                self.test_column(v, &occ, col, cols, rows, decision)
            }
            Shape::Tuple(_) | Shape::Rec(..) => {
                let fs = occ.shape.fields().expect("a record or tuple");
                let names: Vec<&str> = fs.iter().map(|(n, ..)| n.as_str()).collect();
                cols.remove(col);
                cols.extend(fs.iter().map(|(_, at, s)| Occ {
                    at: occ.at + at,
                    shape: (*s).clone(),
                }));
                if !decision.work.product(rows.len(), names.len()) {
                    return pattern_limit();
                }
                for r in &mut rows {
                    let h = r.pats.remove(col);
                    r.pats.extend(sub_pats(h, &names)?);
                }
                let (v, cols) = self.unbox_cols(v, cols);
                self.decide(&v, cols, rows, decision)
            }
            Shape::Sum(_, vs) => {
                cols.remove(col);
                let heads: Vec<&y::Pat> = rows.iter_mut().map(|r| r.pats.remove(col)).collect();
                let mut named = Vec::new();
                for h in &heads {
                    match ctor_name(h, self.types.ctors.variants()) {
                        Some(n) => named.push(n),
                        None if matches!(h, y::Pat::Wild) => {}
                        None => return unsupported("this pattern"),
                    }
                }
                let on = match &v[occ.at] {
                    Operand::Local(l) => *l,
                    o => {
                        let l = self.local(I64);
                        self.emit(Inst::Copy {
                            dst: l,
                            src: o.clone(),
                        });
                        l
                    }
                };
                let mut subs = Vec::new();
                let mut default = None;
                let mut targets = Vec::new();
                for (name, fs) in vs {
                    if !named.contains(&name.as_str()) {
                        let b = *default.get_or_insert_with(|| {
                            let b = self.block_new();
                            let rows = rows
                                .iter()
                                .zip(&heads)
                                .filter(|(_, h)| matches!(h, y::Pat::Wild))
                                .map(|(r, _)| r.clone())
                                .collect();
                            subs.push((b, cols.clone(), rows));
                            b
                        });
                        targets.push(b);
                        continue;
                    }
                    let (_, mut at, _) = occ.shape.variant(name).expect("a variant");
                    if !decision
                        .work
                        .product(rows.len(), cols.len().saturating_add(fs.len()).max(1))
                    {
                        return pattern_limit();
                    }
                    let mut c = cols.clone();
                    for (_, s) in fs {
                        c.push(Occ {
                            at: occ.at + at,
                            shape: s.clone(),
                        });
                        at += s.width();
                    }
                    let names: Vec<&str> = fs.iter().map(|(n, _)| n.as_str()).collect();
                    let mut sub = Vec::new();
                    for (r, h) in rows.iter().zip(&heads) {
                        if matches!(h, y::Pat::Wild)
                            || ctor_name(h, self.types.ctors.variants()) == Some(name)
                        {
                            let mut r = r.clone();
                            r.pats.extend(sub_pats(h, &names)?);
                            sub.push(r);
                        }
                    }
                    let b = self.block_new();
                    subs.push((b, c, sub));
                    targets.push(b);
                }
                self.switch(on, targets);
                for (b, c, sub) in subs {
                    self.cur = b;
                    let (v, c) = self.unbox_cols(v, c);
                    self.decide(&v, c, sub, decision)?;
                }
                Ok(())
            }
            _ => self.test_column(v, &occ, col, cols, rows, decision),
        }
    }

    /// Branch on the head pattern of the first row in column `col`, a scalar or a 128-bit
    /// integer: rows whose head is the same test go on in the yes branch with it cleared, rows
    /// whose head is a different test only in the no branch.
    fn test_column(
        &mut self,
        v: &[Operand],
        occ: &Occ,
        col: usize,
        cols: Vec<Occ>,
        rows: Vec<Row<'m>>,
        decision: &mut Decision<'_>,
    ) -> R<()> {
        if !decision
            .work
            .product(rows.len().saturating_mul(2), cols.len().max(1))
        {
            return pattern_limit();
        }
        let s = &occ.shape;
        let h = rows[0].pats[col];
        let w = s.width();
        // A head whose outcome the column's shape decides (`lit_pat::decided`) tests nothing,
        // and the branch it never takes is not built.
        let decided = match h {
            y::Pat::Lit(l) => lit_pat::decided(l, s),
            _ => None,
        };
        let no = match decided {
            Some(_) => self.cur,
            None => {
                let no = self.block_new();
                self.pat(h, &v[occ.at..occ.at + w], s, no)?;
                no
            }
        };
        let is_bool = matches!(s, Shape::Scalar(Ty::Bool));
        let (mut yes_rows, mut no_rows) = (Vec::new(), Vec::new());
        for r in &rows {
            let same = lit_pat::same_test(h, r.pats[col]);
            if same != Some(false) {
                let mut r = r.clone();
                if same == Some(true) {
                    r.pats[col] = &WILD;
                }
                yes_rows.push(r);
            }
            if same != Some(true) {
                let mut r = r.clone();
                if is_bool && same == Some(false) {
                    r.pats[col] = &WILD;
                }
                no_rows.push(r);
            }
        }
        match decided {
            Some(true) => self.decide(v, cols, yes_rows, decision),
            Some(false) => self.decide(v, cols, no_rows, decision),
            None => {
                self.decide(v, cols.clone(), yes_rows, decision)?;
                self.cur = no;
                self.decide(v, cols, no_rows, decision)
            }
        }
    }

    /// `v` and `cols` with each boxed column's value loaded into new slots after `v`, in the
    /// block that tests it: a variant's boxes are only valid once its tag is known.
    fn unbox_cols(&mut self, v: &[Operand], cols: Vec<Occ>) -> (Vec<Operand>, Vec<Occ>) {
        let mut v = v.to_vec();
        let cols = cols
            .into_iter()
            .map(|c| match &c.shape {
                Shape::Boxed(k) => {
                    let x = self.unbox(k, &v[c.at]);
                    let at = v.len();
                    v.extend(x);
                    Occ {
                        at,
                        shape: k.get().clone(),
                    }
                }
                _ => c,
            })
            .collect();
        (v, cols)
    }

    /// Leave the current block open for `row`'s arm, with the slots each name binds.
    pub(super) fn leaf(&mut self, v: &[Operand], row: &Row, leaves: &mut [Vec<Leaf>]) -> R<()> {
        let binds = row
            .binds
            .iter()
            .map(|(n, o)| {
                let src = v[o.at..o.at + o.shape.width()].to_vec();
                ((*n).to_owned(), src, o.shape.clone())
            })
            .collect();
        leaves[row.arm].push((self.cur, binds));
        Ok(())
    }

    /// Lower `body` after its leaves: in the leaf's own block when there is one, else in a
    /// block they all jump to.
    pub(super) fn arm(&mut self, leaves: Vec<Leaf>, body: &'m y::Block, join: BlockId) -> R<()> {
        let outer = self.names.clone();
        let Some((first, names)) = leaves.first() else {
            return Ok(());
        };
        let vars: Vec<(String, Var)> = names
            .iter()
            .map(|(n, _, s)| (n.clone(), self.var(s.clone())))
            .collect();
        let entry = if leaves.len() == 1 {
            *first
        } else {
            self.block_new()
        };
        for (b, binds) in &leaves {
            self.cur = *b;
            for (n, src, _) in binds {
                let Some((_, var)) = vars.iter().find(|(m, _)| m == n) else {
                    return unsupported("an or-pattern whose alternatives bind different names");
                };
                let dst = var.locals.clone();
                self.copy_to(&dst, src.clone());
            }
            if *b != entry {
                self.finish(Term::Jump(entry));
            }
        }
        self.cur = entry;
        self.names.extend(vars);
        self.block(body)?;
        self.finish(Term::Jump(join));
        self.names = outer;
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn reserves_the_alternative_product_before_copying_rows() {
    let pat = y::Pat::Or(vec![
        y::Pat::Lit(y::Literal::Bool(true)),
        y::Pat::Lit(y::Literal::Bool(false)),
    ]);
    let row = Row {
        pats: vec![&pat, &pat],
        arm: 0,
        binds: Vec::new(),
    };
    let cols = vec![
        Occ {
            at: 0,
            shape: Shape::Scalar(Ty::Bool)
        };
        2
    ];
    let none = HashSet::new();
    assert!(normalize(vec![row.clone()], &cols, &none, &mut Work::new(7)).is_err());
    assert_eq!(
        normalize(vec![row], &cols, &none, &mut Work::new(8))
            .unwrap()
            .len(),
        4
    );
}
