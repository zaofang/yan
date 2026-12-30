//! Source order of effects across folded temporaries (#3675). Elaboration binds each argument's
//! temporary in source order and passes them in parameter order, so `f(b=g(), a=h())` becomes
//! `_t1 = g(); _t2 = h(); f(_t2, _t1)`. Folding both into the call would print `h()` first.

use super::*;

/// No effect: a closure, a literal, or a std call without capabilities or `inout` arguments.
pub(super) fn pure(rhs: &y::Rhs) -> bool {
    matches!(rhs, y::Rhs::Closure(_) | y::Rhs::Atom(y::Atom::Lit(..)))
        || matches!(rhs, y::Rhs::Call(c)
            if c.path.first().is_some_and(|p| p == "std")
                && c.args.iter().all(|a| matches!(a, y::Arg::Value(y::Conv::Let, ..))))
}

/// A call that is not `pure`: the only right-hand side with an effect of its own.
fn effect(rhs: &y::Rhs) -> bool {
    matches!(
        rhs,
        y::Rhs::Call(_) | y::Rhs::Try(_) | y::Rhs::Propagate { .. }
    ) && !pure(rhs)
}

/// Whether folding the temporary `n` bound to the effectful `rhs` into its one read in `rest`
/// would move it after an effect bound later: a temporary bound between them that has an effect,
/// or carries one folded in, is read before `n` in the same statement.
pub(super) fn read_late(rhs: &y::Rhs, n: &str, rest: &[y::Stmt]) -> bool {
    if !effect(rhs) {
        return false;
    }
    let mut carrying = std::collections::HashSet::new();
    for s in rest {
        let mut uses = HashMap::new();
        count_stmts(std::slice::from_ref(s), &mut uses);
        if uses.contains_key(n) {
            return reads(s)
                .iter()
                .take_while(|m| m.as_str() != n)
                .any(|m| carrying.contains(m));
        }
        if let y::StmtKind::Let {
            pat: y::Pat::Bind(m),
            rhs,
            ..
        } = &s.kind
            && generated(m)
            && (effect(rhs) || uses.keys().any(|u| carrying.contains(u)))
        {
            carrying.insert(m.clone());
        }
    }
    false
}

/// The names statement `s` reads directly, its callee first (#4461) and then in argument order;
/// empty for a compound statement.
fn reads(s: &y::Stmt) -> Vec<String> {
    use y::StmtKind as K;
    let mut out = Vec::new();
    let atom = |a: &y::Atom, out: &mut Vec<String>| {
        if let y::Atom::Name(n, _) = a {
            out.push(n.clone());
        }
    };
    let place = |p: &y::Place, out: &mut Vec<String>| {
        out.push(p.root.clone());
        for pr in &p.projs {
            if let y::Proj::Index(a) = pr {
                atom(a, out);
            }
        }
    };
    let call = |c: &y::Call, out: &mut Vec<String>| {
        out.extend(callee::temporary(c).map(str::to_owned));
        for a in &c.args {
            match a {
                y::Arg::Value(_, a, _) => atom(a, out),
                y::Arg::Place(p, _) => place(p, out),
                y::Arg::Cap(..) => {}
            }
        }
    };
    match &s.kind {
        K::Let { rhs, .. } | K::Rhs(rhs) | K::Assign { rhs, .. } => match rhs {
            y::Rhs::Call(c) | y::Rhs::Try(c) | y::Rhs::Propagate { call: c, .. } => {
                call(c, &mut out)
            }
            y::Rhs::Ctor(y::Ctor::Named { fields, .. }) => {
                fields.iter().for_each(|(_, a)| atom(a, &mut out))
            }
            y::Rhs::Ctor(y::Ctor::Tuple(xs)) => xs.iter().for_each(|a| atom(a, &mut out)),
            _ => {}
        },
        K::Become(c) => call(c, &mut out),
        _ => {}
    }
    out
}

/// The bindings a statement reads and the ones it writes, at any depth.
pub(super) struct Footprint {
    reads: HashSet<String>,
    /// Assigned places, `inout` arguments, moves and drops. A `sink` argument is not a write: a
    /// value of a copy type stays readable, and a later read of a moved one fails to check.
    writes: HashSet<String>,
}

impl Footprint {
    fn of(ss: &[y::Stmt]) -> Self {
        let mut uses = HashMap::new();
        count_stmts(ss, &mut uses);
        let mut f = Footprint {
            reads: uses.into_keys().collect(),
            writes: HashSet::new(),
        };
        writes(ss, &mut f.writes);
        f
    }

    fn of_rhs(r: &y::Rhs) -> Self {
        let mut uses = HashMap::new();
        count_rhs(r, &mut uses);
        let mut f = Footprint {
            reads: uses.into_keys().collect(),
            writes: HashSet::new(),
        };
        rhs_writes(r, &mut f.writes);
        f
    }

    fn add(&mut self, other: &Footprint) {
        self.reads.extend(other.reads.iter().cloned());
        self.writes.extend(other.writes.iter().cloned());
    }

    /// Whether the two cannot trade places: one writes what the other reads or writes.
    fn conflicts(&self, other: &Footprint) -> bool {
        let hit = |w: &HashSet<String>, f: &Footprint| {
            w.iter()
                .any(|n| f.reads.contains(n) || f.writes.contains(n))
        };
        hit(&self.writes, other) || hit(&other.writes, self)
    }
}

fn call_writes(c: &y::Call, out: &mut HashSet<String>) {
    for a in &c.args {
        match a {
            y::Arg::Value(y::Conv::Inout, y::Atom::Name(n, _), _) => {
                out.insert(n.clone());
            }
            y::Arg::Place(p, _) => {
                out.insert(p.root.clone());
            }
            _ => {}
        }
    }
}

fn rhs_writes(r: &y::Rhs, out: &mut HashSet<String>) {
    match r {
        y::Rhs::Call(c) | y::Rhs::Try(c) | y::Rhs::Propagate { call: c, .. } => call_writes(c, out),
        y::Rhs::Move(p)
        | y::Rhs::Dyn {
            copy: false,
            place: p,
        }
        | y::Rhs::Widen {
            copy: false,
            place: p,
        } => {
            out.insert(p.root.clone());
        }
        y::Rhs::Rest { root, .. } => {
            out.insert(root.clone());
        }
        _ => {}
    }
}

/// What a block's statements write (see [`Footprint`]). A closure's body is not run where the
/// closure is built.
fn writes(ss: &[y::Stmt], out: &mut HashSet<String>) {
    use y::StmtKind as K;
    for s in ss {
        match &s.kind {
            K::Let { rhs, .. } | K::Rhs(rhs) => rhs_writes(rhs, out),
            K::Assign { place, rhs, .. } => {
                out.insert(place.root.clone());
                rhs_writes(rhs, out);
            }
            K::Become(c) => call_writes(c, out),
            K::Drop(n) | K::Reuse { name: n, .. } => {
                out.insert(n.clone());
            }
            K::Asm { operands, .. } => {
                for o in operands {
                    if let y::AsmOperand::Reg {
                        dir: y::AsmDir::Out | y::AsmDir::Inout | y::AsmDir::Lateout,
                        value: y::Atom::Name(n, _),
                        ..
                    } = o
                    {
                        out.insert(n.clone());
                    }
                }
            }
            _ => blocks(&s.kind)
                .into_iter()
                .for_each(|b| writes(&b.stmts, out)),
        }
    }
}

/// The blocks nested directly in a statement.
fn blocks(k: &y::StmtKind) -> Vec<&y::Block> {
    use y::StmtKind as K;
    match k {
        K::If { then, els, .. } | K::ComptimeIf { then, els, .. } => {
            std::iter::once(then).chain(els).collect()
        }
        K::Match { arms, .. } => arms.iter().map(|(_, b)| b).collect(),
        K::Par { blocks, .. } => blocks.iter().collect(),
        K::Loop { body, .. }
        | K::Jp { body, .. }
        | K::With { body, .. }
        | K::Deadline { body, .. }
        | K::ComptimeFor { body, .. }
        | K::Unsafe(body) => vec![body],
        _ => Vec::new(),
    }
}

/// The footprint of each temporary's right-hand side, by name, at any depth of `ss` and of the
/// closures in it. Elaboration binds each temporary once, so folding one carries its footprint
/// to wherever it is placed.
pub(super) fn bound(ss: &[y::Stmt]) -> HashMap<String, Footprint> {
    let mut out = HashMap::new();
    bound_into(ss, &mut out);
    out
}

fn bound_into(ss: &[y::Stmt], out: &mut HashMap<String, Footprint>) {
    for s in ss {
        if let y::StmtKind::Let {
            mutable: false,
            pat: y::Pat::Bind(n),
            rhs,
            ..
        } = &s.kind
            && generated(n)
        {
            out.insert(n.clone(), Footprint::of_rhs(rhs));
        }
        if let y::StmtKind::Let {
            rhs: y::Rhs::Closure(c),
            ..
        }
        | y::StmtKind::Rhs(y::Rhs::Closure(c)) = &s.kind
        {
            bound_into(&c.body.stmts, out);
        }
        blocks(&s.kind)
            .into_iter()
            .for_each(|b| bound_into(&b.stmts, out));
    }
}

impl Fold<'_> {
    /// The footprint of `rhs` once the temporaries folded into it are printed in place.
    fn footprint_through(&self, rhs: &y::Rhs) -> Footprint {
        self.through(Footprint::of_rhs(rhs))
    }

    /// `f` with the footprints of the temporaries it reads, and of theirs, added.
    fn through(&self, mut f: Footprint) -> Footprint {
        let mut todo: Vec<String> = f.reads.iter().cloned().collect();
        let mut seen = HashSet::new();
        while let Some(n) = todo.pop() {
            if !seen.insert(n.clone()) {
                continue;
            }
            if let Some(b) = self.bound.get(&n) {
                todo.extend(b.reads.iter().cloned());
                f.add(b);
            }
        }
        f
    }

    /// Whether folding the temporary `n` bound to `rhs` into its one read in `rest` would trade
    /// the places of a read and a write of one binding (#4646): the fold moves `rhs` past every
    /// statement between them that is printed in place, past the whole of the statement that
    /// reads `n` when that statement nests the read in a block (a loop that steps a counter),
    /// and past what that statement reads before `n`, temporaries folded there included.
    pub(super) fn reordered(&self, rhs: &y::Rhs, n: &str, rest: &[y::Stmt]) -> bool {
        let moved = self.footprint_through(rhs);
        let mut carrying: HashMap<&str, Footprint> = HashMap::new();
        // What a name read before `n` in the statement that reads `n` stands for there: a
        // temporary bound since `n`, one still pending from before it, or the binding itself.
        let carried = |carrying: &HashMap<&str, Footprint>, m: &str| match carrying.get(m) {
            Some(f) => moved.conflicts(f),
            None => {
                let f = Footprint {
                    reads: HashSet::from([m.to_owned()]),
                    writes: HashSet::new(),
                };
                moved.conflicts(&if self.pending.contains_key(m) {
                    self.through(f)
                } else {
                    f
                })
            }
        };
        for s in rest {
            let mut here = Footprint::of(std::slice::from_ref(s));
            let names: Vec<String> = here.reads.iter().cloned().collect();
            let consumer = here.reads.contains(n);
            for m in &names {
                if let Some(f) = carrying.get(m.as_str()) {
                    here.add(f);
                }
            }
            if consumer {
                if !blocks(&s.kind).is_empty() {
                    return moved.conflicts(&here);
                }
                // A statement without a nested block reads its operands, in order, before it
                // writes.
                let order = reads(s);
                return if order.iter().any(|m| m == n) {
                    order
                        .iter()
                        .take_while(|m| *m != n)
                        .any(|m| carried(&carrying, m))
                } else {
                    names.iter().any(|m| m != n && carried(&carrying, m))
                };
            }
            match &s.kind {
                y::StmtKind::Let {
                    mutable: false,
                    pat: y::Pat::Bind(m),
                    ..
                } if generated(m) && self.uses(m) == 1 => {
                    carrying.insert(m, here);
                }
                _ if moved.conflicts(&here) => return true,
                _ => {}
            }
        }
        false
    }
}
