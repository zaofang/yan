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
#[derive(Clone)]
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
        let mut f = Footprint::of_rhs(rhs);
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
    /// statement between them that is printed in place, past the whole of a loop that holds the
    /// read (a loop that steps a counter), and past what the statement that reads `n` reads
    /// before it, temporaries folded there included.
    pub(super) fn reordered(&self, rhs: &y::Rhs, n: &str, rest: &[y::Stmt]) -> bool {
        // A marked tuple assignment's stores print as one statement after all its values.
        if self.group {
            return false;
        }
        let moved = self.footprint_through(rhs);
        self.reordered_in(&moved, n, rest, Order::default())
    }

    fn reordered_in(&self, moved: &Footprint, n: &str, rest: &[y::Stmt], mut seen: Order) -> bool {
        use y::StmtKind as K;
        // A name read before `n` in the statement that reads `n`: a temporary bound since `n`,
        // or a binding. A temporary pending from before `n` is left alone: it was evaluated
        // before `n` and prints before it, and keeping `n` bound would print `n` first.
        let carried = |seen: &Order, m: &str| match seen.carrying.get(m) {
            Some(f) => moved.conflicts(f),
            None => moved.writes.contains(m),
        };
        for (k, s) in rest.iter().enumerate() {
            let mut here = Footprint::of(std::slice::from_ref(s));
            let names: Vec<String> = here.reads.iter().cloned().collect();
            let consumer = here.reads.contains(n);
            match &s.kind {
                // A join point's body runs where a statement jumps to it, after the statements
                // that follow it, which raise prints where the body reads its parameter (an `and`,
                // an `or` or a fallback).
                K::Jp { params, body, .. } if consumer => {
                    let after = seen.expand(Footprint::of(&rest[k + 1..]), &rest[k + 1..]);
                    let mut inner = seen;
                    let mut bound = false;
                    for p in params {
                        if let y::Param::Value { name, .. } = p {
                            inner.carrying.insert(name.clone(), after.clone());
                            bound = true;
                        }
                    }
                    return (!bound && moved.conflicts(&after))
                        || self.reordered_in(moved, n, &body.stmts, inner);
                }
                K::Jp { name, body, .. } => {
                    seen.joins.insert(name.clone(), Footprint::of(&body.stmts));
                    continue;
                }
                _ => {}
            }
            here = seen.expand(here, std::slice::from_ref(s));
            if !consumer {
                match &s.kind {
                    K::Let {
                        mutable: false,
                        pat: y::Pat::Bind(m),
                        ..
                    } if generated(m) && self.uses(m) == 1 => {
                        seen.carrying.insert(m.clone(), here);
                    }
                    _ if moved.conflicts(&here) => return true,
                    _ => {}
                }
                continue;
            }
            // The atom a branching statement reads before any of its blocks runs.
            let first = match &s.kind {
                K::If { cond: a, .. } | K::ComptimeIf { cond: a, .. } => Some(a),
                K::Match { scrutinee: a, .. } => Some(a),
                K::With { handler: a, .. } | K::Deadline { at: a, .. } => Some(a),
                K::Unsafe(_) => None,
                _ if blocks(&s.kind).is_empty() => {
                    // A statement without a nested block reads its operands, in order, before
                    // it writes.
                    let order = reads(s);
                    return if order.iter().any(|m| m == n) {
                        order
                            .iter()
                            .take_while(|m| *m != n)
                            .any(|m| carried(&seen, m))
                    } else {
                        names.iter().any(|m| m != n && carried(&seen, m))
                    };
                }
                // A loop or a `par` block runs its body again or alongside: all of it counts.
                _ => return moved.conflicts(&here),
            };
            return match first {
                Some(y::Atom::Name(c, _)) if c == n => false,
                Some(y::Atom::Name(c, _)) if carried(&seen, c) => true,
                _ => blocks(&s.kind)
                    .into_iter()
                    .find(|b| {
                        let mut uses = HashMap::new();
                        count_stmts(&b.stmts, &mut uses);
                        uses.contains_key(n)
                    })
                    .is_some_and(|b| self.reordered_in(moved, n, &b.stmts, seen.clone())),
            };
        }
        false
    }
}

/// What [`Fold::reordered`] has passed: the temporaries bound since the fold's temporary, which
/// fold too, and the join points bound, by name.
#[derive(Clone, Default)]
struct Order {
    carrying: HashMap<String, Footprint>,
    joins: HashMap<String, Footprint>,
}

impl Order {
    /// `f`, the footprint of `ss`, with what the join points they jump to and the temporaries
    /// they read carry.
    fn expand(&self, mut f: Footprint, ss: &[y::Stmt]) -> Footprint {
        let mut jumped = Vec::new();
        jumps(ss, &mut jumped);
        for j in jumped {
            if let Some(g) = self.joins.get(j) {
                f.add(g);
            }
        }
        let names: Vec<String> = f.reads.iter().cloned().collect();
        for m in names {
            if let Some(g) = self.carrying.get(&m) {
                f.add(g);
            }
        }
        f
    }
}

/// The join points the statements jump to, at any depth.
fn jumps<'s>(ss: &'s [y::Stmt], out: &mut Vec<&'s str>) {
    for s in ss {
        match &s.kind {
            y::StmtKind::Jump { name, .. } => out.push(name),
            k => blocks(k).into_iter().for_each(|b| jumps(&b.stmts, out)),
        }
    }
}
