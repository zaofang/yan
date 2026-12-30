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

impl Fold<'_> {
    /// Whether folding the temporary `n` bound to `rhs`, which has an effect or carries one
    /// folded in, into its one read in `rest` would move it after an effect bound later: a
    /// temporary bound between them that has an effect, or carries one folded in, and is read
    /// before `n` in the same statement, or is bound in place because its own fold is refused
    /// (#4651).
    pub(super) fn read_late(&self, rhs: &y::Rhs, n: &str, rest: &[y::Stmt]) -> bool {
        if !effect(rhs)
            && !self
                .tree(Footprint::of_rhs(rhs).reads)
                .iter()
                .any(|t| t.effect)
        {
            return false;
        }
        let mut carrying = std::collections::HashSet::new();
        for (k, s) in rest.iter().enumerate() {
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
                if self.single_use(s).is_some() && !self.placed(rhs, m, &rest[k + 1..]) {
                    return true;
                }
                carrying.insert(m.clone());
            }
        }
        false
    }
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

    /// A read of the one name `n`.
    fn read(n: &str) -> Self {
        Footprint {
            reads: HashSet::from([n.to_owned()]),
            writes: HashSet::new(),
        }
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

/// A temporary's right-hand side: what it reads and writes, whether it has an effect of its
/// own, and its place among the temporaries of the body, in source order.
pub(super) struct Temp {
    at: usize,
    f: Footprint,
    effect: bool,
}

impl Temp {
    /// Whether the two must keep their source order: one writes what the other reads or writes,
    /// or both have an effect.
    fn ordered(&self, other: &Temp) -> bool {
        self.f.conflicts(&other.f) || (self.effect && other.effect)
    }
}

/// What the order checks know of a body's temporaries: each one's [`Temp`], by name, at any
/// depth of the body and of the closures in it, and whether the single-use fold places it at its
/// read ([`Fold::placed`]). Elaboration binds each temporary once, so folding one carries its
/// footprint to wherever it is placed.
pub(super) struct Bound {
    temps: HashMap<String, Temp>,
    placed: RefCell<HashMap<(String, usize), bool>>,
}

pub(super) fn bound(ss: &[y::Stmt]) -> Bound {
    let mut temps = HashMap::new();
    bound_into(ss, &mut temps);
    Bound {
        temps,
        placed: RefCell::default(),
    }
}

fn bound_into(ss: &[y::Stmt], out: &mut HashMap<String, Temp>) {
    for s in ss {
        if let y::StmtKind::Let {
            mutable: false,
            pat: y::Pat::Bind(n),
            rhs,
            ..
        } = &s.kind
            && generated(n)
        {
            let at = out.len();
            out.insert(
                n.clone(),
                Temp {
                    at,
                    f: Footprint::of_rhs(rhs),
                    effect: effect(rhs),
                },
            );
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

/// A fold's value as the check compares it: the footprint of all of it, the temporaries folded
/// into it, each at its own place, and the place of the temporary folded (0 for one without a
/// [`Temp`], a `var`).
struct Moved<'s> {
    f: Footprint,
    tree: Vec<&'s Temp>,
    at: usize,
}

impl Fold<'_> {
    /// Whether the single-use fold folds the temporary `n` bound to `rhs` into its one read in
    /// `rest`. Inside the group of a marked tuple assignment (R216), whose stores print as one
    /// statement after all its values, only effects keep their order.
    pub(super) fn folds(&self, rhs: &y::Rhs, n: &str, rest: &[y::Stmt]) -> bool {
        if self.group {
            return !super::stmt::crosses_handler(rhs, n, rest) && !self.read_late(rhs, n, rest);
        }
        self.placed(rhs, n, rest)
    }

    /// Whether the single-use fold places the temporary `n` bound to `rhs` at its one read in
    /// `rest` rather than binding it in place. Decided once for each temporary and `rest`, so a
    /// check of a temporary bound earlier, which asks this of the temporaries bound between it
    /// and its read, sees each where it is printed (#4651). Each decision asks only of
    /// temporaries bound after it, so the decisions are well founded.
    fn placed(&self, rhs: &y::Rhs, n: &str, rest: &[y::Stmt]) -> bool {
        let key = (n.to_owned(), rest.len());
        if let Some(&p) = self.bound.placed.borrow().get(&key) {
            return p;
        }
        let p = !super::stmt::crosses_handler(rhs, n, rest)
            && !self.read_late(rhs, n, rest)
            && !self.reordered(rhs, n, rest);
        self.bound.placed.borrow_mut().insert(key, p);
        p
    }

    /// The temporary `s` binds when it is one the single-use fold may place later: an immutable
    /// generated temporary read once.
    fn single_use<'s>(&self, s: &'s y::Stmt) -> Option<(&'s str, &'s y::Rhs)> {
        match &s.kind {
            y::StmtKind::Let {
                mutable: false,
                pat: y::Pat::Bind(m),
                rhs,
                ..
            } if generated(m) && self.uses(m) == 1 => Some((m, rhs)),
            _ => None,
        }
    }

    /// The temporaries read by `names`, and those folded into them, transitively.
    fn tree(&self, names: impl IntoIterator<Item = String>) -> Vec<&Temp> {
        let mut todo: Vec<String> = names.into_iter().collect();
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        while let Some(n) = todo.pop() {
            if !seen.insert(n.clone()) {
                continue;
            }
            if let Some(t) = self.bound.temps.get(&n) {
                todo.extend(t.f.reads.iter().cloned());
                out.push(t);
            }
        }
        out
    }

    /// Whether printing code with footprint `f` before `moved`, the value of the temporary `n`,
    /// puts two of their parts out of source order: `f` conflicts with all of `moved`, or `f`
    /// reads a temporary other than `n` whose value has a part bound before `n` but after a part
    /// of `moved` that must stay before it ([`Temp::ordered`]). The second catches a temporary
    /// whose value elaboration interleaved with the temporaries folded into `n`'s, which only
    /// Yan Core can hold (#4651); a part bound after `n` is in `f` as a whole.
    fn passes(&self, moved: &Moved, n: &str, f: &Footprint) -> bool {
        moved.f.conflicts(f)
            || f.reads.iter().any(|r| {
                r != n
                    && self.tree([r.clone()]).iter().any(|x| {
                        x.at < moved.at && moved.tree.iter().any(|y| y.at < x.at && y.ordered(x))
                    })
            })
    }

    /// Whether folding the temporary `n` bound to `rhs` into its one read in `rest` would trade
    /// the places of a read and a write of one binding (#4646), or of two effects interleaved
    /// with its value ([`Fold::passes`]): the fold moves `rhs` past every
    /// statement between them that is printed in place, a temporary whose own fold is refused
    /// included, past the whole of a loop that holds the read (a loop that steps a counter), and
    /// past what the statement that reads `n` reads before it, temporaries folded there
    /// included.
    fn reordered(&self, rhs: &y::Rhs, n: &str, rest: &[y::Stmt]) -> bool {
        let own = Footprint::of_rhs(rhs);
        let tree = self.tree(own.reads.iter().cloned());
        let mut f = own;
        tree.iter().for_each(|t| f.add(&t.f));
        let at = self.bound.temps.get(n).map_or(0, |t| t.at);
        self.reordered_in(&Moved { f, tree, at }, n, rest, Order::default())
    }

    fn reordered_in(&self, moved: &Moved, n: &str, rest: &[y::Stmt], mut seen: Order) -> bool {
        use y::StmtKind as K;
        // A name read before `n` in the statement that reads `n`: a temporary bound since `n`,
        // or a binding. A temporary pending from before `n` was evaluated before `n` and prints
        // before it, and keeping `n` bound would print `n` first; it counts only for the parts
        // of `n` bound before it.
        let carried = |seen: &Order, m: &str| match seen.carrying.get(m) {
            Some(f) => self.passes(moved, n, f),
            None => self.passes(moved, n, &Footprint::read(m)),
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
                    return (!bound && self.passes(moved, n, &after))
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
                match self.single_use(s) {
                    Some((m, r)) if self.placed(r, m, &rest[k + 1..]) => {
                        seen.carrying.insert(m.to_owned(), here);
                    }
                    _ if self.passes(moved, n, &here) => return true,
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
                _ => return self.passes(moved, n, &here),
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
