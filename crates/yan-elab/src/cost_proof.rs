//! Static proof of `cost` bounds (R610, R925). The analysis gives each function an upper envelope
//! of linear forms over its integer parameters and the lengths of its list parameters: the cost
//! of every run is at most one of them. A sequence adds envelopes, a branch joins them, a counted
//! loop multiplies a constant body cost by its trip count, and a call costs the callee's `cost`
//! clause, or else its own envelope. The bound is proven when, for every form `c`, the linear
//! program `requires ∧ len ≥ 0 ∧ c ≥ bound + 1` has no integer solution. Anything outside the
//! fragment (a `while` loop, recursion, a call through a value, a nonlinear trip count) leaves the
//! bound unproven, never wrongly proven.

use std::collections::{HashMap, HashSet};

use yan_core::ast::{self as y, Arg, Atom, Conv, Literal, Rhs, StmtKind};
use yan_hir::raise::Std;

use crate::bounds::{Lin, len, unsat, var, with_lens};

/// The resources of a `cost` clause, as the interpreter counts them.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Resource {
    Steps,
    Alloc,
}

/// More forms than this in one envelope is outside the fragment.
const MAX_FORMS: usize = 32;

/// Whether `f`'s body provably stays within `bound` of `resource` on every input `requires` admits.
pub(crate) fn proves(items: &[y::Item], f: &y::FnDef, resource: Resource, bound: &y::Expr) -> bool {
    let prog = Prog::new(items);
    let Some((env, facts, forms)) = envelope(&prog, f, resource) else {
        return false;
    };
    let Some(b) = value_expr(&prog, &env, bound) else {
        return false;
    };
    forms.iter().all(|c| below(&facts, c, &b))
}

/// The inferred `cost` line of `f` (R610), shown where it has none: each resource's envelope as
/// its one dominating form, or the `max` of its forms.
pub fn inferred(items: &[y::Item], f: &y::FnDef) -> Option<String> {
    let prog = Prog::new(items);
    let mut parts = Vec::new();
    for (word, r) in [("steps", Resource::Steps), ("alloc", Resource::Alloc)] {
        let (_, facts, forms) = envelope(&prog, f, r)?;
        // A form another one covers drops out; of two that cover each other, the first stays.
        let top: Vec<&Lin> = forms
            .iter()
            .enumerate()
            .filter(|&(i, c)| {
                !forms
                    .iter()
                    .enumerate()
                    .any(|(j, d)| j != i && below(&facts, c, d) && (j < i || !below(&facts, d, c)))
            })
            .map(|(_, c)| c)
            .collect();
        let shown = match top.as_slice() {
            [one] => show(one),
            more => format!(
                "max({})",
                more.iter().map(|c| show(c)).collect::<Vec<_>>().join(", ")
            ),
        };
        parts.push(format!("{word} <= {shown}"));
    }
    Some(format!("cost {}", parts.join(", ")))
}

/// Whether `c <= b` wherever `facts` hold: `facts, c >= b + 1` has no integer solution.
/// A goal whose arithmetic overflows is not proven (#2921).
fn below(facts: &[Lin], c: &Lin, b: &Lin) -> bool {
    let Some(over) = c.sub(b).and_then(|d| d.sub(&Lin::konst(1))) else {
        return false;
    };
    let cs = with_lens(&[facts.to_vec(), vec![over.clone()]].concat(), &over);
    unsat(&cs)
}

/// What is known at `f`'s entry, its `requires` facts, and its envelope for `resource`.
fn envelope(prog: &Prog, f: &y::FnDef, resource: Resource) -> Option<(Env, Vec<Lin>, Vec<Lin>)> {
    let mut a = An {
        prog,
        resource,
        stack: vec![f.path.join(".")],
    };
    let mut env = Env::default();
    for p in &f.params {
        if let y::Param::Value { conv, name, ty, .. } = p {
            env.declare(prog, name, ty, *conv);
            if is_int(ty) {
                env.vals.insert(name.clone(), Lin::term(var(name)));
            }
        }
    }
    let facts: Vec<Lin> = f
        .contracts
        .iter()
        .filter_map(|c| match c {
            y::Contract::Requires(e) => fact(&env, e),
            _ => None,
        })
        .flatten()
        .collect();
    let entry = env.clone();
    let forms = a.block(&f.body.as_ref()?.stmts, &mut env)?;
    Some((entry, facts, forms))
}

/// `c` in the surfaces' shared spelling: `2 * len(xs) + n + 1`.
fn show(c: &Lin) -> String {
    let mut parts: Vec<(bool, String)> = Vec::new();
    for (t, a) in &c.terms {
        let name = match t.split_once(':') {
            Some(("len", n)) => format!("len({n})"),
            Some((_, n)) => n.to_owned(),
            None => t.clone(),
        };
        let m = a.abs();
        parts.push((
            *a < 0,
            if m == 1 {
                name
            } else {
                format!("{m} * {name}")
            },
        ));
    }
    if c.k != 0 || parts.is_empty() {
        parts.push((c.k < 0, c.k.abs().to_string()));
    }
    let mut out = String::new();
    for (k, (neg, p)) in parts.into_iter().enumerate() {
        match (k, neg) {
            (0, true) => out += &format!("-{p}"),
            (0, false) => out += &p,
            (_, true) => out += &format!(" - {p}"),
            (_, false) => out += &format!(" + {p}"),
        }
    }
    out
}

/// The module's functions with bodies, the method names a call may dispatch to, and its
/// records and sums, which are values.
struct Prog<'a> {
    fns: HashMap<String, &'a y::FnDef>,
    methods: HashSet<String>,
    data: HashSet<String>,
    /// The variant names, which a bare `match` pattern tests rather than binds.
    variants: HashSet<String>,
}

impl<'a> Prog<'a> {
    fn new(items: &'a [y::Item]) -> Self {
        let mut fns = HashMap::new();
        let mut methods = HashSet::new();
        let mut data = HashSet::new();
        let mut variants = HashSet::from(["None".to_owned()]);
        for it in items {
            match &it.kind {
                y::ItemKind::Record(r) => {
                    data.insert(r.path.join("."));
                }
                y::ItemKind::Sum(s) => {
                    data.insert(s.path.join("."));
                    variants.extend(s.variants.iter().map(|v| v.name.clone()));
                }
                y::ItemKind::Fn(d) | y::ItemKind::Inst(y::Inst { def: d, .. }) => {
                    if d.body.is_some() {
                        fns.insert(d.path.join("."), d);
                    }
                }
                y::ItemKind::Impl(i) => {
                    methods.extend(i.fns.iter().map(|d| d.path.join(".")));
                }
                _ => {}
            }
        }
        Prog {
            fns,
            methods,
            data,
            variants,
        }
    }
}

/// What is known at a point: linear values of integer locals, the parameter whose length each
/// list local has, and each local's type and whether it may hold a heap value.
#[derive(Clone, Default)]
struct Env {
    vals: HashMap<String, Lin>,
    lists: HashMap<String, String>,
    heap: HashMap<String, bool>,
}

impl Env {
    fn declare(&mut self, prog: &Prog, name: &str, ty: &y::Type, conv: Conv) {
        self.heap.insert(name.to_owned(), is_heap(prog, ty));
        if conv == Conv::Let && is_list(ty) {
            self.lists.insert(name.to_owned(), name.to_owned());
        }
    }

    /// Forget what `stmts` may change.
    fn forget(&mut self, prog: &Prog, stmts: &[y::Stmt]) {
        let mut names = HashSet::new();
        assigned(stmts, &prog.variants, &mut names);
        for n in names {
            self.vals.remove(&n);
            self.lists.remove(&n);
        }
    }
}

struct An<'p, 'a> {
    prog: &'p Prog<'a>,
    resource: Resource,
    /// The functions being analyzed, for recursion.
    stack: Vec<String>,
}

impl An<'_, '_> {
    fn block(&mut self, stmts: &[y::Stmt], env: &mut Env) -> Option<Vec<Lin>> {
        let mut total = vec![Lin::konst(0)];
        for s in stmts {
            let c = self.stmt(s, env)?;
            total = seq(&total, &c)?;
        }
        Some(total)
    }

    fn stmt(&mut self, s: &y::Stmt, env: &mut Env) -> Option<Vec<Lin>> {
        let zero = || Some(vec![Lin::konst(0)]);
        match &s.kind {
            StmtKind::Let {
                mutable,
                pat,
                ty,
                rhs,
                ..
            } => {
                let c = self.rhs(rhs, Some(is_heap(self.prog, ty)), env)?;
                if let y::Pat::Bind(n) = pat {
                    env.heap.insert(n.clone(), is_heap(self.prog, ty));
                    match value_rhs(self.prog, env, rhs) {
                        Some(v) => env.vals.insert(n.clone(), v),
                        None => env.vals.remove(n),
                    };
                    match list_alias(env, rhs) {
                        Some(root) if !mutable => env.lists.insert(n.clone(), root),
                        _ => env.lists.remove(n),
                    };
                }
                Some(c)
            }
            StmtKind::Assign { place, rhs, .. } => {
                let heap = place
                    .projs
                    .is_empty()
                    .then(|| env.heap.get(&place.root).copied().unwrap_or(true));
                let c = self.rhs(rhs, Some(heap.unwrap_or(true)), env)?;
                let v = place
                    .projs
                    .is_empty()
                    .then(|| value_rhs(self.prog, env, rhs))
                    .flatten();
                match v {
                    Some(v) => env.vals.insert(place.root.clone(), v),
                    None => env.vals.remove(&place.root),
                };
                env.lists.remove(&place.root);
                Some(c)
            }
            StmtKind::Rhs(r) => self.rhs(r, None, env),
            StmtKind::If { then, els, .. } => {
                let mut arms = vec![then.stmts.as_slice()];
                arms.extend(els.as_ref().map(|b| b.stmts.as_slice()));
                if els.is_none() {
                    arms.push(&[]);
                }
                self.join(&arms, env)
            }
            StmtKind::Match { arms, .. } => {
                let arms: Vec<&[y::Stmt]> = arms.iter().map(|(_, b)| b.stmts.as_slice()).collect();
                self.join(&arms, env)
            }
            StmtKind::Loop { label, body, .. } => self.counted_loop(label, &body.stmts, env),
            StmtKind::Jp { body, .. } => {
                let mut inner = env.clone();
                let c = self.block(&body.stmts, &mut inner)?;
                env.forget(self.prog, &body.stmts);
                Some(c)
            }
            StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::Unsafe(body) => {
                let c = self.block(&body.stmts, env)?;
                Some(c)
            }
            StmtKind::Par { blocks, .. } => {
                let mut total = vec![Lin::konst(0)];
                for b in blocks {
                    let mut inner = env.clone();
                    total = seq(&total, &self.block(&b.stmts, &mut inner)?)?;
                }
                for b in blocks {
                    env.forget(self.prog, &b.stmts);
                }
                Some(total)
            }
            // A tail call costs what the call would; its work counts against this frame.
            StmtKind::Become(c) => self.call(c, Some(false), env),
            StmtKind::Break { .. }
            | StmtKind::Continue { .. }
            | StmtKind::Jump { .. }
            | StmtKind::Ret(_)
            | StmtKind::Fail(_)
            | StmtKind::Assert(_)
            | StmtKind::Unreachable
            | StmtKind::Drop(_) => zero(),
            StmtKind::Yield(_)
            | StmtKind::ComptimeFor { .. }
            | StmtKind::ComptimeIf { .. }
            | StmtKind::Asm { .. }
            | StmtKind::Reuse { .. } => None,
        }
    }

    /// The join of `arms`, each from what is known now.
    fn join(&mut self, arms: &[&[y::Stmt]], env: &mut Env) -> Option<Vec<Lin>> {
        let mut out: Vec<Lin> = Vec::new();
        for a in arms {
            let mut inner = env.clone();
            for c in self.block(a, &mut inner)? {
                if !out.contains(&c) {
                    out.push(c);
                }
            }
        }
        for a in arms {
            env.forget(self.prog, a);
        }
        (out.len() <= MAX_FORMS).then_some(out)
    }

    /// A loop the elaborator emits for `for`: `let c = ge_i64(i, n)`, `if c { break }`, then
    /// `i = add_checked_i64(i, 1)` before any `continue`, with `i` assigned nowhere else and `n`
    /// unchanged. It runs `max(0, n - i0)` times.
    fn counted_loop(&mut self, label: &str, body: &[y::Stmt], env: &mut Env) -> Option<Vec<Lin>> {
        let [check, exit, rest @ ..] = body else {
            return None;
        };
        let StmtKind::Let {
            pat: y::Pat::Bind(c),
            rhs: Rhs::Call(cmp),
            ..
        } = &check.kind
        else {
            return None;
        };
        let StmtKind::If {
            cond: Atom::Name(cond, _),
            then,
            els: None,
        } = &exit.kind
        else {
            return None;
        };
        let breaks = matches!(then.stmts.as_slice(), [y::Stmt { kind: StmtKind::Break { label: l, .. }, .. }] if l == label);
        if cond != c || !breaks || cmp.path != ["ge_i64"] {
            return None;
        }
        let [Arg::Value(_, Atom::Name(i, _), _), Arg::Value(_, limit, _)] = cmp.args.as_slice()
        else {
            return None;
        };
        let mut changed = HashSet::new();
        assigned(body, &self.prog.variants, &mut changed);
        if let Atom::Name(n, _) = limit
            && changed.contains(n)
        {
            return None;
        }
        let n = value_atom(env, limit)?;
        let i0 = env.vals.get(i)?.clone();
        // `i` steps by one, once per iteration, before anything can `continue`.
        let step = rest.iter().position(|s| increments(s, i))?;
        if rest[..step].iter().any(|s| continues(s, label)) {
            return None;
        }
        let mut others = HashSet::new();
        for (k, s) in rest.iter().enumerate() {
            if k != step {
                assigned(std::slice::from_ref(s), &self.prog.variants, &mut others);
            }
        }
        if others.contains(i) {
            return None;
        }
        env.forget(self.prog, body);
        let mut inner = env.clone();
        let per = self.block(rest, &mut inner)?;
        let back_edge = i128::from(self.resource == Resource::Steps);
        let trips = n.sub(&i0)?;
        let mut out = vec![Lin::konst(0)];
        for b in per {
            let b = b.add(&Lin::konst(back_edge))?;
            let form = if trips.terms.is_empty() {
                b.scale(trips.k.max(0))?
            } else if b.terms.is_empty() {
                trips.scale(b.k)?
            } else {
                // A trip count times a varying body cost is not linear.
                return None;
            };
            if !out.contains(&form) {
                out.push(form);
            }
        }
        (out.len() <= MAX_FORMS).then_some(out)
    }

    /// The cost of `r`; `heap` is whether its result may be a heap value, none for a statement.
    fn rhs(&mut self, r: &Rhs, heap: Option<bool>, env: &Env) -> Option<Vec<Lin>> {
        match r {
            Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => self.call(c, heap, env),
            Rhs::Closure(k) => Some(vec![Lin::konst(i128::from(
                self.resource == Resource::Alloc && !k.captures.is_empty(),
            ))]),
            // The box of a `dyn` value (R1004).
            Rhs::Dyn { .. } => Some(vec![Lin::konst(i128::from(
                self.resource == Resource::Alloc,
            ))]),
            Rhs::Atom(_)
            | Rhs::Ctor(_)
            | Rhs::Proj(_)
            | Rhs::Copy(_)
            | Rhs::Move(_)
            | Rhs::Widen { .. }
            | Rhs::Rest { .. } => Some(vec![Lin::konst(0)]),
        }
    }

    fn call(&mut self, c: &y::Call, heap: Option<bool>, env: &Env) -> Option<Vec<Lin>> {
        let name = c.path.join(".");
        if let Some(&d) = self.prog.fns.get(&name) {
            let callee = self.callee(d, c, env)?;
            let step = i128::from(self.resource == Resource::Steps);
            return callee.iter().map(|f| f.add(&Lin::konst(step))).collect();
        }
        let suffix = format!(".{name}");
        if self
            .prog
            .methods
            .iter()
            .any(|m| m.ends_with(&suffix) || *m == name)
            || (c.path.len() == 1 && env.heap.contains_key(&name))
        {
            // A dispatched or closure call: its target is not known here.
            return None;
        }
        // A std operation: no steps; an alloc for a fresh heap result and one for each `inout`
        // argument it may grow (R925).
        if self.resource == Resource::Steps {
            return Some(vec![Lin::konst(0)]);
        }
        let fresh = match heap {
            Some(h) => h,
            None => crate::stdlib::StdInfo.returns_value(&name) || !known_std(&name),
        };
        let grown = c
            .args
            .iter()
            .filter(|a| match a {
                Arg::Value(Conv::Inout, Atom::Name(n, _), _) => {
                    env.heap.get(n).copied().unwrap_or(true)
                }
                _ => false,
            })
            .count() as i128;
        Some(vec![Lin::konst(i128::from(fresh).checked_add(grown)?)])
    }

    /// A module function's cost for this call: its `cost` clause as the specification, else its
    /// own envelope with the arguments' values.
    fn callee(&mut self, d: &y::FnDef, c: &y::Call, env: &Env) -> Option<Vec<Lin>> {
        // A place argument has no value here to bind its parameter to.
        if c.args.iter().any(|a| matches!(a, Arg::Place(..))) {
            return None;
        }
        let mut inner = Env::default();
        let args: Vec<&Atom> = c
            .args
            .iter()
            .filter_map(|a| match a {
                Arg::Value(_, a, _) => Some(a),
                Arg::Place(..) | Arg::Cap(..) => None,
            })
            .collect();
        let params: Vec<(&String, &y::Type, Conv)> = d
            .params
            .iter()
            .filter_map(|p| match p {
                y::Param::Value { name, ty, conv, .. } => Some((name, ty, *conv)),
                y::Param::Cap { .. } => None,
            })
            .collect();
        if args.len() != params.len() {
            return None;
        }
        for ((p, ty, conv), a) in params.iter().zip(&args) {
            inner.heap.insert((*p).clone(), is_heap(self.prog, ty));
            if let Some(v) = value_atom(env, a) {
                inner.vals.insert((*p).clone(), v);
            }
            if *conv == Conv::Let
                && let Atom::Name(n, _) = a
                && let Some(root) = env.lists.get(n)
            {
                inner.lists.insert((*p).clone(), root.clone());
            }
        }
        let clause = d.contracts.iter().find_map(|k| match (k, self.resource) {
            (y::Contract::Cost { steps: Some(e), .. }, Resource::Steps)
            | (y::Contract::Cost { alloc: Some(e), .. }, Resource::Alloc) => Some(e),
            _ => None,
        });
        if let Some(e) = clause {
            return Some(vec![value_expr(self.prog, &inner, e)?]);
        }
        let key = d.path.join(".");
        if self.stack.contains(&key) {
            return None;
        }
        self.stack.push(key);
        let body = &d.body.as_ref()?.stmts;
        let r = self.block(body, &mut inner);
        self.stack.pop();
        r
    }
}

/// Every sum of one form of `a` and one of `b`.
fn seq(a: &[Lin], b: &[Lin]) -> Option<Vec<Lin>> {
    let mut out: Vec<Lin> = Vec::new();
    for x in a {
        for y in b {
            let s = x.add(y)?;
            if !out.contains(&s) {
                out.push(s);
            }
        }
    }
    (out.len() <= MAX_FORMS).then_some(out)
}

/// `i = add_checked_i64(i, 1)`.
fn increments(s: &y::Stmt, i: &str) -> bool {
    matches!(&s.kind, StmtKind::Assign { place, rhs: Rhs::Call(c), .. }
        if place.root == i && place.projs.is_empty() && c.path == ["add_checked_i64"]
            && matches!(c.args.as_slice(), [Arg::Value(_, Atom::Name(a, _), _), Arg::Value(_, Atom::Lit(Literal::Int(one), _), _)] if a == i && one == "1"))
}

fn continues(s: &y::Stmt, label: &str) -> bool {
    let mut hit = false;
    visit(std::slice::from_ref(s), &mut |s| {
        hit |= matches!(&s.kind, StmtKind::Continue { label: l } if l == label);
    });
    hit
}

/// The names `stmts` assign or bind, nested blocks included.
pub(crate) fn assigned(stmts: &[y::Stmt], variants: &HashSet<String>, out: &mut HashSet<String>) {
    written(stmts, variants, out);
    visit(stmts, &mut |s| {
        if let StmtKind::Let {
            pat: y::Pat::Bind(n),
            ..
        } = &s.kind
        {
            out.insert(n.clone());
        }
    });
}

/// The names `stmts` assign or pass `inout`. A `let` of a name binds a new one to the end of its
/// block, so a write after it there is not to the outer name. A bare name in a `match` pattern
/// that is one of `variants` tests for it and binds nothing.
pub(crate) fn written(stmts: &[y::Stmt], variants: &HashSet<String>, out: &mut HashSet<String>) {
    written_in(
        stmts,
        &HashSet::new(),
        None,
        out,
        &mut HashMap::new(),
        &HashMap::new(),
        variants,
    );
}

/// `written`, but only the writes on a path that can reach the end of `stmts`: a block every path
/// of which returns, fails or breaks out of `stmts` writes nothing past it.
pub(crate) fn written_reaching(
    stmts: &[y::Stmt],
    variants: &HashSet<String>,
    out: &mut HashSet<String>,
) {
    written_in(
        stmts,
        &HashSet::new(),
        Some(&HashSet::new()),
        out,
        &mut HashMap::new(),
        &HashMap::new(),
        variants,
    );
}

/// What a jump to a join point does on the walk: whether the join point's body can leave, its
/// writes on a path that does, and its `break`s and `continue`s by loop label.
type JpFlow = (bool, HashSet<String>, Jumps);

/// The writes on the paths that `break` (`true`) or `continue` (`false`) to each loop label.
type Jumps = HashMap<(String, bool), HashSet<String>>;

/// Adds the writes of `stmts` to `out` and returns whether control can leave `stmts` other than by
/// an exit. With `loops`, the labels of the loops entered inside the walk, a block that cannot
/// leave adds nothing to `out`; a `break` or `continue` to one of those loops instead adds the
/// writes on its path to `jumps` under the loop's label. A loop is left only by a `break`, so its
/// writes reach its end only when it has one; then the writes on a path back to its head do too.
/// Without `loops`, every write counts. A jump runs the body of its join point (`jps`) in its place.
fn written_in(
    stmts: &[y::Stmt],
    outer: &HashSet<String>,
    loops: Option<&HashSet<String>>,
    out: &mut HashSet<String>,
    jumps: &mut Jumps,
    outer_jps: &HashMap<String, JpFlow>,
    variants: &HashSet<String>,
) -> bool {
    let mut shadow = outer.clone();
    let mut jps = outer_jps.clone();
    let mut here = HashSet::new();
    let mut leaves = true;
    for s in stmts {
        let mut write = |n: &String| {
            if !shadow.contains(n) {
                here.insert(n.clone());
            }
        };
        let rhs = match &s.kind {
            StmtKind::Assign { place, rhs, .. } => {
                write(&place.root);
                Some(rhs)
            }
            StmtKind::Rhs(rhs) | StmtKind::Let { rhs, .. } => Some(rhs),
            _ => None,
        };
        if let Some(Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. }) = rhs {
            for a in &c.args {
                match a {
                    Arg::Value(Conv::Inout, Atom::Name(n, _), _) => write(n),
                    Arg::Place(p, _) => write(&p.root),
                    _ => {}
                }
            }
        }
        if let StmtKind::Let { pat, .. } = &s.kind {
            pat_binds(pat, &mut shadow);
        }
        let Some(loops) = loops else {
            // A `par` branch sees the bindings of the branches before it, as lowering does.
            let par = matches!(s.kind, StmtKind::Par { .. });
            let mut seen = shadow.clone();
            for (b, pat) in arms(s, false) {
                let mut inner = seen.clone();
                pat.into_iter()
                    .for_each(|p| arm_binds(p, variants, &mut inner));
                written_in(&b.stmts, &inner, None, &mut here, jumps, &jps, variants);
                if par {
                    branch_binds(&b.stmts, &mut seen);
                }
            }
            par_exports(s, &mut shadow);
            continue;
        };
        match &s.kind {
            StmtKind::Ret(_) | StmtKind::Fail(_) | StmtKind::Become(_) | StmtKind::Unreachable => {
                leaves = false;
                break;
            }
            StmtKind::Break { label, .. } | StmtKind::Continue { label } => {
                if loops.contains(label) {
                    let key = (label.clone(), matches!(s.kind, StmtKind::Break { .. }));
                    jumps.entry(key).or_default().extend(here.drain());
                }
                leaves = false;
                break;
            }
            StmtKind::Jp { name, body, .. } => {
                let mut w = HashSet::new();
                let mut nj = HashMap::new();
                let falls = written_in(
                    &body.stmts,
                    &shadow,
                    Some(loops),
                    &mut w,
                    &mut nj,
                    &jps,
                    variants,
                );
                jps.insert(name.clone(), (falls, w, nj));
                continue;
            }
            StmtKind::Jump { name, .. } => {
                let Some((falls, w, nj)) = jps.get(name) else {
                    continue;
                };
                for (l, ws) in nj {
                    let to = jumps.entry(l.clone()).or_default();
                    to.extend(ws.iter().cloned());
                    to.extend(here.iter().cloned());
                }
                here.extend(w.iter().cloned());
                if !falls {
                    leaves = false;
                    break;
                }
                continue;
            }
            _ => {}
        }
        let mut inner = loops.clone();
        let label = match &s.kind {
            StmtKind::Loop { label, .. } => {
                inner.insert(label.clone());
                Some(label)
            }
            _ => None,
        };
        let mut through = !matches!(
            &s.kind,
            StmtKind::If { els: Some(_), .. }
                | StmtKind::If {
                    cond: Atom::Lit(Literal::Bool(true), _),
                    ..
                }
                | StmtKind::ComptimeIf { els: Some(_), .. }
                | StmtKind::Match { .. }
                | StmtKind::With { .. }
                | StmtKind::Deadline { .. }
                | StmtKind::Unsafe(_)
        );
        // A `par` runs every branch, so it falls through only when all of them do.
        let all = matches!(s.kind, StmtKind::Par { .. });
        let mut nested = HashMap::new();
        let mut body = HashSet::new();
        let mut seen = shadow.clone();
        for (b, pat) in arms(s, true) {
            let mut arm = seen.clone();
            pat.into_iter()
                .for_each(|p| arm_binds(p, variants, &mut arm));
            // Branches of a `par` run in order, so a jump out of one follows the earlier ones' writes.
            let prior = if all { body.clone() } else { HashSet::new() };
            let mut own = HashMap::new();
            let falls = written_in(
                &b.stmts,
                &arm,
                Some(&inner),
                &mut body,
                &mut own,
                &jps,
                variants,
            );
            for (k, ws) in own {
                let to: &mut HashSet<String> = nested.entry(k).or_default();
                to.extend(ws);
                to.extend(prior.iter().cloned());
            }
            if all {
                branch_binds(&b.stmts, &mut seen);
            }
            through = if all {
                through && falls
            } else {
                through || falls
            };
            // Past a branch that leaves, a sequential `par` runs no more of them; a pooled one
            // has no jumps to record and does not fall through.
            if all && !falls {
                break;
            }
        }
        // A jump out of `s` follows only the writes before `s`, and, out of a loop, those of
        // the iterations that went back to its head.
        let mut before = here.clone();
        if let Some(l) = label {
            before.extend(nested.remove(&(l.clone(), false)).unwrap_or_default());
            before.extend(body);
            let out = nested.remove(&(l.clone(), true));
            through = out.is_some();
            if let Some(out) = out {
                here.extend(out.into_iter().chain(before.iter().cloned()));
            }
        } else {
            here.extend(body);
        }
        for (k, ws) in nested {
            let to = jumps.entry(k).or_default();
            to.extend(ws);
            to.extend(before.iter().cloned());
        }
        par_exports(s, &mut shadow);
        if !through {
            leaves = false;
            break;
        }
    }
    if leaves || loops.is_none() {
        out.extend(here);
    }
    leaves
}

/// The blocks of `s`, each with the pattern a `match` arm binds in it. With `live`, an `if` on a
/// constant has only the arm it takes, as `while True` lowers to one.
fn arms(s: &y::Stmt, live: bool) -> Vec<(&y::Block, Option<&y::Pat>)> {
    match &s.kind {
        StmtKind::If {
            cond: Atom::Lit(Literal::Bool(c), _),
            then,
            els,
        } if live => {
            if *c {
                vec![(then, None)]
            } else {
                els.iter().map(|b| (b, None)).collect()
            }
        }
        StmtKind::Match { arms, .. } => arms.iter().map(|(p, b)| (b, Some(p))).collect(),
        _ => blocks(s).into_iter().map(|b| (b, None)).collect(),
    }
}

/// The names the `match` pattern `p` binds: Core writes a nullary variant as a bare name too.
fn arm_binds(p: &y::Pat, variants: &HashSet<String>, out: &mut HashSet<String>) {
    let mut own = HashSet::new();
    pat_binds(p, &mut own);
    out.extend(own.into_iter().filter(|n| !variants.contains(n)));
}

/// The names `p` binds.
fn pat_binds(p: &y::Pat, out: &mut HashSet<String>) {
    match p {
        y::Pat::Bind(n) => {
            out.insert(n.clone());
        }
        y::Pat::Ctor { fields, .. } => {
            for (_, p) in fields.iter().flat_map(|(fs, _)| fs) {
                pat_binds(p, out);
            }
        }
        y::Pat::Tuple(ps) | y::Pat::Or(ps) => ps.iter().for_each(|p| pat_binds(p, out)),
        y::Pat::Slice { elems, rest } => {
            elems.iter().for_each(|p| pat_binds(p, out));
            if let Some(Some(n)) = rest {
                out.insert(n.clone());
            }
        }
        y::Pat::Wild | y::Pat::Lit(_) | y::Pat::Range(..) => {}
    }
}

/// A `par` keeps the bindings its branches make, a nested `par`'s included, to the end of the
/// enclosing block.
fn par_exports(s: &y::Stmt, shadow: &mut HashSet<String>) {
    if let StmtKind::Par { blocks, .. } = &s.kind {
        blocks.iter().for_each(|b| branch_binds(&b.stmts, shadow));
    }
}

/// The bindings a `par` branch makes in its own scope: a join point's body is the rest of the
/// branch after a conditional value.
fn branch_binds(stmts: &[y::Stmt], shadow: &mut HashSet<String>) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { pat, .. } => pat_binds(pat, shadow),
            StmtKind::Jp { body, .. } => branch_binds(&body.stmts, shadow),
            _ => par_exports(s, shadow),
        }
    }
}

fn visit(stmts: &[y::Stmt], f: &mut impl FnMut(&y::Stmt)) {
    for s in stmts {
        f(s);
        for b in blocks(s) {
            visit(&b.stmts, f);
        }
    }
}

/// The blocks nested directly in `s`.
fn blocks(s: &y::Stmt) -> Vec<&y::Block> {
    match &s.kind {
        StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
            std::iter::once(then).chain(els).collect()
        }
        StmtKind::Match { arms, .. } => arms.iter().map(|(_, b)| b).collect(),
        StmtKind::Loop { body, .. }
        | StmtKind::Jp { body, .. }
        | StmtKind::With { body, .. }
        | StmtKind::Deadline { body, .. }
        | StmtKind::ComptimeFor { body, .. }
        | StmtKind::Unsafe(body) => vec![body],
        StmtKind::Par { blocks, .. } => blocks.iter().collect(),
        _ => Vec::new(),
    }
}

fn value_atom(env: &Env, a: &Atom) -> Option<Lin> {
    match a {
        Atom::Lit(Literal::Int(s), _) => s.parse().ok().map(Lin::konst),
        Atom::Name(n, _) => env.vals.get(n).cloned(),
        Atom::Lit(..) => None,
    }
}

/// The linear value of an integer right-hand side.
fn value_rhs(prog: &Prog, env: &Env, r: &Rhs) -> Option<Lin> {
    match r {
        Rhs::Atom(a) => value_atom(env, a),
        Rhs::Call(c) => value_call(prog, env, c),
        Rhs::Copy(p) | Rhs::Move(p) if p.projs.is_empty() => env.vals.get(&p.root).cloned(),
        _ => None,
    }
}

fn value_expr(prog: &Prog, env: &Env, e: &y::Expr) -> Option<Lin> {
    match e {
        y::Expr::Atom(a) => value_atom(env, a),
        y::Expr::Call(c) => value_call(prog, env, c),
    }
}

fn value_call(prog: &Prog, env: &Env, c: &y::Call) -> Option<Lin> {
    if c.args.iter().any(|a| matches!(a, Arg::Place(..))) {
        return None;
    }
    let vals: Vec<&Atom> = c
        .args
        .iter()
        .filter_map(|a| match a {
            Arg::Value(_, a, _) => Some(a),
            Arg::Place(..) | Arg::Cap(..) => None,
        })
        .collect();
    let path: Vec<&str> = c.path.iter().map(String::as_str).collect();
    match (path.as_slice(), vals.as_slice()) {
        (["add_checked_i64"], [a, b]) => value_atom(env, a)?.add(&value_atom(env, b)?),
        (["sub_checked_i64"], [a, b]) => value_atom(env, a)?.sub(&value_atom(env, b)?),
        (["mul_checked_i64"], [a, b]) => {
            let (a, b) = (value_atom(env, a)?, value_atom(env, b)?);
            match (a.terms.is_empty(), b.terms.is_empty()) {
                (true, _) => b.scale(a.k),
                (_, true) => a.scale(b.k),
                _ => None,
            }
        }
        (["std", "list", "len"], [Atom::Name(xs, _)]) => {
            env.lists.get(xs).map(|root| Lin::term(len(root)))
        }
        _ => {
            // A generated bound helper: straight-line integer code ending in `ret`.
            let d = prog.fns.get(&c.path.join("."))?;
            if !c.path[0].starts_with("__cost_") {
                return None;
            }
            let mut inner = Env::default();
            for (p, a) in d
                .params
                .iter()
                .filter_map(|p| match p {
                    y::Param::Value { name, .. } => Some(name),
                    y::Param::Cap { .. } => None,
                })
                .zip(&vals)
            {
                if let Some(v) = value_atom(env, a) {
                    inner.vals.insert(p.clone(), v);
                }
                if let Atom::Name(n, _) = a
                    && let Some(root) = env.lists.get(n)
                {
                    inner.lists.insert(p.clone(), root.clone());
                }
            }
            for s in &d.body.as_ref()?.stmts {
                match &s.kind {
                    StmtKind::Let {
                        pat: y::Pat::Bind(n),
                        rhs,
                        ..
                    } => {
                        let v = value_rhs(prog, &inner, rhs)?;
                        inner.vals.insert(n.clone(), v);
                    }
                    StmtKind::Ret(a) => return value_atom(&inner, a),
                    _ => return None,
                }
            }
            None
        }
    }
}

/// The list parameter `r` reads the length of, when it is a plain copy of one.
fn list_alias(env: &Env, r: &Rhs) -> Option<String> {
    match r {
        Rhs::Atom(Atom::Name(n, _)) => env.lists.get(n).cloned(),
        Rhs::Copy(p) | Rhs::Move(p) if p.projs.is_empty() => env.lists.get(&p.root).cloned(),
        _ => None,
    }
}

/// A `requires` comparison of two linear atoms, as constraints `>= 0`; a constraint that
/// overflows is left out, which only weakens what is known.
fn fact(env: &Env, e: &y::Expr) -> Option<Vec<Lin>> {
    let y::Expr::Call(c) = e else { return None };
    let [Arg::Value(_, a, _), Arg::Value(_, b, _)] = c.args.as_slice() else {
        return None;
    };
    let (a, b) = (value_atom(env, a)?, value_atom(env, b)?);
    let one = Lin::konst(1);
    let cs = match c.path.join(".").as_str() {
        "ge_i64" => vec![a.sub(&b)],
        "gt_i64" => vec![a.sub(&b).and_then(|d| d.sub(&one))],
        "le_i64" => vec![b.sub(&a)],
        "lt_i64" => vec![b.sub(&a).and_then(|d| d.sub(&one))],
        "eq_i64" => vec![a.sub(&b), b.sub(&a)],
        _ => return None,
    };
    Some(cs.into_iter().flatten().collect())
}

fn named(ty: &y::Type) -> Option<&y::Named> {
    match ty {
        y::Type::Named(n) => Some(n),
        y::Type::Refined { ty, .. } => named(ty),
        _ => None,
    }
}

fn is_int(ty: &y::Type) -> bool {
    named(ty).is_some_and(|n| n.path == ["i64"])
}

/// A list, or a literal-sized `Array`, which is stored as one (RFC 0206 D2).
fn is_list(ty: &y::Type) -> bool {
    named(ty).is_some_and(|n| n.path == ["List"] || yan_core::array::literal(n).is_some())
}

/// Whether a value of `ty` may be a heap value the interpreter counts (R925): anything but a
/// scalar, `Option`, `Result`, a time value, a tuple or a record or sum of the module. A type
/// parameter may be one.
fn is_heap(prog: &Prog, ty: &y::Type) -> bool {
    let Some(n) = named(ty) else {
        return false;
    };
    const VALUES: [&str; 25] = [
        "i8",
        "i16",
        "i32",
        "i64",
        "i128",
        "u8",
        "u16",
        "u32",
        "u64",
        "u128",
        "f32",
        "f64",
        "bool",
        "char",
        "Unit",
        "Never",
        "Option",
        "Result",
        "Duration",
        "Instant",
        "MonoInstant",
        "PlainDate",
        "PlainTime",
        "PlainDateTime",
        "Period",
    ];
    let name = n.path.join(".");
    !(VALUES.contains(&name.as_str()) || prog.data.contains(&name))
}

fn known_std(name: &str) -> bool {
    crate::stdlib::StdInfo.inserted(name) || crate::stdlib::StdInfo.params(name).is_some()
}
