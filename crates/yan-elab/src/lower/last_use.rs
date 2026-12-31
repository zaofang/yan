//! Last use of a local on the control-flow graph (RFC 0054 stage 2). E413 and the choice of
//! `move` or `copy` ask whether a read is followed, on some path, by another read of the same
//! name before it is reassigned. Loop back edges are ordinary edges, so a read inside a loop is
//! followed by every read reachable around it. The branches of a `par` block are laid out in
//! source order, but a branch may run after a later sibling or at once with it (9.2), so a read
//! in one branch is also followed by every read of the name in its siblings (#4239).

use std::collections::{HashMap, HashSet};

use yan_diag::Span;
use yan_flow::{Binding, Cfg, Event, Node, Point, Site};
use yan_hir as j;

use super::blocks::bound_fallback_blocks;
use super::{is_hole, stmt_exprs, sub_blocks, walk};

pub(super) struct LastUse {
    cfg: Cfg,
    names: HashMap<String, Binding>,
    /// The reads of names their own expression binds, `e` in `else e -> e` and a lambda's or a
    /// comprehension's, by where each starts: the binding is not the one [`Self::names`] holds.
    inner: HashMap<(u32, u32), Binding>,
    /// The point after each read, keyed by where the read starts.
    after: HashMap<(u32, u32), Point>,
    /// Each read's span; a read's site is its index, so sites follow source order.
    spans: Vec<Span>,
    /// Names read anywhere, for W812.
    read: HashSet<String>,
    /// The `par` branches each point keyed in `after` is in; a point in no branch has no entry.
    par_of: HashMap<(u32, u32), Branches>,
    /// The reads inside `par` branches: binding, site and branches.
    par_reads: Vec<(Binding, Site, Branches)>,
}

/// The `par` branches a point is in, outermost first: each block's number and the branch's
/// index.
type Branches = Vec<(usize, usize)>;

/// Two `par` branch stacks name different branches of one block.
fn siblings(a: &[(usize, usize)], b: &[(usize, usize)]) -> bool {
    a.iter()
        .any(|&(p, x)| b.iter().any(|&(q, y)| p == q && x != y))
}

impl LastUse {
    /// `contracts` are the function's: each `post` that runs (not ghost) reads its names, outside
    /// `old(...)`, at every return (8.4, R1459), so a value it reads must not be moved before.
    pub(super) fn new(
        stmts: &[j::Stmt],
        contracts: &[j::Contract],
        ghosts: &[(usize, String)],
    ) -> Self {
        let (mut spans, mut read) = (Vec::new(), HashSet::new());
        collect(stmts, &mut spans, &mut read);
        let posts = run_posts(contracts, ghosts);
        let mut post_reads = Vec::new();
        for e in &posts {
            post_reads_of(e, &mut post_reads);
        }
        spans.extend(post_reads.iter().map(|(_, sp)| *sp));
        spans.sort_by_key(|s| (s.line, s.col));
        let mut cfg = Cfg::new();
        let cur = cfg.node();
        let exit = cfg.node();
        let ret = cfg.node();
        let mut b = Build {
            cfg,
            cur,
            exit,
            ret,
            names: HashMap::new(),
            inner: HashMap::new(),
            bindings: 0,
            after: HashMap::new(),
            spans: &spans,
            loops: Vec::new(),
            par: Vec::new(),
            pars: 0,
            par_of: HashMap::new(),
            par_reads: Vec::new(),
        };
        b.stmts(stmts);
        b.jump(Some(b.ret));
        b.cur = b.ret;
        let free = |(name, at)| Read {
            name,
            at,
            binder: None,
        };
        b.read_all(post_reads.into_iter().map(free).collect());
        let (cfg, names, after, par_of, par_reads) =
            (b.cfg, b.names, b.after, b.par_of, b.par_reads);
        Self {
            cfg,
            names,
            inner: b.inner,
            after,
            spans,
            read,
            par_of,
            par_reads,
        }
    }

    pub(super) fn is_read(&self, n: &str) -> bool {
        self.read.contains(n)
    }

    /// A read the lowering resolves itself, such as a narrowed optional.
    pub(super) fn mark_read(&mut self, n: &str) {
        self.read.insert(n.to_owned());
    }

    /// The first read of `n` reachable from the read that starts at `at`, or from the end of
    /// the assignment whose plain name target starts there, before `n` is reassigned; else a
    /// read of `n` in a sibling of a `par` branch `at` is in.
    pub(super) fn next_use(&self, n: &str, at: Span) -> Option<Span> {
        let key = (at.line, at.col);
        let b = *self.inner.get(&key).or_else(|| self.names.get(n))?;
        let p = *self.after.get(&key)?;
        let here = self.par_of.get(&key).map_or(&[][..], Vec::as_slice);
        let sibling = || {
            (self.par_reads.iter())
                .find(|(x, _, par)| *x == b && siblings(here, par))
                .map(|&(_, s, _)| s)
        };
        self.cfg
            .next_use(b, p)
            .or_else(sibling)
            .map(|Site(i)| self.spans[i as usize])
    }
}

/// A plain name an expression reads.
struct Read<'e> {
    name: &'e str,
    at: Span,
    /// The name that binds it, when a lambda, a comprehension or an `else e -> ...` of the same
    /// expression does. Two of one text are two bindings (#5076).
    binder: Option<*const u8>,
}

/// Plain-name reads of a statement, outside its blocks and outside assignment targets.
fn reads(s: &j::Stmt) -> Vec<Read<'_>> {
    let exprs = match &s.kind {
        j::StmtKind::Assign { target, value, .. } => {
            let mut v: Vec<&j::Expr> = match &target.kind {
                j::ExprKind::Name(_) => Vec::new(),
                j::ExprKind::Tuple(ts) => ts
                    .iter()
                    .filter(|t| !matches!(t.kind, j::ExprKind::Name(_)))
                    .collect(),
                _ => vec![target],
            };
            v.push(value);
            v
        }
        _ => stmt_exprs(s),
    };
    let mut out = Vec::new();
    for e in exprs {
        expr_reads(e, &mut out);
    }
    out
}

fn expr_reads<'e>(e: &'e j::Expr, out: &mut Vec<Read<'e>>) {
    super::subexprs::walk_scoped(e, &mut Vec::new(), &mut |x, bound| {
        if let j::ExprKind::Name(name) = &x.kind {
            let binder = bound.iter().rev().find(|b| *b == name);
            out.push(Read {
                name,
                at: x.span,
                binder: binder.map(|b| b.as_ptr()),
            });
        }
    });
}

/// What `post` `e` reads at a return: its free names but the result `out`, outside `old(...)`,
/// which reads its argument on entry.
fn post_reads_of<'e>(e: &'e j::Expr, out: &mut Vec<(&'e str, Span)>) {
    let mut entry = Vec::new();
    walk(e, &mut |x| {
        if let j::ExprKind::Call(f, _) = &x.kind
            && matches!(&f.kind, j::ExprKind::Name(o) if o == "old")
        {
            walk(x, &mut |y| entry.push(y.span));
        }
    });
    super::subexprs::walk_scoped(e, &mut Vec::new(), &mut |x, bound| {
        if let j::ExprKind::Name(n) = &x.kind
            && n != "out"
            && !bound.contains(&n.as_str())
            && !entry.contains(&x.span)
        {
            out.push((n, x.span));
        }
    });
}

/// The `post` clauses that run.
fn run_posts(contracts: &[j::Contract], ghosts: &[(usize, String)]) -> Vec<j::Expr> {
    let ghost = |n: &str| ghosts.iter().any(|(_, g)| g == n);
    let ghostly = |e: &j::Expr| {
        let mut hit = false;
        walk(e, &mut |x| {
            hit |= matches!(&x.kind, j::ExprKind::Name(n) if ghost(n))
        });
        hit
    };
    contracts
        .iter()
        .filter_map(|c| match c {
            j::Contract::Post(e) if !ghostly(e) => Some(e.clone()),
            _ => None,
        })
        .collect()
}

fn collect(stmts: &[j::Stmt], spans: &mut Vec<Span>, names: &mut HashSet<String>) {
    for s in stmts {
        for r in reads(s) {
            spans.push(r.at);
            names.insert(r.name.to_owned());
        }
        for b in sub_blocks(s) {
            collect(b, spans, names);
        }
    }
}

/// Names a plain or tuple assignment target binds.
fn targets(target: &j::Expr) -> Vec<&str> {
    match &target.kind {
        j::ExprKind::Name(n) => vec![n],
        j::ExprKind::Tuple(ts) => ts
            .iter()
            .filter_map(|t| match &t.kind {
                j::ExprKind::Name(n) => Some(n.as_str()),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// The spans of the plain names a target assigns.
fn name_targets(target: &j::Expr) -> Vec<Span> {
    match &target.kind {
        j::ExprKind::Name(_) => vec![target.span],
        j::ExprKind::Tuple(ts) => ts.iter().flat_map(name_targets).collect(),
        _ => Vec::new(),
    }
}

struct Loop<'a> {
    label: Option<&'a str>,
    head: Node,
    exit: Node,
}

struct Build<'a> {
    cfg: Cfg,
    cur: Node,
    exit: Node,
    /// Where a normal return goes: a `post` reads its names here.
    ret: Node,
    names: HashMap<String, Binding>,
    inner: HashMap<(u32, u32), Binding>,
    bindings: u32,
    after: HashMap<(u32, u32), Point>,
    spans: &'a [Span],
    loops: Vec<Loop<'a>>,
    /// The `par` branches the walk is in, and how many `par` blocks it has entered.
    par: Branches,
    pars: usize,
    par_of: HashMap<(u32, u32), Branches>,
    par_reads: Vec<(Binding, Site, Branches)>,
}

impl<'a> Build<'a> {
    fn fresh(&mut self) -> Binding {
        self.bindings += 1;
        Binding(self.bindings)
    }

    fn binding(&mut self, n: &str) -> Binding {
        if let Some(b) = self.names.get(n) {
            return *b;
        }
        let b = self.fresh();
        self.names.insert(n.to_owned(), b);
        b
    }

    fn read_all(&mut self, mut rs: Vec<Read<'_>>) {
        rs.sort_by_key(|r| (r.at.line, r.at.col));
        let mut inner: HashMap<*const u8, Binding> = HashMap::new();
        for Read { name, at, binder } in rs {
            let binding = match binder {
                None => self.binding(name),
                // Bound anew each time the expression runs.
                Some(b) => *inner.entry(b).or_insert_with(|| {
                    let binding = self.fresh();
                    let owned = false;
                    self.cfg.push(self.cur, Event::Def { binding, owned });
                    binding
                }),
            };
            if binder.is_some() {
                self.inner.insert((at.line, at.col), binding);
            }
            let site = self
                .spans
                .binary_search_by_key(&(at.line, at.col), |s| (s.line, s.col))
                .expect("collected");
            let site = Site(site as u32);
            let p = self.cfg.push(self.cur, Event::Use { binding, site });
            self.after.insert((at.line, at.col), p);
            if !self.par.is_empty() {
                self.par_of.insert((at.line, at.col), self.par.clone());
                self.par_reads.push((binding, site, self.par.clone()));
            }
        }
    }

    fn expr(&mut self, e: &'a j::Expr) {
        let mut rs = Vec::new();
        expr_reads(e, &mut rs);
        self.read_all(rs);
        self.fallbacks(e);
    }

    /// A statement's reads, then a path into each block-form fallback in it (#3175).
    fn reads(&mut self, s: &'a j::Stmt) {
        self.read_all(reads(s));
        for e in stmt_exprs(s) {
            self.fallbacks(e);
        }
    }

    /// A block-form fallback is a path that leaves the statement: its block ends by exiting.
    fn fallbacks(&mut self, e: &'a j::Expr) {
        for (binder, b) in bound_fallback_blocks(e) {
            let from = self.cur;
            self.cur = self.branch(from);
            if let Some(n) = binder {
                self.def(n);
            }
            self.stmts(b);
            self.cur = self.branch(from);
        }
    }

    fn def(&mut self, n: &str) {
        let binding = self.binding(n);
        self.cfg.push(
            self.cur,
            Event::Def {
                binding,
                owned: false,
            },
        );
    }

    /// The names pattern `p` binds: a read after them is of the new binding. A name that turns out
    /// to be a variant or a constant is not a local, so its entry is never asked for.
    fn binders(&mut self, p: &j::Pat) {
        match p {
            j::Pat::Wild | j::Pat::Lit(_) => {}
            j::Pat::Path { path, args: None } => {
                if let [n] = path.as_slice() {
                    self.def(n);
                }
            }
            j::Pat::Path {
                args: Some(args), ..
            } => args.iter().for_each(|(_, p)| self.binders(p)),
            j::Pat::Tuple(ps) => ps.iter().for_each(|p| self.binders(p)),
            j::Pat::As(p, n) => {
                self.binders(p);
                self.def(n);
            }
        }
    }

    /// A node entered from the current one.
    fn branch(&mut self, from: Node) -> Node {
        let n = self.cfg.node();
        self.cfg.edge(from, n);
        n
    }

    /// Control leaves for `to`; what follows is unreachable until a join.
    fn jump(&mut self, to: Option<Node>) {
        if let Some(to) = to {
            self.cfg.edge(self.cur, to);
        }
        self.cur = self.cfg.node();
    }

    fn target(&self, label: Option<&str>) -> Option<&Loop<'a>> {
        match label {
            None => self.loops.last(),
            Some(l) => self.loops.iter().rev().find(|lp| lp.label == Some(l)),
        }
    }

    fn arms(&mut self, from: Node, arms: &[&'a [j::Stmt]], join: Node) {
        for b in arms {
            self.cur = self.branch(from);
            self.stmts(b);
            self.cfg.edge(self.cur, join);
        }
    }

    /// `targets` are bound at the head of each iteration.
    fn looped(&mut self, label: Option<&'a str>, targets: &[String], body: &'a [j::Stmt]) {
        let head = self.branch(self.cur);
        let exit = self.branch(head);
        self.cur = self.branch(head);
        for t in targets {
            self.def(t);
        }
        self.loops.push(Loop { label, head, exit });
        self.stmts(body);
        self.loops.pop();
        self.cfg.edge(self.cur, head);
        self.cur = exit;
    }

    fn stmts(&mut self, stmts: &'a [j::Stmt]) {
        for s in stmts {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &'a j::Stmt) {
        use j::StmtKind as K;
        match &s.kind {
            K::If { arms, els } => {
                let join = self.cfg.node();
                for (c, b) in arms {
                    self.expr(c);
                    let from = self.cur;
                    self.arms(from, &[&b.stmts], join);
                    self.cur = self.branch(from);
                }
                if let Some(b) = els {
                    self.stmts(&b.stmts);
                }
                self.cfg.edge(self.cur, join);
                self.cur = join;
            }
            K::StageIf { cond, then, els } => {
                self.expr(cond);
                let (from, join) = (self.cur, self.cfg.node());
                let empty: &[j::Stmt] = &[];
                self.arms(from, &[then, els.as_deref().unwrap_or(empty)], join);
                self.cur = join;
            }
            K::Match { scrutinee, cases } if cases.iter().any(|c| c.guard.is_some()) => {
                // Cases are tried in turn, as for `if`/`elif`: a guard is read once its
                // pattern matches, and a case whose guard fails goes on to the next (#2844).
                self.expr(scrutinee);
                let join = self.cfg.node();
                for c in cases {
                    self.cur = self.branch(self.cur);
                    self.binders(&c.pat);
                    if let Some(g) = &c.guard {
                        self.expr(g);
                    }
                    let from = self.cur;
                    self.arms(from, &[&c.body.stmts], join);
                    self.cur = self.branch(from);
                }
                self.cfg.edge(self.cur, join);
                self.cur = join;
            }
            K::Match { scrutinee, cases } => {
                self.expr(scrutinee);
                let (from, join) = (self.cur, self.cfg.node());
                for c in cases {
                    self.cur = self.branch(from);
                    self.binders(&c.pat);
                    self.stmts(&c.body.stmts);
                    self.cfg.edge(self.cur, join);
                }
                self.cur = join;
            }
            K::While {
                label, cond, body, ..
            } => {
                let head = self.branch(self.cur);
                self.cur = head;
                self.expr(cond);
                let exit = self.branch(self.cur);
                self.cur = self.branch(self.cur);
                self.loops.push(Loop {
                    label: label.as_deref(),
                    head,
                    exit,
                });
                self.stmts(body);
                self.loops.pop();
                self.cfg.edge(self.cur, head);
                self.cur = exit;
            }
            K::For {
                label,
                target,
                iter,
                body,
                ..
            } => {
                self.expr(iter);
                self.looped(label.as_deref(), target, body);
            }
            K::StageFor { target, iter, body } => {
                self.expr(iter);
                self.looped(None, std::slice::from_ref(target), body);
            }
            K::Par { body, limit, .. } => match body {
                j::ParBody::Block(b) => {
                    let id = self.pars;
                    self.pars += 1;
                    for (i, s) in b.iter().enumerate() {
                        self.par.push((id, i));
                        self.stmt(s);
                        self.par.pop();
                    }
                }
                j::ParBody::For {
                    target, iter, body, ..
                } => {
                    // A streaming `par for`'s `limit:` is read before its iterable (RFC 0145 D4).
                    if let Some(l) = limit {
                        self.expr(l);
                    }
                    self.expr(iter);
                    self.looped(None, target, body);
                }
            },
            K::With { kind, body } => {
                self.reads(s);
                if let j::WithKind::Bind(n, _) = kind {
                    self.def(n);
                }
                self.stmts(&body.stmts);
            }
            K::Unsafe(b) => self.stmts(b),
            K::Assign { target, .. } | K::AugAssign { target, .. } => {
                self.reads(s);
                // The point after the statement's reads, keyed by where a plain name target
                // starts, which is no read: the place a view of the old value is used again
                // from (E402, #3005).
                for t in name_targets(target) {
                    let p = self.cfg.end(self.cur);
                    self.after.entry((t.line, t.col)).or_insert(p);
                    if !self.par.is_empty() {
                        (self.par_of.entry((t.line, t.col))).or_insert_with(|| self.par.clone());
                    }
                }
                for n in targets(target) {
                    self.def(n);
                }
            }
            K::Bind { target, .. } | K::Ghost { name: target, .. } => {
                self.reads(s);
                self.def(target);
            }
            K::Return(_) => {
                self.reads(s);
                self.jump(Some(self.ret));
            }
            K::Fail(_) | K::Become(_) | K::Unreachable => {
                self.reads(s);
                self.jump(Some(self.exit));
            }
            K::Expr(_) if is_hole(s) => self.jump(Some(self.ret)),
            K::Break | K::BreakTo(_) | K::Continue | K::ContinueTo(_) => {
                let (label, cont) = match &s.kind {
                    K::BreakTo(l) => (Some(l.as_str()), false),
                    K::ContinueTo(l) => (Some(l.as_str()), true),
                    K::Continue => (None, true),
                    _ => (None, false),
                };
                let to = self
                    .target(label)
                    .map(|l| if cont { l.head } else { l.exit });
                self.jump(to);
            }
            _ => self.reads(s),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{Options, elaborate};

    fn diags(src: &str) -> Vec<(String, u32)> {
        let (m, d) = yan_yag::parse("t.yag", src, false);
        assert!(d.is_empty(), "{d:?}");
        let (_, d) =
            elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("elaborates");
        d.into_iter().map(|d| (d.code, d.span.line)).collect()
    }

    fn yn_diags(src: &str) -> Vec<(String, u32)> {
        let (ast, d) = yan_yn::parse("t.yn", src);
        assert!(d.is_empty(), "{d:?}");
        let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
        assert!(d.is_empty(), "{d:?}");
        let opts = Options {
            yn: true,
            ..Options::default()
        };
        let (_, d) = elaborate("t.yn", src, &h, opts).expect("elaborates");
        d.into_iter().map(|d| (d.code, d.span.line)).collect()
    }

    /// A parameter read only in a fallback block is read (#3175); an unread one is still W812.
    #[test]
    fn a_read_in_a_fallback_block_counts() {
        let src = "g() -> int? = None\n\nf(n: int, unused: int) -> int =\n  let x = g() else\n    return n\n  x\n";
        assert_eq!(yn_diags(src), [("W812".to_owned(), 3)]);
    }

    /// A parameter read only in a `match` guard is read (#2844); an unread one is still W812.
    #[test]
    fn a_read_in_a_match_guard_counts() {
        let src = "type Light = Red() | Amber()\n\ndef wait(l: Light, slow: bool, unused: int) -> int:\n    match l:\n        case Red() if slow:\n            return 60\n        case Red():\n            return 30\n        case Amber():\n            return 5\n";
        assert_eq!(diags(src), [("W812".to_owned(), 3)]);
    }

    /// A pattern binds its names anew, so a read in a later `match` is not of the earlier binding.
    #[test]
    fn a_case_binds_its_names_anew() {
        for guard in ["", " if len(f) > 0"] {
            let src = format!(
                "eat(take f: List[int]) -> int = len(f)\n\nmain() uses io =\n  match Some([1])\n    None -> io.print(\"none\")\n    Some(f){guard} -> io.print(\"\\(eat(f))\")\n    Some(_) -> io.print(\"empty\")\n  match Some([2])\n    None -> io.print(\"none\")\n    Some(f) -> io.print(\"\\(f)\")\n"
            );
            let src = match guard {
                "" => src.replace("    Some(_) -> io.print(\"empty\")\n", ""),
                _ => src,
            };
            assert_eq!(yn_diags(&src), [], "{src}");
        }
    }

    /// A `post` reads its names at each return (R1461): moving one before is E413, moving
    /// another parameter is not.
    #[test]
    fn a_post_reads_at_each_return() {
        let head = "def sink(take s: str) -> int:\n    return s.char_count()\n\n";
        let moved = format!(
            "{head}def f(take s: str, n: int) -> int:\n    post s.char_count() == n\n    return sink(s)\n"
        );
        assert_eq!(diags(&moved), [("E413".to_owned(), 6)]);
        let other = format!(
            "{head}def f(take s: str, n: int) -> int:\n    post out >= n\n    return sink(s)\n"
        );
        assert_eq!(diags(&other), []);
    }

    /// A read in a sibling `par` branch follows a branch's move whatever their order (#4239):
    /// the move is E413, as when the sibling comes later; a branch's own earlier read, and
    /// reads in two branches, are not.
    #[test]
    fn a_read_in_a_sibling_par_branch_follows_a_move() {
        let head = "def eat(take xs: list[int]) -> int:\n    return len(xs)\n\n\
                    def look(xs: list[int]) -> int:\n    return len(xs)\n\n\
                    def f(take xs: list[int], take ys: list[int]) -> int:\n    r = 0\n    q = 0\n    par:\n";
        let f = |arms: &str| diags(&format!("{head}{arms}    return r + q + len(ys)\n"));
        assert_eq!(
            f("        r = look(xs)\n        q = eat(xs)\n"),
            [("E413".to_owned(), 12)]
        );
        assert_eq!(
            f("        q = eat(xs)\n        r = look(xs)\n"),
            [("E413".to_owned(), 11)]
        );
        let own =
            "        if len(xs) > 0:\n            q = eat(xs)\n        r = look(ys) + look(ys)\n";
        assert_eq!(f(own), []);
        assert_eq!(
            f("        r = look(ys)\n        q = look(ys) + eat(xs)\n"),
            []
        );
    }

    /// A name the `post` binds, the result `out` and a name under `old(...)` are not the body's
    /// names, so moving a body value of the same name before the return is no E413.
    #[test]
    fn a_post_reads_only_its_free_names() {
        let head = "def sink(take s: str) -> int:\n    return s.char_count()\n\n\
                    def keep(take s: str) -> str:\n    return s\n\n";
        let bound = format!(
            "{head}def f(take s: str) -> int:\n    post len([s for s in [1]]) == 1\n    return sink(s)\n"
        );
        assert_eq!(diags(&bound), []);
        let result = format!(
            "{head}def f(n: int) -> str:\n    post out.char_count() >= n\n    out = \"x\".upper()\n    return keep(out)\n"
        );
        assert_eq!(diags(&result), []);
        let entry = format!(
            "{head}def f(var s: str) -> int:\n    post old(s).char_count() >= 0\n    old_s = \"x\".upper()\n    return sink(old_s)\n"
        );
        assert_eq!(diags(&entry), []);
    }

    /// Each `else e -> e` binds an `e` of its own, anew each time it runs (#5076). A name read
    /// twice under one binder is still used again.
    #[test]
    fn a_name_an_expression_binds_is_its_own() {
        let src = "def f(n: int) -> str fail str:\n\
                   \x20   fail f\"x{n}\"\n\n\
                   def g(n: int) -> str:\n\
                   \x20   a = f(1) else e -> e\n\
                   \x20   b = f(2) else e -> e\n\
                   \x20   for i in range(n):\n\
                   \x20       b = f(i) else e -> e\n\
                   \x20   return a + b\n";
        assert_eq!(diags(src), []);
        let twice = "def f(n: int) -> list[str] fail str:\n\
                     \x20   fail f\"x{n}\"\n\n\
                     def g(n: int) -> list[str]:\n\
                     \x20   return f(n) else e -> [e, e]\n";
        assert_eq!(diags(twice), [("E413".to_owned(), 5)]);
        let block = "f(n: int) -> str fail str =\n  fail \"x\\(n)\"\n\n\
                     g(n: int) -> str =\n\
                     \x20 let a = f(n) else e ->\n\
                     \x20   return e\n\
                     \x20 let b = f(2) else e -> e\n\
                     \x20 a + b\n";
        assert_eq!(yn_diags(block), []);
    }
}
