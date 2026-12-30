//! Where the temporaries of a body drop (5.3): at the end of the statement that made them, not
//! at the end of its block.
//!
//! Yan Core has no expression statements to read that end from, so it is read from the names. A
//! statement goes on while something it made is still read: a name elaboration generates (`_tN`)
//! or the value a join point receives (`_vN`), bound since the temporary, or a projection of one
//! of those. It ends after the last such read. Where that read is the condition of an `if`, the
//! temporaries drop before the branches run: a condition is a `bool`, so no branch reads one.
//!
//! Only a value whose drop can be observed is placed here; when the others are freed cannot be
//! told (R385).

use std::collections::{HashMap, HashSet};

use yan_check::own;
use yan_core::ast::*;
use yan_core::bindings::{children, jump_targets};
use yan_core::reads::names;

use crate::owned::{Key, addr};

/// The temporaries that drop at each point, last made first.
pub(crate) type Ends = HashMap<Key, Vec<Name>>;

/// A name elaboration generates: `_`, letters, digits. `unshadow` may add `_` and digits.
fn generated(n: &str) -> bool {
    let Some(rest) = n.strip_prefix('_') else {
        return false;
    };
    let tail = rest.trim_start_matches(|c: char| c.is_ascii_lowercase());
    tail.len() < rest.len()
        && tail.starts_with(|c: char| c.is_ascii_digit())
        && tail.bytes().all(|b| b.is_ascii_digit() || b == b'_')
}

pub(crate) fn ends(body: &Block, copy: &own::Ctors, obs: &own::Observable) -> Ends {
    let mut reads = HashMap::new();
    for s in &body.stmts {
        names(s, &mut |n| *reads.entry(n.as_str()).or_insert(0) += 1);
    }
    let mut f = Finder {
        copy,
        obs,
        reads,
        ends: Ends::new(),
    };
    f.block(body, &[]);
    f.ends
}

type Jps<'a> = HashMap<&'a str, (&'a [Param], &'a Block)>;

struct Finder<'a> {
    copy: &'a own::Ctors,
    obs: &'a own::Observable,
    /// How often the body reads each name.
    reads: HashMap<&'a str, usize>,
    ends: Ends,
}

/// One path from where a temporary was made.
#[derive(Clone)]
struct Path<'a> {
    /// The statements still to run, innermost block last.
    rest: Vec<&'a [Stmt]>,
    /// The join points declared since the temporary was made. A jump to another leaves its scope.
    jps: Jps<'a>,
    /// What the statement made that can still be read, and how many reads of it are ahead.
    open: HashSet<&'a str>,
    left: usize,
    /// Where the statement ends if nothing further reads what it made.
    end: Option<Key>,
}

impl<'a> Finder<'a> {
    fn block(&mut self, b: &'a Block, params: &'a [Param]) {
        for p in params {
            if let Param::Value {
                conv: Conv::Sink,
                name,
                ty,
                ..
            } = p
                && self.placed(name, ty)
            {
                self.place(name, &b.stmts, Key::Enter(addr(b)));
            }
        }
        for (i, s) in b.stmts.iter().enumerate() {
            match &s.kind {
                StmtKind::Let { pat, ty, rhs, .. } if !matches!(rhs, Rhs::Proj(_)) => {
                    for (n, t) in yan_check::owned_binders(self.copy, pat, ty) {
                        if self.placed(n, t) {
                            self.place(n, &b.stmts[i + 1..], Key::Ended(addr(s)));
                        }
                    }
                }
                _ => {}
            }
            match &s.kind {
                StmtKind::Jp { params, body, .. } => self.block(body, params),
                StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                    if let Rhs::Closure(c) = rhs {
                        self.block(&c.body, &[]);
                    }
                }
                _ => children(s).into_iter().for_each(|b| self.block(b, &[])),
            }
        }
    }

    fn placed(&self, n: &str, t: &Type) -> bool {
        generated(n) && !self.copy.is_copy(t) && self.obs.of(t)
    }

    /// Finds where the temporary `t`, made at `made`, drops on each path through `rest`.
    fn place(&mut self, t: &'a Name, rest: &'a [Stmt], made: Key) {
        let mut paths = vec![Path {
            rest: vec![rest],
            jps: Jps::new(),
            open: HashSet::new(),
            left: 0,
            end: Some(made),
        }];
        self.open(&mut paths[0], t);
        let mut entered = HashSet::new();
        while let Some(p) = paths.pop() {
            if let Some(k) = self.follow(p, &mut paths, &mut entered) {
                let at = self.ends.entry(k).or_default();
                if !at.contains(t) {
                    at.insert(0, t.clone());
                }
            }
        }
    }

    fn open(&self, p: &mut Path<'a>, n: &'a str) {
        if p.open.insert(n) {
            p.left += self.reads.get(n).copied().unwrap_or(0);
        }
    }

    /// Runs `p` to the end of the statement, adding the paths that part from it to `paths`.
    fn follow(
        &self,
        mut p: Path<'a>,
        paths: &mut Vec<Path<'a>>,
        entered: &mut HashSet<&'a str>,
    ) -> Option<Key> {
        while p.left > 0 {
            let Some(top) = p.rest.last_mut() else { break };
            let Some((s, tail)) = top.split_first() else {
                p.rest.pop();
                continue;
            };
            *top = tail;
            if let StmtKind::Jp { name, params, body } = &s.kind {
                p.jps.insert(name, (params, body));
                continue;
            }
            let mut read = 0;
            names(s, &mut |n| read += usize::from(p.open.contains(n.as_str())));
            p.left = p.left.saturating_sub(read);
            let decides = match &s.kind {
                StmtKind::If {
                    cond: Atom::Name(c, _),
                    ..
                } => read == 1 && p.open.contains(c.as_str()),
                _ => false,
            };
            if decides {
                p.end = Some(Key::Before(addr(s)));
                if p.left == 0 {
                    break;
                }
            } else if read > 0 {
                p.end = Some(Key::Ended(addr(s)));
            }
            self.bind(s, &mut p);
            let targets: Vec<&str> = (jump_targets(s).into_iter())
                .filter(|t| p.jps.contains_key(t))
                .collect();
            let parts = !targets.is_empty();
            for t in targets {
                let (&name, &(params, body)) = p.jps.get_key_value(t).expect("filtered");
                if !entered.insert(name) {
                    continue;
                }
                let mut q = p.clone();
                q.rest.push(&body.stmts);
                if q.end == Some(Key::Ended(addr(s))) && !completes(body, &q.jps, 0) {
                    q.end = Some(Key::Enter(addr(body)));
                }
                for v in params {
                    if let Param::Value { name, .. } = v
                        && generated(name)
                    {
                        self.open(&mut q, name);
                    }
                }
                paths.push(q);
            }
            if !stmt_completes(s, &Jps::new(), 0) {
                // An exit drops what it still owns, and a path into a join point is its own.
                return p.end.filter(|k| !parts && *k != Key::Ended(addr(s)));
            }
        }
        p.end
    }

    /// What `s` makes for the rest of its statement: generated names, and projections of them.
    fn bind(&self, s: &'a Stmt, p: &mut Path<'a>) {
        if let StmtKind::Let { pat, rhs, .. } = &s.kind {
            let view = matches!(rhs, Rhs::Proj(x) if p.open.contains(x.root.as_str()));
            bound(pat, &mut |n| {
                if view || generated(n) {
                    self.open(p, n);
                }
            });
        }
    }
}

fn bound<'a>(p: &'a Pat, f: &mut dyn FnMut(&'a Name)) {
    match p {
        Pat::Bind(n) => f(n),
        Pat::Tuple(ps) => ps.iter().for_each(|p| bound(p, f)),
        _ => {}
    }
}

/// Whether control can reach the end of `b`. `depth` bounds the chain of join points followed.
fn completes(b: &Block, jps: &Jps, depth: usize) -> bool {
    let mut jps = jps.clone();
    for s in &b.stmts {
        if let StmtKind::Jp { name, params, body } = &s.kind {
            jps.insert(name, (params, body));
        }
    }
    b.stmts.iter().all(|s| stmt_completes(s, &jps, depth))
}

fn stmt_completes(s: &Stmt, jps: &Jps, depth: usize) -> bool {
    match &s.kind {
        StmtKind::Ret(_)
        | StmtKind::Fail(_)
        | StmtKind::Become(_)
        | StmtKind::Break { .. }
        | StmtKind::Continue { .. }
        | StmtKind::Unreachable => false,
        StmtKind::Jump { name, .. } => match jps.get(name.as_str()) {
            Some((_, body)) if depth < 64 => completes(body, jps, depth + 1),
            _ => false,
        },
        StmtKind::If { then, els, .. } => {
            els.as_ref().is_none_or(|e| completes(e, jps, depth)) || completes(then, jps, depth)
        }
        StmtKind::Match { arms, .. } => arms.iter().any(|(_, b)| completes(b, jps, depth)),
        StmtKind::Unsafe(b)
        | StmtKind::With { body: b, .. }
        | StmtKind::Deadline { body: b, .. } => completes(b, jps, depth),
        _ => true,
    }
}
