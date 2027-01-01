//! `m[k] += v` and `m[k.copy()] = v` copy the key for `std.dict.insert`, which keeps it only where the dict has none
//! such. That copy is not made when nothing else reads it and the key is still there at the insert: the insert then
//! reads the key itself, and copies it when it adds an entry (#5174).
//!
//! `m[text.slice_exact(a, b)] += v` makes its key only to look for it. Where nothing else reads that slice, the dict is
//! asked for the part of `text` itself, and the slice is made when an entry is added.

use yan_core::bindings::children;
use yan_core::reads::names;

use super::*;

/// What a function's names tell of keys that need not be made. A name stands in it for as long as it is in scope: a block
/// beside this one may give the same name to another value.
#[derive(Clone, Default)]
pub(super) struct Keys {
    /// The copies that are not made, each with its key.
    pub(super) lent: HashMap<y::Name, Lent>,
    /// The slices that need not be made.
    slices: HashSet<y::Name>,
    /// The slices that are not made, each with its bytes and its ends.
    pub(super) parts: HashMap<y::Name, [Operand; 3]>,
    /// The names of values of their own: parameters, and what a `let` binds to a value that it was given. The name of a
    /// part of a value is none, as a change of its owner frees what it reads.
    pub(super) held: HashSet<y::Name>,
}

/// A copy of `key` that only an insert reads.
#[derive(Clone)]
pub(super) struct Lent {
    pub(super) key: y::Name,
    /// Nothing runs between the copy and the insert that could change or free a value.
    still: bool,
}

impl Fn<'_, '_> {
    /// Notes what `b` need not make. Where a program has pointers to its values, any call may write to a key.
    pub(super) fn scan_keys(&mut self, b: &y::Block) {
        if !self.mono.borrow().points {
            self.keys.lent.extend(of(b));
            self.keys.slices.extend(parts(b));
        }
    }

    /// `let n: ty = rhs`: whether it is the copy of a key that stays as it is until the insert, so that none is made.
    pub(super) fn lends(&mut self, n: &y::Name, ty: &y::Type) -> bool {
        let Some(l) = self.keys.lent.get(n) else {
            return false;
        };
        let stays = self.keys.held.contains(&l.key) && !self.by_ref.contains(&l.key);
        let yes = (l.still || stays) && self.tys.get(&l.key).is_some_and(|t| *t == ty);
        if !yes {
            self.keys.lent.remove(n);
        }
        yes
    }

    /// Notes whether `let n = rhs` gave `n` a value of its own.
    pub(super) fn owns(&mut self, n: &y::Name, rhs: &y::Rhs) {
        use y::Rhs as R;
        let own = matches!(
            rhs,
            R::Atom(y::Atom::Lit(..)) | R::Call(_) | R::Propagate { .. } | R::Ctor(_) | R::Copy(_)
        );
        if own && !self.keys.lent.contains_key(n) {
            self.keys.held.insert(n.clone());
        } else {
            self.keys.held.remove(n);
        }
    }

    /// Whether the slice `n` of `text` need not be made.
    pub(super) fn unmade(&self, n: &y::Name, text: &y::Atom) -> bool {
        self.keys.slices.contains(n)
            && matches!(text, y::Atom::Name(t, _)
                if self.keys.held.contains(t) && !self.by_ref.contains(t))
    }
}

/// The names that `b` binds to such copies.
fn of(b: &y::Block) -> HashMap<y::Name, Lent> {
    let mut reads: HashMap<&str, usize> = HashMap::new();
    for s in &b.stmts {
        names(s, &mut |n| *reads.entry(n.as_str()).or_default() += 1);
    }
    let mut out = HashMap::new();
    for (i, s) in b.stmts.iter().enumerate() {
        let Some((n, key)) = copied(s) else { continue };
        if reads.get(n.as_str()) != Some(&1) {
            continue;
        }
        let mut still = true;
        for s in &b.stmts[i + 1..] {
            if inserted(s) == Some(n) {
                let key = key.clone();
                out.insert(n.clone(), Lent { key, still });
            } else if straight(s) && !mentions(s, key) {
                still &= computes(s);
                continue;
            }
            break;
        }
    }
    out
}

/// Whether `s` only names a value that it reads, makes or computes from numbers.
fn computes(s: &y::Stmt) -> bool {
    use y::Rhs as R;
    let y::StmtKind::Let { rhs, .. } = &s.kind else {
        return false;
    };
    match rhs {
        R::Atom(_) | R::Ctor(_) | R::Proj(_) | R::Copy(_) => true,
        R::Call(c) => matches!(&c.path[..], [op] if scalar(op).is_some()),
        _ => false,
    }
}

/// The names that `b` binds to slices of `bytes` that only look for an entry.
fn parts(b: &y::Block) -> HashSet<y::Name> {
    let mut out = HashSet::new();
    for (i, s) in b.stmts.iter().enumerate() {
        let Some((n, [of @ .., _, _])) = sliced(s) else {
            continue;
        };
        let rest = &b.stmts[i + 1..];
        let Some(last) = rest.iter().rposition(|s| mentions(s, n)) else {
            continue;
        };
        let lent = self::of(b);
        if rest[..=last]
            .iter()
            .all(|s| looks(s, n, &lent) && of.iter().all(|t| !touches(s, t)))
        {
            out.insert(n.clone());
        }
    }
    out
}

/// `let n: bytes = std.encoding.slice_exact(text, start, stop)`, and the three.
pub(super) fn sliced(s: &y::Stmt) -> Option<(&y::Name, [&y::Atom; 3])> {
    let y::StmtKind::Let {
        mutable: false,
        pat: y::Pat::Bind(n),
        rhs: y::Rhs::Call(c),
        ..
    } = &s.kind
    else {
        return None;
    };
    match &c.args[..] {
        [
            y::Arg::Value(y::Conv::Let, text @ y::Atom::Name(..), _),
            y::Arg::Value(_, start, _),
            y::Arg::Value(_, stop, _),
        ] if is(c, ["std", "encoding", "slice_exact"]) => Some((n, [text, start, stop])),
        _ => None,
    }
}

fn is(c: &y::Call, path: [&str; 3]) -> bool {
    c.path.iter().map(String::as_str).eq(path)
}

/// Whether `s` goes on or ends the program, and reads the key `n` at most to look for its entry.
fn looks(s: &y::Stmt, n: &y::Name, lent: &HashMap<y::Name, Lent>) -> bool {
    use y::StmtKind as K;
    let quiet = |a: &y::Arg| !matches!(a, y::Arg::Value(_, y::Atom::Name(m, _), _) if m == n);
    match &s.kind {
        K::If { then, els, .. } => std::iter::once(then).chain(els).all(|b| {
            let lent = of(b);
            b.stmts.iter().all(|s| looks(s, n, &lent))
        }),
        K::Drop(_) => true,
        K::Let {
            pat: y::Pat::Bind(c),
            rhs: y::Rhs::Copy(p),
            ..
        } if p.root == *n => lent.contains_key(c),
        K::Let {
            rhs: y::Rhs::Call(c),
            ..
        } if is(c, ["std", "dict", "contains_key"]) || is(c, ["std", "dict", "index"]) => {
            c.args.iter().skip(2).all(quiet) && c.args.iter().take(1).all(quiet)
        }
        _ => straight(s) && !mentions(s, n),
    }
}

/// Whether `s` may change or end what `text` holds.
fn touches(s: &y::Stmt, text: &y::Atom) -> bool {
    let y::Atom::Name(t, _) = text else {
        return false;
    };
    mentions(s, t)
        || children(s)
            .iter()
            .any(|b| b.stmts.iter().any(|s| touches(s, text)))
}

/// `let n: T = copy key`.
fn copied(s: &y::Stmt) -> Option<(&y::Name, &y::Name)> {
    match &s.kind {
        y::StmtKind::Let {
            pat: y::Pat::Bind(n),
            rhs: y::Rhs::Copy(p),
            ..
        } if p.projs.is_empty() => Some((n, &p.root)),
        _ => None,
    }
}

/// The name of the key that `s` gives to a dict.
fn inserted(s: &y::Stmt) -> Option<&y::Name> {
    let (y::StmtKind::Rhs(y::Rhs::Call(c))
    | y::StmtKind::Let {
        rhs: y::Rhs::Call(c),
        ..
    }) = &s.kind
    else {
        return None;
    };
    match &c.args[..] {
        [_, y::Arg::Value(y::Conv::Sink, y::Atom::Name(n, _), _), _]
            if c.path
                .iter()
                .map(String::as_str)
                .eq(["std", "dict", "insert"]) =>
        {
            Some(n)
        }
        _ => None,
    }
}

/// Whether `s` goes on to the statement after it or ends the program.
fn straight(s: &y::Stmt) -> bool {
    use y::StmtKind as K;
    matches!(&s.kind, K::Let { rhs, .. } | K::Assign { rhs, .. } | K::Rhs(rhs)
        if !matches!(rhs, y::Rhs::Propagate { .. }))
        && children(s).is_empty()
}

fn mentions(s: &y::Stmt, key: &y::Name) -> bool {
    let mut found = matches!(&s.kind, y::StmtKind::Assign { place, .. } if place.root == *key);
    names(s, &mut |n| found |= n == key);
    found
}
