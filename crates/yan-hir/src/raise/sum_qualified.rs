//! Variants written qualified by their sum's name (#2808). Yan Core names a variant `Sum.V`
//! only where two of the module's sums declare `V`, so `Shape.Circle(r)` of a variant no other
//! sum declares lowers to `Circle { r }` and carries a `SumQualified` mark: on the `let` whose
//! right side the value is, on the argument or field that takes it, or on the pattern. Raise
//! prints the variant through its sum while the node is a variant of a sum the module declares,
//! and refuses the mark on any other node (R840).

use super::*;

thread_local! {
    /// The sums that declare each variant of the module being raised, by the variant's name.
    static SUMS: RefCell<HashMap<String, Vec<Vec<String>>>> = RefCell::default();
}

/// Records the sums of each variant `m` declares, before its items are raised.
pub(super) fn declare(m: &y::Module) {
    let mut out: HashMap<String, Vec<Vec<String>>> = HashMap::new();
    for it in &m.items {
        if let y::ItemKind::Sum(s) = &it.kind {
            for v in &s.variants {
                out.entry(v.name.clone()).or_default().push(s.path.clone());
            }
        }
    }
    SUMS.with(|s| *s.borrow_mut() = out);
}

/// The path of each `let` or assignment of `it` whose right side is a constructor or an atom,
/// by the address of that constructor or atom.
pub(super) fn rhs_paths(it: &y::Item) -> HashMap<usize, Vec<u32>> {
    let mut out = HashMap::new();
    yan_core::path::walk(it, &mut |p, n| {
        if let yan_core::path::Node::Stmt(s) = n
            && let y::StmtKind::Let { rhs, .. } | y::StmtKind::Assign { rhs, .. } = &s.kind
        {
            let at = match rhs {
                y::Rhs::Ctor(c) => c as *const y::Ctor as usize,
                y::Rhs::Atom(a) => a as *const y::Atom as usize,
                _ => return,
            };
            out.insert(at, p.to_vec());
        }
    });
    out
}

/// `path`, the Yan Core path of a variant, qualified by the variant's sum: `Some` when it names
/// a variant of a sum the module declares, the one sum that declares it or, already qualified,
/// a sum that does.
fn qualify(path: &[String]) -> Option<Vec<String>> {
    SUMS.with(|s| {
        let s = s.borrow();
        match path {
            [v] => match s.get(v).map(Vec::as_slice) {
                Some([sum]) => {
                    let mut out = sum.clone();
                    out.push(v.clone());
                    Some(out)
                }
                _ => None,
            },
            [t, v] => (s.get(v)?.iter())
                .any(|sum| sum == std::slice::from_ref(t))
                .then(|| path.to_vec()),
            _ => None,
        }
    })
}

impl Marks<'_> {
    /// The path of the `let` whose right side is `at` (a constructor or atom), when it carries
    /// `SumQualified`.
    fn rhs_mark(&self, at: usize) -> Option<Vec<u32>> {
        let p = self.rhs.get(&at).filter(|_| self.sourced)?;
        (self.trivia.at(&self.key, p).iter())
            .any(|t| matches!(t, Trivia::Mark(Mark::SumQualified)))
            .then(|| p.clone())
    }
}

impl Fold<'_> {
    /// `x`, raised from right side `r`, through its variant's sum when `r` carries
    /// `SumQualified`.
    pub(super) fn sum_rhs(&mut self, r: &y::Rhs, x: Expr) -> Expr {
        let (at, path) = match r {
            y::Rhs::Ctor(c @ y::Ctor::Named { path, .. }) => (c as *const y::Ctor as usize, path),
            y::Rhs::Ctor(c) => (c as *const y::Ctor as usize, &Vec::new()),
            y::Rhs::Atom(a @ y::Atom::Name(n, _)) => {
                (a as *const y::Atom as usize, &vec![n.clone()])
            }
            y::Rhs::Atom(a) => (a as *const y::Atom as usize, &Vec::new()),
            _ => return x,
        };
        match self.marks.rhs_mark(at) {
            Some(p) => self.qualified_value(p, path, x),
            None => x,
        }
    }

    /// `x`, raised from atom `a` that an argument or a field takes, through its variant's sum
    /// when `a` carries `SumQualified`.
    pub(super) fn sum_atom(&mut self, a: &y::Atom, x: Expr) -> Expr {
        let Some(p) = self.marks.atom_mark(a, &Mark::SumQualified) else {
            return x;
        };
        let path = match a {
            y::Atom::Name(n, _) => vec![n.clone()],
            _ => Vec::new(),
        };
        self.qualified_value(p, &path, x)
    }

    /// `x`, the variant value at Yan Core path `path` printed as `V(..)` or `Sum.V(..)`, as
    /// `Sum.V(..)`; the mark at `p` is refused on any other node.
    fn qualified_value(&mut self, p: Vec<u32>, path: &[String], x: Expr) -> Expr {
        let Some(q) = qualify(path) else {
            self.marks.refuse(p);
            return x;
        };
        match x.kind {
            ExprKind::Call(f, args)
                if matches!(&f.kind, ExprKind::Name(n) if Some(n) == q.last())
                    || matches!(&f.kind, ExprKind::Attr(_, n, _) if Some(n) == q.last()) =>
            {
                self.marks.accept(p);
                call(path_expr(&q), args)
            }
            kind => {
                self.marks.refuse(p);
                Expr { kind, ..x }
            }
        }
    }

    /// Pattern `p` raised as `out`, through its variant's sum when `p` carries `SumQualified`.
    pub(super) fn sum_pat(&self, p: &y::Pat, out: Pat) -> Pat {
        let Some(at) = self.marks.pat_mark(p, &Mark::SumQualified) else {
            return out;
        };
        match out {
            Pat::Path { path, args } if let Some(q) = qualify(&path) => {
                self.marks.accept(at);
                Pat::Path { path: q, args }
            }
            out => {
                self.marks.refuse(at);
                out
            }
        }
    }
}
