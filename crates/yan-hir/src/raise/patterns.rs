//! `match` patterns back to class patterns (#2807, #2839). Yan Core names every field of a
//! constructor pattern and keeps the written order, so a field prints by position only where
//! that position names it: a field the source wrote `f=p` carries a `Keyword` mark (R839), and a
//! field out of its declared place prints by keyword whatever the marks say, since printing it by
//! position would bind another field. A payload-less variant written `case A:` carries
//! `Lenient("N25")` on the arm's pattern and prints without parentheses.

use super::*;

/// The fields of each record and variant `m` declares, in declared order, by the path a pattern
/// names it with: a record by its path, a variant by its name and by `Sum.Variant`. A variant name
/// two sums declare is left out, so its order is not known.
pub(super) fn shapes(m: &y::Module) -> HashMap<String, Vec<String>> {
    let names = |fs: &[y::Field]| fs.iter().map(|f| f.name.clone()).collect::<Vec<_>>();
    let mut out: HashMap<String, Vec<String>> = HashMap::new();
    let mut twice = HashSet::new();
    for it in &m.items {
        match &it.kind {
            y::ItemKind::Record(r) => {
                out.insert(r.path.join("."), names(&r.fields));
            }
            y::ItemKind::Sum(s) => {
                for v in &s.variants {
                    let fs = names(v.fields.as_deref().unwrap_or_default());
                    out.insert(format!("{}.{}", s.path.join("."), v.name), fs.clone());
                    if out.insert(v.name.clone(), fs).is_some() {
                        twice.insert(v.name.clone());
                    }
                }
            }
            _ => {}
        }
    }
    for n in twice {
        out.remove(&n);
    }
    out
}

impl Fold<'_> {
    /// Pattern `p` as written: the marks at its path, checked against the node (R840).
    pub(super) fn pat(&self, p: &y::Pat) -> R<Pat> {
        Ok(match p {
            y::Pat::Wild => Pat::Wild,
            y::Pat::Bind(n) if self.bare_variant(p, n) => Pat::Path {
                path: vec![n.clone()],
                args: None,
            },
            // A nullary variant is a class pattern, so it does not read as a capture; a variant
            // the module declares is one whatever its spelling.
            y::Pat::Bind(n) => Pat::Path {
                path: vec![n.clone()],
                args: (variant(n) || self.marks.shapes.get(n).is_some_and(Vec::is_empty))
                    .then(Vec::new),
            },
            y::Pat::Ctor { path, fields: None } => Pat::Path {
                path: path.clone(),
                args: path.last().is_some_and(|n| variant(n)).then(Vec::new),
            },
            y::Pat::Ctor {
                path,
                fields: Some((fs, _)),
            } if fs.is_empty() && path.last().is_some_and(|n| self.bare_variant(p, n)) => {
                Pat::Path {
                    path: path.clone(),
                    args: None,
                }
            }
            y::Pat::Ctor {
                path,
                fields: Some((fs, _)),
            } => {
                let declared = self.marks.shapes.get(&path.join("."));
                let mut by_name = false;
                let mut args = Vec::new();
                for (k, (f, q)) in fs.iter().enumerate() {
                    let marked = self.marks.pat_mark(q, &Mark::Keyword);
                    // Yan Agent's canonical class patterns are positional; a keyword field
                    // stays one, and every field after a keyword field is one too.
                    let moved = declared.is_some_and(|d| d.get(k) != Some(f));
                    by_name |= marked.is_some() || moved;
                    if let Some(m) = marked {
                        self.marks.accept(m);
                    }
                    args.push((by_name.then(|| f.clone()), self.pat(q)?));
                }
                Pat::Path {
                    path: path.clone(),
                    args: Some(args),
                }
            }
            y::Pat::Tuple(ps) => Pat::Tuple(ps.iter().map(|q| self.pat(q)).collect::<R<_>>()?),
            _ => return no("this pattern"),
        })
    }

    /// Whether `p`, the payload-less variant `n`, carries `Lenient("N25")`: the source wrote
    /// `case A:`, which prints back so. The mark needs `n` to name a variant, never a capture.
    fn bare_variant(&self, p: &y::Pat, n: &str) -> bool {
        let Some(at) = self.marks.pat_mark(p, &Mark::Lenient("N25".into())) else {
            return false;
        };
        let nullary = self.marks.shapes.get(n).map(Vec::is_empty);
        if nullary.unwrap_or_else(|| n.starts_with(|c: char| c.is_ascii_uppercase())) {
            self.marks.accept(at);
            true
        } else {
            self.marks.refuse(at);
            false
        }
    }
}
