use super::*;
use y::StmtKind as K;

/// A block's speculative scans share a budget. Nested blocks have their own statement lists.
pub(in crate::raise) struct Lookahead(usize);

impl Lookahead {
    pub(in crate::raise) fn new() -> Self {
        Self(1_000_000)
    }

    fn visit(&mut self) -> R<()> {
        self.0 = self.0.checked_sub(1).ok_or_else(|| {
            Unraised(
                "source projection exceeded its statement lookahead budget".into(),
                None,
            )
        })?;
        Ok(())
    }

    pub(in crate::raise) fn find(
        &mut self,
        indices: impl Iterator<Item = usize>,
        mut matches: impl FnMut(usize) -> bool,
    ) -> R<Option<usize>> {
        for i in indices {
            self.visit()?;
            if matches(i) {
                return Ok(Some(i));
            }
        }
        Ok(None)
    }

    pub(in crate::raise) fn snapshots<'s>(
        &mut self,
        ss: &'s [y::Stmt],
    ) -> R<Option<(usize, HashSet<&'s str>)>> {
        let mut temps = HashSet::new();
        let mut p = 0;
        for s in ss {
            self.visit()?;
            let K::Let {
                pat: y::Pat::Bind(n),
                rhs,
                ..
            } = &s.kind
            else {
                break;
            };
            if !generated(n) {
                break;
            }
            // Tuple unpacking is not a snapshot.
            if matches!(rhs, y::Rhs::Proj(pl) if generated(&pl.root)) {
                return Ok(None);
            }
            temps.insert(n.as_str());
            p += 1;
        }
        Ok(Some((p, temps)))
    }

    pub(in crate::raise) fn collect_stores<T>(
        &mut self,
        ss: &[y::Stmt],
        mut store: impl FnMut(&y::Stmt) -> Option<T>,
        out: &mut Vec<T>,
    ) -> R<()> {
        for s in ss {
            self.visit()?;
            let Some(value) = store(s) else { break };
            out.push(value);
        }
        Ok(())
    }

    /// Reads of a builder: its final value, its build calls, and the extra read by a lowered for.
    pub(in crate::raise) fn builder_uses(&mut self, n: &str, ss: &[y::Stmt]) -> R<usize> {
        let mut uses = 1;
        let mut for_over = false;
        for (i, s) in ss.iter().enumerate() {
            self.visit()?;
            if !for_over {
                for_over = matches!(
                    ss[i..].get(..3).map(|w| (&w[0].kind, &w[1].kind, &w[2].kind)),
                    Some((
                        K::Let { pat: y::Pat::Bind(index), rhs: y::Rhs::Atom(y::Atom::Lit(y::Literal::Int(z), _)), .. },
                        K::Let { rhs: y::Rhs::Call(c), .. },
                        K::Loop { .. },
                    )) if generated(index) && z == "0"
                        && c.path.join(".") == "std.list.len"
                        && matches!(c.args.as_slice(), [y::Arg::Value(_, y::Atom::Name(x, _), _)] if x == n)
                );
            }
            match &s.kind {
                K::Let {
                    pat: y::Pat::Bind(t),
                    ..
                } if generated(t) => {}
                K::Rhs(y::Rhs::Call(c)) if BUILDERS.contains(&c.path.join(".").as_str()) => {
                    if matches!(c.args.first(), Some(y::Arg::Value(y::Conv::Inout, y::Atom::Name(t, _), _)) if t == n)
                    {
                        uses += 1;
                    }
                }
                _ => break,
            }
        }
        Ok(uses + usize::from(for_over))
    }
}

pub(in crate::raise) fn latest_reads(ss: &[y::Stmt]) -> HashMap<String, usize> {
    let mut latest = HashMap::new();
    let mut reads = HashMap::new();
    for (i, s) in ss.iter().enumerate() {
        count_stmts(std::slice::from_ref(s), &mut reads);
        for (name, _) in reads.drain() {
            latest.insert(name, i);
        }
    }
    latest
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_speculative_scans_share_the_block_budget() {
        let s = |i| y::Stmt {
            span: AT,
            kind: K::Let {
                pat: y::Pat::Bind(format!("_t{i}")),
                ty: y::Type::Tuple(vec![]),
                rhs: y::Rhs::Atom(y::Atom::Lit(y::Literal::Int("1".into()), AT)),
                mutable: false,
                pat_span: AT,
                rhs_span: AT,
            },
        };
        let ss: Vec<_> = (0..40).map(s).collect();
        let mut work = Lookahead(60);
        assert_eq!(work.snapshots(&ss).unwrap().unwrap().0, 40);
        let error = work.snapshots(&ss[1..]).unwrap_err();
        assert_eq!(
            error.0,
            "source projection exceeded its statement lookahead budget"
        );
    }
}
