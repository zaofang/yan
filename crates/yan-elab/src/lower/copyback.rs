//! `&` of a field or element (R903): the call takes a temporary standing for the place, `inout`,
//! and the temporary is stored back into the place right after the statement that makes the
//! call. That is the one copy-back point (#2995): an argument (`f(&xs[i])`) and a method
//! receiver (`xs[i].append(x)`) both register here, and `emit` stores back when it emits the
//! call. A call that propagates its failure (`f(&xs[i])?`) is caught as a `Result` first, so
//! the store runs before the failure leaves (R765). A call in a `while` condition or on the
//! right of `and`/`or` is emitted where it runs, so its copy-back runs exactly when the call
//! does.

use super::*;

impl Lower<'_, '_, '_> {
    /// A temporary for the place `p` of type `t`, for a call to take `inout`. It aliases the
    /// place (a projection moves nothing), and the call's statement stores it back.
    pub(super) fn lend_place(&mut self, p: Place, t: &Ty, at: Span) -> Atom {
        let n = self.fresh("w");
        self.bind(&n, true, t, Rhs::Proj(p.clone()), at, at);
        self.writeback.push((n.clone(), p, at));
        Atom::Name(n, at)
    }

    /// `&x` of an optional `x` narrowed to the local `m`: the call writes `m`, and its statement
    /// stores `m` back into `x`, so the write reaches `x` and ends its narrowing after the branch.
    /// A value that is not copied would be moved out of `m` by the store; #3348 tracks that case.
    pub(super) fn write_narrowed_back(&mut self, e: &j::Expr, m: &str, t: &Ty, at: Span) {
        if let j::ExprKind::Name(n) = &e.kind
            && self.narrowed(n) == Some(m)
            && t.is_copy()
        {
            let place = Place {
                root: n.clone(),
                root_span: e.span,
                projs: Vec::new(),
            };
            self.writeback.push((m.to_owned(), place, at));
        }
    }

    /// `&x` of a name narrowed from an optional, where the parameter takes the optional: the
    /// optional itself, with its type, and the narrowing ends here, since the callee may store
    /// `None` (R1448, RFC 0191 D3).
    pub(super) fn lend_optional(
        &mut self,
        e: &j::Expr,
        pl: &Place,
        t: &Ty,
        want: &Ty,
    ) -> Option<(String, Ty)> {
        let j::ExprKind::Name(n) = &e.kind else {
            return None;
        };
        if !pl.projs.is_empty() || self.narrowed(n) != Some(pl.root.as_str()) || t == want {
            return None;
        }
        let wide = self.locals.get(n)?.ty.clone();
        if !wide.fits(want) {
            return None;
        }
        // Only this binding's narrowing ends: a shadowed one is another (R962).
        let b = self.binding(n);
        self.narrow.retain(|m| m.0 != *n || m.3 != b);
        Some((n.clone(), wide))
    }

    /// An `&` argument has exactly its parameter's type: a narrower place would let the callee
    /// store a value the place's type does not hold (R1448). Type parameters are bound from it,
    /// and a view parameter borrows the place instead (R1411).
    pub(super) fn expect_lent(&mut self, got: &Ty, want: &Ty, at: Span) {
        let view = matches!(want, Ty::View(_) | Ty::MutView(_) | Ty::StrView);
        // A type parameter stands for what this argument binds it to: `list[T | None]` lent
        // a `list[int]` is `list[int | None]`, still wider than the place.
        let mut map = Vec::new();
        want.unify(got, &mut map);
        let inst = want.subst(&map);
        if view || !got.fits(want) || inst.open() || inst.fits(got) {
            self.expect(got, want, at);
            return;
        }
        self.err(
            "E201",
            at,
            yan_diag::message(
                "E201.lent_exact",
                &[
                    ("got", &self.ty_text(got).to_string()),
                    ("want", &self.ty_text(&inst).to_string()),
                ],
            ),
        );
    }

    /// Whether `c` takes a lent temporary or a place (R1467), which its statement stores back.
    pub(super) fn lends(&self, c: &y::Call) -> bool {
        c.args.iter().any(|a| match a {
            Arg::Value(Conv::Inout, Atom::Name(n, _), _) => {
                self.writeback.iter().any(|(t, ..)| t == n)
            }
            Arg::Value(_, Atom::Name(n, _), _) => self.viewed.iter().any(|(v, _)| v == n),
            Arg::Place(..) => true,
            _ => false,
        })
    }

    /// Whether `c` takes a lent temporary that its statement stores back into `root`, or a
    /// place of `root`.
    pub(super) fn lends_to(&self, c: &y::Call, root: &str) -> bool {
        c.args.iter().any(|a| match a {
            Arg::Value(conv, Atom::Name(n, _), _) => {
                let temp = match conv {
                    Conv::Inout => Some(n),
                    _ => self.temp_viewed(n),
                };
                (self.writeback.iter()).any(|(t, p, _)| Some(t) == temp && p.root == root)
            }
            Arg::Place(p, _) => p.root == root,
            _ => false,
        })
    }

    /// The lent temporary whose elements the `MutView` `view` writes.
    fn temp_viewed(&self, view: &str) -> Option<&String> {
        (self.viewed.iter()).find_map(|(v, t)| (v == view).then_some(t))
    }

    /// After `emit` pushed a statement: the copy-back of each lent temporary its call takes
    /// `inout`.
    pub(super) fn copy_back(&mut self) {
        if self.writeback.is_empty() && self.dict_places.is_empty() {
            return;
        }
        let Some(last) = self.out.last() else { return };
        if let StmtKind::Let {
            pat: y::Pat::Bind(view),
            ty: y::Type::Named(ty),
            rhs: Rhs::Call(c),
            ..
        } = &last.kind
            && ty.path == ["MutView"]
            && let [Arg::Value(_, Atom::Name(source, _), _), ..] = c.args.as_slice()
        {
            // A view of the temporary, or of a view of it: the call that takes the view writes.
            let temp = match yan_core::lent::makes_mut_view(&c.path) {
                true => (self.writeback.iter().map(|(t, ..)| t))
                    .chain(self.dict_places.iter().map(|d| &d.value))
                    .find(|t| *t == source),
                false => self.temp_viewed(source),
            };
            if let Some(t) = temp {
                let of = (view.clone(), t.clone());
                self.viewed.push(of);
                return;
            }
        }
        let call = match &last.kind {
            StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                match rhs {
                    Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => c,
                    _ => return,
                }
            }
            _ => return,
        };
        let lent: Vec<String> = call
            .args
            .iter()
            .filter_map(|a| match a {
                Arg::Value(Conv::Inout, Atom::Name(n, _), _) => Some(n.clone()),
                Arg::Value(_, Atom::Name(n, _), _) => self.temp_viewed(n).cloned(),
                _ => None,
            })
            .collect();
        self.viewed.retain(|(_, t)| !lent.contains(t));
        let mut stored = lent.clone();
        // A place is stored back by the backends, right after the call (R1467).
        stored.extend(call.args.iter().filter_map(|a| match a {
            Arg::Place(p, _) => Some(p.root.clone()),
            _ => None,
        }));
        for n in lent {
            let Some(k) = self.writeback.iter().position(|(t, ..)| *t == n) else {
                continue;
            };
            let (t, place, at) = self.writeback.remove(k);
            stored.push(place.root.clone());
            // The temp aliases the place: a projection moves nothing, so the place keeps
            // its owner and nothing is dropped or double-owned.
            let mut rhs = Rhs::Proj(Place {
                root: t.clone(),
                root_span: at,
                projs: Vec::new(),
            });
            // A narrowed optional takes its value back as `Some`.
            if place.projs.is_empty()
                && let (Some(to), Some(from)) = (self.locals.get(&place.root), self.locals.get(&t))
                && to.ty != from.ty
            {
                let (to, from) = (to.ty.clone(), from.ty.clone());
                rhs = self.inject(rhs, from, Some(&to), at).0;
            }
            self.emit(
                StmtKind::Assign {
                    moved: Vec::new(),
                    place,
                    rhs,
                    rhs_span: at,
                },
                at,
            );
        }
        // A dict element the call wrote, lent itself (`f(&d[k])`) or through a projection of
        // it (`f(&d[k][0])`), goes back into its dict once the copy-backs above have run.
        let (keep, back): (Vec<_>, Vec<_>) = mem::take(&mut self.dict_places)
            .into_iter()
            .partition(|d| !stored.contains(&d.value));
        self.dict_places = keep;
        if let Some(at) = back.first().map(|d| d.root_span) {
            self.store_dict_places(back, at);
        }
    }
}
