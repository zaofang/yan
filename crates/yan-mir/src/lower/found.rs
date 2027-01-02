//! `m[k] += v` asks a dict for one entry three times: whether it is there, what it holds, and where the sum goes. The
//! first answer holds for the others while nothing between them changes the dict or the key (#5174).

use super::time::U64;
use super::*;

/// The last entry looked for: in which dict, by which key, and the local with the address of its value, or null.
#[derive(Clone, PartialEq)]
pub(super) struct Found {
    map: String,
    key: Key,
    at: Local,
}

/// A key by its name, or by the place that it was read from, and the names whose change would change it.
#[derive(Clone, PartialEq)]
pub(super) struct Key {
    text: String,
    of: Vec<String>,
}

/// The entry found last, and the names that were read from places that still hold the same.
#[derive(Clone, Default)]
pub(super) struct Finds {
    last: Option<Found>,
    reads: HashMap<String, Key>,
}

impl Finds {
    /// What holds after an `if` whose branches ended with `self` and, where there is one, with `els`.
    pub(super) fn or(mut self, els: &Finds) -> Finds {
        if self.last != els.last {
            self.last = None;
        }
        self.reads.retain(|n, k| els.reads.get(n) == Some(k));
        self
    }
}

impl<'a, 'm> Fn<'a, 'm> {
    /// The address of the value of the entry of the dict `map` for the key `k`, whose slots are `key`, or null. `m` is
    /// the dict where a name holds it.
    pub(super) fn entry_of(
        &mut self,
        m: Option<&y::Atom>,
        k: &y::Atom,
        map: &Operand,
        key: &[Operand],
    ) -> Operand {
        let names = m.and_then(|m| self.named(m, k));
        if let (Some((m, k)), Some(f)) = (&names, &self.finds.last)
            && f.map == *m
            && f.key == *k
        {
            return Operand::Local(f.at);
        }
        let p = if let Some([of, start, stop]) = self.part(k) {
            self.rt(
                RtFn::MapFindPart,
                Ty::Ptr,
                vec![map.clone(), of, start, stop],
            )
        } else {
            let buf = self.key_buf(key.to_vec());
            self.rt(RtFn::MapFind, Ty::Ptr, vec![map.clone(), buf])
        };
        let Some((map, key)) = names else {
            self.finds.last = None;
            return p;
        };
        let at = self.local(Ty::Ptr);
        self.copy_to(&[at], vec![p]);
        self.finds.last = Some(Found { map, key, at });
        Operand::Local(at)
    }

    /// The key `k`, or nothing where it is a slice that is not made.
    pub(super) fn key_of(&mut self, k: &y::Atom, shape: &Shape) -> R<Vec<Operand>> {
        if self.part(k).is_some() {
            return Ok(Vec::new());
        }
        self.atom(k, shape)
    }

    /// The key `k`, which an entry or a panic is to have.
    pub(super) fn key_made(&mut self, k: &y::Atom, key: Vec<Operand>) -> Vec<Operand> {
        match self.part(k) {
            Some(part) => vec![self.rt(RtFn::BytesSlice, Ty::Ptr, part.to_vec())],
            None => key,
        }
    }

    pub(super) fn part(&self, k: &y::Atom) -> Option<[Operand; 3]> {
        match k {
            y::Atom::Name(n, _) => self.keys.parts.get(n).cloned(),
            y::Atom::Lit(..) => None,
        }
    }

    /// Lowers a `let` of a slice that is not made, or of a copy of one: only its ends are checked.
    pub(super) fn part_let(&mut self, s: &y::Stmt) -> R<bool> {
        if let y::StmtKind::Let {
            pat: y::Pat::Bind(n),
            rhs: y::Rhs::Copy(p),
            ..
        } = &s.kind
            && let Some(part) = self.keys.parts.get(&p.root)
        {
            self.keys.parts.insert(n.clone(), part.clone());
            return Ok(true);
        }
        let Some((n, [of, start, stop])) = lent_key::sliced(s) else {
            return Ok(false);
        };
        if !self.unmade(n, of) {
            return Ok(false);
        }
        let of = self.scalar1(of)?;
        let (start, stop) = (self.as_it_is(start)?, self.as_it_is(stop)?);
        let n_bytes = self.rt(RtFn::BytesLen, I64, vec![of.clone()]);
        let low = self.scalar_op(ScalarOp::Le, U64, vec![start.clone(), stop.clone()]);
        let high = self.scalar_op(ScalarOp::Le, U64, vec![stop.clone(), n_bytes]);
        let inside = self.scalar_op(ScalarOp::And, Ty::Bool, vec![low, high]);
        let (good, bad) = self.branch(inside);
        self.cur = bad;
        // It panics here, as it does where the slice is made.
        let part = [of, start, stop];
        self.rt(RtFn::BytesSlice, Ty::Ptr, part.to_vec());
        self.finish(Term::Panic("bounds"));
        self.cur = good;
        self.keys.parts.insert(n.clone(), part);
        Ok(true)
    }

    /// The `int` that `a` holds now.
    fn as_it_is(&mut self, a: &y::Atom) -> R<Operand> {
        let v = self.scalar1(a)?;
        let at = self.local(I64);
        self.copy_to(&[at], vec![v]);
        Ok(Operand::Local(at))
    }

    /// The entry looked for last is new, and its value is at `p`.
    pub(super) fn added(&mut self, m: &y::Atom, k: &y::Atom, p: &Operand) {
        if let (Some((m, k)), Some(f)) = (self.named(m, k), self.finds.last.clone())
            && f.map == m
            && f.key == k
        {
            self.copy_to(&[f.at], vec![p.clone()]);
        }
    }

    /// The name of a dict and a key that stays as it is, a copy that is not made by that of the key itself.
    fn named(&self, m: &y::Atom, k: &y::Atom) -> Option<(String, Key)> {
        let (y::Atom::Name(m, _), y::Atom::Name(k, _)) = (m, k) else {
            return None;
        };
        if self.mono.borrow().points {
            return None;
        }
        let k = self.keys.lent.get(k).map_or(k, |l| &l.key);
        let key = self.finds.reads.get(k).cloned().unwrap_or_else(|| Key {
            text: k.clone(),
            of: vec![k.clone()],
        });
        // A call may run a closure that writes to what it captures.
        let stays = |n: &String| !self.by_ref.contains(n);
        (stays(m) && key.of.iter().all(stays)).then(|| (m.clone(), key))
    }

    /// The place that `s` binds a name to the value of.
    fn read_from(&self, s: &y::Stmt) -> Option<(String, Key)> {
        let y::StmtKind::Let {
            pat: y::Pat::Bind(n),
            rhs: y::Rhs::Proj(p) | y::Rhs::Copy(p),
            ..
        } = &s.kind
        else {
            return None;
        };
        let mut key = Key {
            text: p.root.clone(),
            of: vec![p.root.clone()],
        };
        for q in &p.projs {
            key.text += &match q {
                y::Proj::Field(f, _) => format!(".{f}"),
                y::Proj::Index(y::Atom::Name(i, _)) | y::Proj::Entry(y::Atom::Name(i, _), _) => {
                    key.of.push(i.clone());
                    format!("[{i}]")
                }
                y::Proj::Index(y::Atom::Lit(l, _)) | y::Proj::Entry(y::Atom::Lit(l, _), _) => {
                    format!("[{l:?}]")
                }
            };
        }
        Some((n.clone(), key))
    }

    /// Forgets what is not as it was before `s`.
    pub(super) fn keep_finds(&mut self, s: &y::Stmt) {
        let mut finds = std::mem::take(&mut self.finds);
        if let Some(f) = &finds.last {
            self.finds.reads.clone_from(&finds.reads);
            if !self.leaves(s, &f.key.of, Some(f)) {
                finds.last = None;
            }
        }
        finds.reads.retain(|_, k| self.leaves(s, &k.of, None));
        if let y::StmtKind::Let { pat, .. } = &s.kind {
            // A block beside this one may have bound the same name.
            let mut bound = Vec::new();
            yan_check::own::pat_binders(pat, &mut bound);
            bound.iter().for_each(|n| drop(finds.reads.remove(n)));
            if finds.last.as_ref().is_some_and(|f| {
                (bound.iter()).any(|n| f.map == *n || f.key.of.contains(n) || f.key.text == *n)
            }) {
                finds.last = None;
            }
        }
        finds.reads.extend(self.read_from(s));
        self.finds = finds;
    }

    /// Whether `names`, and the dict of `found`, hold what they did before `s`.
    fn leaves(&self, s: &y::Stmt, names: &[String], found: Option<&Found>) -> bool {
        use y::StmtKind as K;
        let kept = |n: &String| names.contains(n) || found.is_some_and(|f| f.map == *n);
        let rhs = match &s.kind {
            K::Let { rhs, .. } | K::Rhs(rhs) => rhs,
            K::Assign { place, rhs, .. } if !kept(&place.root) => rhs,
            // A write into an entry moves no entry.
            K::Assign { place, rhs, .. }
                if !names.contains(&place.root)
                    && matches!(place.projs.first(), Some(y::Proj::Entry(..))) =>
            {
                rhs
            }
            // `block` has seen to what its branches do.
            K::If { .. } => return true,
            _ => return false,
        };
        match rhs {
            y::Rhs::Atom(y::Atom::Lit(..)) | y::Rhs::Copy(_) | y::Rhs::Proj(_) => true,
            y::Rhs::Atom(y::Atom::Name(n, _)) => !kept(n),
            y::Rhs::Call(c) => {
                if let Some(f) = found
                    && c.path.len() == 3
                    && c.path[0] == "std"
                    && c.path[1] == "dict"
                    && let [y::Arg::Value(_, m, _), y::Arg::Value(_, k, _), ..] = &c.args[..]
                    && self
                        .named(m, k)
                        .is_some_and(|(m, k)| m == f.map && k == f.key)
                {
                    return matches!(c.path[2].as_str(), "contains_key" | "index" | "insert");
                }
                // A call changes only what it is given, and here that is none of them.
                c.args.iter().all(|a| match a {
                    y::Arg::Value(_, y::Atom::Lit(..), _) => true,
                    y::Arg::Value(conv, y::Atom::Name(n, _), _) => {
                        !kept(n) || matches!(conv, y::Conv::Let) && !self.may_write(n)
                    }
                    y::Arg::Place(..) | y::Arg::Cap(..) => false,
                })
            }
            _ => false,
        }
    }

    /// Whether a call that is lent `n` may write to what it holds: a `MutView` lends what it reaches.
    fn may_write(&self, n: &String) -> bool {
        fn plain(t: &y::Type) -> bool {
            match t {
                y::Type::Named(t) => {
                    let of_std = matches!(
                        t.path.last().map(String::as_str),
                        Some(
                            "List"
                                | "View"
                                | "Map"
                                | "Str"
                                | "StrView"
                                | "Bytes"
                                | "bool"
                                | "char"
                                | "bigint"
                        )
                    ) || (t.path.len() == 1 && scalar_ty(&t.path[0]).is_some());
                    of_std
                        && t.args.iter().all(|a| match a {
                            y::TArg::Type(t) => plain(t),
                            _ => true,
                        })
                }
                y::Type::Tuple(ts) => ts.iter().all(plain),
                _ => false,
            }
        }
        !self.tys.get(n).is_some_and(|t| plain(t))
    }
}
