//! Moves and `@linear` consumption on the control-flow graph (RFC 0054 stage 3).
//!
//! The checker's walk lowers each body to a [`Cfg`] as it goes: every binding it makes is a new
//! [`Binding`], so shadowing needs no special case. E401 is a read at which the binding is
//! maybe-moved; E412 is a `@linear` local still maybe-owned where its body exits. A field taken
//! out of a `@linear` record leaves a hole, and a record whose linear fields are all holes is
//! consumed with them. A path that fails (`fail`, or the failing edge of `?`) is not an exit
//! for E412: the handler's release intrinsic frees what it still owns (5.4, R443). A write over
//! a `@linear` value that is still there drops it, and is E412 too, for an `inout` parameter as
//! for a local.
//!
//! An `inout` parameter is handed back to the caller at each exit of its body, so each exit reads
//! it: a read the walk marks with [`Flow::hand_back`], reported as [`Finding::HandedBack`] when
//! the parameter may have been moved there (RFC 0216 D2).
//!
//! The branches of a `par` are laid out in source order, which is right for what holds after
//! the block, but a branch may run after a later sibling or at once with it (9.2): a move in one
//! branch also reaches every read in its siblings, whatever their order (#4239).

use std::collections::{HashMap, HashSet};

use yan_core::ast::Name;
use yan_diag::Span;
use yan_flow::{Binding, Cfg, Event, Field, Node, Point, Site};

/// `Field` numbers from here on name field paths; below it they are positions of linear fields.
const PATH_BASE: u32 = 1 << 16;

struct Info {
    name: Name,
    span: Span,
    /// For an owned `@linear` local: its linear fields, empty when it is not a record.
    linear: Option<Vec<Name>>,
    /// The exit node of the body that must have consumed it by then; none for an `inout`
    /// parameter, whose value is the caller's.
    exit: Option<Node>,
}

/// What a body saves of the enclosing one.
pub(crate) struct Body {
    cur: Node,
    exit: Node,
    loops: Vec<(Name, Node, Node)>,
    par: Branches,
}

pub(crate) enum Finding {
    /// `bound` is where the binding was made, for a name the source does not write (#4134).
    UseAfterMove {
        name: Name,
        bound: Span,
        at: Span,
        moved: Span,
    },
    /// A read of a value, or of a part of it, after a part it overlaps was moved out; `part` is
    /// how the source writes the part, when the move names it.
    UseAfterPartMove {
        name: Name,
        bound: Span,
        path: Name,
        part: Option<String>,
        at: Span,
        moved: Span,
    },
    NotConsumed {
        name: Name,
        at: Span,
        missing: Vec<Name>,
    },
    /// A write at `at` to `place` that may drop the `@linear` value there; `parts` are the
    /// fields still in it, when it is a record.
    Overwritten {
        place: String,
        at: Span,
        parts: Vec<Name>,
    },
    /// An `inout` parameter handed back at the exit `at` that it may have been moved out of.
    HandedBack { name: Name, at: Span, moved: Span },
}

pub(crate) struct Flow {
    cfg: Cfg,
    pub(crate) cur: Node,
    exit: Node,
    exits: Vec<Node>,
    /// Where failing paths go, from every body.
    failed: Node,
    /// Label, head and exit of each enclosing loop.
    loops: Vec<(Name, Node, Node)>,
    /// The `par` branches the walk is in; a closure body starts with none.
    pub(crate) par: Branches,
    jps: HashMap<Name, Node>,
    info: Vec<Info>,
    /// Each read's binding, field path, point and place, and the `par` branches it is in.
    reads: Vec<(Binding, Vec<Name>, Point, Span, Branches)>,
    /// The field paths moved out or written, each with its `Field` (offset by `PATH_BASE`).
    paths: Vec<(Binding, Vec<Name>)>,
    /// Each move by its site: the binding, place and node, how the source writes the part a
    /// field move takes, the path moved (empty for the whole value) and its `par` branches.
    moves: Vec<Move>,
    /// The reads in `reads` that hand an `inout` parameter back at an exit, by index.
    handed: HashSet<usize>,
    /// The entries of `reads` that write the field at their path, by index.
    writes: HashSet<usize>,
    /// Each field written whole, with its path.
    fills: Vec<(Binding, Field, Vec<Name>)>,
    overwrites: Vec<Overwrite>,
}

/// A write of the place `path` of `binding`, whose type is `@linear` with the linear fields
/// `parts`; `at` is just before it.
struct Overwrite {
    binding: Binding,
    path: Vec<Name>,
    parts: Vec<Name>,
    before: Point,
    at: Span,
}

struct Move {
    binding: Binding,
    at: Span,
    node: Node,
    part: Option<String>,
    path: Vec<Name>,
    par: Branches,
}

/// Where the bodies of one block's join points go on when they fall through (R764): after the
/// statement of the block that jumped to the join point, which a jump from another join point's
/// body leaves as that join point's own.
#[derive(Default)]
pub(crate) struct Falls<'b> {
    /// Each join point of the block and the node its body ends in.
    ends: Vec<(&'b str, Node)>,
    /// A statement of the block that jumps to the join point goes on at the node.
    after: Vec<(&'b str, Node)>,
    /// The body of the second join point jumps to the first.
    chains: Vec<(&'b str, &'b str)>,
}

impl<'b> Falls<'b> {
    /// The body of the join point `k`, which jumps to the block's join points `targets`, ends
    /// at `end`.
    pub(crate) fn body(&mut self, k: &'b str, end: Node, targets: &[&'b str]) {
        self.ends.push((k, end));
        self.chains.extend(targets.iter().map(|&t| (t, k)));
    }
}

/// The `par` branches a point is in, outermost first: each block's id and the branch's index.
pub(crate) type Branches = Vec<(usize, usize)>;

/// Two `par` branch stacks name different branches of one block.
fn siblings(a: &[(usize, usize)], b: &[(usize, usize)]) -> bool {
    a.iter()
        .any(|&(p, x)| b.iter().any(|&(q, y)| p == q && x != y))
}

impl Flow {
    pub(crate) fn new() -> Self {
        let mut cfg = Cfg::new();
        let cur = cfg.node();
        let exit = cfg.node();
        let failed = cfg.node();
        Flow {
            cfg,
            cur,
            exit,
            exits: vec![exit],
            failed,
            loops: Vec::new(),
            par: Vec::new(),
            jps: HashMap::new(),
            info: Vec::new(),
            reads: Vec::new(),
            paths: Vec::new(),
            moves: Vec::new(),
            handed: HashSet::new(),
            writes: HashSet::new(),
            fills: Vec::new(),
            overwrites: Vec::new(),
        }
    }

    /// A new binding, owned when `linear` is given. What it owns is consumed before the body exits
    /// when `owed`.
    pub(crate) fn bind(
        &mut self,
        name: &Name,
        span: Span,
        linear: Option<Vec<Name>>,
        owed: bool,
    ) -> Binding {
        let b = Binding(self.info.len() as u32);
        let owned = linear.is_some();
        self.info.push(Info {
            name: name.clone(),
            span,
            linear,
            exit: owed.then_some(self.exit),
        });
        self.cfg.push(self.cur, Event::Def { binding: b, owned });
        b
    }

    /// `b` now holds a closure value; `owned` when the closure took a `@linear` value by `sink`,
    /// so it is `@linear` too and is consumed whole, by its one call or a move (R816). The
    /// obligation is the value's: a later plain closure in the same `var` owns nothing.
    pub(crate) fn define_closure(&mut self, b: Binding, owned: bool) {
        if owned {
            self.info[b.0 as usize].linear = Some(Vec::new());
        }
        self.cfg.push(self.cur, Event::Def { binding: b, owned });
    }

    /// Whether `b` has held a `@linear` value or a closure that owns one.
    pub(crate) fn holds_linear(&self, b: Binding) -> bool {
        self.info[b.0 as usize].linear.is_some()
    }

    /// A whole-value assignment: the binding holds a fresh value.
    pub(crate) fn redefine(&mut self, b: Binding) {
        let owned = self.info[b.0 as usize].linear.is_some();
        self.cfg.push(self.cur, Event::Def { binding: b, owned });
    }

    /// A read of `b`, or of its field `path`.
    pub(crate) fn read(&mut self, b: Binding, path: &[Name], at: Span) {
        let site = Site(self.reads.len() as u32);
        let p = self.cfg.push(self.cur, Event::Use { binding: b, site });
        self.reads.push((b, path.to_vec(), p, at, self.par.clone()));
    }

    /// A write to the field `path` of `b`: what it is a part of must still be there, it need not.
    pub(crate) fn write(&mut self, b: Binding, path: &[Name], at: Span) {
        self.writes.insert(self.reads.len());
        self.read(b, path, at);
    }

    /// The walk is about to write the place `path` of `b`, which is of a `@linear` type with the
    /// linear fields `parts`: the write drops what is still there.
    pub(crate) fn overwrite(&mut self, b: Binding, path: &[Name], parts: Vec<Name>, at: Span) {
        self.overwrites.push(Overwrite {
            binding: b,
            path: path.to_vec(),
            parts,
            before: self.cfg.end(self.cur),
            at,
        });
    }

    /// The field `path` of `b` has been written: it and every part below it are there again.
    pub(crate) fn fill(&mut self, b: Binding, path: &[Name]) {
        let field = self.path_field(b, path);
        self.fills.push((b, field, path.to_vec()));
        self.cfg.push(self.cur, Event::Fill { binding: b, field });
    }

    /// What each written field covers: the moved paths below it, and the linear field it is.
    fn cover(&mut self) {
        for (b, field, path) in std::mem::take(&mut self.fills) {
            let below = |(i, (x, q)): (usize, &(Binding, Vec<Name>))| {
                (*x == b && q.starts_with(&path)).then(|| Field(PATH_BASE + i as u32))
            };
            let linear = self.info[b.0 as usize].linear.iter().flatten();
            let linear = linear.enumerate().filter(|(_, f)| path == [f.as_str()]);
            let fields = self.paths.iter().enumerate().filter_map(below);
            let fields = fields.chain(linear.map(|(i, _)| Field(i as u32)));
            let fields = fields.collect();
            self.cfg.cover(b, field, fields);
        }
    }

    /// The exit at `at` hands the `inout` parameters `bs` back whole: each is read there.
    pub(crate) fn hand_back(&mut self, bs: &[Binding], at: Span) {
        for &b in bs {
            self.handed.insert(self.reads.len());
            self.read(b, &[], at);
        }
    }

    fn path_field(&mut self, b: Binding, path: &[Name]) -> Field {
        let i = self
            .paths
            .iter()
            .position(|(x, p)| *x == b && p == path)
            .unwrap_or_else(|| {
                self.paths.push((b, path.to_vec()));
                self.paths.len() - 1
            });
        Field(PATH_BASE + i as u32)
    }

    /// Records a move of `path` out of `b` (empty for the whole value) and returns its site.
    fn record(&mut self, b: Binding, path: &[Name], at: Span, part: Option<String>) -> Site {
        let site = Site(self.moves.len() as u32);
        self.moves.push(Move {
            binding: b,
            at,
            node: self.cur,
            part,
            path: path.to_vec(),
            par: self.par.clone(),
        });
        site
    }

    /// The field at `path` leaves `b`, written `part` in the source when the move names it; the
    /// rest of `b` stays with it.
    pub(crate) fn move_path(&mut self, b: Binding, path: &[Name], at: Span, part: Option<String>) {
        let field = self.path_field(b, path);
        let site = self.record(b, path, at, part);
        self.cfg.push(
            self.cur,
            Event::MoveField {
                binding: b,
                field,
                site,
            },
        );
    }

    /// How many moves the walk has made, a mark for [`Flow::moved_since`].
    pub(crate) fn move_mark(&self) -> usize {
        self.moves.len()
    }

    /// The bindings moved, wholly or in part, since `mark` at a node `from` reaches, with where.
    pub(crate) fn moved_since(&self, mark: usize, from: Node) -> Vec<(Binding, Span)> {
        (self.moves[mark..].iter())
            .filter(|m| self.cfg.reaches(from, m.node))
            .map(|m| (m.binding, m.at))
            .collect()
    }

    pub(crate) fn moved(&mut self, b: Binding, at: Span) {
        let site = self.record(b, &[], at, None);
        self.cfg.push(self.cur, Event::Move { binding: b, site });
    }

    /// Ownership leaves `b` without making a later read a use after move: a return, a store
    /// into a value, a jump argument.
    pub(crate) fn release(&mut self, b: Binding) {
        self.cfg.push(self.cur, Event::Drop { binding: b });
    }

    /// Takes field `f` out of `b` when it is one of its linear fields.
    pub(crate) fn take(&mut self, b: Binding, f: &str, at: Span) {
        let Some(i) = self.info[b.0 as usize]
            .linear
            .as_ref()
            .and_then(|fs| fs.iter().position(|x| x == f))
        else {
            return;
        };
        let site = self.record(b, &[f.into()], at, None);
        let field = Field(i as u32);
        self.cfg.push(
            self.cur,
            Event::MoveField {
                binding: b,
                field,
                site,
            },
        );
    }

    pub(crate) fn node(&mut self) -> Node {
        self.cfg.node()
    }

    pub(crate) fn edge(&mut self, from: Node, to: Node) {
        self.cfg.edge(from, to);
    }

    /// A node entered from `from`.
    pub(crate) fn branch(&mut self, from: Node) -> Node {
        let n = self.cfg.node();
        self.cfg.edge(from, n);
        n
    }

    /// Control leaves for `to`; what follows is unreachable until a join.
    pub(crate) fn jump(&mut self, to: Option<Node>) {
        if let Some(to) = to {
            self.cfg.edge(self.cur, to);
        }
        self.cur = self.cfg.node();
    }

    /// The body returns here.
    pub(crate) fn exit(&mut self) {
        self.jump(Some(self.exit));
    }

    /// The statement just walked jumps to the block's join points `targets`: what follows it
    /// starts in a node of its own, where their bodies go on.
    pub(crate) fn after_jumps<'b>(&mut self, falls: &mut Falls<'b>, targets: &[&'b str]) {
        if targets.is_empty() {
            return;
        }
        self.cur = self.branch(self.cur);
        falls.after.extend(targets.iter().map(|&k| (k, self.cur)));
    }

    /// The block's statements are walked: each join point body that falls through goes on
    /// after each statement that jumped to it, directly or through other join points.
    pub(crate) fn link_falls(&mut self, falls: Falls<'_>) {
        let mut conts = falls.after;
        let mut grew = true;
        while grew {
            grew = false;
            for &(k, from) in &falls.chains {
                let more: Vec<Node> = (conts.iter())
                    .filter(|(j, _)| *j == from)
                    .map(|&(_, n)| n)
                    .filter(|n| !conts.contains(&(k, *n)))
                    .collect();
                grew |= !more.is_empty();
                conts.extend(more.into_iter().map(|n| (k, n)));
            }
        }
        for (k, end) in falls.ends {
            for &(_, n) in conts.iter().filter(|(j, _)| *j == k) {
                self.cfg.edge(end, n);
            }
        }
    }

    /// Whether control reaches the walk's current point from `entry`: at the end of a body
    /// walked from `entry`, whether the body can fall off its end.
    pub(crate) fn reaches_cur(&self, entry: Node) -> bool {
        self.cfg.reaches(entry, self.cur)
    }

    /// The walk is in the function's own body, not in a closure body inside it.
    pub(crate) fn in_fn_body(&self) -> bool {
        self.exits.first() == Some(&self.exit)
    }

    pub(crate) fn fail(&mut self) {
        self.jump(Some(self.failed));
    }

    /// The body may fail here and otherwise goes on (`?`). The failing edge hands the `inout`
    /// parameters `bs` back at `at`, and only it does.
    pub(crate) fn may_fail(&mut self, bs: &[Binding], at: Span) {
        let from = self.cur;
        if !bs.is_empty() {
            self.cur = self.branch(from);
            self.hand_back(bs, at);
        }
        self.cfg.edge(self.cur, self.failed);
        // An edge leaves a node after all its events, so the body goes on in a new one.
        self.cur = self.branch(from);
    }

    pub(crate) fn enter_loop(&mut self, label: &Name) -> Node {
        let head = self.branch(self.cur);
        self.cur = head;
        let exit = self.cfg.node();
        self.loops.push((label.clone(), head, exit));
        head
    }

    pub(crate) fn leave_loop(&mut self) {
        let (_, head, exit) = self.loops.pop().expect("entered");
        self.cfg.edge(self.cur, head);
        self.cur = exit;
    }

    /// Where `break` (or `continue`) of the loop labelled `label` goes.
    pub(crate) fn loop_target(&self, label: &str, cont: bool) -> Option<Node> {
        self.loops
            .iter()
            .rev()
            .find(|(l, ..)| l == label)
            .map(|&(_, head, exit)| if cont { head } else { exit })
    }

    pub(crate) fn declare_jp(&mut self, name: &Name) -> Option<Node> {
        let n = self.cfg.node();
        self.jps.insert(name.clone(), n)
    }

    pub(crate) fn jp(&self, name: &str) -> Option<Node> {
        self.jps.get(name).copied()
    }

    pub(crate) fn restore_jp(&mut self, name: &Name, prev: Option<Node>) {
        match prev {
            Some(n) => self.jps.insert(name.clone(), n),
            None => self.jps.remove(name),
        };
    }

    /// A closure body: entered from here, it returns to its caller, not to this body. The
    /// enclosing body goes on in a new node, as after `?`.
    pub(crate) fn enter_body(&mut self) -> Body {
        let entry = self.branch(self.cur);
        let resume = self.branch(self.cur);
        let exit = self.cfg.node();
        self.exits.push(exit);
        self.cur = entry;
        Body {
            cur: resume,
            exit: std::mem::replace(&mut self.exit, exit),
            loops: std::mem::take(&mut self.loops),
            par: std::mem::take(&mut self.par),
        }
    }

    pub(crate) fn leave_body(&mut self, saved: Body) {
        self.cfg.edge(self.cur, self.exit);
        self.cur = saved.cur;
        self.exit = saved.exit;
        self.loops = saved.loops;
        self.par = saved.par;
    }

    /// Ends the function body and reports, in order, each first use after move and each
    /// `@linear` local that some path leaves unconsumed.
    pub(crate) fn finish(mut self) -> Vec<Finding> {
        self.cfg.edge(self.cur, self.exit);
        self.cover();
        let sol = self.cfg.solve();
        let mut out = Vec::new();
        let mut reported = HashSet::new();
        for (i, (b, path, p, at, par)) in self.reads.iter().enumerate() {
            let (b, p, at) = (*b, *p, *at);
            if reported.contains(&b) {
                continue;
            }
            let info = &self.info[b.0 as usize];
            let (name, bound) = (info.name.clone(), info.span);
            if sol.maybe_moved(b, None, p) {
                reported.insert(b);
                let Site(last) = *sol.moves(b, p).last().expect("maybe-moved has a move");
                let moved = self.moves[last as usize].at;
                out.push(if self.handed.contains(&i) {
                    Finding::HandedBack { name, at, moved }
                } else {
                    Finding::UseAfterMove {
                        name,
                        bound,
                        at,
                        moved,
                    }
                });
                continue;
            }
            // A part overlaps the read when one path is a prefix of the other. A write needs only
            // what its field is a part of (RFC 0119).
            let write = self.writes.contains(&i);
            let overlap = sol
                .field_moves(b, p)
                .into_iter()
                .find_map(|(f, Site(site))| {
                    let q = &self.paths.get(f.0.checked_sub(PATH_BASE)? as usize)?.1;
                    let overlap = match write {
                        true => path.len() > q.len() && path.starts_with(q),
                        false => q.starts_with(path) || path.starts_with(q),
                    };
                    overlap.then(|| (q.join("."), site))
                });
            if let Some((q, site)) = overlap {
                reported.insert(b);
                out.push(Finding::UseAfterPartMove {
                    name,
                    bound,
                    path: q,
                    part: self.moves[site as usize].part.clone(),
                    at,
                    moved: self.moves[site as usize].at,
                });
                continue;
            }
            // A move of the value, or of a part the read overlaps, in a sibling branch.
            let sibling = self.moves.iter().find(|m| {
                m.binding == b
                    && siblings(par, &m.par)
                    && (m.path.starts_with(path) || path.starts_with(&m.path))
            });
            if let Some(m) = sibling {
                reported.insert(b);
                out.push(if m.path.is_empty() {
                    Finding::UseAfterMove {
                        name,
                        bound,
                        at,
                        moved: m.at,
                    }
                } else {
                    Finding::UseAfterPartMove {
                        name,
                        bound,
                        path: m.path.join("."),
                        part: m.part.clone(),
                        at,
                        moved: m.at,
                    }
                });
            }
        }
        for &exit in &self.exits {
            let Some(owned) = sol.owned_at(Point {
                node: exit,
                event: 0,
            }) else {
                continue;
            };
            for &b in &owned.may {
                let info = &self.info[b.0 as usize];
                let Some(fields) = info.linear.as_ref().filter(|_| info.exit == Some(exit)) else {
                    continue;
                };
                let missing: Vec<Name> = fields
                    .iter()
                    .enumerate()
                    .filter(|&(i, _)| !owned.holes.contains(&(b, Field(i as u32))))
                    .map(|(_, f)| f.clone())
                    .collect();
                if fields.is_empty() || !missing.is_empty() {
                    out.push(Finding::NotConsumed {
                        name: info.name.clone(),
                        at: info.span,
                        missing,
                    });
                }
            }
        }
        for w in &self.overwrites {
            let Some(owned) = sol.owned_at(w.before) else {
                continue;
            };
            if !owned.may.contains(&w.binding) {
                continue;
            }
            // A field taken out leaves nothing there to drop, whichever of its parts were.
            let taken = |part: Option<&Name>| {
                let at: Vec<&Name> = w.path.iter().chain(part).collect();
                owned.holes.iter().any(|&(b, Field(f))| {
                    let q = f.checked_sub(PATH_BASE).map(|i| &self.paths[i as usize].1);
                    b == w.binding && q.is_some_and(|q| at.iter().zip(q).all(|(x, y)| *x == y))
                })
            };
            let parts: Vec<Name> = (w.parts.iter().filter(|p| !taken(Some(p))).cloned()).collect();
            if !parts.is_empty() || (w.parts.is_empty() && !taken(None)) {
                let root = std::iter::once(&self.info[w.binding.0 as usize].name);
                let place = root.chain(&w.path).map(|n| n.as_str());
                out.push(Finding::Overwritten {
                    place: place.collect::<Vec<_>>().join("."),
                    at: w.at,
                    parts,
                });
            }
        }
        out
    }
}
