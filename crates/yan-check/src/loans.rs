//! Places and loans over Yan Core (RFC 0191 D4): one loan analysis on a control-flow graph.
//!
//! A place is a binding, by binding id, and a path of fields and elements (D1). A loan is a place
//! lent shared (a `let` argument at a `from` position) or unique (an `inout` one, or a closure's
//! `inout` capture), made at one program point (D4.1). Every value that can hold a view carries
//! an origin, the set of loans it holds, inferred and never written (D4.2): building a value
//! unions its parts' origins, with a tuple or record keeping one origin per part; reading a part,
//! matching and copying give the whole's origin; a call with no `from` clause gives its result
//! the origins of its arguments, and an `inout` argument takes the origins of the call's other
//! arguments, as a store into a container does (D4.3). A view made from a view is a loan on the
//! outer view's binding, and holds what that view holds (D4.4).
//!
//! A loan is live while a binding whose origin holds it may still be read, decided by binding
//! liveness on the graph. An access conflicts with a live loan on an overlapping place when the
//! modes conflict (E402); a live loan on a binding whose scope ends, a returned value, or an
//! `inout` parameter left holding a loan on a local, is E414 (D4.5).
//!
//! `views.rs` still runs; this pass reports only for functions where that one reports nothing,
//! until the differential gate of #3561 retires it.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use yan_core::ast::*;
use yan_core::bindings::Site;
use yan_diag::{Diagnostic, Span};

use super::{Globals, error, own, passing, views};

type Bid = usize;
type Lid = usize;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Step {
    Field(Name),
    /// An element, or an entry of a dict.
    Index(At),
    /// The run `[lo:hi]` of a `MutView`, from `std.mut_slices.slice_clamped` (D1).
    Slice(Bound, Bound),
}

/// What is known of where an element is.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct At {
    /// Its position, when that is a literal from the start.
    lit: Option<u128>,
    /// The `exclusive_check`s that it passed, and on which side of each (4.3).
    apart: Vec<(usize, bool)>,
}

impl At {
    fn meets(&self, o: &At) -> bool {
        let differ = matches!((self.lit, o.lit), (Some(a), Some(b)) if a != b);
        let checked = (self.apart.iter()).any(|&(n, side)| o.apart.contains(&(n, !side)));
        !differ && !checked
    }
}

/// An index or a key as written: its literal, or the binding that it names and the writes to that so far.
type Operand = (String, Option<(Bid, u32)>);

/// A slice bound, as far as it is known to hold one value (D1: a place's bounds are evaluated
/// once).
#[derive(Clone, Debug, PartialEq, Eq)]
enum Bound {
    /// `None`: the run starts at 0 or ends at the end.
    Open,
    Lit(i128),
    /// The value of an `i64` binding after its `n`th write in walk order: two reads with one
    /// `n` see one value, except across a loop that writes the binding or after a closure that
    /// can (`seal` drops those).
    Val(Bid, u32),
    /// A bound that may change, or may be `None`, so it proves no split.
    Unknown,
}

/// Whether two runs of one view are disjoint whatever the values: one ends where the other
/// starts, at one known position (`m[:k]` and `m[k:]` split at one position however `k` clamps),
/// or both are runs of non-negative literals that do not meet.
fn disjoint((lo1, hi1): (&Bound, &Bound), (lo2, hi2): (&Bound, &Bound)) -> bool {
    let at = |b: &Bound| matches!(b, Bound::Lit(_) | Bound::Val(..));
    if (at(hi1) && hi1 == lo2) || (at(hi2) && hi2 == lo1) {
        return true;
    }
    let lit = |b: &Bound, open: i128| match b {
        Bound::Open => Some(open),
        Bound::Lit(v) if *v >= 0 => Some(*v),
        _ => None,
    };
    let end = i128::MAX;
    match (lit(lo1, 0), lit(hi1, end), lit(lo2, 0), lit(hi2, end)) {
        (Some(a), Some(b), Some(c), Some(d)) => b <= c || d <= a,
        _ => false,
    }
}

#[derive(Clone, Debug)]
struct Pl {
    root: Bid,
    path: Vec<Step>,
}

impl Pl {
    /// 4.3's prefix rule: one path is a prefix of the other. An element overlaps every other
    /// step at its position but one at another literal position, or one that an
    /// `exclusive_check` told apart from it.
    fn overlaps(&self, o: &Pl) -> bool {
        self.root == o.root
            && (self.path.iter().zip(&o.path)).all(|(a, b)| match (a, b) {
                (Step::Field(x), Step::Field(y)) => x == y,
                (Step::Slice(a, b), Step::Slice(c, d)) => !disjoint((a, b), (c, d)),
                (Step::Index(a), Step::Index(b)) => a.meets(b),
                _ => true,
            })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Shared,
    Unique,
}

enum Loan {
    Made {
        place: Pl,
        mode: Mode,
        at: Span,
    },
    /// What a parameter holds when the function starts.
    Param(Bid),
    /// A guard a closure captured: the closure value carries it wherever it goes (R1037).
    Capture {
        guard: Bid,
        at: Span,
    },
}

/// How deep a joined value keeps its parts apart.
const DEPTH: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Val {
    Flat(BTreeSet<Lid>),
    /// A tuple's or record's origin per part, by field (`_0` for a tuple's first).
    Parts(BTreeMap<Name, Val>),
}

impl Default for Val {
    fn default() -> Self {
        Val::Flat(BTreeSet::new())
    }
}

impl Val {
    fn flat(&self) -> BTreeSet<Lid> {
        match self {
            Val::Flat(s) => s.clone(),
            Val::Parts(vs) => vs.values().flat_map(Val::flat).collect(),
        }
    }

    fn is_empty(&self) -> bool {
        match self {
            Val::Flat(s) => s.is_empty(),
            Val::Parts(vs) => vs.values().all(Val::is_empty),
        }
    }

    /// The join, with parts deeper than [`DEPTH`] flattened, so that a loop that wraps a value
    /// in a recursive sum reaches a fixed point.
    fn join(&self, o: &Val) -> Val {
        if self == o {
            return self.clone();
        }
        self.join_parts(o).capped(DEPTH)
    }

    fn capped(self, depth: usize) -> Val {
        match self {
            Val::Parts(_) if depth == 0 => Val::Flat(self.flat()),
            Val::Parts(vs) => Val::Parts(
                (vs.into_iter())
                    .map(|(k, v)| (k, v.capped(depth - 1)))
                    .collect(),
            ),
            v => v,
        }
    }

    fn join_parts(&self, o: &Val) -> Val {
        match (self, o) {
            _ if o.is_empty() => self.clone(),
            _ if self.is_empty() => o.clone(),
            (Val::Parts(a), Val::Parts(b)) => {
                let mut out = a.clone();
                for (k, v) in b {
                    let j = out.get(k).map_or_else(|| v.clone(), |o| o.join_parts(v));
                    out.insert(k.clone(), j);
                }
                Val::Parts(out)
            }
            _ => Val::Flat(&self.flat() | &o.flat()),
        }
    }

    /// `self` with `v` stored at `path`: a field part is replaced, and from the first element
    /// step, or a part not kept apart, `v` is added.
    fn put(self, path: &[Step], v: Val) -> Val {
        match (path, self) {
            ([], _) => v,
            ([Step::Field(f), rest @ ..], Val::Parts(mut vs)) => {
                let p = vs.remove(f).unwrap_or_default().put(rest, v);
                vs.insert(f.clone(), p);
                Val::Parts(vs)
            }
            ([Step::Field(f), rest @ ..], o) if o.is_empty() => {
                Val::Parts(BTreeMap::from([(f.clone(), Val::default().put(rest, v))]))
            }
            (_, o) => o.join(&v),
        }
    }

    fn part(&self, f: &str) -> Val {
        match self {
            Val::Parts(vs) => vs.get(f).cloned().unwrap_or_default(),
            v => v.clone(),
        }
    }

    /// `self` with the loan `l` in every part.
    fn with(self, l: Lid) -> Val {
        match self {
            Val::Flat(mut s) => {
                s.insert(l);
                Val::Flat(s)
            }
            Val::Parts(vs) => Val::Parts(vs.into_iter().map(|(k, v)| (k, v.with(l))).collect()),
        }
    }

    /// `self` without the loans in `drop`.
    fn without(self, drop: &BTreeSet<Lid>) -> Val {
        match self {
            Val::Flat(s) => Val::Flat(&s - drop),
            Val::Parts(vs) => {
                Val::Parts(vs.into_iter().map(|(k, v)| (k, v.without(drop))).collect())
            }
        }
    }
}

/// How a value is computed from the bindings before a node.
#[derive(Clone, Debug)]
enum Ve {
    /// A binding's value, then a part (`Some`) or the whole flattened (`None`) per step.
    Var(Bid, Vec<Option<Name>>),
    Parts(Vec<(Name, Ve)>),
    Union(Vec<Ve>),
    Loan(Lid),
    /// The value with the loan in every part: a reborrow keeps its parts apart.
    With(Box<Ve>, Lid),
}

type State = HashMap<Bid, Val>;

/// Each loan an `inout` capture makes, with the place it captures (`Graph::by_ref`).
type ByRef = BTreeMap<Lid, Pl>;

fn eval(e: &Ve, st: &State) -> Val {
    match e {
        Ve::Var(b, sel) => {
            let mut v = st.get(b).cloned().unwrap_or_default();
            for s in sel {
                v = match s {
                    Some(f) => v.part(f),
                    None => Val::Flat(v.flat()),
                };
            }
            v
        }
        Ve::Parts(xs) => Val::Parts(xs.iter().map(|(f, x)| (f.clone(), eval(x, st))).collect()),
        Ve::Union(xs) => Val::Flat(xs.iter().flat_map(|x| eval(x, st).flat()).collect()),
        Ve::Loan(l) => Val::Flat(BTreeSet::from([*l])),
        Ve::With(x, l) => eval(x, st).with(*l),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Read,
    Write,
    Assign,
    Move,
    Lend(Mode),
}

impl Kind {
    /// Whether this access conflicts with a live loan of mode `m`. A plain read conflicts with
    /// none: a list is read while a `MutView` of it is live (R1411), as the older pass allows.
    fn conflicts(self, m: Mode) -> bool {
        match self {
            Kind::Read => false,
            Kind::Lend(Mode::Shared) => m == Mode::Unique,
            _ => true,
        }
    }

    fn reads(self) -> bool {
        matches!(self, Kind::Read | Kind::Lend(Mode::Shared))
    }

    fn key(self) -> &'static str {
        match self {
            Kind::Read | Kind::Lend(Mode::Shared) => "E402.source_lent",
            Kind::Write | Kind::Lend(Mode::Unique) => "E402.source_written",
            Kind::Assign => "E402.source_assigned",
            Kind::Move => "E402.source_moved",
        }
    }
}

struct Access {
    /// The binding that the statement names, which may itself stand for a part of another.
    by: Bid,
    place: Pl,
    kind: Kind,
    at: Span,
    /// The access happens after the node's own reads (the target of an assignment), so only
    /// what is read later keeps a loan against it.
    after: bool,
}

/// A `var` of a part: its node, its binding, the part, the steps that name it and where.
struct Open {
    n: usize,
    b: Bid,
    part: Pl,
    steps: Steps,
    at: Span,
}

/// A place as written: its root, and each step's text or the binding an index names, with the
/// writes of that so far.
type Steps = (Bid, Vec<Operand>);

#[derive(Default)]
struct Node {
    span: Span,
    call: bool,
    succ: Vec<usize>,
    uses: Vec<Bid>,
    acc: Vec<Access>,
    /// Strong definitions, which replace the binding's value.
    defs: Vec<(Bid, Ve)>,
    /// Stores at a path in a binding: through known fields they replace that part, and from
    /// the first element step on they add to it.
    weak: Vec<(Bid, Vec<Step>, Ve)>,
    /// Closures the node's call may run, with what it may pass them: each by-reference
    /// capture (`Graph::by_ref`) the first holds takes what the second holds.
    calls: Vec<(Ve, Ve)>,
    /// Bindings whose scope ends here.
    dead: Vec<Bid>,
    /// What a `ret` or `become` returns, the statement and the value returned.
    ret: Option<(Ve, Span, Span)>,
    /// The function ends here, so its `inout` parameters go back to the caller.
    exit: bool,
    /// Loans made here.
    made: Vec<Lid>,
    /// Bindings replaced here, each with the loans that lend it again (D4.4), which its new
    /// value drops: a binding holds no loan on itself, nor a jump's parameter on another
    /// parameter that the jump rebinds. `Graph::seal` adds the loans rooted at the binding.
    unlend: Vec<(Bid, BTreeSet<Lid>)>,
    /// Entered with its predecessor's state, not its output: the failing edge of `x = f()?`,
    /// on which `x` is never assigned. It carries the call's own stores (`inout` effects).
    before: bool,
}

struct Binding {
    name: Name,
    /// Its type can hold a loan: a view, a closure, an arena reference, or one containing one.
    carries: bool,
    copy: bool,
    /// Its type owns storage a view can point into (`views::owns_storage`); unknown counts.
    owns: bool,
    /// Its type holds a `MutView`: a copy of it is a unique view, made by lending it (D4.4).
    unique: bool,
    /// Its type keeps views in it (`keeps_views`, R1433).
    keeps: bool,
    /// Its type holds a `MutView` or an arena `Ref`, in a field included, or is unknown: a
    /// store through a copy of one lands in it without being a store into it.
    indirect: bool,
    param: Option<Conv>,
    /// A `match` binder names a part of its scrutinee: this place (D1).
    alias: Option<Pl>,
    /// A closure: whether each parameter passes its argument's sources to the result (R1435).
    passes: Option<Vec<bool>>,
    /// A closure literal: whether its body lets each argument's guard captures escape (R1037).
    sinks: Option<Vec<bool>>,
    /// Its type holds a `MutexGuard`: read only by the guard's own functions or as a `match`
    /// scrutinee (R1023, R1038).
    guard: bool,
}

impl Binding {
    fn writes_back(&self) -> bool {
        writes_back(self.param, self.unique)
    }
}

/// A parameter whose stores the caller sees after the call: an `inout` one, or a `MutView`
/// (`unique`) one, which writes the caller's elements (4.5, R1433).
pub(super) fn writes_back(param: Option<Conv>, unique: bool) -> bool {
    param == Some(Conv::Inout) || (param == Some(Conv::Let) && unique)
}

struct LoopCx {
    label: Name,
    head: usize,
    exit: usize,
    depth: usize,
}

struct JpCx {
    name: Name,
    params: Vec<Bid>,
    entry: usize,
    end: Option<usize>,
    depth: usize,
    jumped: bool,
    /// The join points its body jumps to: where their bodies fall through, it resumes.
    chain: Vec<usize>,
}

struct Graph<'g, 'm> {
    g: &'g Globals<'m>,
    nodes: Vec<Node>,
    binds: Vec<Binding>,
    loans: Vec<Loan>,
    /// Loans that lend a unique view again (D4.4): each borrows only what that view holds,
    /// which the value holds too, so it can conflict but outlives nothing.
    relent: HashSet<Lid>,
    /// The loans of names that stand for a part of another binding, each on that part: it keeps its
    /// value while the name may be read, and the name is never what conflicts with its own loan.
    named: HashSet<Lid>,
    /// Each such name, with its loan: the name holds it wherever it is live, and no other does but a
    /// closure that captures the name, so the loan is in no state (`origins`).
    stands: HashMap<Bid, Lid>,
    /// Each `var` of a part, with its node and the part: it is that part, changed in place until an
    /// assignment puts it back (`backs`, each with its node).
    opens: Vec<Open>,
    /// The binding each name for a part was made from, as the source names it.
    made_from: HashMap<Bid, Bid>,
    backs: HashSet<(usize, Bid)>,
    /// The loans a closure's `inout` captures make, each on the place it captures, where that
    /// place can hold a loan: a call that may run the closure may store there (4.5, #3808).
    by_ref: ByRef,
    /// Each store into an `inout` parameter: its node, the parameter, the value stored and
    /// where that value is written.
    into: Vec<(usize, Bid, Ve, Span)>,
    scopes: Vec<Vec<(Name, Bid)>>,
    /// The `let`s of `par` branch join point bodies whose names the `par` exports
    /// (`bindings::jp_exports`), and their bindings: these outlive the body, to the end of the
    /// block that holds the `par`.
    jp_exports: HashMap<*const Stmt, Vec<Name>>,
    kept: HashSet<Bid>,
    loops: Vec<LoopCx>,
    jps: Vec<JpCx>,
    /// The names the statement being built consumes (`own::consumed`).
    consumed: HashSet<Name>,
    /// Each binding a closure captures by `let`, at the node that makes the closure.
    captures: Vec<(usize, Bid, Span)>,
    /// Each binding passed `sink`, at the node of the call: it may outlive this body.
    sunk: Vec<(usize, Bid)>,
    /// Each closure-holding argument passed `sink` to a user function, at its call's node: it
    /// escapes even where the result carries it on (4.6, #3333).
    escaping: Vec<(usize, Bid, Span)>,
    /// Each closure literal made in this body, with its captures as parameters of their types
    /// where every type is known: `check` checks its body's operands as a body of its own.
    lits: Vec<(Closure, Vec<Param>)>,
    /// The capabilities among the parameters, with their types, for a closure that captures one.
    cap_types: HashMap<Bid, Named>,
    /// Writes so far of each binding, the loop heads around each binding's declaration, each
    /// write and each read as a bound (`Bound::Val`), and the bindings closures capture
    /// `inout`.
    gens: HashMap<Bid, u32>,
    /// The operands that the `exclusive_check`s right before this statement told apart, each with the
    /// check's number and side.
    apart: Vec<(Operand, (usize, bool))>,
    checks: usize,
    decl_loops: HashMap<Bid, Vec<usize>>,
    writes: Vec<(Bid, Vec<usize>)>,
    reads: Vec<(Bid, u32, Vec<usize>)>,
    inout_caps: HashSet<Bid>,
    /// The loans those captures make: the closure may write the place in any call it reaches.
    capture_loans: HashSet<Lid>,
    /// Guard captures that closure literals' bodies let escape.
    inner: Vec<Esc>,
    /// In a closure literal's body: the node of the enclosing body that makes it, and each
    /// capture's binding there.
    outer: usize,
    caps: HashMap<Bid, Bid>,
    /// In a closure literal's body: the index of each parameter's binding.
    args: HashMap<Bid, usize>,
    /// What the closure literal just made passes on and lets escape (`literal`).
    closure_passes: Option<Vec<bool>>,
    closure_sinks: Option<Vec<bool>>,
    /// Each argument of a `become`, at its node: none may borrow a caller local (R260).
    tails: Vec<(usize, Bid, Span)>,
    /// Bindings that hold one value for their whole scope: `let` locals and `let` parameters.
    fixed: HashSet<Bid>,
    /// An immutable `Option[i64]` binding made as `Some { value: x }`: the bound `x` gives.
    somes: HashMap<Bid, Bound>,
    /// The body's type parameters: a closure parameter of such a type passes its sources on.
    tparams: HashSet<String>,
    /// The next access is one a guard allows: a guard function's `let` argument, a `match`
    /// scrutinee, or a closure capture (escape is the loans' rule, R1037).
    guard_ok: bool,
    /// The `try_lock` option the previous statement bound, with its call: the statement after
    /// it must match on it (R1038).
    try_lock: Option<(Bid, Span)>,
    /// A guard passed on, returned, rebound or stored (R1023), and a `try_lock` option not
    /// matched where it is made (R1038), each with its message key.
    misplaced: Vec<(Span, &'static str)>,
}

impl<'g, 'm> Graph<'g, 'm> {
    fn new(g: &'g Globals<'m>, tparams: HashSet<String>) -> Self {
        Graph {
            g,
            nodes: Vec::new(),
            binds: Vec::new(),
            loans: Vec::new(),
            relent: HashSet::new(),
            named: HashSet::new(),
            stands: HashMap::new(),
            opens: Vec::new(),
            made_from: HashMap::new(),
            backs: HashSet::new(),
            by_ref: ByRef::new(),
            into: Vec::new(),
            scopes: vec![Vec::new()],
            jp_exports: HashMap::new(),
            kept: HashSet::new(),
            loops: Vec::new(),
            jps: Vec::new(),
            consumed: HashSet::new(),
            captures: Vec::new(),
            lits: Vec::new(),
            cap_types: HashMap::new(),
            gens: HashMap::new(),
            apart: Vec::new(),
            checks: 0,
            decl_loops: HashMap::new(),
            writes: Vec::new(),
            reads: Vec::new(),
            inout_caps: HashSet::new(),
            capture_loans: HashSet::new(),
            sunk: Vec::new(),
            escaping: Vec::new(),
            inner: Vec::new(),
            outer: 0,
            caps: HashMap::new(),
            args: HashMap::new(),
            closure_passes: None,
            closure_sinks: None,
            tails: Vec::new(),
            fixed: HashSet::new(),
            somes: HashMap::new(),
            tparams,
            guard_ok: false,
            try_lock: None,
            misplaced: Vec::new(),
        }
    }

    /// Which parameters of the closure literal `c`, made at node `n`, reach what it returns: a
    /// literal's body shows what each parameter passes on (R1435), where its type alone would
    /// say any can. Also the guard captures its body lets escape (`guard_escapes`) and the
    /// guards it misplaces.
    fn literal(&self, n: usize, c: &Closure, outer: &HashMap<Bid, Type>) -> LiteralScan {
        let mut gr = Graph::new(self.g, self.tparams.clone());
        gr.outer = n;
        let entry = gr.node(Span::default(), None);
        let mut start = State::new();
        let mut types = HashMap::new();
        // A capture shadows any global of its name. It keeps its type, so a guard stays a
        // guard, and what it holds is what the enclosing binding holds where the literal is
        // made.
        for (_, name, _) in &c.captures {
            let ob = self.lookup(name);
            let ty = ob.and_then(|ob| outer.get(&ob));
            let cb = gr.declare(name, ty, None);
            if let Some(t) = ty {
                types.insert(cb, t.clone());
            }
            if let Some(ob) = ob {
                gr.binds[cb].guard = self.binds[ob].guard;
                if self.binds[ob].passes.is_some() {
                    gr.binds[cb].passes = self.binds[ob].passes.clone();
                }
                gr.binds[cb].sinks = self.binds[ob].sinks.clone();
                gr.caps.insert(cb, ob);
                let l = gr.loans.len();
                gr.loans.push(Loan::Param(cb));
                start.insert(cb, Val::Flat(BTreeSet::from([l])));
            }
        }
        let mut params = Vec::new();
        for p in &c.params {
            let Param::Value { name, ty, conv, .. } = p else {
                params.push(None);
                continue;
            };
            let b = gr.declare(name, Some(ty), Some(*conv));
            types.insert(b, ty.clone());
            gr.args.insert(b, params.len());
            let l = gr.loans.len();
            gr.loans.push(Loan::Param(b));
            start.insert(b, Val::Flat(BTreeSet::from([l])));
            params.push(Some(b));
        }
        gr.block(&c.body, Some(entry), &mut types);
        gr.seal();
        let ins = origins(&gr.nodes, &gr.by_ref, start);
        let mut reached = HashSet::new();
        for (n, st) in gr.nodes.iter().zip(&ins) {
            if let Some((ve, ..)) = &n.ret {
                for l in eval(ve, st).flat() {
                    reached.insert(match &gr.loans[l] {
                        Loan::Made { place, .. } => place.root,
                        Loan::Param(b) => *b,
                        Loan::Capture { guard, .. } => *guard,
                    });
                }
            }
        }
        let passes = (params.iter())
            .map(|b| b.is_some_and(|b| reached.contains(&b)))
            .collect();
        let mut sinks = vec![false; params.len()];
        let mut inner = Vec::new();
        for e in guard_escapes(&gr, &ins, &types, Some(&c.ret)) {
            match e {
                Esc::Arg(k) => sinks[k] = true,
                e => inner.push(e),
            }
        }
        (passes, sinks, inner, gr.misplaced)
    }

    /// Whether a value of type `t` can hold a closure, and so a guard it captured.
    fn holds_closure(&self, t: &Type) -> bool {
        views::holds_closure(self.g, t, &self.tparams)
    }

    fn node(&mut self, span: Span, pred: Option<usize>) -> usize {
        let n = self.nodes.len();
        self.nodes.push(Node {
            span,
            ..Node::default()
        });
        if let Some(p) = pred {
            self.nodes[p].succ.push(n);
        }
        n
    }

    /// Adds to each node's `unlend` loans the reborrows rooted at its binding, once every loan
    /// is made.
    fn seal(&mut self) {
        // A read inside a loop that writes the binding, declared outside it, may see another
        // iteration's value; a closure that captures it `inout` writes it unseen.
        let unsettled: HashSet<(Bid, u32)> = (self.reads.iter())
            .filter(|(b, _, around)| {
                self.inout_caps.contains(b)
                    || (self.writes.iter()).any(|(w, wl)| {
                        w == b
                            && around.iter().any(|l| {
                                wl.contains(l)
                                    && !self.decl_loops.get(b).is_some_and(|d| d.contains(l))
                            })
                    })
            })
            .map(|&(b, g, _)| (b, g))
            .collect();
        let settle = |p: &mut Pl| {
            for s in &mut p.path {
                if let Step::Slice(lo, hi) = s {
                    for b in [lo, hi] {
                        if matches!(b, Bound::Val(v, g) if unsettled.contains(&(*v, *g))) {
                            *b = Bound::Unknown;
                        }
                    }
                }
            }
        };
        for a in self.nodes.iter_mut().flat_map(|n| &mut n.acc) {
            settle(&mut a.place);
        }
        for l in &mut self.loans {
            if let Loan::Made { place, .. } = l {
                settle(place);
            }
        }
        let loans = &self.loans;
        let relent = &self.relent;
        for node in &mut self.nodes {
            for (b, drop) in &mut node.unlend {
                drop.extend((relent.iter().copied()).filter(
                    |&l| matches!(&loans[l], Loan::Made { place, .. } if place.root == *b),
                ));
            }
        }
    }

    /// A loan a live binding holds at the head of a loop it was made in came round the back
    /// edge, so a bound on a binding declared in that loop is another iteration's value: it
    /// proves no split.
    fn carry(&mut self, ins: &[State], live: &[BTreeSet<Bid>]) {
        let heads: BTreeSet<usize> = self.decl_loops.values().flatten().copied().collect();
        let back: Vec<(Lid, usize)> = (heads.into_iter())
            .flat_map(|h| {
                (ins[h].iter())
                    .filter(move |(b, _)| live[h].contains(b))
                    .flat_map(|(_, v)| v.flat())
                    .map(move |l| (l, h))
            })
            .collect();
        let decl = &self.decl_loops;
        for (l, h) in back {
            if let Loan::Made { place, .. } = &mut self.loans[l] {
                for s in &mut place.path {
                    if let Step::Slice(lo, hi) = s {
                        for b in [lo, hi] {
                            if matches!(b, Bound::Val(v, _) if decl.get(v).is_some_and(|d| d.contains(&h)))
                            {
                                *b = Bound::Unknown;
                            }
                        }
                    }
                }
            }
        }
    }

    fn edge(&mut self, from: Option<usize>, to: usize) {
        if let Some(f) = from {
            self.nodes[f].succ.push(to);
        }
    }

    fn lookup(&self, n: &str) -> Option<Bid> {
        (self.scopes.iter().rev().flat_map(|s| s.iter().rev()))
            .find(|(m, _)| m == n)
            .map(|&(_, b)| b)
    }

    fn loop_heads(&self) -> Vec<usize> {
        self.loops.iter().map(|l| l.head).collect()
    }

    /// Counts a write to `b` for its bounds (`Bound::Val`).
    fn wrote(&mut self, b: Bid, kind: Kind) {
        if !matches!(kind, Kind::Read | Kind::Lend(Mode::Shared)) {
            *self.gens.entry(b).or_default() += 1;
            let around = self.loop_heads();
            self.writes.push((b, around));
        }
    }

    fn declare(&mut self, name: &str, ty: Option<&Type>, param: Option<Conv>) -> Bid {
        let b = self.binds.len();
        let around = self.loop_heads();
        self.decl_loops.insert(b, around);
        // A guard, or the option `try_lock` returns; a container that holds one was already
        // reported where the guard was stored in it.
        let is_guard = |t: &Type| self.g.ctors.is_guard(t);
        let guard = ty.is_some_and(|t| {
            is_guard(t)
                || matches!(t, Type::Named(n) if n.path == ["Option"]
                    && matches!(n.args.as_slice(), [TArg::Type(a)] if is_guard(a)))
        });
        let carries = ty.is_none_or(|t| carries(self.g, t));
        let copy = ty.is_some_and(|t| self.g.ctors.is_copy(t));
        let owns = ty.is_none_or(|t| views::owns_storage(self.g, t));
        let unique = ty.is_some_and(|t| views::holds_mut_view(self.g, t));
        let keeps = ty.is_some_and(|t| keeps_views(self.g, t));
        let indirect = ty
            .is_none_or(|t| views::holds_mut_view(self.g, t) || views::holds_arena_ref(self.g, t));
        let passes = match ty {
            Some(Type::Fn(f)) => Some(
                (f.params.iter())
                    .map(|(_, t)| {
                        views::carries_view(self.g, t)
                            || views::holds_ref(&self.g.ctors, t)
                            || own::mentions(t, &self.tparams)
                    })
                    .collect(),
            ),
            _ => None,
        };
        self.binds.push(Binding {
            name: name.to_owned(),
            carries,
            copy,
            owns,
            unique,
            keeps,
            indirect,
            param,
            alias: None,
            passes,
            sinks: None,
            guard,
        });
        self.scopes
            .last_mut()
            .expect("a scope")
            .push((name.to_owned(), b));
        b
    }

    /// Gives `b` the value `v` at node `n`, as nothing when its type holds no loan.
    fn def(&mut self, n: usize, b: Bid, v: Ve) {
        let v = if self.binds[b].carries {
            v
        } else {
            Ve::Union(Vec::new())
        };
        self.nodes[n].defs.push((b, v));
    }

    /// Stores the value `v` at `path` in `b` at node `n`; with no path, adds it to what `b` holds.
    fn weak(&mut self, n: usize, b: Bid, path: Vec<Step>, v: Ve) {
        if self.binds[b].carries {
            self.nodes[n].weak.push((b, path, v));
        }
    }

    /// Notes that node `n` stores `v`, written at `at`, in `b`, if `b` is an `inout` parameter.
    fn store_into(&mut self, n: usize, b: Bid, v: &Ve, at: Span) {
        if self.binds[b].writes_back() && self.binds[b].carries {
            self.into.push((n, b, v.clone(), at));
        }
    }

    fn loan(&mut self, n: usize, mut place: Pl, mode: Mode, at: Span) -> Lid {
        let l = self.loans.len();
        // A view may live into the next pass of a loop, where a check tells other elements apart.
        for s in &mut place.path {
            if let Step::Index(at) = s {
                at.apart.clear();
            }
        }
        self.loans.push(Loan::Made { place, mode, at });
        self.nodes[n].made.push(l);
        l
    }

    /// Has the new binding `b` stand for `place` from node `n` on: its storage is that place's, so it
    /// holds a loan on it (R1462).
    fn stand_for(&mut self, n: usize, b: Bid, from: Option<Bid>, place: Pl, at: Span) {
        self.made_from.extend(from.map(|f| (b, f)));
        let l = self.loan(n, place.clone(), Mode::Shared, at);
        self.relent.insert(l);
        self.named.insert(l);
        self.stands.insert(b, l);
        self.binds[b].alias = Some(place);
    }

    /// `p` as written here, to tell whether a later place is the same.
    fn steps(&self, p: &Place) -> Option<Steps> {
        let steps = (p.projs.iter())
            .map(|s| match s {
                Proj::Field(f, _) => Some((f.to_string(), None)),
                Proj::Index(a) | Proj::Entry(a, _) => self.operand(a),
            })
            .collect::<Option<_>>()?;
        Some((self.lookup(&p.root)?, steps))
    }

    fn operand(&self, a: &Atom) -> Option<Operand> {
        match a {
            Atom::Lit(l, _) => Some((format!("{l:?}"), None)),
            Atom::Name(x, _) => {
                let b = self.lookup(x)?;
                let writes = self.gens.get(&b).copied().unwrap_or(0);
                Some((String::new(), Some((b, writes))))
            }
        }
    }

    /// Notes what `s` shows of the operands of the statements after it: a passed `exclusive_check`
    /// tells its two apart, until a statement that is none and reads no place.
    fn tell_apart(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Rhs(Rhs::Call(c)) if c.path == ["exclusive_check"] => {
                let sides = c.args.iter().filter_map(|a| match a {
                    Arg::Value(_, a, _) => self.operand(a),
                    _ => None,
                });
                if let [a, b] = &sides.collect::<Vec<_>>()[..] {
                    self.checks += 1;
                    let (n, a, b) = (self.checks, a.clone(), b.clone());
                    self.apart.extend([(a, (n, false)), (b, (n, true))]);
                }
            }
            StmtKind::Let {
                rhs: Rhs::Proj(_), ..
            } => {}
            _ => self.apart.clear(),
        }
    }

    fn at(&self, a: &Atom, lit: Option<u128>) -> At {
        let of = self.operand(a);
        let passed = (self.apart.iter()).filter(|(o, _)| of.as_ref() == Some(o));
        At {
            lit,
            apart: passed.map(|(_, side)| *side).collect(),
        }
    }

    /// `b` is `v` or a name for a part of it.
    fn within(&self, mut b: Bid, v: Bid) -> bool {
        while b != v {
            let Some(&f) = self.made_from.get(&b) else {
                return false;
            };
            b = f;
        }
        true
    }

    /// The parts (`opens`) that are not put back where each node starts, each with whether it has
    /// been changed by then.
    fn open_parts(&self) -> Vec<BTreeMap<usize, bool>> {
        let mut open = vec![BTreeMap::<usize, bool>::new(); self.nodes.len()];
        let mut work: Vec<usize> = self.opens.iter().map(|o| o.n).collect();
        while let Some(i) = work.pop() {
            let changes = |v: Bid| {
                (self.nodes[i].acc.iter()).any(|a| !a.kind.reads() && self.within(a.by, v))
            };
            let mut out: BTreeMap<usize, bool> = (open[i].iter())
                .map(|(&k, &changed)| (k, self.opens[k].b, changed))
                .filter(|&(_, v, _)| !self.backs.contains(&(i, v)))
                .map(|(k, v, changed)| (k, changed || changes(v)))
                .collect();
            out.extend(
                (0..self.opens.len())
                    .filter(|&k| self.opens[k].n == i)
                    .map(|k| (k, false)),
            );
            for &s in &self.nodes[i].succ {
                let mut grew = false;
                for (&k, &changed) in &out {
                    let was = open[s].get(&k).copied();
                    if was.is_none() || changed && was == Some(false) {
                        open[s].insert(k, changed);
                        grew = true;
                    }
                }
                if grew {
                    work.push(s);
                }
            }
        }
        open
    }

    /// Reads (or, where the statement consumes it, moves) the name `a` at node `n`.
    fn atom(&mut self, n: usize, a: &Atom) -> Option<Ve> {
        let Atom::Name(x, at) = a else {
            return None;
        };
        let b = self.lookup(x)?;
        // A `var` of a part is put back, which moves nothing (`opens`).
        let open = self.opens.iter().any(|o| o.b == b);
        let kind = if self.consumed.contains(x) && !self.binds[b].copy && !open {
            Kind::Move
        } else {
            Kind::Read
        };
        self.access(n, b, Vec::new(), kind, *at);
        Some(Ve::Var(b, Vec::new()))
    }

    /// A copy of a unique view is itself one, so it is made by lending the place copied from
    /// uniquely (D4.4): two unique views held in distinct places then never overlap unnoticed.
    /// The copy holds that loan beside what the original holds. The copy's accesses at node `n`
    /// begin at `from`; the last read among them is of the place copied.
    fn reborrow(&mut self, n: usize, from: usize, v: Ve) -> Ve {
        let Some(a) = (self.nodes[n].acc[from..].iter_mut().rev()).find(|a| a.kind == Kind::Read)
        else {
            return v;
        };
        a.kind = Kind::Lend(Mode::Unique);
        let (place, at) = (a.place.clone(), a.at);
        let l = self.loan(n, place, Mode::Unique, at);
        self.relent.insert(l);
        Ve::With(Box::new(v), l)
    }

    /// Reads the name `a` at node `n` as a copy of its value: of a unique view, a reborrow.
    fn copy_atom(&mut self, n: usize, a: &Atom) -> Option<Ve> {
        let from = self.nodes[n].acc.len();
        let v = self.atom(n, a)?;
        let unique =
            matches!(a, Atom::Name(x, _) if self.lookup(x).is_some_and(|b| self.binds[b].unique));
        Some(if unique { self.reborrow(n, from, v) } else { v })
    }

    fn access(&mut self, n: usize, b: Bid, path: Vec<Step>, kind: Kind, at: Span) {
        // Through `g.value` the guard is a place (R1035); only the whole guard is second-class.
        if !std::mem::take(&mut self.guard_ok) && self.binds[b].guard && path.is_empty() {
            self.misplaced.push((at, "E414.mutexguard_passed_returned"));
        }
        self.nodes[n].uses.push(b);
        let place = self.pl(b, path);
        self.wrote(place.root, kind);
        self.nodes[n].acc.push(Access {
            by: b,
            place,
            kind,
            at,
            after: false,
        });
    }

    /// The place `path` in `b`, through the part of a scrutinee `b` names.
    /// The bound an `i64` atom gives: a literal, or a binding's value.
    fn int_bound(&mut self, a: &Atom) -> Bound {
        match a {
            Atom::Lit(Literal::Int(t), _) => int_parts(t)
                .and_then(|(neg, m)| i128::try_from(m).ok().map(|v| if neg { -v } else { v }))
                .map_or(Bound::Unknown, Bound::Lit),
            Atom::Name(x, _) => match self.lookup(x) {
                Some(b) => {
                    let g = self.gens.get(&b).copied().unwrap_or(0);
                    let around = self.loop_heads();
                    self.reads.push((b, g, around));
                    Bound::Val(b, g)
                }
                None => Bound::Unknown,
            },
            Atom::Lit(..) => Bound::Unknown,
        }
    }

    /// The bound an `Option[i64]` atom gives: `None` is open, `Some { value: x }` is `x`'s.
    fn opt_bound(&self, a: &Atom) -> Bound {
        match a {
            Atom::Name(x, _) => match self.lookup(x) {
                Some(b) => self.somes.get(&b).cloned().unwrap_or(Bound::Unknown),
                None if x == "None" => Bound::Open,
                None => Bound::Unknown,
            },
            Atom::Lit(..) => Bound::Unknown,
        }
    }

    fn pl(&self, b: Bid, path: Vec<Step>) -> Pl {
        match &self.binds[b].alias {
            Some(a) => Pl {
                root: a.root,
                path: a.path.iter().cloned().chain(path).collect(),
            },
            None => Pl { root: b, path },
        }
    }

    /// The place `p` at node `n`, with its index operands read; `None` for a global.
    fn place(&mut self, n: usize, p: &Place) -> Option<(Bid, Vec<Step>, Vec<Option<Name>>)> {
        let mut path = Vec::new();
        let mut sel = Vec::new();
        for pr in &p.projs {
            match pr {
                Proj::Field(f, _) => {
                    sel.push(Some(f.clone()));
                    path.push(Step::Field(f.clone()));
                }
                Proj::Index(a) => {
                    self.atom(n, a);
                    sel.push(None);
                    let lit = match a {
                        Atom::Lit(Literal::Int(t), _) => {
                            int_parts(t).filter(|(neg, _)| !neg).map(|(_, at)| at)
                        }
                        _ => None,
                    };
                    path.push(Step::Index(self.at(a, lit)));
                }
                Proj::Entry(a, _) => {
                    self.atom(n, a);
                    sel.push(None);
                    path.push(Step::Index(self.at(a, None)));
                }
            }
        }
        Some((self.lookup(&p.root)?, path, sel))
    }

    fn read_place(&mut self, n: usize, p: &Place, kind: Kind) -> Option<Ve> {
        let (b, path, sel) = self.place(n, p)?;
        let kind = if kind == Kind::Move && self.binds[b].copy {
            Kind::Read
        } else {
            kind
        };
        self.access(n, b, path, kind, p.root_span);
        Some(Ve::Var(b, sel))
    }

    fn rhs(&mut self, n: usize, r: &Rhs, types: &HashMap<Bid, Type>) -> Ve {
        let none = || Ve::Union(Vec::new());
        match r {
            Rhs::Atom(a) => self.copy_atom(n, a).unwrap_or_else(none),
            Rhs::Call(c) | Rhs::Try(c) => self.call(n, c, types),
            Rhs::Propagate { call, drops, .. } => {
                for d in drops {
                    if let Some(b) = self.lookup(&d.name) {
                        self.nodes[n].uses.push(b);
                    }
                }
                let k = self.nodes[n].weak.len();
                let j = self.nodes[n].calls.len();
                let v = self.call(n, call, types);
                // The failing edge leaves the function after the call, with its effects.
                let effects = self.nodes[n].weak[k..].to_vec();
                let runs = self.nodes[n].calls[j..].to_vec();
                let e = self.node(call.span, Some(n));
                self.nodes[e].before = true;
                self.nodes[e].weak = effects;
                self.nodes[e].calls = runs;
                let f = self.node(call.span, Some(e));
                self.nodes[f].exit = true;
                v
            }
            Rhs::Ctor(Ctor::Named { fields, .. }) => Ve::Parts(
                (fields.iter())
                    .filter_map(|(f, a)| Some((f.clone(), self.copy_atom(n, a)?)))
                    .collect(),
            ),
            Rhs::Ctor(Ctor::Tuple(xs)) => Ve::Parts(
                (xs.iter().enumerate())
                    .filter_map(|(i, a)| Some((format!("_{i}"), self.copy_atom(n, a)?)))
                    .collect(),
            ),
            Rhs::Proj(p) | Rhs::Copy(p) => self.read_place(n, p, Kind::Read).unwrap_or_else(none),
            Rhs::Move(p) => self.read_place(n, p, Kind::Move).unwrap_or_else(none),
            Rhs::Dyn { copy, place } | Rhs::Widen { copy, place } => {
                let kind = if *copy { Kind::Read } else { Kind::Move };
                match self.read_place(n, place, kind) {
                    Some(Ve::Var(b, mut sel)) => {
                        sel.push(None);
                        Ve::Var(b, sel)
                    }
                    _ => none(),
                }
            }
            Rhs::Closure(c) => {
                let mut held = Vec::new();
                for (conv, name, at) in &c.captures {
                    let Some(b) = self.lookup(name) else {
                        continue;
                    };
                    match conv {
                        Conv::Inout => {
                            self.inout_caps.insert(b);
                            self.access(n, b, Vec::new(), Kind::Lend(Mode::Unique), *at);
                            let place = self.pl(b, Vec::new());
                            let l = self.loan(n, place.clone(), Mode::Unique, *at);
                            self.capture_loans.insert(l);
                            if self.binds[b].carries {
                                self.by_ref.insert(l, place);
                            }
                            held.push(Ve::Loan(l));
                        }
                        Conv::Sink if !self.binds[b].copy => {
                            self.access(n, b, Vec::new(), Kind::Move, *at)
                        }
                        _ => {
                            self.guard_ok = true;
                            self.access(n, b, Vec::new(), Kind::Read, *at);
                            self.captures.push((n, b, *at));
                            held.extend(self.stands.get(&b).map(|&l| Ve::Loan(l)));
                            if self.binds[b].guard {
                                held.push(Ve::Loan(self.loans.len()));
                                self.loans.push(Loan::Capture { guard: b, at: *at });
                            }
                        }
                    }
                    held.push(Ve::Var(b, vec![None]));
                }
                let (passes, sinks, inner, misplaced) = self.literal(n, c, types);
                self.inner.extend(inner);
                self.misplaced.extend(misplaced);
                self.closure_passes = Some(passes);
                self.closure_sinks = Some(sinks);
                let caps: Option<Vec<Param>> = (c.captures.iter())
                    .map(|(conv, name, _)| {
                        let b = self.lookup(name)?;
                        if let Some(ty) = self.cap_types.get(&b) {
                            return Some(Param::Cap {
                                name: name.clone(),
                                ty: ty.clone(),
                            });
                        }
                        Some(Param::Value {
                            comptime: false,
                            conv: *conv,
                            name: name.clone(),
                            ty: types.get(&b)?.clone(),
                        })
                    })
                    .collect();
                if let Some(caps) = caps {
                    self.lits.push(((**c).clone(), caps));
                }
                Ve::Union(held)
            }
        }
    }

    /// A call of a local closure whose result can hold a view lends every argument it passes
    /// `let` or `inout` that owns storage a view can point into: the closure's type names no
    /// `from`, and its body may return a view of any parameter that lends (R1462, #3911). What it
    /// passes that holds a view, the result holds already (R1435).
    fn closure_lent(&self, c: &Call, types: &HashMap<Bid, Type>) -> Option<Vec<usize>> {
        let [name] = c.path.as_slice() else {
            return None;
        };
        let Some(Type::Fn(f)) = types.get(&self.lookup(name)?) else {
            return None;
        };
        if !views::carries_view(self.g, &f.ret) {
            return None;
        }
        Some(
            (f.params.iter().enumerate())
                .filter(|(_, (conv, t))| *conv != Conv::Sink && views::owns_storage(self.g, t))
                .map(|(k, _)| k)
                .collect(),
        )
    }

    fn call(&mut self, n: usize, c: &Call, types: &HashMap<Bid, Type>) -> Ve {
        use yan_std::registry::id as std_id;
        self.nodes[n].call = true;
        let callee = std_id(&c.path.join("."));
        // A guard is a view of the mutex it locked (R1037).
        let lent = if callee.is_some_and(|i| {
            i == std_id::STD_SYNC_MUTEX_LOCK || i == std_id::STD_SYNC_MUTEX_TRY_LOCK
        }) {
            Some(vec![0])
        } else {
            views::lent_positions(self.g, c, |x| self.lookup(x).is_some())
        };
        let closure_lent = lent
            .is_none()
            .then(|| self.closure_lent(c, types))
            .flatten();
        // A run of a `MutView` is a unique loan on that run of the view's place (D1, D4.4).
        let slice = match c.args.as_slice() {
            [
                Arg::Value(_, Atom::Name(m, _), _),
                Arg::Value(_, lo, _),
                Arg::Value(_, hi, _),
            ] if callee == Some(std_id::STD_MUT_SLICES_SLICE_CLAMPED) => self
                .lookup(m)
                .map(|m| (m, Step::Slice(self.opt_bound(lo), self.opt_bound(hi)))),
            _ => None,
        };
        let guard_fn = c.path.len() == 5 && c.path[..4] == ["std", "sync", "mutex", "guard"];
        let mut held = Vec::new();
        // A call of a local closure returns what it captured and what its parameters that pass
        // sources through (R1435) were given.
        let mut passes = None;
        let mut sinks = None;
        let mut runs = Vec::new();
        if c.path.len() == 1
            && let Some(b) = self.lookup(&c.path[0])
        {
            self.access(n, b, Vec::new(), Kind::Read, c.span);
            held.push(Ve::Var(b, vec![None]));
            runs.push(Ve::Var(b, vec![None]));
            passes = self.binds[b].passes.clone();
            sinks = self.binds[b].sinks.clone();
        }
        let mut inouts = Vec::new();
        let mut values = Vec::new();
        let mut returned = Vec::new();
        let mut given = Vec::new();
        let mut spans = HashMap::new();
        let mut sunk = Vec::new();
        let mut reloans = HashMap::new();
        for (k, a) in c.args.iter().enumerate() {
            // A place argument is its root's field or element, written for the call (RFC 0191).
            // Whether the argument owns storage is a fact of its own type, not its root's.
            let (conv, b, path, sel, owns, at, span) = match a {
                Arg::Value(conv, atom, at) => {
                    let Atom::Name(x, _) = atom else {
                        continue;
                    };
                    let Some(b) = self.lookup(x) else {
                        continue;
                    };
                    let owns = self.binds[b].owns;
                    (*conv, b, Vec::new(), vec![None], owns, *at, atom.span())
                }
                Arg::Place(p, at) => {
                    let Some((b, path, sel)) = self.place(n, p) else {
                        continue;
                    };
                    let owns = (types.get(&b))
                        .and_then(|t| yan_core::lent::place_ty(self.g.ast, t, &p.projs))
                        .map_or(self.binds[b].owns, |t| views::owns_storage(self.g, &t));
                    (Conv::Inout, b, path, sel, owns, *at, p.root_span)
                }
                Arg::Cap(name, at) => {
                    if let Some(b) = self.lookup(name) {
                        self.access(n, b, Vec::new(), Kind::Read, *at);
                    }
                    continue;
                }
            };
            let from = (lent.as_ref().or(closure_lent.as_ref())).is_some_and(|l| l.contains(&k));
            self.guard_ok = guard_fn && conv == Conv::Let;
            // A `sink` argument moves into the result, and one that owns no storage (a view, a
            // closure, a record of them) has nothing of its own to point into: the result holds
            // what they hold, with no loan on them.
            let lends = from && conv != Conv::Sink && owns;
            // A unique view passed on is a copy of it, lent uniquely for the call (D4.4).
            let reborrows = conv == Conv::Let && self.binds[b].unique && !lends;
            let kind = match conv {
                Conv::Let if lends => Kind::Lend(Mode::Shared),
                Conv::Let if reborrows => Kind::Lend(Mode::Unique),
                Conv::Let => Kind::Read,
                Conv::Inout if lends => Kind::Lend(Mode::Unique),
                Conv::Inout => Kind::Write,
                Conv::Sink if self.binds[b].copy => Kind::Read,
                Conv::Sink => Kind::Move,
            };
            match &slice {
                // The run is the slice written, where the view of it is made.
                Some((m, step)) if k == 0 && *m == b => {
                    let place = vec![step.clone()];
                    self.access(n, b, place.clone(), Kind::Lend(Mode::Unique), c.span);
                    let l = self.loan(n, self.pl(b, place), Mode::Unique, c.span);
                    // A run of a view lends that view again.
                    if !self.binds[b].owns {
                        self.relent.insert(l);
                    }
                    held.push(Ve::Loan(l));
                }
                _ => {
                    self.access(n, b, path.clone(), kind, at);
                    if reborrows {
                        let l = self.loan(n, self.pl(b, Vec::new()), Mode::Unique, at);
                        self.relent.insert(l);
                        reloans.insert(b, l);
                    }
                }
            }
            // One the result carries escapes only where the result goes. A closure literal's
            // body shows which of its arguments escape.
            let goes = match &sinks {
                Some(s) => s.get(k).is_some_and(|&x| x),
                None => conv == Conv::Sink && !from,
            };
            if goes {
                sunk.push(b);
                // A std call stores what it sinks into its `inout` container.
                if c.path.first().is_none_or(|s| s != "std") {
                    self.escaping.push((n, b, span));
                }
            }
            if lends {
                let mode = if conv == Conv::Inout {
                    Mode::Unique
                } else {
                    Mode::Shared
                };
                held.push(Ve::Loan(self.loan(n, self.pl(b, path.clone()), mode, at)));
            }
            if from {
                held.push(Ve::Var(b, sel.clone()));
                held.extend(reloans.get(&b).map(|&l| Ve::Loan(l)));
            }
            if conv == Conv::Inout {
                inouts.push((k, b, path, sel.clone()));
            }
            values.push((k, b, sel));
            spans.insert(b, span);
            if passes.as_ref().is_none_or(|p| p.get(k).is_none_or(|&x| x)) {
                returned.push(b);
            }
            given.push((k, b));
        }
        // A user function's parameter whose type does not show what it holds passes its
        // argument's origin on to the result (R1435); a std function keeps its own signature.
        if lent.is_some()
            && let Some(f) = passing::user_callee(self.g, c)
        {
            let passing = passing::Sig::of(f).passing(self.g, &f.ret);
            for &(k, b) in &given {
                if passing.contains(&k) {
                    held.push(Ve::Var(b, vec![None]));
                    held.extend(reloans.get(&b).map(|&l| Ve::Loan(l)));
                    sunk.retain(|&x| x != b);
                }
            }
        }
        self.sunk.extend(sunk.into_iter().map(|b| (n, b)));
        // A store into a container through `inout` adds what the call's other arguments hold,
        // a unique view's with its reborrow.
        // A user function whose parameter's type keeps views may not store a parameter it holds
        // a loan on there (R1433), which its own body shows; what it holds no loan on (a `sink`
        // or a type parameter's value, R1435), a closure, and a view replaced whole it may.
        let local = c.path.len() == 1 && self.lookup(&c.path[0]).is_some();
        let mut checked = HashSet::new();
        let mut unseen = HashSet::new();
        if let Some((_, f)) = self.g.function(&c.path.join("."))
            && !local
            && c.path.first().is_some_and(|s| s != "std")
        {
            for &(k, b) in &given {
                if let Some(Param::Value { conv, ty, .. }) = f.params.get(k) {
                    // A unique view or `Ref` inside the argument, as instantiated, is written
                    // through a copy, a store its body does not show as one into the parameter.
                    if keeps_views(self.g, ty) && !self.binds[b].indirect {
                        checked.insert(k);
                    }
                    if !loaned(self.g, *conv, ty, &f.ret) {
                        unseen.insert(k);
                    }
                }
            }
        }
        // Another argument is another argument, not another root: `swap(inout r.a, inout r.b)`
        // may store each field in the other, and each is checked or unseen by its own parameter.
        for (k, b, path, sel) in inouts {
            if self.binds[b].carries {
                let mut others = (values.iter())
                    .filter(|&&(j, v, _)| j != k && self.binds[v].carries)
                    .filter(|(j, _, _)| !checked.contains(&k) || unseen.contains(j))
                    .flat_map(|(_, v, vsel)| {
                        let part = if *v == b { vsel.clone() } else { vec![None] };
                        std::iter::once(Ve::Var(*v, part))
                            .chain(reloans.get(v).map(|&l| Ve::Loan(l)))
                    })
                    .collect::<Vec<_>>();
                for o in &others {
                    let Ve::Var(v, _) = o else { continue };
                    if *v != b {
                        self.store_into(n, b, o, spans[v]);
                    }
                }
                if !others.is_empty() {
                    // The call may leave a field as it was, and a store at a field path
                    // replaces it, so the field keeps what it held.
                    if !path.is_empty() {
                        others.push(Ve::Var(b, sel));
                    }
                    self.weak(n, b, path, Ve::Union(others));
                }
            }
        }
        // A closure the call may run, the callee or one passed to it, may store in what it
        // captures by reference what the call passes it, the closures' own captures included
        // (4.5, #3808): each such place takes what the call's arguments hold, as an `inout`
        // argument does. A call may run any closure an argument holds, whatever its convention.
        runs.extend(
            (values.iter())
                .filter(|&&(_, v, _)| self.binds[v].carries)
                .map(|(_, v, sel)| Ve::Var(*v, sel.clone())),
        );
        if !runs.is_empty() {
            let mut given = runs.clone();
            given.extend(
                (values.iter()).filter_map(|(_, v, _)| reloans.get(v).map(|&l| Ve::Loan(l))),
            );
            self.nodes[n]
                .calls
                .push((Ve::Union(runs), Ve::Union(given)));
        }
        // `std.arena.ref.set` stores its second argument in the first's slot.
        if yan_std::registry::id(&c.path.join("."))
            == Some(yan_std::registry::id::STD_ARENA_REF_SET)
            && matches!(c.targs.as_slice(), [TArg::Type(t)] if views::holds_view(self.g, t))
            && let [
                Arg::Value(_, Atom::Name(d, _), _),
                Arg::Value(_, Atom::Name(x, _), _),
            ] = c.args.as_slice()
            && let (Some(d), Some(x)) = (self.lookup(d), self.lookup(x))
        {
            self.weak(n, d, Vec::new(), Ve::Var(x, vec![None]));
        }
        if lent.is_none() {
            held.extend(returned.iter().map(|&v| Ve::Var(v, vec![None])));
            held.extend((returned.iter()).filter_map(|v| reloans.get(v).map(|&l| Ve::Loan(l))));
        }
        Ve::Union(held)
    }

    /// Declares the binders of `p`, matched against a value computed by `v` of type `ty`, and
    /// defines each at node `n`.
    /// Binds `p` to `v` at node `n`; returns each binder with the type the pattern gives it.
    fn bind_pat(
        &mut self,
        n: usize,
        p: &Pat,
        ty: Option<&Type>,
        v: Ve,
        site: Site,
    ) -> Vec<(Bid, Type)> {
        let mut typed: HashMap<String, Type> = HashMap::new();
        if let Some(t) = ty {
            yan_core::bindings::bind(self.g.ast, p, t, site, &mut |x, t| {
                typed.insert(x.clone(), t.clone());
            });
        }
        let mut out = Vec::new();
        let mut bound = Vec::new();
        Self::pat_vals(p, v, &mut out);
        for (x, ve) in out {
            if ty.is_some() && !typed.contains_key(x.as_str()) {
                continue;
            }
            let t = typed.get(x.as_str());
            let b = self.declare(&x, t, None);
            if let Some(t) = t {
                bound.push((b, t.clone()));
            }
            // A binder names the part of the scrutinee it binds (R1068), unless its type is copy
            // and holds no loan: then it is bound to a new name and so a plain value (4.2 rule 2),
            // as the `let` of a copy projection is (#4159), and it lends nothing a call's `inout`
            // of the scrutinee meets (#4161). A copy of a view (`MutView`) is still that view.
            if site == Site::Test
                && !(self.binds[b].copy && !self.binds[b].carries)
                && let Ve::Var(root, sel) = &ve
            {
                let path = (sel.iter())
                    .map(|f| f.clone().map_or(Step::Index(At::default()), Step::Field))
                    .collect();
                let (from, place) = (*root, self.pl(*root, path));
                self.def(n, b, ve);
                if self.binds[b].copy {
                    self.binds[b].alias = Some(place);
                } else {
                    self.stand_for(n, b, Some(from), place, self.nodes[n].span);
                }
                continue;
            }
            self.def(n, b, ve);
        }
        bound
    }

    fn pat_vals(p: &Pat, v: Ve, out: &mut Vec<(Name, Ve)>) {
        let flat = |v: &Ve| match v {
            Ve::Var(b, sel) => {
                let mut sel = sel.clone();
                sel.push(None);
                Ve::Var(*b, sel)
            }
            v => Ve::Union(vec![v.clone()]),
        };
        match p {
            Pat::Bind(x) => out.push((x.clone(), v)),
            Pat::Tuple(ps) => {
                for (i, p) in ps.iter().enumerate() {
                    Self::pat_vals(p, Self::part(&v, &format!("_{i}")), out);
                }
            }
            Pat::Ctor {
                fields: Some((fs, _)),
                ..
            } => {
                for (f, p) in fs {
                    Self::pat_vals(p, Self::part(&v, f), out);
                }
            }
            Pat::Or(ps) => {
                for p in ps {
                    Self::pat_vals(p, flat(&v), out);
                }
            }
            Pat::Slice { elems, rest } => {
                for p in elems {
                    Self::pat_vals(p, flat(&v), out);
                }
                if let Some(Some(r)) = rest {
                    out.push((r.clone(), flat(&v)));
                }
            }
            Pat::Wild | Pat::Lit(_) | Pat::Range(..) | Pat::Ctor { fields: None, .. } => {}
        }
    }

    fn part(v: &Ve, f: &str) -> Ve {
        match v {
            Ve::Var(b, sel) => {
                let mut sel = sel.clone();
                sel.push(Some(f.to_owned()));
                Ve::Var(*b, sel)
            }
            Ve::Parts(xs) => {
                (xs.iter().find(|(g, _)| g == f)).map_or(Ve::Union(Vec::new()), |(_, x)| x.clone())
            }
            Ve::With(x, l) => Ve::With(Box::new(Self::part(x, f)), *l),
            v => v.clone(),
        }
    }

    fn type_of(&self, a: &Atom, types: &HashMap<Bid, Type>) -> Option<Type> {
        match a {
            Atom::Name(x, _) => types.get(&self.lookup(x)?).cloned(),
            Atom::Lit(..) => None,
        }
    }

    /// The bindings of the scopes from `depth` on, innermost first.
    fn dying(&self, depth: usize) -> Vec<Bid> {
        (self.scopes[depth..].iter().rev())
            .flat_map(|s| s.iter().rev().map(|&(_, b)| b))
            .filter(|b| !self.kept.contains(b))
            .collect()
    }

    /// Ends the scopes from `depth` on; what a `par` exports from a join point body in them
    /// moves to the scope that holds them (`kept`).
    fn close(&mut self, depth: usize) {
        let kept: Vec<(Name, Bid)> = (self.scopes[depth..].iter().flatten())
            .filter(|(_, b)| self.kept.contains(b))
            .cloned()
            .collect();
        self.scopes.truncate(depth);
        if let Some(top) = self.scopes.last_mut() {
            top.extend(kept);
        }
    }

    fn die(&mut self, depth: usize, span: Span, cur: Option<usize>) -> Option<usize> {
        let dead = self.dying(depth);
        let cur = cur?;
        let n = self.node(span, Some(cur));
        self.nodes[n].dead = dead;
        Some(n)
    }

    /// Marks `k` jumped to, and the join points its body falls through by.
    fn mark(&mut self, k: usize) {
        if std::mem::replace(&mut self.jps[k].jumped, true) {
            return;
        }
        for i in self.jps[k].chain.clone() {
            self.mark(i);
        }
    }

    fn block(
        &mut self,
        b: &Block,
        cur: Option<usize>,
        types: &mut HashMap<Bid, Type>,
    ) -> Option<usize> {
        self.scoped(b, cur, types, true)
    }

    /// A block; an unscoped one binds into the enclosing scope (a par that exports).
    fn scoped(
        &mut self,
        b: &Block,
        cur: Option<usize>,
        types: &mut HashMap<Bid, Type>,
        scope: bool,
    ) -> Option<usize> {
        let depth = self.scopes.len();
        if scope {
            self.scopes.push(Vec::new());
        }
        let base = self.jps.len();
        self.apart.clear();
        let mut cur = cur;
        let mut end = Span::default();
        for s in &b.stmts {
            end = s.span;
            for j in &mut self.jps[base..] {
                j.jumped = false;
            }
            let out = self.stmt(s, cur, types);
            self.tell_apart(s);
            let after = self.node(s.span, out);
            let mut reached = out.is_some();
            let ends: Vec<usize> = (self.jps[base..].iter())
                .filter(|j| j.jumped)
                .filter_map(|j| j.end)
                .collect();
            for e in ends {
                self.edge(Some(e), after);
                reached = true;
            }
            cur = reached.then_some(after);
        }
        if let Some((_, at)) = self.try_lock.take() {
            self.misplaced.push((at, "E414"));
        }
        self.jps.truncate(base);
        if !scope {
            return cur;
        }
        let out = self.die(depth, end, cur);
        self.close(depth);
        out
    }

    fn stmt(
        &mut self,
        s: &Stmt,
        cur: Option<usize>,
        types: &mut HashMap<Bid, Type>,
    ) -> Option<usize> {
        self.consumed = own::consumed(&s.kind).into_iter().cloned().collect();
        let sp = s.span;
        // R1038: the `try_lock` option is the scrutinee of the statement after its `let`.
        if let Some((b, at)) = self.try_lock.take() {
            let matched = matches!(&s.kind, StmtKind::Match { scrutinee: Atom::Name(x, _), .. }
                if self.lookup(x) == Some(b));
            if !matched {
                self.misplaced.push((at, "E414"));
            }
        }
        match &s.kind {
            StmtKind::Let {
                mutable,
                pat,
                ty,
                rhs,
                ..
            } => {
                let n = self.node(sp, cur);
                let from = self.nodes[n].acc.len();
                let mut v = self.rhs(n, rhs, types);
                if matches!(rhs, Rhs::Proj(_) | Rhs::Copy(_)) && views::holds_mut_view(self.g, ty) {
                    v = self.reborrow(n, from, v);
                }
                // A `var` of a part is that part, to be changed in place and stored back (R903).
                let open = match (pat, rhs) {
                    (Pat::Bind(_), Rhs::Proj(p))
                        if *mutable && !p.projs.is_empty() && !self.g.ctors.is_copy(ty) =>
                    {
                        (self.nodes[n].acc.last().map(|a| a.place.clone())).zip(self.steps(p))
                    }
                    _ => None,
                };
                let before = self.binds.len();
                // A projection copies no storage (it is a read of the place), so the temporary the
                // elaborator reads a field into before calling a method on it (`_t1 = s.xs`) names
                // that place, as a `match` binder does: a view of it is a view of the place. A
                // projection of a copy type is a copy (4.2), made before the statement that reads
                // it, so it names no place: `xs.remove(xs[0])` on a `List[i64]` lends nothing
                // the call's `inout xs` meets (#4159), as the older check and `post` treat it.
                let (named, from) = match (pat, rhs, &v) {
                    (Pat::Bind(_), Rhs::Proj(p), Ve::Var(..))
                        if !*mutable && !p.projs.is_empty() =>
                    {
                        // The place is read after its index operands.
                        let place = self.nodes[n].acc.last().map(|a| a.place.clone());
                        (place, self.lookup(&p.root))
                    }
                    _ => (None, None),
                };
                let mark = self.scopes.last().map_or(0, Vec::len);
                types.extend(self.bind_pat(n, pat, Some(ty), v, Site::Let));
                if let Some(names) = self.jp_exports.get(&std::ptr::from_ref(s))
                    && let Some(top) = self.scopes.last()
                {
                    let kept = (top[mark..].iter()).filter(|(x, _)| names.contains(x));
                    self.kept.extend(kept.map(|&(_, b)| b).collect::<Vec<_>>());
                }
                if let Some(place) = named
                    && before < self.binds.len()
                    && !self.binds[before].copy
                {
                    self.stand_for(n, before, from, place, sp);
                }
                if let Some((part, steps)) = open {
                    self.made_from.insert(before, steps.0);
                    self.binds[before].alias = Some(part.clone());
                    self.opens.push(Open {
                        n,
                        b: before,
                        part,
                        steps,
                        at: sp,
                    });
                }
                if let (Pat::Bind(_), Rhs::Call(c)) = (pat, rhs)
                    && yan_std::registry::id(&c.path.join("."))
                        == Some(yan_std::registry::id::STD_SYNC_MUTEX_TRY_LOCK)
                    && before < self.binds.len()
                {
                    self.try_lock = Some((before, c.span));
                }
                if let Pat::Bind(_) = pat {
                    for b in before..self.binds.len() {
                        if !mutable {
                            self.fixed.insert(b);
                            if let Rhs::Ctor(Ctor::Named { path, fields, .. }) = rhs
                                && path.len() == 1
                                && path[0] == "Some"
                                && let [(_, x)] = fields.as_slice()
                            {
                                let v = self.int_bound(x);
                                self.somes.insert(b, v);
                            }
                        }
                        // A `var` can be reassigned another closure, so only a `let` keeps
                        // what its literal passes on.
                        if let Rhs::Closure(_) = rhs
                            && !mutable
                        {
                            self.binds[b].passes = self.closure_passes.take();
                            self.binds[b].sinks = self.closure_sinks.take();
                        }
                    }
                }
                Some(n)
            }
            StmtKind::Assign { place, rhs, .. } => {
                let n = self.node(sp, cur);
                let from = self.nodes[n].acc.len();
                let mut v = self.rhs(n, rhs, types);
                if matches!(rhs, Rhs::Proj(_) | Rhs::Copy(_))
                    && place.projs.is_empty()
                    && self
                        .lookup(&place.root)
                        .is_some_and(|b| self.binds[b].unique)
                {
                    v = self.reborrow(n, from, v);
                }
                let steps = self.steps(place);
                if let Some((b, path, _)) = self.place(n, place) {
                    let kind = if path.is_empty() {
                        Kind::Assign
                    } else {
                        Kind::Write
                    };
                    let mut place = self.pl(b, path.clone());
                    self.wrote(place.root, kind);
                    let whole = match rhs {
                        Rhs::Atom(Atom::Name(x, _)) => Some(x),
                        Rhs::Proj(q) | Rhs::Move(q) if q.projs.is_empty() => Some(&q.root),
                        _ => None,
                    };
                    if let Some(x) = whole.and_then(|x| self.lookup(x))
                        && let Some(o) = (self.opens.iter())
                            .find(|o| o.b == x && Some(&o.steps) == steps.as_ref())
                    {
                        place = o.part.clone();
                        self.backs.insert((n, x));
                    }
                    self.nodes[n].acc.push(Access {
                        by: b,
                        place,
                        kind,
                        at: sp,
                        after: true,
                    });
                    let at = match rhs {
                        Rhs::Atom(a) => a.span(),
                        Rhs::Proj(p) | Rhs::Copy(p) | Rhs::Move(p) => p.root_span,
                        _ => sp,
                    };
                    self.store_into(n, b, &v, at);
                    if kind == Kind::Assign {
                        self.nodes[n].unlend.push((b, BTreeSet::new()));
                        self.def(n, b, v);
                    } else {
                        self.weak(n, b, path, v);
                    }
                }
                Some(n)
            }
            StmtKind::If { cond, then, els } | StmtKind::ComptimeIf { cond, then, els } => {
                let n = self.node(sp, cur);
                self.atom(n, cond);
                let t = self.block(then, Some(n), types);
                let e = match els {
                    Some(e) => self.block(e, Some(n), types),
                    None => Some(n),
                };
                self.join(sp, &[t, e])
            }
            StmtKind::Match { scrutinee, arms } => {
                let n = self.node(sp, cur);
                // A `try_lock` option is matched, and where is the rule above (R1038).
                self.guard_ok = true;
                let v = self.atom(n, scrutinee).unwrap_or(Ve::Union(Vec::new()));
                self.guard_ok = false;
                let ty = self.type_of(scrutinee, types);
                let mut outs = Vec::new();
                for (p, b) in arms {
                    let depth = self.scopes.len();
                    self.scopes.push(Vec::new());
                    let a = self.node(sp, Some(n));
                    // A nested `match` on a binder needs its type, as a guard's does (R1023).
                    types.extend(self.bind_pat(a, p, ty.as_ref(), v.clone(), Site::Test));
                    let o = self.block(b, Some(a), types);
                    outs.push(self.die(depth, sp, o));
                    self.scopes.truncate(depth);
                    // The arms after a catch-all are never taken. A bare name that tests a variant
                    // binds nothing and is no catch-all.
                    let all = match p {
                        Pat::Wild => true,
                        Pat::Bind(x) => ty.as_ref().is_some_and(|t| {
                            let mut binds = false;
                            yan_core::bindings::bind(self.g.ast, p, t, Site::Test, &mut |y, _| {
                                binds |= y == x
                            });
                            binds
                        }),
                        _ => false,
                    };
                    if all {
                        break;
                    }
                }
                self.join(sp, &outs)
            }
            StmtKind::Loop {
                label,
                invariants,
                decreases,
                body,
            } => {
                let head = self.node(sp, cur);
                for e in invariants.iter().chain(decreases) {
                    self.expr(head, e, types);
                }
                let exit = self.node(sp, None);
                self.loops.push(LoopCx {
                    label: label.clone(),
                    head,
                    exit,
                    depth: self.scopes.len(),
                });
                let end = self.block(body, Some(head), types);
                self.edge(end, head);
                self.loops.pop();
                Some(exit)
            }
            StmtKind::Break { label, value } => {
                let n = self.node(sp, cur);
                if let Some(v) = value {
                    self.atom(n, v);
                }
                let (depth, exit) = self.target(label, |l| (l.depth, l.exit))?;
                let d = self.die(depth, sp, Some(n));
                self.edge(d, exit);
                None
            }
            StmtKind::Continue { label } => {
                let (depth, head) = self.target(label, |l| (l.depth, l.head))?;
                let d = self.die(depth, sp, cur);
                self.edge(d, head);
                None
            }
            StmtKind::Jp { name, params, body } => {
                let entry = self.node(sp, None);
                let depth = self.scopes.len();
                self.scopes.push(Vec::new());
                let mut ps = Vec::new();
                for p in params {
                    let (Param::Value { name, .. } | Param::Cap { name, .. }) = p;
                    let ty = match p {
                        Param::Value { ty, .. } => Some(ty),
                        Param::Cap { .. } => None,
                    };
                    let b = self.declare(name, ty, None);
                    if let Some(t) = ty {
                        types.insert(b, t.clone());
                    }
                    ps.push(b);
                }
                self.jps.push(JpCx {
                    name: name.clone(),
                    params: ps,
                    entry,
                    end: None,
                    depth,
                    jumped: false,
                    chain: Vec::new(),
                });
                let k = self.jps.len() - 1;
                let before: Vec<bool> = (self.jps[..k].iter_mut())
                    .map(|j| std::mem::replace(&mut j.jumped, false))
                    .collect();
                // The body sees the parameters; their scope is the body's.
                let o = self.block(body, Some(entry), types);
                let o = self.die(depth, sp, o);
                self.close(depth);
                self.jps[k].end = o;
                self.jps[k].jumped = false;
                for (i, was) in before.into_iter().enumerate() {
                    if std::mem::replace(&mut self.jps[i].jumped, was) {
                        self.jps[k].chain.push(i);
                    }
                }
                cur
            }
            StmtKind::Jump { name, args } => {
                let k = self.jps.iter().rposition(|j| &j.name == name)?;
                let n = self.node(sp, cur);
                let vals: Vec<_> = args.iter().map(|a| self.copy_atom(n, a)).collect();
                let depth = self.jps[k].depth;
                let d = self.die(depth, sp, Some(n));
                let set = self.node(sp, d);
                let params = self.jps[k].params.clone();
                // The parameters are rebound together, so a parameter's old value passed on
                // lives on only in its new slot: a reborrow of it lends nothing that remains.
                let moved: BTreeSet<Lid> = (args.iter().zip(&vals))
                    .filter_map(|(a, v)| match (a, v) {
                        (Atom::Name(x, _), Some(Ve::With(_, l)))
                            if self.lookup(x).is_some_and(|b| params.contains(&b)) =>
                        {
                            Some(*l)
                        }
                        _ => None,
                    })
                    .collect();
                for (p, v) in params.into_iter().zip(vals) {
                    self.nodes[set].unlend.push((p, moved.clone()));
                    self.def(set, p, v.unwrap_or(Ve::Union(Vec::new())));
                }
                let entry = self.jps[k].entry;
                self.edge(Some(set), entry);
                self.mark(k);
                None
            }
            StmtKind::Ret(a) => {
                let n = self.node(sp, cur);
                let v = self.atom(n, a).unwrap_or(Ve::Union(Vec::new()));
                self.nodes[n].ret = Some((v, sp, a.span()));
                self.nodes[n].exit = true;
                None
            }
            StmtKind::Fail(a) => {
                let n = self.node(sp, cur);
                self.atom(n, a);
                self.nodes[n].exit = true;
                None
            }
            StmtKind::Yield(a) => {
                let n = self.node(sp, cur);
                self.atom(n, a);
                Some(n)
            }
            StmtKind::Become(c) => {
                // A tail call returns its callee's result.
                let n = self.node(sp, cur);
                for a in &c.args {
                    if let Arg::Value(_, Atom::Name(x, _), at) = a
                        && let Some(b) = self.lookup(x)
                    {
                        self.tails.push((n, b, *at));
                    }
                }
                let v = self.call(n, c, types);
                self.nodes[n].ret = Some((v, sp, sp));
                self.nodes[n].exit = true;
                None
            }
            StmtKind::With {
                name,
                handler,
                body,
                ..
            } => {
                let n = self.node(sp, cur);
                let v = self.atom(n, handler).unwrap_or(Ve::Union(Vec::new()));
                let depth = self.scopes.len();
                self.scopes.push(Vec::new());
                let b = self.declare(name, None, None);
                self.def(n, b, v);
                let o = self.block(body, Some(n), types);
                let o = self.die(depth, sp, o);
                self.scopes.truncate(depth);
                o
            }
            StmtKind::Deadline { at, body, .. } => {
                let n = self.node(sp, cur);
                self.atom(n, at);
                self.block(body, Some(n), types)
            }
            StmtKind::Unsafe(body) => self.block(body, cur, types),
            StmtKind::Par { blocks, .. } => {
                // A loan an arm keeps past the `par` is live while the later arms run, in source
                // order or on workers (R1072), so the arms are checked in sequence (#3761). An arm
                // after one that cannot end is still checked, from the block's start.
                let n = self.node(sp, cur);
                let scope = !views::par_exports(blocks);
                (self.jp_exports).extend(yan_core::bindings::jp_exports(self.g.ast, blocks));
                let mut exported = Vec::new();
                let mut at = Some(n);
                for b in blocks {
                    let mark = self.scopes.last().map_or(0, Vec::len);
                    at = self.scoped(b, at.or(Some(n)), types, scope);
                    let top = self.scopes.last_mut().expect("a scope");
                    exported.extend(top.drain(mark..));
                }
                self.scopes.last_mut().expect("a scope").extend(exported);
                at
            }
            StmtKind::ComptimeFor {
                name, iter, body, ..
            } => {
                let head = self.node(sp, cur);
                let v = self.atom(head, iter).unwrap_or(Ve::Union(Vec::new()));
                let depth = self.scopes.len();
                self.scopes.push(Vec::new());
                let n = self.node(sp, Some(head));
                let b = self.declare(name, None, None);
                self.def(n, b, Ve::Union(vec![v]));
                let o = self.block(body, Some(n), types);
                let o = self.die(depth, sp, o);
                self.scopes.truncate(depth);
                self.edge(o, head);
                Some(head)
            }
            StmtKind::Assert(e) => {
                let n = self.node(sp, cur);
                self.expr(n, e, types);
                Some(n)
            }
            StmtKind::Unreachable => None,
            StmtKind::Asm { operands, .. } => {
                let n = self.node(sp, cur);
                for o in operands {
                    if let AsmOperand::Reg { dir, value, .. } = o
                        && let Atom::Name(x, at) = value
                        && let Some(b) = self.lookup(x)
                    {
                        let kind = if *dir == AsmDir::In {
                            Kind::Read
                        } else {
                            Kind::Write
                        };
                        self.access(n, b, Vec::new(), kind, *at);
                    }
                }
                Some(n)
            }
            StmtKind::Drop(d) => {
                let n = self.node(sp, cur);
                if let Some(b) = self.lookup(&d.name) {
                    self.access(n, b, Vec::new(), Kind::Move, sp);
                }
                Some(n)
            }
            StmtKind::Reuse { name, ctor } => {
                let n = self.node(sp, cur);
                let v = self.rhs(n, &Rhs::Ctor(ctor.clone()), types);
                if let Some(b) = self.lookup(name) {
                    self.access(n, b, Vec::new(), Kind::Move, sp);
                    self.def(n, b, v);
                }
                Some(n)
            }
            StmtKind::Rhs(r) => {
                let n = self.node(sp, cur);
                self.rhs(n, r, types);
                Some(n)
            }
        }
    }

    fn expr(&mut self, n: usize, e: &Expr, types: &HashMap<Bid, Type>) {
        match e {
            Expr::Atom(a) => {
                self.atom(n, a);
            }
            Expr::Call(c) => {
                self.call(n, c, types);
            }
        }
    }

    fn target<T>(&self, label: &str, f: impl Fn(&LoopCx) -> T) -> Option<T> {
        self.loops.iter().rev().find(|l| l.label == label).map(f)
    }

    fn join(&mut self, span: Span, outs: &[Option<usize>]) -> Option<usize> {
        if outs.iter().all(Option::is_none) {
            return None;
        }
        let j = self.node(span, None);
        for &o in outs {
            self.edge(o, j);
        }
        Some(j)
    }
}

/// A guard capture that escapes a body: the capture itself, or whatever a closure literal's
/// capture held, as binding `b` of the enclosing body at node `n`.
#[derive(Clone)]
enum Esc {
    At(Span, Name),
    Via(usize, Bid),
    /// What the closure literal's argument `k` held.
    Arg(usize),
}

/// What `Graph::literal` finds in a closure literal's body.
type LiteralScan = (Vec<bool>, Vec<bool>, Vec<Esc>, Vec<(Span, &'static str)>);

/// The guard captures among loans `ls` of a value in `gr`: each lock ends with its binding,
/// and a closure that carries the capture may run later (R1037).
fn escapes(gr: &Graph<'_, '_>, ls: BTreeSet<Lid>) -> Vec<Esc> {
    (ls.into_iter())
        .filter_map(|l| match gr.loans[l] {
            Loan::Capture { guard, at } => Some(Esc::At(at, gr.binds[guard].name.clone())),
            Loan::Param(b) => (gr.caps.get(&b).map(|&ob| Esc::Via(gr.outer, ob)))
                .or_else(|| gr.args.get(&b).map(|&k| Esc::Arg(k))),
            Loan::Made { .. } => None,
        })
        .collect()
}

/// The guard captures that escape the body of `gr`: in values passed on `sink`, from closure
/// literals' bodies, and, for a closure literal returning `ret`, in what it returns.
fn guard_escapes(
    gr: &Graph<'_, '_>,
    ins: &[State],
    types: &HashMap<Bid, Type>,
    ret: Option<&Type>,
) -> Vec<Esc> {
    let held = |n: usize, b: Bid| ins[n].get(&b).map(Val::flat).unwrap_or_default();
    let mut out = Vec::new();
    for e in &gr.inner {
        match e {
            Esc::At(..) | Esc::Arg(_) => out.push(e.clone()),
            &Esc::Via(n, b) => out.extend(escapes(gr, held(n, b))),
        }
    }
    for &(n, b) in &gr.sunk {
        if types.get(&b).is_none_or(|t| gr.holds_closure(t)) {
            out.extend(escapes(gr, held(n, b)));
        }
    }
    // An argument the literal returns goes where its call's result goes (`passes`).
    if ret.is_some_and(|t| gr.holds_closure(t)) {
        for (node, st) in gr.nodes.iter().zip(ins) {
            if let Some((ve, ..)) = &node.ret {
                let es = escapes(gr, eval(ve, st).flat());
                out.extend(es.into_iter().filter(|e| !matches!(e, Esc::Arg(_))));
            }
        }
    }
    out
}

/// The forward origins: the state before each node.
fn origins(nodes: &[Node], by_ref: &ByRef, start: State) -> Vec<State> {
    let mut ins: Vec<Option<State>> = vec![None; nodes.len()];
    ins[0] = Some(start);
    let mut work: VecDeque<usize> = VecDeque::from([0]);
    let mut queued = vec![false; nodes.len()];
    queued[0] = true;
    while let Some(n) = work.pop_front() {
        queued[n] = false;
        let inn = ins[n].clone().expect("reached");
        let out = transfer(&nodes[n], by_ref, &inn);
        for &s in &nodes[n].succ {
            let st = if nodes[s].before { &inn } else { &out };
            let next = match &ins[s] {
                None => st.clone(),
                Some(old) => join_state(old, st),
            };
            if ins[s].as_ref() != Some(&next) {
                ins[s] = Some(next);
                if !queued[s] {
                    queued[s] = true;
                    work.push_back(s);
                }
            }
        }
    }
    ins.into_iter().map(Option::unwrap_or_default).collect()
}

/// A container of views (R1433): a type that holds a view and is not itself one. A view
/// parameter replaced whole is not a store into a container; its caller sees the link.
fn keeps_views(g: &Globals<'_>, t: &Type) -> bool {
    views::holds_view(g, t) && !g.ctors.is_view(t)
}

fn transfer(n: &Node, by_ref: &ByRef, st: &State) -> State {
    let mut out = st.clone();
    let strong: Vec<_> = (n.defs.iter())
        .map(|(b, e)| {
            let v = eval(e, st);
            match n.unlend.iter().find(|(x, _)| x == b) {
                Some((_, drop)) => (*b, v.without(drop)),
                None => (*b, v),
            }
        })
        .collect();
    let mut weak: Vec<_> = (n.weak.iter())
        .map(|(b, path, e)| (*b, path.as_slice(), eval(e, st)))
        .collect();
    // A closure the call runs stores what it is given in the places it captures by reference.
    // A closure that captures by reference is never stored (E406), so what lands there holds
    // no such capture.
    if !by_ref.is_empty() {
        let refs: BTreeSet<Lid> = by_ref.keys().copied().collect();
        for (runs, given) in &n.calls {
            let mut v = None;
            for l in eval(runs, st).flat() {
                if let Some(place) = by_ref.get(&l) {
                    let v = v.get_or_insert_with(|| eval(given, st).without(&refs));
                    weak.push((place.root, place.path.as_slice(), v.clone()));
                }
            }
        }
    }
    // A call's `inout` stores land before its result is assigned, which replaces them.
    for (b, path, v) in weak {
        let j = match path {
            [] => out.get(&b).map_or_else(|| v.clone(), |o| o.join(&v)),
            _ => out
                .get(&b)
                .cloned()
                .unwrap_or_default()
                .put(path, v)
                .capped(DEPTH),
        };
        if j.is_empty() {
            out.remove(&b);
        } else {
            out.insert(b, j);
        }
    }
    for (b, v) in strong {
        if v.is_empty() {
            out.remove(&b);
        } else {
            out.insert(b, v);
        }
    }
    out
}

fn join_state(a: &State, b: &State) -> State {
    let mut out = a.clone();
    for (k, v) in b {
        let j = out.get(k).map_or_else(|| v.clone(), |o| o.join(v));
        out.insert(*k, j);
    }
    out
}

/// The bindings live after each node: read on some path before being replaced.
fn live_out(nodes: &[Node]) -> Vec<BTreeSet<Bid>> {
    let mut lin: Vec<BTreeSet<Bid>> = vec![BTreeSet::new(); nodes.len()];
    let mut lout: Vec<BTreeSet<Bid>> = vec![BTreeSet::new(); nodes.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for n in (0..nodes.len()).rev() {
            let out: BTreeSet<Bid> = (nodes[n].succ.iter())
                .flat_map(|&s| lin[s].iter().copied())
                .collect();
            let killed: HashSet<Bid> = nodes[n].defs.iter().map(|(b, _)| *b).collect();
            let mut inn: BTreeSet<Bid> = out
                .iter()
                .filter(|b| !killed.contains(b))
                .copied()
                .collect();
            inn.extend(nodes[n].uses.iter().copied());
            if inn != lin[n] {
                lin[n] = inn;
                changed = true;
            }
            lout[n] = out;
        }
    }
    lout
}

/// A value of type `t` may hold a loan: a view, a `Ref` or a guard.
fn carries(g: &Globals<'_>, t: &Type) -> bool {
    views::holds_guard(g, t) || views::carries_view(g, t) || views::holds_ref(&g.ctors, t)
}

/// The callee holds a loan of its own on the parameter, so its body shows where it goes.
fn loaned(g: &Globals<'_>, conv: Conv, ty: &Type, ret: &Type) -> bool {
    !passed_as_itself(g, conv, ty, ret) && carries(g, ty)
}

/// As `views::Fx::lends`: a `sink` parameter, and one `views::passed_on` names, is passed on as
/// itself (#3299), with no loan of its own in the callee.
fn passed_as_itself(g: &Globals<'_>, conv: Conv, ty: &Type, ret: &Type) -> bool {
    conv == Conv::Sink || views::passed_on(g, ty, ret)
}

/// E402 and E414 from the loan analysis for the body `def`. Reports nothing when the older
/// checks already reported a borrow error (E402, E406, E414) for it, the codes in `reported`.
pub(crate) fn check(
    g: &Globals<'_>,
    file: &str,
    src: &str,
    item: &str,
    def: &FnDef,
    reported: &HashSet<String>,
    diags: &mut Vec<Diagnostic>,
) {
    let Some(body) = &def.body else {
        return;
    };
    if super::BORROW_CODES.iter().any(|c| reported.contains(*c)) {
        return;
    }
    let mut gr = Graph::new(g, def.tparams.iter().map(|t| t.name.clone()).collect());
    let entry = gr.node(def.name_span, None);
    let mut start = State::new();
    let mut types = HashMap::new();
    let mut from = HashSet::new();
    for p in &def.params {
        let (name, ty, conv) = match p {
            Param::Value { name, ty, conv, .. } => (name, Some(ty), Some(*conv)),
            Param::Cap { name, .. } => (name, None, None),
        };
        let b = gr.declare(name, ty, conv);
        if conv == Some(Conv::Let) {
            gr.fixed.insert(b);
        }
        if let Some(t) = ty {
            types.insert(b, t.clone());
        }
        if let Param::Cap { ty, .. } = p {
            gr.cap_types.insert(b, ty.clone());
        }
        if def.from.contains(name) {
            from.insert(b);
        }
        if ty.is_some_and(|t| loaned(g, conv.unwrap_or(Conv::Let), t, &def.ret)) {
            let l = gr.loans.len();
            gr.loans.push(Loan::Param(b));
            start.insert(b, Val::Flat(BTreeSet::from([l])));
        }
    }
    let end = gr.block(body, Some(entry), &mut types);
    if let Some(e) = end {
        let x = gr.node(def.name_span, Some(e));
        gr.nodes[x].exit = true;
    }
    let mut found: Vec<(&'static str, Span, String, Option<Span>)> = Vec::new();
    for &(at, key) in &gr.misplaced {
        found.push(("E414", at, yan_diag::message(key, &[]), None));
    }
    gr.seal();
    let ins = origins(&gr.nodes, &gr.by_ref, start);
    let live = live_out(&gr.nodes);
    gr.carry(&ins, &live);
    let outs: Vec<State> = (gr.nodes.iter().zip(&ins))
        .map(|(n, s)| transfer(n, &gr.by_ref, s))
        .collect();
    // A returned closure that captures a view its `from` does not name: E406 at the capture.
    // The closure is the returned expression itself, where lowering puts the value returned;
    // a closure named first is a returned value that holds it, E414 at the return (R1416).
    let closure_ret = views::holds_fn(g, &def.ret) && !views::holds_view(g, &def.ret);
    // A result whose type holds no loan returns none, whatever a `become` callee was given.
    let ret_carries = views::carries_view(g, &def.ret) || views::holds_ref(&g.ctors, &def.ret);
    // The capture that brings loan `l` into the closure `ret` names, made in this body.
    let captured = |l: Lid, ret: &Ve, value: Span| {
        let holds = |&&(c, b, _): &&(usize, Bid, Span)| {
            ins[c].get(&b).is_some_and(|v| v.flat().contains(&l))
        };
        let made = |&&(c, ..): &&(usize, Bid, Span)| {
            let at = gr.nodes[c].span;
            (at.line, at.col) == (value.line, value.col)
                && matches!(ret, Ve::Var(r, _) if gr.nodes[c].defs.iter().any(|(d, _)| d == r))
        };
        gr.captures.iter().filter(holds).find(made)
    };
    let name = |b: Bid| gr.binds[b].name.as_str();
    for e in guard_escapes(&gr, &ins, &types, None) {
        if let Esc::At(at, g) = e {
            let msg = yan_diag::message("E406", &[("n", g.as_str())]);
            found.push(("E406", at, msg, None));
        }
    }
    // A closure passed `sink` escapes (4.6), so it may not borrow: a view of a local or of a
    // parameter. A closure parameter passed on holds only what its caller lent it (#3333).
    for &(n, b, at) in &gr.escaping {
        if !types.get(&b).is_some_and(|t| gr.holds_closure(t)) {
            continue;
        }
        let held = ins[n].get(&b).map(Val::flat).unwrap_or_default();
        // A captured guard is that one finding.
        if (held.iter()).any(|&l| matches!(gr.loans[l], Loan::Capture { .. })) {
            continue;
        }
        let root = held.into_iter().find_map(|l| match &gr.loans[l] {
            Loan::Made { place, .. } => Some(place.root),
            &Loan::Param(p) => (!types.get(&p).is_some_and(|t| gr.holds_closure(t))).then_some(p),
            Loan::Capture { .. } => None,
        });
        if let Some(r) = root {
            let msg = yan_diag::message("E406.borrows", &[("n", name(r))]);
            found.push(("E406", at, msg, None));
        }
    }
    let made_on = |l: Lid| match &gr.loans[l] {
        Loan::Made { place, mode, at } => Some((place, *mode, *at)),
        Loan::Param(_) | Loan::Capture { .. } => None,
    };
    let stored = |l: Lid| made_on(l).filter(|_| !gr.relent.contains(&l));
    // One statement's operands are taken together: a place written or lent uniquely is not
    // also taken by another (4.3, D4.4), through any name for it.
    // What each such report covers: the statement, and the places its temporaries read before it.
    let mut clashed = HashSet::new();
    let mut covered: HashSet<(Bid, Bid)> = HashSet::new();
    for (i, n) in gr.nodes.iter().enumerate() {
        let acc: Vec<&Access> = n.acc.iter().filter(|a| !a.after).collect();
        let mutates = |k: Kind| matches!(k, Kind::Write | Kind::Lend(Mode::Unique));
        let clash = (1..acc.len()).find_map(|j| {
            acc[..j]
                .iter()
                .any(|i| {
                    (mutates(i.kind) || mutates(acc[j].kind)) && i.place.overlaps(&acc[j].place)
                })
                .then_some(acc[j])
        });
        if let Some(a) = clash {
            clashed.insert(i);
            covered.extend(acc.iter().map(|o| (o.by, a.place.root)));
            let msg = yan_diag::message(
                "E402.passed_mutation_accessed",
                &[("nj", name(a.place.root))],
            );
            found.push(("E402", a.at, msg, None));
        }
    }
    // A call lent a place, and a closure that captures it by reference (4.6) or a `MutView` of it
    // (4.3), could write it while it reads it. A copy passes its value.
    for (n, st) in gr.nodes.iter().zip(&ins) {
        let holds = |a: &Access| {
            n.uses.iter().filter_map(|h| st.get(h)).any(|v| {
                (v.flat().iter()).any(|l| {
                    made_on(*l).is_some_and(|(p, mode, _)| {
                        (mode == Mode::Unique || gr.capture_loans.contains(l))
                            && p.overlaps(&a.place)
                    })
                })
            })
        };
        let lent = |a: &&Access| a.kind == Kind::Read && !gr.binds[a.place.root].copy && !a.after;
        if n.call
            && let Some(a) = n.acc.iter().filter(lent).find(|a| holds(a))
        {
            covered.insert((a.by, a.place.root));
            let msg = yan_diag::message(
                "E402.passed_mutation_accessed",
                &[("nj", name(a.place.root))],
            );
            found.push(("E402", a.at, msg, None));
        }
    }
    // A `var` of a part is the only way to that part until it is put back, and it is put back on
    // every path: one that is not would take a value that its owner still drops.
    let open = gr.open_parts();
    let kept: BTreeSet<usize> = (gr.nodes.iter().zip(&open))
        .filter(|(n, _)| n.exit)
        .flat_map(|(_, o)| o.keys().copied())
        .collect();
    for &k in &kept {
        let Open { b: v, part, at, .. } = &gr.opens[k];
        let msg = yan_diag::message(
            "E413.part_not_put_back",
            &[("n", name(part.root)), ("v", name(*v))],
        );
        found.push(("E413", *at, msg, None));
    }
    // A name for a part is held to this by its own loan.
    let mut told = kept;
    for (i, (n, open)) in gr.nodes.iter().zip(&open).enumerate() {
        for (k, changed) in open {
            let Open { b: v, part, .. } = &gr.opens[*k];
            if !told.contains(k)
                && !gr.backs.contains(&(i, *v))
                && let Some(a) = n.acc.iter().find(|a| {
                    a.place.overlaps(part)
                        && !gr.within(a.by, *v)
                        && !gr.stands.contains_key(&a.by)
                        && (*changed || !a.kind.reads())
                })
            {
                told.insert(*k);
                // The elaborator's own `var` is the part that a call is about to change.
                let key = if name(*v).starts_with('_') {
                    "E402.part_held_by_call"
                } else {
                    "E402.part_not_put_back"
                };
                let msg = yan_diag::message(key, &[("n", name(part.root)), ("v", name(*v))]);
                found.push(("E402", a.at, msg, None));
            }
        }
    }
    // A `become` argument that holds a view of a caller local, which ends before the transfer
    // (R260); one that is such a local itself is E420 in `check_in`.
    if !reported.contains("E420") {
        for &(n, b, at) in &gr.tails {
            let held = ins[n].get(&b).map(Val::flat).unwrap_or_default();
            if let Some(root) = (held.into_iter())
                .filter_map(|l| stored(l).map(|(p, ..)| p.root))
                .find(|&r| gr.binds[r].param.is_none())
            {
                let msg = yan_diag::message("E420.become_argument_borrows", &[("n", name(root))]);
                found.push(("E420", at, msg, None));
            }
        }
    }
    // A temporary ends with its statement (4.5), so a named binding, or a place stored into
    // through one, that comes to hold a view of it outlives it.
    let temporary = |b: Bid| {
        let bd = &gr.binds[b];
        bd.param.is_none() && bd.owns && is_temporary(&bd.name)
    };
    for i in 0..gr.nodes.len() {
        let mut held: Vec<(Bid, &Val)> = (outs[i].iter())
            .filter(|(h, _)| !gr.binds[**h].name.starts_with('_'))
            .map(|(&h, v)| (h, v))
            .collect();
        held.sort_by_key(|&(h, _)| h);
        for (h, v) in held {
            let before = ins[i].get(&h).map(Val::flat).unwrap_or_default();
            let kept = (v.flat().into_iter())
                .filter(|l| !before.contains(l))
                .find_map(|l| stored(l).filter(|(p, ..)| temporary(p.root)));
            if let Some((_, _, at)) = kept {
                let msg = yan_diag::message("E414.borrows_temporary", &[("n", name(h))]);
                found.push(("E414", at, msg, None));
            }
        }
    }
    for (i, n) in gr.nodes.iter().enumerate() {
        for a in &n.acc {
            let mut holders: Vec<(Bid, &State)> = live[i].iter().map(|&b| (b, &outs[i])).collect();
            if !a.after {
                holders.extend(n.uses.iter().map(|&b| (b, &ins[i])));
            }
            // One cause, one diagnostic: an access is reported once, naming the earliest declared
            // view that holds a conflicting loan.
            let hits = holders.into_iter().filter_map(|(h, st)| {
                let stands = gr.stands.get(&h).copied();
                let held = st.get(&h).map(Val::flat).unwrap_or_default();
                held.into_iter().chain(stands).find_map(|l| {
                    let (place, mode, _) = made_on(l)?;
                    // A loan this node makes that `h` held before it, and still holds, is
                    // the previous iteration's.
                    let fresh = n.made.contains(&l)
                        && (n.defs.iter().any(|(d, _)| *d == h)
                            || !ins[i].get(&h).is_some_and(|v| v.flat().contains(&l)));
                    let own = gr.named.contains(&l)
                        && (h == a.by
                            || clashed.contains(&i)
                            || a.kind == Kind::Move && reported.contains("E401")
                            || is_temporary(name(h)) && covered.contains(&(h, place.root)));
                    (!fresh && !own && place.overlaps(&a.place) && a.kind.conflicts(mode))
                        .then_some((h, place.root, l))
                })
            });
            if let Some((h, src, l)) = hits.min_by_key(|&(h, ..)| h) {
                // A view held only by a temporary is one of this statement's operands.
                let part = gr.named.contains(&l);
                let key = match a.kind {
                    Kind::Move if part && is_temporary(name(h)) => "E402.read_part_moved",
                    _ if part && is_temporary(name(h)) => "E402.read_part_changed",
                    Kind::Move if part => "E402.part_moved",
                    _ if part => "E402.part_changed",
                    Kind::Lend(_) if is_temporary(name(h)) => "E402.views_overlap",
                    k => k.key(),
                };
                let msg = yan_diag::message(key, &[("n", name(src)), ("v", name(h))]);
                found.push(("E402", a.at, msg, next_use(&gr.nodes, i, h)));
            }
        }
        if !n.dead.is_empty() {
            let dying: HashSet<Bid> = n.dead.iter().copied().collect();
            let hit = (live[i].iter().filter(|h| !dying.contains(h))).find_map(|&h| {
                let v = outs[i].get(&h)?;
                v.flat().into_iter().find_map(|l| {
                    let (place, _, at) = stored(l)?;
                    dying.contains(&place.root).then_some((h, place.root, at))
                })
            });
            if let Some((h, src, at)) = hit {
                let msg =
                    yan_diag::message("E414.outlives_binding", &[("n", name(src)), ("v", name(h))]);
                found.push(("E414", at, msg, next_use(&gr.nodes, i, h)));
            }
        }
        if ret_carries && let Some((ve, _, value)) = &n.ret {
            let held = eval(ve, &ins[i]).flat();
            // A returned closure that captured a guard is that one finding.
            let guarded = gr.holds_closure(&def.ret)
                && (held.iter()).any(|&l| matches!(gr.loans[l], Loan::Capture { .. }));
            for l in held {
                let root = match &gr.loans[l] {
                    Loan::Made { .. } if gr.relent.contains(&l) => continue,
                    Loan::Made { place, .. } => place.root,
                    Loan::Param(b) => *b,
                    // A captured guard's lock ends with its binding, whatever `from` keeps
                    // borrowed (R1037).
                    &Loan::Capture { guard, at } => {
                        if gr.holds_closure(&def.ret) {
                            let msg = yan_diag::message("E406", &[("n", name(guard))]);
                            found.push(("E406", at, msg, None));
                        }
                        continue;
                    }
                };
                if guarded {
                    continue;
                }
                let local = gr.binds[root].param.is_none();
                let hit = (captured(l, ve, *value)).filter(|_| local || !from.contains(&root));
                if closure_ret && let Some(&(_, b, at)) = hit {
                    let msg = yan_diag::message("E406", &[("n", name(b))]);
                    found.push(("E406", at, msg, None));
                    continue;
                }
                if local
                    && temporary(root)
                    && let Some((.., at)) = stored(l)
                {
                    found.push((
                        "E414",
                        at,
                        yan_diag::message("E414.returns_temporary", &[]),
                        None,
                    ));
                    continue;
                }
                let msg = if local {
                    yan_diag::message("E414.value_borrows_from", &[("root", name(root))])
                } else if !from.contains(&root) {
                    let v = match ve {
                        Ve::Var(b, _) => name(*b),
                        _ => "",
                    };
                    yan_diag::message(
                        "E414.returns_unnamed_source",
                        &[("v", v), ("n", name(root))],
                    )
                } else {
                    continue;
                };
                // At the value returned, not the `ret`.
                found.push(("E414", *value, msg, None));
            }
        }
        if n.exit {
            for (b, bd) in gr.binds.iter().enumerate() {
                if !bd.writes_back() {
                    continue;
                }
                // After the exit's own effects, a `become`'s store among them.
                let held = outs[i].get(&b).map(Val::flat).unwrap_or_default();
                // Where the value holding `l` was written into `b`.
                let site = |l: Lid| {
                    (gr.into.iter())
                        .find(|(m, p, ve, _)| *p == b && eval(ve, &ins[*m]).flat().contains(&l))
                        .map(|&(.., at)| at)
                };
                for l in held {
                    if let Some((place, _, at)) = stored(l) {
                        let root = &gr.binds[place.root];
                        // At the store that leaves the view in `b`, not where the view was made.
                        if root.param.is_none() {
                            let msg = yan_diag::message(
                                "E414.stored_through_parameter",
                                &[("root", name(place.root)), ("p", name(b))],
                            );
                            found.push(("E414", site(l).unwrap_or(at), msg, None));
                        } else if place.root != b && root.owns {
                            // A view of another parameter's own storage: its caller lent that
                            // storage for the call only, and does not see `b` keep it (#3716).
                            let msg = yan_diag::message(
                                "E414.stored_parameter_through_parameter",
                                &[("p", name(b)), ("q", name(place.root))],
                            );
                            found.push(("E414", site(l).unwrap_or(at), msg, None));
                        }
                    }
                    // Another parameter's source is the caller's, and the caller cannot see that
                    // `b` now keeps it borrowed (R1433).
                    if let Loan::Param(q) = gr.loans[l]
                        && q != b
                        && bd.keeps
                        && let Some(at) = site(l)
                    {
                        let msg = yan_diag::message(
                            "E414.stored_parameter_through_parameter",
                            &[("p", name(b)), ("q", name(q))],
                        );
                        found.push(("E414", at, msg, None));
                    }
                }
            }
        }
    }
    // One source expression, one E402 or E414: what is lowered from it shares its span.
    let mut seen = HashSet::new();
    for (code, at, msg, used) in found {
        let key = if matches!(code, "E402" | "E414") {
            String::new()
        } else {
            msg.clone()
        };
        if !seen.insert((code, at.line, at.col, key)) {
            continue;
        }
        let d = error(file, src, item, code, at, msg);
        diags.push(match used {
            Some(u) => d.with_label(u, yan_diag::message("E402.label_view_used_here", &[])),
            None => d,
        });
    }
    // A closure body's operands, with its captures as parameters. A guard it lets escape is
    // also the literal scan's, so one source span gives one finding.
    for (c, caps) in &gr.lits {
        let params: Vec<Param> = caps.iter().chain(&c.params).cloned().collect();
        let from = (params.iter())
            .map(|p| match p {
                Param::Value { name, .. } | Param::Cap { name, .. } => name.clone(),
            })
            .collect();
        let lit = FnDef {
            params,
            ret: c.ret.clone(),
            from,
            fail: c.fail.clone(),
            contracts: Vec::new(),
            body: Some(c.body.clone()),
            ..def.clone()
        };
        let mut inner = Vec::new();
        check(g, file, src, item, &lit, reported, &mut inner);
        for d in inner {
            let at = (d.code.as_str(), d.span.line, d.span.col);
            if matches!(at.0, "E402" | "E406")
                && !(diags.iter()).any(|e| (e.code.as_str(), e.span.line, e.span.col) == at)
            {
                diags.push(d);
            }
        }
    }
}

/// An elaborator temporary: a call's or display's result bound to `_tN` (`yan-elab`'s `tmp`).
pub fn is_temporary(name: &str) -> bool {
    name.strip_prefix("_t")
        .is_some_and(|d| !d.is_empty() && d.bytes().all(|c| c.is_ascii_digit()))
}

/// The span of the first node after `from` that reads `h`.
fn next_use(nodes: &[Node], from: usize, h: Bid) -> Option<Span> {
    let mut seen = vec![false; nodes.len()];
    let mut work: VecDeque<usize> = nodes[from].succ.iter().copied().collect();
    while let Some(n) = work.pop_front() {
        if std::mem::replace(&mut seen[n], true) {
            continue;
        }
        if nodes[n].uses.contains(&h) {
            return Some(nodes[n].span);
        }
        work.extend(nodes[n].succ.iter().copied());
    }
    None
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use yan_core::ast::ItemKind;

    /// The functions the borrow probes call, as `formal/drt.py` declares them.
    const FNS: &str = "fn whole(let t: Str) -> StrView from t {
    let v: StrView = std.text.view(let t)
    ret v
}

fn show(cap io: Io, let v: StrView) -> Unit {
    let o: Str = std.text.of_view(let v)
    std.io.print(cap io, let o)
    ret ()
}

fn put(let v: StrView, inout t: Str) -> Unit {
    t = std.text.of_view(let v)
    ret ()
}

fn eat(sink t: Str) -> Unit {
    ret ()
}
";

    /// The messages this pass alone reports for `main` with `body`, each with its code and line.
    fn found(items: &str, body: &str) -> Vec<(String, u32, String)> {
        let body: String = body.lines().map(|l| format!("    {l}\n")).collect();
        let src = format!(
            "module t\n\n{items}\n{FNS}\nfn main(cap io: Io) -> Unit {{\n{body}    ret ()\n}}\n"
        );
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(
            d.is_empty(),
            "{:?}",
            (d.iter()).map(|d| d.render_line(None)).collect::<Vec<_>>()
        );
        let m = m.expect("parses");
        let g = super::super::Globals::new(&m);
        let mut diags = Vec::new();
        for it in &m.items {
            if let ItemKind::Fn(def) = &it.kind {
                super::check(&g, "t.yir", &src, "t", def, &HashSet::new(), &mut diags);
            }
        }
        (diags.into_iter())
            .map(|d| (d.code, d.span.line, d.message))
            .collect()
    }

    fn codes(items: &str, body: &str) -> Vec<String> {
        found(items, body).into_iter().map(|(c, ..)| c).collect()
    }

    #[test]
    fn a_view_out_of_a_branch_outlives_its_source() {
        // #3139: `d` holds a view of `s`, which ends with the branch.
        let body = "let h: Str = \"hel\"
let z: Str = \"zz\"
let w: StrView = std.text.view(let z)
var d: StrView = w
let b: bool = true
if b {
    let s: Str = std.text.concat(let h, let \"lo\")
    let v: StrView = std.text.view(let s)
    d = v
}
show(cap io, let d)";
        let got = found("", body);
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].0, "E414");
        assert!(got[0].2.contains("`d` keeps a view of `s`"), "{got:?}");
        // Not read after the branch: nothing outlives `s`.
        assert!(codes("", &body.replace("show(cap io, let d)", "")).is_empty());
    }

    #[test]
    fn a_failing_call_leaves_with_what_its_inout_slots_hold() {
        // #3625 item 1: the `?` edge leaves while `d` still views the local `s`.
        let items = "record Cancelled {}
fn g() -> Unit fail Cancelled {
    ret ()
}
fn f(inout d: StrView) -> Unit fail Cancelled {
    let s: Str = \"hello\"
    let v: StrView = std.text.view(let s)
    let w: StrView = d
    d = v
    g()?
    d = w
    ret ()
}
";
        let got = found(items, "");
        assert_eq!(got.len(), 1, "{got:?}");
        assert!(got[0].2.contains("through `d`"), "{got:?}");
        // Without the failing call, `d` is restored before every exit.
        assert!(found(&items.replace("    g()?\n", ""), "").is_empty());
    }

    #[test]
    fn a_failing_call_skips_the_store_of_its_result() {
        // On the `?` edge `d` was never assigned: it still views the local `s`.
        let items = "record Cancelled {}
fn restore(let w: StrView) -> StrView from w fail Cancelled {
    ret w
}
fn f(inout d: StrView) -> Unit fail Cancelled {
    let s: Str = \"hello\"
    let v: StrView = std.text.view(let s)
    let w: StrView = d
    d = v
    d = restore(let w)?
    ret ()
}
";
        let got = found(items, "");
        assert_eq!(got.len(), 1, "{got:?}");
        assert!(got[0].2.contains("through `d`"), "{got:?}");
        assert!(found(&items.replace("restore(let w)?", "w"), "").is_empty());
    }

    #[test]
    fn a_qualified_call_lends_only_its_from_parameters() {
        let items = "fn choose(let a: StrView, let b: StrView) -> StrView from a {
    ret a
}
";
        let body = "let s: Str = \"a\"
var r: Str = \"b\"
let a: StrView = std.text.view(let s)
let b: StrView = std.text.view(let r)
let c: StrView = t.choose(let a, let b)
r = \"c\"
show(cap io, let c)";
        assert_eq!(codes(items, body), Vec::<String>::new());
        assert_eq!(
            codes(items, &body.replace("let a, let b", "let b, let a")),
            ["E402"]
        );
    }

    #[test]
    fn a_closure_view_parameter_passes_its_origin_on() {
        let body = "var t: Str = \"a\"
let v: StrView = std.text.view(let t)
let f: Fn(let StrView) -> StrView = fn [] (let x: StrView) -> StrView {
    ret x
}
let u: StrView = f(let v)
t = \"b\"
show(cap io, let u)";
        assert_eq!(codes("", body), ["E402"]);
        // A literal that returns something else passes nothing of `x` on.
        let other = body
            .replace("fn [] (", "fn [let w] (")
            .replace("    ret x", "    ret w")
            .replace(
                "let f:",
                "let w: StrView = std.text.view(let \"c\")\nlet f:",
            );
        assert_eq!(codes("", &other), Vec::<String>::new());
        // Through a parameter only the type is known, so the view passes on.
        let items = "fn apply(cap io: Io, let f: Fn(let StrView) -> StrView) -> Unit {
    var t: Str = \"a\"
    let v: StrView = std.text.view(let t)
    let u: StrView = f(let v)
    t = \"b\"
    show(cap io, let u)
    ret ()
}
";
        assert_eq!(codes(items, ""), ["E402"]);
    }

    #[test]
    fn a_closure_call_lends_the_str_it_is_passed() {
        // #3911: through a parameter the closure may return a view of a `Str` it is passed, so
        // the result borrows it and a wrapper that returns it names it in `from`.
        let items = "fn wrap(let g: Fn(let Str) -> StrView, let s: Str, let spare: Str) -> StrView from spare {
    let w: StrView = g(let s)
    ret w
}
";
        assert_eq!(codes(items, ""), ["E414"]);
        assert_eq!(
            codes(&items.replace("from spare", "from s"), ""),
            Vec::<String>::new()
        );
        // A result that holds no view borrows nothing of it.
        let count = "fn run(let h: Fn(let Str) -> i64, cap io: Io) -> Unit {
    var t: Str = \"a\"
    let r: i64 = h(let t)
    t = \"b\"
    let q: i64 = r
    std.io.print(cap io, let t)
    ret ()
}
";
        assert_eq!(codes(count, ""), Vec::<String>::new());
    }

    #[test]
    fn a_guard_is_used_only_through_its_functions() {
        // R1023, R1038 over Yan Core (#3630).
        let ok = "let m: Mutex[i64] = std.sync.mutex.Mutex[i64](sink 0)
var g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
let a: i64 = std.sync.mutex.guard.get[i64](let g)
g.value = add_checked_i64(let a, let 1)
let b: i64 = g.value";
        assert_eq!(codes("", ok), Vec::<String>::new());
        for bad in [
            "let h: MutexGuard[i64] = move g",
            "let o: Option[MutexGuard[i64]] = Some { value: g }",
            "eat_guard(sink g)",
        ] {
            let items = "fn eat_guard(sink g: MutexGuard[i64]) -> Unit {
    ret ()
}
";
            let got = found(items, &format!("{ok}\n{bad}"));
            assert_eq!(got.len(), 1, "{bad}: {got:?}");
            assert!(got[0].2.contains("`MutexGuard`"), "{got:?}");
        }
        let items = "fn leak(let m: Mutex[i64]) -> MutexGuard[i64] from m {
    let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
    ret g
}
";
        assert_eq!(codes(items, ""), ["E414"]);
    }

    #[test]
    fn a_try_lock_option_is_matched_where_it_is_made() {
        let items = "fn probe(cap nondet: Nondet, let m: Mutex[i64]) -> i64 {
    let r: Option[MutexGuard[i64]] = std.sync.mutex.try_lock[i64](let m)
    MATCH
    ret 1
}
";
        let arms = "match r {
        Some { value: g } => {
            std.sync.mutex.guard.set[i64](let g, sink 1)
        }
        None => {}
    }";
        assert_eq!(
            codes(&items.replace("MATCH", arms), ""),
            Vec::<String>::new()
        );
        let got = found(&items.replace("    MATCH\n", ""), "");
        assert_eq!(got.len(), 1, "{got:?}");
        assert!(got[0].2.contains("`try_lock`"), "{got:?}");
        let later = format!("let k: i64 = 1\n    {arms}");
        assert_eq!(codes(&items.replace("MATCH", &later), ""), ["E414"]);
    }

    #[test]
    fn an_escaping_closure_does_not_capture_a_guard() {
        let items = "fn make(let m: Mutex[i64]) -> Fn() -> i64 {
    let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
    let f: Fn() -> i64 = fn [let g]() -> i64 {
        let x: i64 = std.sync.mutex.guard.get[i64](let g)
        ret x
    }
    ret f
}
";
        assert_eq!(codes(items, ""), ["E406"]);
        // Naming the mutex in `from` keeps it borrowed, not the guard's lock held (R1037).
        let named = items.replace("-> Fn() -> i64 {", "-> Fn() -> i64 from m {");
        assert_eq!(codes(&named, ""), ["E406"]);
        // A copy of the closure still holds the guard's loan.
        let copied = named.replace(
            "    ret f\n",
            "    let h: Fn() -> i64 = copy f\n    ret h\n",
        );
        assert_eq!(codes(&copied, ""), ["E406"]);
    }

    #[test]
    fn a_closure_passed_on_by_sink_does_not_capture_a_guard() {
        // A `sink` closure may outlive the guard's binding, as a returned one does (R1037).
        let items = "fn run(sink f: Fn() -> i64) -> i64 {
    let r: i64 = f()
    ret r
}

fn probe(cap nondet: Nondet, let m: Mutex[i64]) -> i64 {
    let r: Option[MutexGuard[i64]] = std.sync.mutex.try_lock[i64](let m)
    match r {
        Some { value: g } => {
            let f: Fn() -> i64 = fn [let g]() -> i64 {
                let x: i64 = std.sync.mutex.guard.get[i64](let g)
                ret x
            }
            let k: i64 = run(sink f)
        }
        None => {}
    }
    ret 1
}
";
        assert_eq!(codes(items, ""), ["E406"]);
        let locked = items.replace(
            "    let r: Option[MutexGuard[i64]] = std.sync.mutex.try_lock[i64](let m)
    match r {
        Some { value: g } => {",
            "    let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
    match g {
        _ => {",
        );
        assert_eq!(codes(&locked, ""), ["E406"]);
        // A closure that only runs here may read the guard.
        let local = items.replace("let k: i64 = run(sink f)", "let k: i64 = f()");
        assert_eq!(codes(&local, ""), Vec::<String>::new());
    }

    #[test]
    fn a_guard_capture_goes_with_its_closure_only() {
        // The capture goes where the closure value goes: not to a view that shares the guard's
        // loan, and not past a reassignment that drops the closure (R1037).
        let items = "fn eat(sink v: StrView) -> i64 {
    ret 1
}

fn run(sink f: Fn() -> i64) -> i64 {
    let r: i64 = f()
    ret r
}

fn probe(let m: Mutex[StrView]) -> i64 {
    let g: MutexGuard[StrView] = std.sync.mutex.lock[StrView](let m)
    let f: Fn() -> i64 = fn [let g]() -> i64 {
        ret 1
    }
    let k: i64 = f()
    let v: StrView = std.sync.mutex.guard.get[StrView](let g)
    let e: i64 = eat(sink v)
    ret k
}
";
        assert_eq!(codes(items, ""), Vec::<String>::new());
        let swapped = "fn run(sink f: Fn() -> i64) -> i64 {
    let r: i64 = f()
    ret r
}

fn probe(let m: Mutex[i64]) -> i64 {
    let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
    var f: Fn() -> i64 = fn [let g]() -> i64 {
        let x: i64 = std.sync.mutex.guard.get[i64](let g)
        ret x
    }
    let k: i64 = f()
    f = fn []() -> i64 {
        ret 2
    }
    let r: i64 = run(sink f)
    ret r
}
";
        assert_eq!(codes(swapped, ""), Vec::<String>::new());
        let kept = swapped.replace("f = fn []() -> i64 {\n        ret 2\n    }\n", "");
        assert_eq!(codes(&kept, ""), ["E406"]);
    }

    #[test]
    fn a_sink_closure_carried_into_the_result_goes_where_the_result_goes() {
        // `wrap` keeps `f` in its result: the closure escapes only if the result does (R1037).
        let items = "fn wrap(sink f: Fn() -> i64) -> Fn() -> i64 from f {
    ret f
}

fn probe(let m: Mutex[i64]) -> i64 {
    let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
    let f: Fn() -> i64 = fn [let g]() -> i64 {
        let x: i64 = std.sync.mutex.guard.get[i64](let g)
        ret x
    }
    let h: Fn() -> i64 = wrap(sink f)
    let r: i64 = h()
    ret r
}
";
        assert_eq!(codes(items, ""), Vec::<String>::new());
        let leaked = items
            .replace("-> i64 {\n    let g", "-> Fn() -> i64 from m {\n    let g")
            .replace("    let r: i64 = h()\n    ret r\n", "    ret h\n");
        assert_eq!(codes(&leaked, ""), ["E406"]);
    }

    #[test]
    fn a_closure_body_does_not_sink_a_captured_guard() {
        // Inside a closure, a captured guard is still a guard (R1037).
        let items = "fn run(sink f: Fn() -> i64) -> i64 {
    let r: i64 = f()
    ret r
}

fn probe(let m: Mutex[i64]) -> i64 {
    let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
    let f: Fn() -> i64 = fn [let g]() -> i64 {
        let h: Fn() -> i64 = fn [let g]() -> i64 {
            let x: i64 = std.sync.mutex.guard.get[i64](let g)
            ret x
        }
        let k: i64 = run(sink h)
        ret k
    }
    let r: i64 = f()
    ret r
}
";
        assert_eq!(codes(items, ""), ["E406"]);
        let local = items.replace("run(sink h)", "h()");
        assert_eq!(codes(&local, ""), Vec::<String>::new());
    }

    #[test]
    fn a_closure_body_keeps_what_its_captures_hold() {
        // `f` carries the guard into `w`'s body; a copy of it sunk there escapes (R1037).
        let items = "fn run(sink f: Fn() -> i64) -> i64 {
    let r: i64 = f()
    ret r
}

fn probe(let m: Mutex[i64]) -> i64 {
    let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
    let f: Fn() -> i64 = fn [let g]() -> i64 {
        let x: i64 = std.sync.mutex.guard.get[i64](let g)
        ret x
    }
    let w: Fn() -> i64 = fn [let f]() -> i64 {
        let h: Fn() -> i64 = copy f
        let k: i64 = run(sink h)
        ret k
    }
    let r: i64 = w()
    ret r
}
";
        assert_eq!(codes(items, ""), ["E406"]);
        let local = items.replace("run(sink h)", "h()");
        assert_eq!(codes(&local, ""), Vec::<String>::new());
    }

    #[test]
    fn a_closure_does_not_return_a_closure_holding_its_own_guard() {
        // `g`'s lock ends with `mk`'s body, before `h` can run (R1037).
        let items = "fn probe(let m: Mutex[i64]) -> i64 {
    let mk: Fn() -> Fn() -> i64 = fn [let m]() -> Fn() -> i64 {
        let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
        let h: Fn() -> i64 = fn [let g]() -> i64 {
            let x: i64 = std.sync.mutex.guard.get[i64](let g)
            ret x
        }
        ret h
    }
    let h: Fn() -> i64 = mk()
    let r: i64 = h()
    ret r
}
";
        assert_eq!(codes(items, ""), ["E406"]);
    }

    #[test]
    fn a_closure_body_passes_a_captured_guard_only_to_the_guard_functions() {
        // As in a function body (R1023).
        let items = "fn peek(let g: MutexGuard[i64]) -> i64 {
    ret 1
}

fn probe(let m: Mutex[i64]) -> i64 {
    let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
    let f: Fn() -> i64 = fn [let g]() -> i64 {
        let x: i64 = peek(let g)
        ret x
    }
    let k: i64 = f()
    ret k
}
";
        assert_eq!(codes(items, ""), ["E414"]);
    }

    #[test]
    fn a_closure_body_keeps_a_captured_guard_through_a_match() {
        // The capture keeps its type, so the binder is the guard too (R1023).
        let items = "fn probe(let m: Mutex[i64]) -> i64 {
    let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
    let f: Fn() -> MutexGuard[i64] = fn [let g]() -> MutexGuard[i64] {
        match g {
            h => {
                ret h
            }
        }
    }
    ret 0
}
";
        assert_eq!(codes(items, ""), ["E414"]);
        let direct = items.replace(
            "        match g {\n            h => {\n                ret h\n            }\n        }\n",
            "        ret g\n",
        );
        assert_eq!(codes(&direct, ""), ["E414"]);
    }

    #[test]
    fn a_local_closure_that_returns_its_sink_argument_carries_it() {
        // `wrap` keeps `f` in its result, as a function with `from f` does (R1037).
        let items = "fn probe(let m: Mutex[i64]) -> i64 {
    let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
    let f: Fn() -> i64 = fn [let g]() -> i64 {
        let x: i64 = std.sync.mutex.guard.get[i64](let g)
        ret x
    }
    let wrap: Fn(sink Fn() -> i64) -> Fn() -> i64 = fn [](sink x: Fn() -> i64) -> Fn() -> i64 {
        ret x
    }
    let h: Fn() -> i64 = wrap(sink f)
    let r: i64 = h()
    ret r
}
";
        assert_eq!(codes(items, ""), Vec::<String>::new());
        let leaked = items
            .replace("-> i64 {\n    let g", "-> Fn() -> i64 from m {\n    let g")
            .replace("    let r: i64 = h()\n    ret r\n", "    ret h\n");
        assert_eq!(codes(&leaked, ""), ["E406"]);
        // A body that sinks a copy of its argument lets the capture escape, whatever it returns.
        let sunk = format!(
            "fn run(sink f: Fn() -> i64) -> i64 {{\n    let r: i64 = f()\n    ret r\n}}\n\n{}",
            items.replace(
                "        ret x\n    }\n    let h",
                "        let y: Fn() -> i64 = copy x\n        let k: i64 = run(sink y)\n        ret x\n    }\n    let h",
            )
        );
        assert_eq!(codes(&sunk, ""), ["E406"]);
    }

    #[test]
    fn a_match_binder_of_a_guard_is_a_guard() {
        // A nested `match` sees the outer binder's type, so `j` is still the guard (R1023).
        let items = "fn leak(let m: Mutex[i64]) -> MutexGuard[i64] from m {
    let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
    match g {
        h => {
            match h {
                j => {
                    ret j
                }
            }
        }
    }
}
";
        assert_eq!(codes(items, ""), ["E414"]);
    }

    #[test]
    fn a_literal_capture_shadows_a_global() {
        // Inside `f`, `g` is the captured closure, which passes `x` on, not the global `g`.
        let items = "fn g(let a: StrView, let b: StrView) -> StrView from b {
    ret b
}
";
        let body = "var t: Str = \"a\"
let v: StrView = std.text.view(let t)
let w: StrView = std.text.view(let \"c\")
let g: Fn(let StrView, let StrView) -> StrView = fn [] (let a: StrView, let b: StrView) -> StrView {
    ret a
}
let f: Fn(let StrView) -> StrView = fn [let g let w] (let x: StrView) -> StrView {
    let y: StrView = g(let x, let w)
    ret y
}
let u: StrView = f(let v)
t = \"b\"
show(cap io, let u)";
        assert_eq!(codes(items, body), ["E402"]);
    }

    #[test]
    fn a_failing_call_keeps_its_inout_effects() {
        // On the `?` edge `d` keeps what `put` stored in it: a view of the local `s`.
        let items = "record Cancelled {}
fn put(inout d: StrView, let v: StrView) -> Unit fail Cancelled {
    ret ()
}
fn f(inout d: StrView) -> Unit fail Cancelled {
    let s: Str = \"hello\"
    let v: StrView = std.text.view(let s)
    let w: StrView = d
    let u: Unit = put(inout d, let v)?
    d = w
    ret ()
}
";
        let got = found(items, "");
        assert_eq!(got.len(), 1, "{got:?}");
        assert!(got[0].2.contains("through `d`"), "{got:?}");
    }

    #[test]
    fn one_call_may_not_pass_a_place_twice_for_mutation() {
        // 4.3: `inout a` and another argument naming `a` in one call; two `let`s are fine.
        let items = "fn swap(inout x: i64, inout y: i64) -> Unit {
    ret ()
}
fn add(let x: i64, let y: i64) -> i64 {
    ret x
}
";
        let body = "var a: i64 = 1
var b: i64 = 2
swap(inout a, inout b)
let s: i64 = add(let a, let a)
swap(inout a, inout a)";
        let got = found(items, body);
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].0, "E402", "{got:?}");
        assert!(got[0].2.contains("`a`"), "{got:?}");
    }

    #[test]
    fn a_check_shows_nothing_of_a_view_of_an_earlier_pass() {
        // `held` views the element that `i` named before, which `j` names now.
        let items = "fn first(inout a: List[i64], inout b: List[i64]) -> MutView[i64] from a {
    std.list.append[i64](inout b, sink 1)
    let v: MutView[i64] = std.list.mut_view[i64](inout a)
    ret v
}

fn f(inout xs: List[List[i64]], inout ys: List[i64]) -> Unit {
    var i: i64 = 0
    var j: i64 = 1
    var held: MutView[i64] = std.list.mut_view[i64](inout ys)
    loop 'l {
        exclusive_check(let i, let j)
        let v: MutView[i64] = first(inout xs[i], inout xs[j])
        let n: i64 = std.mut_slices.len[i64](let held)
        let b: bool = eq_i64(let n, let 9)
        if b { break 'l }
        held = v
        let t: i64 = i
        i = j
        j = t
    }
    ret ()
}
";
        let got = found(items, "");
        assert_eq!(got.len(), 2, "{got:?}");
        assert!(got.iter().all(|g| g.0 == "E402"), "{got:?}");
        assert!(codes(&items.replace("        held = v\n", ""), "").is_empty());
    }

    #[test]
    fn a_unique_view_passed_twice_is_lent_twice() {
        let items = "fn both(let a: MutView[i64], let b: MutView[i64]) -> i64 {
    ret 1
}
fn f(let m: MutView[i64]) -> i64 {
    let n: i64 = both(let m, let m)
    ret n
}";
        assert_eq!(codes(items, "let z: i64 = 0"), ["E402"]);
    }

    #[test]
    fn a_unique_view_and_its_place_are_not_passed_together() {
        // The callee could free through the view what it reads by the place (#4750).
        let items = "fn both(let v: MutView[i64], let xs: List[i64]) -> i64 {
    ret 1
}
fn f() -> i64 {
    var a: List[i64] = std.list.new[i64]()
    let v: MutView[i64] = std.list.mut_view[i64](inout a)
    let n: i64 = both(let v, let a)
    ret n
}
fn other() -> i64 {
    var a: List[i64] = std.list.new[i64]()
    let b: List[i64] = std.list.new[i64]()
    let v: MutView[i64] = std.list.mut_view[i64](inout a)
    let n: i64 = both(let v, let b)
    ret n
}
fn copied() -> i64 {
    var a: List[i64] = std.list.new[i64]()
    let b: List[i64] = a
    let v: MutView[i64] = std.list.mut_view[i64](inout a)
    let n: i64 = both(let v, let b)
    ret n
}
";
        let got = found(items, "");
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].0, "E402", "{got:?}");
        assert!(got[0].2.contains("`a`"), "{got:?}");
    }

    #[test]
    fn a_unique_view_is_lent_once_per_statement_by_any_name() {
        // A `match` binder names its scrutinee; a tuple of one view twice lends it twice.
        let items = "fn both(let a: MutView[i64], let b: MutView[i64]) -> i64 {
    ret 1
}
fn f(let m: MutView[i64]) -> i64 {
    match m {
        x => {
            let n: i64 = both(let x, let m)
            ret n
        }
    }
}
fn g(let m: MutView[i64]) -> i64 {
    let p: Tuple(MutView[i64], MutView[i64]) = (m, m)
    ret 1
}";
        assert_eq!(codes(items, "let z: i64 = 0"), ["E402", "E402"]);
    }

    #[test]
    fn a_join_point_parameter_holds_no_loan_on_itself() {
        let items = "fn peek(let a: MutView[i64]) -> i64 {
    ret 1
}
fn f(let m: MutView[i64], let c: bool) -> i64 {
    jp k(let v: MutView[i64]) {
        let n: i64 = peek(let v)
        if c {
            jump k(v)
        }
        ret n
    }
    jump k(m)
}";
        assert!(codes(items, "let z: i64 = 0").is_empty());
    }

    #[test]
    fn crossed_join_point_arguments_keep_no_loan_on_each_other() {
        // `jump k(w, v)` swaps two disjoint views: each new parameter is the other's old
        // value, so neither still lends the slot it came from.
        let items = "fn both(let a: MutView[i64], let b: MutView[i64]) -> i64 {
    ret 1
}
fn f(let m: MutView[i64], let o: MutView[i64], let c: bool) -> i64 {
    jp k(let v: MutView[i64], let w: MutView[i64]) {
        let n: i64 = both(let v, let w)
        if c {
            jump k(w, v)
        }
        ret n
    }
    jump k(m, o)
}";
        assert!(codes(items, "let z: i64 = 0").is_empty());
        // One view passed for both parameters is still lent twice.
        assert_eq!(
            codes(&items.replace("jump k(w, v)", "jump k(w, w)"), ""),
            ["E402"]
        );
    }

    #[test]
    fn a_view_stored_through_inout_keeps_its_reborrow() {
        // `hold` stores `x` in `d`, so `d` is a copy of `a` and `both` gets two views of a run.
        let items = "fn hold(inout d: MutView[i64], let x: MutView[i64]) -> Unit {
    d = x
    ret ()
}
fn both(let a: MutView[i64], let b: MutView[i64]) -> i64 {
    ret 1
}
fn f(let m: MutView[i64], let k: i64) -> i64 {
    let _k: Option[i64] = Some { value: k }
    let a: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let None, let _k)
    let b: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let _k, let None)
    var d: MutView[i64] = b
    hold(inout d, let a)
    let n: i64 = both(let d, let a)
    ret n
}";
        assert_eq!(codes(items, "let z: i64 = 0"), ["E402"]);
    }

    /// `both` and a body that takes two runs `lo1:hi1` and `lo2:hi2` of `m` into one call.
    fn slices(
        params: &str,
        pre: &str,
        b1: (&str, &str),
        b2: (&str, &str),
    ) -> Vec<(String, u32, String)> {
        let items = format!(
            "fn both(let a: MutView[i64], let b: MutView[i64]) -> i64 {{
    ret 1
}}
fn f({params}) -> i64 {{
{pre}    let _r1: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let {}, let {})
    let _r2: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let {}, let {})
    let n: i64 = both(let _r1, let _r2)
    ret n
}}
",
            b1.0, b1.1, b2.0, b2.1
        );
        found(&items, "let z: i64 = 0")
    }

    #[test]
    fn runs_of_one_view_overlap_unless_a_bound_splits_them() {
        // D1: a run of a `MutView` is a place; two unique runs that share an element conflict.
        let lit = "    let _a: Option[i64] = Some { value: 0 }
    let _b: Option[i64] = Some { value: 2 }
    let _c: Option[i64] = Some { value: 1 }
    let _d: Option[i64] = Some { value: 3 }
";
        let p = "let m: MutView[i64]";
        let got = slices(p, lit, ("_a", "_b"), ("_c", "_d"));
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].0, "E402", "{got:?}");
        let got = slices(p, lit, ("_a", "_c"), ("_c", "_d"));
        assert!(got.is_empty(), "{got:?}");
        let got = slices(p, lit, ("None", "_a"), ("_b", "None"));
        assert!(got.is_empty(), "{got:?}");
        // `m[:k]` and `m[k:]` with one fixed `k` meet at `k`.
        let split = "    let _a: Option[i64] = Some { value: k }
";
        let p = "let m: MutView[i64], let k: i64";
        let got = slices(p, split, ("None", "_a"), ("_a", "None"));
        assert!(got.is_empty(), "{got:?}");
        // With `k: Option[i64]`, `None` makes both runs the whole view.
        let p = "let m: MutView[i64], let k: Option[i64]";
        let got = slices(p, "", ("None", "k"), ("k", "None"));
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].0, "E402", "{got:?}");
        // A `var` bound can change between the runs.
        let var = "    var j: i64 = k
    let _a: Option[i64] = Some { value: j }
    j = 0
    let _b: Option[i64] = Some { value: j }
";
        let p = "let m: MutView[i64], let k: i64";
        let got = slices(p, var, ("None", "_a"), ("_b", "None"));
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].0, "E402", "{got:?}");
        // An `inout` bound (a `var` parameter) that nothing changes holds one value, so it
        // splits.
        let read = "    let _a: Option[i64] = Some { value: k }
    let _b: Option[i64] = Some { value: k }
";
        let p = "let m: MutView[i64], inout k: i64";
        let got = slices(p, read, ("None", "_a"), ("_b", "None"));
        assert!(got.is_empty(), "{got:?}");
        // A write after both reads leaves them one value.
        let later = format!("{read}    k = 0\n");
        let got = slices(p, &later, ("None", "_a"), ("_b", "None"));
        assert!(got.is_empty(), "{got:?}");
        // A loop that writes `k` gives a read in it another iteration's value.
        let items = "fn both(let a: MutView[i64], let b: MutView[i64]) -> i64 {
    ret 1
}
fn f(let m: MutView[i64], inout k: i64) -> i64 {
    let _a: Option[i64] = Some { value: k }
    let a: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let None, let _a)
    loop 'l {
        let _b: Option[i64] = Some { value: k }
        let b: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let _b, let None)
        let n: i64 = both(let a, let b)
        k = 0
    }
    ret 0
}
";
        let got = found(items, "let z: i64 = 0");
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].0, "E402", "{got:?}");
        let quiet = items.replace("        k = 0\n", "");
        let got = found(&quiet, "let z: i64 = 0");
        assert!(got.is_empty(), "{got:?}");
    }

    #[test]
    fn a_copied_mut_view_part_outlives_nothing_of_its_record() {
        // D4.4: copying `p.view` lends `p` again, but the copy points where `m` does, so it may
        // be returned `from m` whatever else `p` owns.
        for (label, lit) in [("Str", "\"x\""), ("i64", "0")] {
            let items = format!(
                "record P {{ view: MutView[i64], label: {label} }}
fn g(let m: MutView[i64]) -> MutView[i64] from m {{
    let p: P = P {{ view: m, label: {lit} }}
    let v: MutView[i64] = p.view
    ret v
}}"
            );
            assert!(codes(&items, "let z: i64 = 0").is_empty(), "{label}");
        }
    }

    #[test]
    fn a_unique_view_assigned_itself_holds_no_loan_on_itself() {
        let items = "fn peek(let a: MutView[i64]) -> i64 {
    ret 1
}
fn h(let m: MutView[i64]) -> i64 {
    var a: MutView[i64] = m
    a = a
    let n: i64 = peek(let a)
    ret n
}";
        assert!(codes(items, "let z: i64 = 0").is_empty());
    }

    #[test]
    fn a_unique_view_reassigned_from_its_copy_holds_no_loan_on_itself() {
        let items = "fn peek(let a: MutView[i64]) -> i64 {
    ret 1
}
fn h(let m: MutView[i64]) -> i64 {
    var a: MutView[i64] = m
    let b: MutView[i64] = a
    a = b
    let n: i64 = peek(let a)
    ret n
}";
        assert!(codes(items, "let z: i64 = 0").is_empty());
    }

    #[test]
    fn a_reborrowed_tuple_keeps_its_parts_apart() {
        // Copying `p` lends `p`; `x` is `p`'s first part and holds nothing of `b`.
        let items = "fn both(let a: MutView[i64], let b: MutView[i64]) -> i64 {
    ret 1
}
fn f(let m: MutView[i64], let k: i64) -> i64 {
    let _k: Option[i64] = Some { value: k }
    let a: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let None, let _k)
    let b: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let _k, let None)
    let p: Tuple(MutView[i64], MutView[i64]) = (a, b)
    let (x, y): Tuple(MutView[i64], MutView[i64]) = p
    let n: i64 = both(let x, let b)
    ret n
}";
        assert!(codes(items, "let z: i64 = 0").is_empty());
    }

    #[test]
    fn a_run_of_a_local_view_outlives_nothing_of_it() {
        let items = "fn g(let m: MutView[i64]) -> MutView[i64] from m {
    let a: MutView[i64] = m
    let v: MutView[i64] = std.mut_slices.slice_clamped[i64](let a, let None, let None)
    ret v
}";
        assert!(codes(items, "let z: i64 = 0").is_empty());
    }

    #[test]
    fn a_copied_mut_view_is_a_unique_loan_on_what_it_copies() {
        // D4.4: a unique view is made only by lending a place uniquely, so a copy of `a` lends
        // `a`: `c` may be `a`, and a view of `c` beside one of `a` may alias it.
        let run = |tail: &str| {
            let items = format!(
                "fn both(let a: MutView[i64], let b: MutView[i64]) -> i64 {{
    ret 1
}}
fn f(let m: MutView[i64], let k: i64, let flag: bool) -> i64 {{
    let _k: Option[i64] = Some {{ value: k }}
    let a: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let None, let _k)
    let b: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let _k, let None)
{tail}}}
"
            );
            codes(&items, "let z: i64 = 0")
        };
        let joined = |x: &str, y: &str| {
            run(&format!(
                "    jp _j(sink v: MutView[i64]) {{
        var c: MutView[i64] = v
        let n: i64 = both(let {x}, let {y})
        ret n
    }}
    if flag {{
        jump _j(a)
    }} else {{
        jump _j(b)
    }}
"
            ))
        };
        assert_eq!(joined("c", "a"), ["E402"]);
        assert_eq!(joined("c", "b"), ["E402"]);
        let direct = |y: &str| {
            run(&format!(
                "    let c: MutView[i64] = a
    let n: i64 = both(let c, let {y})
    ret n
"
            ))
        };
        assert_eq!(direct("a"), ["E402"]);
        assert!(direct("b").is_empty());
        // The parts of one split stay disjoint, and a copy no longer read holds nothing.
        let n = run("    let c: MutView[i64] = a
    let n: i64 = both(let a, let b)
    ret n
");
        assert!(n.is_empty(), "{n:?}");
    }

    #[test]
    fn a_tail_argument_may_not_view_a_caller_local() {
        // `v` views `s`, which ends before `become` hands over to `g` (R260).
        let items = "fn g(let v: StrView) -> i64 {
    ret 1
}
fn f(let a: StrView) -> i64 {
    let s: Str = \"hello\"
    let v: StrView = std.text.view(let s)
    become g(let v)
}
fn h(let a: StrView) -> i64 {
    become g(let a)
}
";
        let got = found(items, "");
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].0, "E420", "{got:?}");
        assert!(got[0].2.contains("`s`"), "{got:?}");
    }

    #[test]
    fn a_result_replaces_what_inout_stored() {
        // The call stores `x` through `o`, then its result `y` is assigned to `d`: `d` holds
        // only `w`'s source, so writing `v`'s source is no conflict.
        let body = "var s: Str = \"a\"
let t: Str = \"b\"
let v: StrView = std.text.view(let s)
let w: StrView = std.text.view(let t)
var d: StrView = w
let f: Fn(inout StrView, let StrView, let StrView) -> StrView = fn [] (inout o: StrView, let x: StrView, let y: StrView) -> StrView {
    o = x
    ret y
}
d = f(inout d, let v, let w)
s = \"c\"
show(cap io, let d)";
        let got = codes("", body);
        assert!(got.is_empty(), "{got:?}");
    }

    #[test]
    fn a_var_closure_passes_what_its_type_says() {
        // `f` is reassigned a literal that passes `x` on, so its first literal does not decide.
        let body = "var t: Str = \"a\"
let v: StrView = std.text.view(let t)
let w: StrView = std.text.view(let \"c\")
var f: Fn(let StrView) -> StrView = fn [let w] (let x: StrView) -> StrView {
    ret w
}
f = fn [] (let x: StrView) -> StrView {
    ret x
}
let u: StrView = f(let v)
t = \"b\"
show(cap io, let u)";
        assert_eq!(codes("", body), ["E402"]);
        assert_eq!(
            codes(
                "",
                &body.replace("var f:", "let f:").replace(
                    "f = fn [] (let x: StrView) -> StrView {\n    ret x\n}\n",
                    ""
                )
            ),
            Vec::<String>::new()
        );
    }

    #[test]
    fn a_literal_stores_through_inout_whatever_it_returns() {
        // `f` returns nothing, but stores `x` into `o`: `d` then views `t`.
        let body = "var t: Str = \"a\"
let v: StrView = std.text.view(let t)
var d: StrView = std.text.view(let \"c\")
let f: Fn(inout StrView, let StrView) -> Unit = fn [] (inout o: StrView, let x: StrView) -> Unit {
    o = x
    ret ()
}
let u: Unit = f(inout d, let v)
t = \"b\"
show(cap io, let d)";
        assert_eq!(codes("", body), ["E402"]);
    }

    #[test]
    fn a_signature_reports_each_clause_error_once() {
        let src = "module t\n\nfn g(let a: StrView) -> StrView from b, b {\n    ret a\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty());
        let m = m.expect("parses");
        let g = super::super::Globals::new(&m);
        let mut diags = Vec::new();
        for it in &m.items {
            if let ItemKind::Fn(def) = &it.kind {
                super::super::views::signature(&g, "t.yir", src, "t", def, &mut diags);
            }
        }
        assert_eq!(diags.len(), 1, "{diags:?}");
    }

    #[test]
    fn a_sibling_join_point_resumes_after_the_first_jump() {
        // #3625 item 2: `k` falls through to after the `if`, where `v` is read.
        let body = "var t: Str = \"a\"
let v: StrView = std.text.view(let t)
jp k() {
    t = \"b\"
}
jp m() {
    jump k()
}
let c: bool = true
if c { jump m() } else { jump m() }
show(cap io, let v)
";
        assert_eq!(codes("", body), ["E402"]);
        assert!(codes("", &body.replace("show(cap io, let v)\n", "")).is_empty());
    }

    #[test]
    fn a_par_that_exports_keeps_its_bindings() {
        // #3625 item 3: `v` outlives the branch, so writing `t` before reading `v` conflicts.
        let body = "var t: Str = \"a\"
par {
    {
        let v: StrView = std.text.view(let t)
    }
}
t = \"b\"
show(cap io, let v)
";
        assert_eq!(codes("", body), ["E402"]);
        assert!(codes("", &body.replace("t = \"b\"\n", "")).is_empty());
    }

    #[test]
    fn a_loop_wrapping_a_recursive_sum_ends() {
        let body = "let y: Str = \"hel\"
let v: StrView = std.text.view(let y)
var x: Chain = Leaf { value: v }
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 3)
    if c {
        break 'l
    }
    let old: Chain = x
    x = Link { next: old }
    i = add_checked_i64(let i, let 1)
}";
        assert!(
            codes(
                "sum Chain { Leaf { value: StrView }, Link { next: Chain } }",
                body
            )
            .is_empty()
        );
    }

    #[test]
    fn an_arm_after_a_variant_name_is_built() {
        // `A` tests a variant and binds nothing, so the arm `B` is still taken.
        let body = "var y: Str = \"hello\"
let v: StrView = std.text.view(let y)
let f: Flag = B
match f {
    A => {
    }
    B => {
        y = \"bye\"
    }
}
show(cap io, let v)";
        assert_eq!(codes("sum Flag { A, B }", body), ["E402"]);
    }

    #[test]
    fn joining_a_value_with_itself_keeps_its_parts() {
        // An empty branch joins two equal values: the depth cap must not flatten them, or the
        // part of `z` would carry the loan on `y` too.
        let y = "Tuple(StrView, StrView)";
        let p1 = format!("Tuple({y}, i64)");
        let p2 = format!("Tuple({p1}, i64)");
        let p3 = format!("Tuple({p2}, i64)");
        let p4 = format!("Tuple({p3}, i64)");
        let body = format!(
            "var y: Str = \"hello\"
let z: Str = \"z\"
let a: StrView = std.text.view(let y)
let b: StrView = std.text.view(let z)
let p0: {y} = (a, b)
let p1: {p1} = (p0, 0)
let p2: {p2} = (p1, 0)
let p3: {p3} = (p2, 0)
let p4: {p4} = (p3, 0)
let c: bool = true
if c {{
}}
let (q3, n4): {p4} = p4
let (q2, n3): {p3} = q3
let (q1, n2): {p2} = q2
let (q0, n1): {p1} = q1
let (r, s): {y} = q0
y = \"bye\"
show(cap io, let s)"
        );
        assert!(codes("", &body).is_empty());
    }

    #[test]
    fn a_view_in_a_record_keeps_its_source() {
        // #3141: the record `bx` holds the view of `y`.
        let body = "let h: Str = \"hel\"
var y: Str = std.text.concat(let h, let \"lo\")
let v: StrView = std.text.view(let y)
let bx: Box = Box { value: v }
y = std.text.concat(let h, let \"XX\")
let u: StrView = bx.value
show(cap io, let u)";
        let got = found("record Box { value: StrView }", body);
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].0, "E402");
        assert!(got[0].2.contains("view `bx`"), "{got:?}");
    }

    #[test]
    fn a_field_store_replaces_that_part() {
        // A store through a known field replaces its origin: `u` holds `z`, not `y`.
        let base = "var y: Str = \"hello\"
let z: Str = \"z\"
let v: StrView = std.text.view(let y)
let w: StrView = std.text.view(let z)
var bx: Box = Box { value: v }
bx.value = w
let u: StrView = bx.value
y = \"bye\"
show(cap io, let u)";
        assert!(codes("record Box { value: StrView }", base).is_empty());
        // A record stored in a field keeps its own parts there.
        let items = "record Inner { value: StrView }
record Outer { inner: Inner, k: i64 }";
        let body = "var y: Str = \"hello\"
let z: Str = \"z\"
let v: StrView = std.text.view(let y)
let w: StrView = std.text.view(let z)
let first: Inner = Inner { value: w }
var outer: Outer = Outer { inner: first, k: 0 }
let second: Inner = Inner { value: v }
outer.inner = second
let u: StrView = outer.inner.value
y = \"bye\"
show(cap io, let u)";
        assert_eq!(codes(items, body), ["E402"]);
    }

    #[test]
    fn a_call_may_leave_an_inout_field_as_it_was() {
        // `keep` need not store `w` in `r.value`, which may still view `y`.
        let items = "record Box { value: StrView }
fn keep(inout x: StrView, let v: StrView) -> Unit {
    ret ()
}";
        let body = "var y: Str = \"hello\"
let z: Str = \"z\"
let v: StrView = std.text.view(let y)
let w: StrView = std.text.view(let z)
var r: Box = Box { value: v }
keep(inout r.value, let w)
y = \"bye\"
let u: StrView = r.value
show(cap io, let u)";
        assert_eq!(codes(items, body), ["E402"]);
    }

    #[test]
    fn a_temporary_read_of_a_field_names_the_field() {
        // The elaborator reads `r.b` into `_t1` to call `view` on it: the view is of `r.b`, not
        // of a temporary that ends with its statement, and a write to `r.b` meets it.
        let items = "record R { a: i64, b: Str }";
        let body = "var r: R = R { a: 1, b: \"k\" }
let _t1: Str = r.b
let v: StrView = std.text.view(let _t1)
show(cap io, let v)";
        assert!(codes(items, body).is_empty(), "{:?}", found(items, body));
        let written = body.replace("show(", "r.b = \"x\"\nshow(");
        assert_eq!(codes(items, &written), ["E402"]);
    }

    #[test]
    fn a_copied_element_read_before_the_call_lends_nothing() {
        // #4159: `xs.remove(xs[0])` on a `List[i64]`. The element is a copy (4.2) made before the
        // call, so `inout xs` meets no access of `xs` in it.
        let items = "fn drop_int(inout xs: List[i64], let x: i64) -> Unit {
    ret ()
}
fn drop_str(inout xs: List[Str], let x: Str) -> Unit {
    ret ()
}";
        let ints = "var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, let 1)
let _t1: i64 = xs[0]
drop_int(inout xs, let _t1)";
        assert!(codes(items, ints).is_empty(), "{:?}", found(items, ints));
        // A `Str` element is read by view: passing it beside `inout xs` is still E402.
        let strs = "var xs: List[Str] = std.list.new[Str]()
std.list.append[Str](inout xs, sink \"a\")
let _t1: Str = xs[0]
drop_str(inout xs, let _t1)";
        assert_eq!(codes(items, strs), ["E402"], "{:?}", found(items, strs));
    }

    #[test]
    fn a_copy_match_binder_lends_nothing() {
        // #4161: `match out[0]` binds `n: i64`, a copy (4.2 rule 2), so passing it beside
        // `inout out` meets no access of `out`, as for the `let` of a copy projection (#4159).
        let items = "sum T { A { n: i64 }, B }
sum U { C { s: Str }, D }
fn put_t(inout xs: List[T], let n: i64) -> Unit {
    ret ()
}
fn put_u(inout xs: List[U], let s: Str) -> Unit {
    ret ()
}";
        let ints = "var out: List[T] = std.list.new[T]()
let a: T = A { n: 1 }
std.list.append[T](inout out, sink a)
let _t1: T = out[0]
match _t1 {
    A { n: n } => {
        put_t(inout out, let n)
    }
    B => {}
}";
        assert!(codes(items, ints).is_empty(), "{:?}", found(items, ints));
        // A `Str` binder is a view of the element (R1068): beside `inout out` it is still E402.
        let strs = "var out: List[U] = std.list.new[U]()
let c: U = C { s: \"a\" }
std.list.append[U](inout out, sink c)
let _t1: U = out[0]
match _t1 {
    C { s: s } => {
        put_u(inout out, let s)
    }
    D => {}
}";
        assert_eq!(codes(items, strs), ["E402"], "{:?}", found(items, strs));
    }

    #[test]
    fn a_name_for_a_part_lends_it_until_its_last_read() {
        // #5161: `t` copies nothing, so the text it names goes when `b.s` changes.
        let items = "record P { s: Str, n: i64 }
record B { s: Str, p: P, l: List[Str] }
fn wipe(inout b: B) -> Unit {
    ret ()
}
fn made() -> B {
    let p: P = P { s: \"a\", n: 1 }
    let l: List[Str] = std.list.new[Str]()
    let b: B = B { s: \"b\", p: p, l: l }
    ret b
}
fn free(inout xs: List[Str]) -> Unit {
    ret ()
}";
        let with = |lines: &str| {
            let body = format!("var b: B = made()\n{lines}");
            let got = found(items, &body);
            let mut codes: Vec<String> = (got.into_iter()).map(|(c, ..)| c).collect();
            // A part changed through a `var` of it is written there and where it is stored back.
            codes.dedup();
            codes
        };
        let read = "std.io.print(cap io, let t)";
        for (part, change) in [
            ("b.s", "wipe(inout b)"),
            ("b.s", "b.s = \"c\""),
            ("b.s", "b = made()"),
            ("b.s", "eat(sink b.s)"),
            ("b.p.s", "b.p = P { s: \"c\", n: 2 }"),
            ("b.l[0]", "free(inout b.l)"),
            ("b.l[0]", "b.l[0] = \"c\""),
            (
                "b.l[0]",
                "var _w1: List[Str] = b.l\nfree(inout _w1)\nb.l = _w1",
            ),
        ] {
            let change = change.replace("eat(sink b.s)", "let m: Str = move b.s\neat(sink m)");
            let bound = format!("let t: Str = {part}\n");
            assert_eq!(
                with(&format!("{bound}{change}\n{read}")),
                ["E402"],
                "{part}, {change}"
            );
            // Changed after the last read, or before the name is made.
            let none: [&str; 0] = [];
            assert_eq!(
                with(&format!("{bound}{read}\n{change}")),
                none,
                "{part}, {change}"
            );
            if !change.contains("move") {
                assert_eq!(
                    with(&format!("{change}\n{bound}{read}")),
                    none,
                    "{part}, {change}"
                );
            }
        }
        // Another part, another position, a copied part.
        for apart in [
            format!("let t: Str = b.s\nb.p = P {{ s: \"c\", n: 2 }}\n{read}"),
            format!("let t: Str = b.l[0]\nb.l[1] = \"c\"\n{read}"),
            "let n: i64 = b.p.n\nwipe(inout b)\nlet m: i64 = add_checked_i64(let n, let 1)".into(),
        ] {
            assert!(with(&apart).is_empty(), "{apart}");
        }
        // A name for a part of a name, and a binder of a pattern.
        for through in [
            format!("let q: P = b.p\nlet t: Str = q.s\nwipe(inout b)\n{read}"),
            format!(
                "let q: P = b.p\nmatch q {{\n    P {{ s: t, n: _ }} => {{\n        wipe(inout b)\n        {read}\n    }}\n}}"
            ),
        ] {
            assert_eq!(with(&through), ["E402"], "{through}");
        }
        // A binder of a copy type, a view too, keeps what it copied (4.2 rule 2).
        let view = "let z: Str = \"z\"\nlet y: Str = \"y\"\nvar v: StrView = std.text.view(let y)\nmatch v {\n    u => {\n        v = std.text.view(let z)\n        let c: Str = std.text.of_view(let u)\n        std.io.print(cap io, let c)\n    }\n}";
        assert!(with(view).is_empty());
        // Each round of a loop reads the list again.
        let round = "let t: Str = l[0]\n    wipe(inout b)\n    std.io.print(cap io, let t)";
        let looped = format!("let l: List[Str] = b.l\nloop 'a {{\n    {round}\n}}");
        assert_eq!(with(&looped), ["E402"]);
    }

    #[test]
    fn a_var_of_a_part_is_put_back_before_the_part_is_used() {
        // R1670: `_w1` is the list in `b.l` itself.
        let items = "record B { l: List[i64] }
fn made() -> B {
    let l: List[i64] = std.list.new[i64]()
    let b: B = B { l: l }
    ret b
}";
        let grown =
            "var b: B = made()\nvar _w1: List[i64] = b.l\nstd.list.append[i64](inout _w1, sink 3)";
        let read = "let t: List[i64] = b.l";
        let back = "b.l = _w1";
        for (rest, want) in [
            (format!("{back}\n{read}"), &[][..]),
            (format!("{read}\n{back}"), &["E402"][..]),
            (format!("b = made()\n{back}"), &["E402"][..]),
            (String::new(), &["E413"][..]),
            (format!("if on {{\n    {back}\n}}"), &["E413"][..]),
            (
                format!("if on {{\n    {back}\n}} else {{\n    {back}\n}}\n{read}"),
                &[][..],
            ),
        ] {
            let body = format!("let on: bool = true\n{grown}\n{rest}");
            assert_eq!(codes(items, &body), want, "{rest}");
        }
        // The part may be read until it changes: `b.l.append(b.l[0] + 1)`.
        let early = "var b: B = made()\nvar _w1: List[i64] = b.l\nlet t: List[i64] = b.l\n\
                     let n: i64 = std.list.len[i64](let t)\nstd.list.append[i64](inout _w1, sink n)\nb.l = _w1";
        assert!(codes(items, early).is_empty());
        let late = early.replace("sink n)", "sink n)\nlet m: i64 = std.list.len[i64](let t)");
        assert_eq!(codes(items, &late), ["E402"]);
        // An element goes back at the index it was taken at.
        let item = |from: &str, to: &str| {
            format!(
                "var xs: List[Str] = std.list.new[Str]()\nstd.list.append[Str](inout xs, sink \"a\")\n\
                 let i: i64 = 0\nlet j: i64 = 0\nvar _w1: Str = xs[{from}]\n_w1 = \"b\"\nxs[{to}] = _w1"
            )
        };
        assert!(codes(items, &item("i", "i")).is_empty());
        assert_eq!(codes(items, &item("i", "j")), ["E413"]);
    }

    #[test]
    fn a_view_field_lent_out_owns_nothing() {
        // `r.a` is a view: the result of `pick` holds what it holds, no loan on local `r`,
        // though `r`'s other field owns storage.
        let items = "record R { a: StrView, b: Str }
fn pick(inout x: StrView) -> StrView from x {
    ret x
}
fn f(let s: StrView) -> StrView from s {
    var r: R = R { a: s, b: \"k\" }
    let v: StrView = pick(inout r.a)
    ret v
}";
        assert_eq!(codes(items, "let z: i64 = 0"), Vec::<String>::new());
    }

    #[test]
    fn two_fields_of_one_root_may_swap() {
        // `swap` may store `r.b`'s view of `z` in `r.a`.
        let items = "record Pair { a: StrView, b: StrView }
fn swap(inout x: StrView, inout y: StrView) -> Unit {
    ret ()
}";
        let body = "let y: Str = \"hello\"
var z: Str = \"z\"
let v: StrView = std.text.view(let y)
let w: StrView = std.text.view(let z)
var r: Pair = Pair { a: v, b: w }
swap(inout r.a, inout r.b)
r.b = v
z = \"bye\"
let u: StrView = r.a
show(cap io, let u)";
        assert_eq!(codes(items, body), ["E402"]);
    }

    #[test]
    fn a_sibling_argument_does_not_hide_a_store() {
        // `set` may store `v`'s view of `z` in `r.a`; `r.b`, a container of views passed beside
        // it, does not make `r.a` checked.
        let items = "record R { a: StrView, b: List[StrView] }
fn set(inout a: StrView, inout unused: List[StrView], let v: StrView) -> Unit {
    a = v
    ret ()
}";
        let body = "let y: Str = \"hello\"
var z: Str = \"z\"
let u: StrView = std.text.view(let y)
let v: StrView = std.text.view(let z)
let xs: List[StrView] = std.list.new[StrView]()
var r: R = R { a: u, b: xs }
set(inout r.a, inout r.b, let v)
z = \"bye\"
let t: StrView = r.a
show(cap io, let t)";
        assert_eq!(codes(items, body), ["E402"]);
    }

    #[test]
    fn a_tuple_keeps_one_origin_per_part() {
        // #3162: a tuple holding a view keeps its source; the other part does not (#3620).
        let items = "";
        let base = "var y: Str = \"hello\"
let k: Str = \"k\"
let v: StrView = std.text.view(let y)
let w: StrView = std.text.view(let k)
let p: Tuple(StrView, StrView) = (v, w)
let (a, b): Tuple(StrView, StrView) = p
y = \"bye\"
";
        assert_eq!(
            codes(items, &format!("{base}show(cap io, let a)")),
            ["E402"]
        );
        assert!(codes(items, &format!("{base}show(cap io, let b)")).is_empty());
    }

    #[test]
    fn a_store_through_inout_carries_the_view() {
        // #3048 item 2 and #3162: storing a view in a container through `inout`.
        let body = "var y: Str = \"hello\"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let y)
std.list.append[StrView](inout xs, let v)
y = \"bye\"
let n: int = std.list.len[StrView](let xs)";
        assert_eq!(codes("", body), ["E402"]);
    }

    #[test]
    fn a_parameter_stored_through_inout_escapes_the_callers_sight() {
        // R1433: `keep` stores what `a` views where the caller reads `out`, which the caller
        // cannot see, so it is E414 in `keep`; a type parameter's value may go there (R1435),
        // and its caller sees the link.
        let body = "var y: Str = \"hello\"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let y)
CALL
y = \"bye\"
let n: int = std.list.len[StrView](let xs)";
        let keep = "fn keep(inout out: List[StrView], let a: StrView) -> Unit {
    std.list.append[StrView](inout out, let a)
    ret ()
}";
        let call = body.replace("CALL", "keep(inout xs, let v)");
        let f = found(keep, &call);
        let at: Vec<_> = f.iter().map(|(c, l, _)| (c.as_str(), *l)).collect();
        assert_eq!(at, [("E414", 4)]);
        assert!(f[0].2.contains("parameter `a`"), "{}", f[0].2);
        let stash = "fn stash[T: Type](inout ys: List[T], let x: T) -> Unit {
    std.list.append[T](inout ys, let x)
    ret ()
}";
        let call = body.replace("CALL", "stash[StrView](inout xs, let v)");
        assert_eq!(codes(stash, &call), ["E402"]);
    }

    #[test]
    fn a_view_of_a_parameters_storage_stored_through_inout_escapes_the_call() {
        // #3716: the caller lends `y` to `mk` for the call only, so `t` may not keep a view of
        // it; a view of a view parameter holds the caller's loans, which the caller sees.
        let body = "var y: Str = \"hello\"
let z: Str = \"zz\"
var w: StrView = std.text.view(let z)
let v: StrView = std.text.view(let y)
CALL
y = \"bye\"
let o: Str = std.text.of_view(let w)";
        let mk = "fn mk(let s: Str, inout t: StrView) -> Unit {
    t = std.text.view(let s)
    ret ()
}";
        let f = found(mk, &body.replace("CALL", "mk(let y, inout w)"));
        let at: Vec<_> = f.iter().map(|(c, l, _)| (c.as_str(), *l)).collect();
        assert_eq!(at, [("E414", 4)]);
        assert!(f[0].2.contains("parameter `s`"), "{}", f[0].2);
        let copy = "fn cp(let s: StrView, inout t: StrView) -> Unit {
    t = s
    ret ()
}";
        assert_eq!(
            codes(copy, &body.replace("CALL", "cp(let v, inout w)")),
            ["E402"]
        );
    }

    #[test]
    fn a_store_the_callee_cannot_see_stays_with_the_caller() {
        // The callee reports only a parameter it holds a loan on; a `sink` view, a type
        // parameter's value and a closure's store show only where the call is made.
        let body = "var y: Str = \"hello\"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let y)
CALL
y = \"bye\"
let n: int = std.list.len[StrView](let xs)";
        let sunk = "fn keep(inout out: List[StrView], sink a: StrView) -> Unit {
    std.list.append[StrView](inout out, let a)
    ret ()
}";
        let call = body.replace("CALL", "keep(inout xs, sink v)");
        assert_eq!(codes(sunk, &call), ["E402"]);
        let global = "fn keep(inout out: List[StrView], let a: StrView) -> Unit {
    ret ()
}";
        let closure = "let keep: Fn(inout List[StrView], let StrView) -> Unit = fn [] (inout out: List[StrView], let a: StrView) -> Unit {
    std.list.append[StrView](inout out, let a)
    ret ()
}
keep(inout xs, let v)";
        assert_eq!(codes(global, &body.replace("CALL", closure)), ["E402"]);
        let boxed = "record Box[T: Type] { anchor: StrView, value: T }

fn stash[T: Type](inout out: Box[T], let x: T) -> Unit {
    out.value = x
    ret ()
}";
        let body = "var y: Str = \"hello\"
let z: Str = \"z\"
let w: StrView = std.text.view(let z)
var bx: Box[StrView] = Box[StrView] { anchor: w, value: w }
let v: StrView = std.text.view(let y)
stash[StrView](inout bx, let v)
y = \"bye\"
let u: StrView = bx.value
show(cap io, let u)";
        assert_eq!(codes(boxed, body), ["E402"]);
        // The same store from a callee that returns a view of another parameter.
        let named = "record Box[T: Type] { anchor: StrView, value: T }

fn stash[T: Type](inout out: Box[T], let x: T, let w: StrView) -> StrView from w {
    out.value = x
    ret w
}";
        let call = body.replace(
            "stash[StrView](inout bx, let v)",
            "let r: StrView = stash[StrView](inout bx, let v, let w)",
        );
        assert_eq!(codes(named, &call), ["E402"]);
        // A unique view inside the destination is written through a copy of it, which the
        // callee does not see as a store into its parameter.
        let through = "record Slot { view: MutView[StrView] }

fn keep(inout out: Slot, let a: StrView) -> Unit {
    let m: MutView[StrView] = out.view
    m[0] = a
    ret ()
}";
        let body = "var y: Str = \"hello\"
let z: Str = \"z\"
var ys: List[StrView] = std.list.new[StrView]()
let w: StrView = std.text.view(let z)
std.list.append[StrView](inout ys, let w)
let mv: MutView[StrView] = std.list.mut_view[StrView](inout ys)
var s: Slot = Slot { view: mv }
let v: StrView = std.text.view(let y)
keep(inout s, let v)
y = \"bye\"
let sv: MutView[StrView] = s.view
let u: StrView = sv[0]
show(cap io, let u)";
        assert!(codes(through, body).contains(&"E402".to_owned()));
        // The same through a type parameter instantiated as one: the argument's type decides.
        let hidden = "record Box[T: Type] { anchor: StrView, value: T }

fn keep[T: Type](inout out: Box[T], let store: Fn(let T, let StrView) -> Unit, let a: StrView) -> Unit {
    let m: T = copy out.value
    store(let m, let a)
    ret ()
}";
        let body = "var y: Str = \"hello\"
let z: Str = \"z\"
var ys: List[StrView] = std.list.new[StrView]()
let w: StrView = std.text.view(let z)
std.list.append[StrView](inout ys, let w)
let mv: MutView[StrView] = std.list.mut_view[StrView](inout ys)
var bx: Box[MutView[StrView]] = Box[MutView[StrView]] { anchor: w, value: mv }
let set: Fn(let MutView[StrView], let StrView) -> Unit = fn [] (let m: MutView[StrView], let x: StrView) -> Unit {
    m[0] = x
    ret ()
}
let v: StrView = std.text.view(let y)
keep[MutView[StrView]](inout bx, let set, let v)
y = \"bye\"
let sv: MutView[StrView] = bx.value
let u: StrView = sv[0]
show(cap io, let u)";
        assert!(codes(hidden, body).contains(&"E402".to_owned()));
        // An arena `Ref` in a field is written through a copy as well.
        let cell = "record Cell { anchor: StrView, cell: Ref[StrView] }

fn keep(inout out: Cell, let a: StrView) -> Unit {
    let r: Ref[StrView] = out.cell
    std.arena.ref.set[StrView](let r, sink a)
    ret ()
}";
        let body = "var y: Str = \"hello\"
let z: Str = \"z\"
let w: StrView = std.text.view(let z)
let ar: Arena = std.arena.Arena()
let r: Ref[StrView] = std.arena.alloc[StrView](let ar, sink w)
var c: Cell = Cell { anchor: w, cell: r }
let v: StrView = std.text.view(let y)
keep(inout c, let v)
y = \"bye\"
let q: Ref[StrView] = c.cell
let u: StrView = std.arena.ref.get[StrView](let q)
show(cap io, let u)";
        assert!(codes(cell, body).contains(&"E402".to_owned()));
        // A destination that names no type parameter can still take a `T` turned into a view
        // by a callback, and the same argument may also come through a `sink` view.
        let convert = "fn keep[T: Type](inout out: List[StrView], let x: T, let f: Fn(let T) -> StrView) -> Unit {
    let w: StrView = f(let x)
    std.list.append[StrView](inout out, let w)
    ret ()
}";
        let twice =
            "fn keep[T: Type](inout out: List[StrView], sink a: StrView, let unused: T) -> Unit {
    std.list.append[StrView](inout out, let a)
    ret ()
}";
        // `get` gives an `Option` (#3823); reading `xs` is the use of the view.
        let tail = "y = \"bye\"
let u: Option[StrView] = std.list.get[StrView](let xs, let 0)";
        let head = "var y: Str = \"hello\"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let y)
";
        let id = "let f: Fn(let StrView) -> StrView = fn [] (let x: StrView) -> StrView {
    ret x
}
keep[StrView](inout xs, let v, let f)
";
        assert!(codes(convert, &format!("{head}{id}{tail}")).contains(&"E402".to_owned()));
        let call = "keep[StrView](inout xs, sink v, let v)\n";
        assert!(codes(twice, &format!("{head}{call}{tail}")).contains(&"E402".to_owned()));
    }

    #[test]
    fn a_type_parameter_value_stored_by_the_callee_is_seen_by_the_wrapper() {
        // `v` reaches `out` through `helper`, where `wrap`'s caller reads it.
        let items = "fn helper[T: Type](inout out: List[T], let x: T) -> Unit {
    std.list.append[T](inout out, let x)
    ret ()
}

fn wrap(inout out: List[StrView], let v: StrView) -> Unit {
    helper[StrView](inout out, let v)
    ret ()
}";
        let got = found(items, "");
        assert_eq!(
            got.iter().map(|d| (d.0.as_str(), d.1)).collect::<Vec<_>>(),
            [("E414", 9)]
        );
    }

    #[test]
    fn a_tail_call_store_through_inout_is_checked_at_the_exit() {
        // The store a `become` makes is the exit's own effect.
        let keep = "fn keep(inout out: List[StrView], let a: StrView) -> Unit {
    become std.list.append[StrView](inout out, let a)
}";
        let f = found(keep, "");
        let at: Vec<_> = f.iter().map(|(c, l, _)| (c.as_str(), *l)).collect();
        assert_eq!(at, [("E414", 4)]);
    }

    #[test]
    fn an_access_is_reported_once_whatever_views_it_breaks() {
        // One cause, one diagnostic: the earliest declared view is named.
        let body = "var y: Str = \"hello\"
let v: StrView = std.text.view(let y)
let w: StrView = std.text.view(let y)
y = \"bye\"
show(cap io, let v)
show(cap io, let w)";
        let f = found("", body);
        assert_eq!(f.len(), 1, "{f:?}");
        assert!(f[0].2.contains("`v`"), "{}", f[0].2);
    }

    #[test]
    fn a_closure_or_generic_parameter_passes_its_origin_on() {
        // R1435: `pass` and `ident` return what they are given without a `from` clause.
        let items = "fn pass(let f: Fn() -> Unit) -> Fn() -> Unit {
    let g: Fn() -> Unit = copy f
    ret g
}

fn ident[T: Type](let x: T) -> T {
    let y: T = copy x
    ret y
}

fn wrap(let v: StrView) -> Fn() -> Unit from v {
    let c: Fn() -> Unit = fn [let v]() -> Unit {
        let o: Str = std.text.of_view(let v)
        ret ()
    }
    ret c
}
";
        let body = "var s: Str = \"hello\"
let v: StrView = std.text.view(let s)
let c: Fn() -> Unit = wrap(let v)
let h: Fn() -> Unit = pass(let c)
s = \"bye\"
h()";
        assert_eq!(codes(items, body), ["E402"]);
        let body = "var s: Str = \"hello\"
let v: StrView = std.text.view(let s)
let w: StrView = ident[StrView](let v)
s = \"bye\"
show(cap io, let w)";
        assert_eq!(codes(items, body), ["E402"]);
        // `from v` names only the view; `x: T` reaches the result through its type alone.
        let items = format!(
            "{items}
fn pair[T: Type](let x: T, let v: StrView) -> Tuple(T, StrView) from v {{
    let y: T = copy x
    let r: Tuple(T, StrView) = (y, v)
    ret r
}}

fn keep[T: Type](let x: T) -> Unit {{
    ret ()
}}
"
        );
        let body = "var s: Str = \"hello\"
let v: StrView = std.text.view(let s)
let u: StrView = std.text.view(let \"x\")
let p: Tuple(StrView, StrView) = pair[StrView](let v, let u)
s = \"bye\"
keep[Tuple(StrView, StrView)](let p)";
        assert_eq!(codes(&items, body), ["E402"]);
    }

    #[test]
    fn a_dead_view_lets_its_source_change() {
        let body = "var t: Str = \"hello\"
let v: StrView = whole(let t)
show(cap io, let v)
t = \"bye\"
eat(sink t)";
        assert!(codes("", body).is_empty());
    }

    #[test]
    fn a_live_view_stops_a_write_a_move_and_a_lend() {
        for act in ["t = \"bye\"", "eat(sink t)", "put(let \"x\", inout t)"] {
            let body = format!(
                "var t: Str = \"hello\"\nlet v: StrView = whole(let t)\n{act}\nshow(cap io, let v)"
            );
            assert_eq!(codes("", &body), ["E402"], "{act}");
        }
    }

    #[test]
    fn a_returned_view_of_a_local_is_e414() {
        let got = codes(
            "fn bad(let t: Str) -> StrView from t {
    let s: Str = \"x\"
    let v: StrView = std.text.view(let s)
    ret v
}",
            "",
        );
        assert_eq!(got, ["E414"]);
    }

    #[test]
    fn a_temporary_ends_with_its_statement() {
        // A named binding that keeps a view of an elaborator temporary outlives it (4.5); a
        // temporary that views one does not.
        let body = "let h: Str = \"hel\"
let _t1: Str = std.text.concat(let h, let \"lo\")
let v: StrView = std.text.view(let _t1)
show(cap io, let v)";
        let f = found("", body);
        assert_eq!(f.len(), 1, "{f:?}");
        assert_eq!(f[0].0, "E414");
        assert!(
            f[0].2.contains("`v` would keep a view of this temporary"),
            "{f:?}"
        );
        let ok = body
            .replace("let v: StrView", "let _t2: StrView")
            .replace("let v)", "let _t2)");
        assert!(codes("", &ok).is_empty());
        let ret = "fn bad(let t: Str) -> StrView from t {
    let _t1: Str = std.text.concat(let t, let \"x\")
    let _t2: StrView = std.text.view(let _t1)
    ret _t2
}";
        let f = found(ret, "");
        assert_eq!(f.len(), 1, "{f:?}");
        assert!(
            f[0].2
                .contains("returned value would keep a view of this temporary"),
            "{f:?}"
        );
    }

    #[test]
    fn two_temporaries_lent_one_place_uniquely_overlap() {
        let body = "var xs: List[i64] = std.list.new[i64]()
let _t1: MutView[i64] = std.list.mut_view[i64](inout xs)
let _t2: MutView[i64] = std.list.mut_view[i64](inout xs)
let t: Tuple(MutView[i64], MutView[i64]) = (_t1, _t2)
let _t3: MutView[i64] = t._0
let n: i64 = std.mut_slices.len[i64](let _t3)";
        let f = found("", body);
        assert_eq!(f.len(), 1, "{f:?}");
        assert!(f[0].2.contains("in the same statement"), "{f:?}");
    }

    #[test]
    fn a_bound_from_another_iteration_splits_nothing() {
        // `prev` keeps `m[:j]` round the back edge, where `j` is the next iteration's.
        let items = "fn both(let a: MutView[i64], let b: MutView[i64]) -> i64 {
    ret 1
}
fn f(let m: MutView[i64], let o: MutView[i64], inout k: i64) -> i64 {
    var prev: MutView[i64] = std.mut_slices.slice_clamped[i64](let o, let None, let None)
    loop 'l {
        let j: i64 = k
        let _a: Option[i64] = Some { value: j }
        let cur: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let _a, let None)
        let n: i64 = both(let prev, let cur)
        let _b: Option[i64] = Some { value: j }
        let p: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let None, let _b)
        prev = p
        k = 0
    }
    ret 0
}
";
        let got = found(items, "let z: i64 = 0");
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].0, "E402", "{got:?}");
        // Within one iteration `j` holds one value, so it splits.
        let one = "fn both(let a: MutView[i64], let b: MutView[i64]) -> i64 {
    ret 1
}
fn f(let m: MutView[i64], let k: i64) -> i64 {
    loop 'l {
        let j: i64 = k
        let _a: Option[i64] = Some { value: j }
        let lo: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let None, let _a)
        let hi: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let _a, let None)
        let n: i64 = both(let lo, let hi)
    }
    ret 0
}
";
        let got = found(one, "let z: i64 = 0");
        assert!(got.is_empty(), "{got:?}");
    }

    #[test]
    fn a_closure_in_a_closure_body_that_escapes_may_not_borrow() {
        let items = "fn run(sink f: Fn() -> i64) -> i64 {
    let r: i64 = f()
    ret r
}
fn apply(let f: Fn() -> i64) -> i64 {
    let r: i64 = f()
    ret r
}
fn outer(let v: View[i64]) -> i64 {
    let _t4: Fn() -> i64 = fn [let v]() -> i64 {
        let _t2: Fn() -> i64 = fn [let v]() -> i64 {
            let _t1: i64 = v[0]
            ret _t1
        }
        let _t3: i64 = run(sink _t2)
        ret _t3
    }
    let _t5: i64 = apply(let _t4)
    ret _t5
}
";
        assert_eq!(codes(items, "let z: i64 = 0"), ["E406"]);
    }

    #[test]
    fn a_closure_that_captures_a_capability_is_checked() {
        let items = "fn both(let a: MutView[i64], let b: MutView[i64]) -> i64 {
    ret 1
}
fn touch(cap fs: Fs) -> i64 {
    ret 0
}
fn apply(let f: Fn() -> i64) -> i64 {
    let r: i64 = f()
    ret r
}
fn go(cap fs: Fs, let xs: MutView[i64]) -> i64 {
    let _t3: Fn() -> i64 = fn [let xs let fs]() -> i64 {
        let _t1: i64 = both(let xs, let xs)
        let _t2: i64 = touch(cap fs)
        ret _t2
    }
    let _t4: i64 = apply(let _t3)
    ret _t4
}
";
        assert_eq!(codes(items, "let z: i64 = 0"), ["E402"]);
    }

    /// The items of #3808's program beside [`FNS`]: a closure stored through another's
    /// by-reference capture.
    const STOW: &str = "fn say(cap io: Io, let n: i64) -> Unit {
    ret ()
}

record Slot { value: Fn(let i64) -> i64 }

fn pass_on(inout h: Fn(let Fn(let i64) -> i64) -> Unit, let g: Fn(let i64) -> i64) -> Unit {
    h(let g)
    ret ()
}
";

    /// #3808's `main`, with `CALL` passing `g` to `h` and `LATE` after the last read of `b`.
    const STOWED: &str = "var t: Str = \"hello\"
let v: StrView = std.text.view(let t)
let g: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
    let n: i64 = std.str_slices.char_count(let v)
    ret n
}
let z: Fn(let i64) -> i64 = fn [](let i: i64) -> i64 { ret i }
var b: Slot = Slot { value: z }
var h: Fn(let Fn(let i64) -> i64) -> Unit = fn [inout b](let k: Fn(let i64) -> i64) -> Unit {
    b.value = k
    ret ()
}
CALL
EARLY
let k: Fn(let i64) -> i64 = b.value
let r: i64 = k(let 1)
say(cap io, let r)
LATE";

    fn stowed(call: &str, early: bool) -> Vec<(String, u32, String)> {
        let (early, late) = if early {
            ("t = \"bye\"", "")
        } else {
            ("", "t = \"bye\"")
        };
        let body = (STOWED.replace("CALL", call).replace("EARLY", early)).replace("LATE", late);
        found(STOW, &body)
    }

    #[test]
    fn a_closure_stored_through_a_by_reference_capture_keeps_its_views() {
        // #3808: `pass_on` runs `h`, which stores `g` in `b`, so `b` holds `g`'s view of `t`.
        let f = stowed("pass_on(inout h, let g)", true);
        assert_eq!(
            f.iter().map(|(c, ..)| c.as_str()).collect::<Vec<_>>(),
            ["E402"]
        );
        assert!(
            f[0].2
                .contains("`t` is assigned while the view `b` of it is live"),
            "{f:?}"
        );
        // Written after the last read of `b`, `t` is free.
        assert!(stowed("pass_on(inout h, let g)", false).is_empty());
    }

    #[test]
    fn a_closure_called_directly_stores_through_its_by_reference_captures() {
        // `h` called directly, or passed by `let`, may store `g` in `b` as well.
        for call in ["h(let g)", "pass_on(inout h, let g)"] {
            let codes: Vec<_> = stowed(call, true).into_iter().map(|(c, ..)| c).collect();
            assert_eq!(codes, ["E402"], "{call}");
            assert!(stowed(call, false).is_empty(), "{call}");
        }
        // What it captures by `let` too, and what it is given in a view it captures `inout`.
        let own = "let z: Str = \"zz\"
var d: StrView = std.text.view(let z)
var t: Str = \"hello\"
let v: StrView = std.text.view(let t)
var h: Fn() -> Unit = fn [let v inout d]() -> Unit {
    d = v
    ret ()
}
h()
t = \"bye\"
show(cap io, let d)";
        assert_eq!(codes("", own), ["E402"]);
        let given = own
            .replace("fn [let v inout d]()", "fn [inout d](let x: StrView)")
            .replace("Fn() -> Unit", "Fn(let StrView) -> Unit")
            .replace("d = v", "d = x")
            .replace("h()", "h(let v)");
        assert_eq!(codes("", &given), ["E402"]);
    }

    #[test]
    fn a_by_reference_capture_takes_only_what_it_can_hold() {
        // An `i64` holds no view, and a closure stores nothing in itself or in another of its
        // by-reference captures that the call writes.
        let count = "var t: Str = \"hello\"
let v: StrView = std.text.view(let t)
var n: i64 = 0
var h: Fn(let StrView) -> Unit = fn [inout n](let x: StrView) -> Unit {
    n = std.str_slices.char_count(let x)
    ret ()
}
h(let v)
t = \"bye\"
let m: i64 = n";
        assert!(codes("", count).is_empty());
        let other = STOWED
            .replace("fn [inout b]", "fn [inout b inout c]")
            .replace(
                "var b: Slot = Slot { value: z }",
                "var b: Slot = Slot { value: z }
let z2: Fn(let i64) -> i64 = fn [](let i: i64) -> i64 { ret i }
var c: Slot = Slot { value: z2 }",
            )
            .replace("CALL", "pass_on(inout h, let g)")
            .replace(
                "EARLY",
                "let z3: Fn(let i64) -> i64 = fn [](let i: i64) -> i64 { ret i }
c = Slot { value: z3 }",
            )
            .replace("LATE", "");
        assert!(found(STOW, &other).is_empty());
    }

    #[test]
    fn a_call_takes_no_place_that_its_closure_captured_by_reference() {
        let items = "fn each(let xs: List[i64], let f: Fn(let i64) -> i64) -> i64 {
    let n: i64 = std.list.len[i64](let xs)
    let r: i64 = f(let n)
    ret r
}
";
        let body = "var xs: List[i64] = std.list.new[i64]()
var ys: List[i64] = std.list.new[i64]()
let f: Fn(let i64) -> i64 = fn [inout xs](let x: i64) -> i64 {
    std.list.append[i64](inout xs, sink x)
    ret x
}
let n: i64 = std.list.len[i64](let xs)
let r: i64 = each(let ARG, let f)";
        assert_eq!(codes(items, &body.replace("ARG", "xs")), ["E402"]);
        assert!(codes(items, &body.replace("ARG", "ys")).is_empty());
        let copied = body
            .replace("[inout xs]", "[let xs]")
            .replace("inout xs, sink x", "inout ys2, sink x");
        let copied = copied.replace(
            "    std.list",
            "    var ys2: List[i64] = std.list.new[i64]()\n    std.list",
        );
        assert!(codes(items, &copied.replace("ARG", "xs")).is_empty());
    }

    #[test]
    fn a_by_reference_capture_of_an_inout_parameter_leaves_with_what_it_was_given() {
        // The caller reads `d` after the call, so a view of a local stored there is E414.
        let items = "fn stash(inout d: StrView) -> Unit {
    let s: Str = std.text.concat(let \"lo\", let \"cal-heap-string-long-enough\")
    let v: StrView = std.text.view(let s)
    var h: Fn(let StrView) -> Unit = fn [inout d](let x: StrView) -> Unit {
        d = x
        ret ()
    }
    h(let v)
    ret ()
}
";
        assert_eq!(codes(items, "let z: i64 = 0"), ["E414"]);
    }
}
