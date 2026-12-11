//! Borrowed traversal before operations that recurse over a Core tree.

use crate::ast::*;

pub(crate) const MAX_DEPTH: usize = 160;

type Pending<'a> = Vec<(&'a dyn Children, usize)>;

pub(crate) trait Children {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize);

    fn hash_children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.children(pending, depth);
    }
}

pub(crate) fn within_limit(root: &dyn Children) -> bool {
    walk_with(root, 0, true, |depth| {
        if depth < MAX_DEPTH { Ok(()) } else { Err(()) }
    })
    .is_ok()
}

pub(crate) fn walk<E>(
    root: &dyn Children,
    depth: usize,
    visit: impl FnMut(usize) -> Result<(), E>,
) -> Result<(), E> {
    walk_with(root, depth, false, visit)
}

fn walk_with<E>(
    root: &dyn Children,
    depth: usize,
    hash: bool,
    mut visit: impl FnMut(usize) -> Result<(), E>,
) -> Result<(), E> {
    let mut pending = vec![(root, depth)];
    while let Some((node, depth)) = pending.pop() {
        visit(depth)?;
        if hash {
            node.hash_children(&mut pending, depth + 1);
        } else {
            node.children(&mut pending, depth + 1);
        }
    }
    Ok(())
}

// Containers do not add syntax depth. Each AST node queues its children on the heap.
impl<T: Children> Children for Vec<T> {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        pending.extend(self.iter().map(|v| (v as &dyn Children, depth)));
    }
}

impl<T: Children> Children for Option<T> {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        if let Some(v) = self {
            pending.push((v, depth));
        }
    }
}

impl<T: Children> Children for Box<T> {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        pending.push((self.as_ref(), depth));
    }
}

impl Children for Item {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.attrs.children(pending, depth);
        pending.push((&self.kind, depth));
    }
}

impl Children for Attr {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        if let Some(v) = &self.args {
            v.children(pending, depth);
        }
    }
}

impl Children for AttrArg {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        pending.push((&self.value, depth));
    }
}

impl Children for ItemKind {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Fn(f) | Self::Gen(f) => pending.push((f, depth)),
            Self::Inst(f0) => pending.push((f0, depth)),
            Self::Record(f0) => pending.push((f0, depth)),
            Self::Sum(f0) => pending.push((f0, depth)),
            Self::Newtype(f0) => pending.push((f0, depth)),
            Self::Trait(f0) => pending.push((f0, depth)),
            Self::Impl(f0) => pending.push((f0, depth)),
            Self::Const(f0) => pending.push((f0, depth)),
            Self::Lazy(f0) => pending.push((f0, depth)),
            Self::Test(f0) => pending.push((f0, depth)),
            Self::Extern(f0) => pending.push((f0, depth)),
        }
    }
}

impl Children for FnDef {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.tparams.children(pending, depth);
        self.params.children(pending, depth);
        pending.push((&self.ret, depth));
        self.fail.children(pending, depth);
        self.contracts.children(pending, depth);
        self.body.children(pending, depth);
    }
}

impl Children for Inst {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.args.children(pending, depth);
        pending.push((&self.def, depth));
    }
}

impl Children for Param {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Value { ty, .. } => pending.push((ty, depth)),
            Self::Cap { ty, .. } => pending.push((ty, depth)),
        }
    }
}

impl Children for Contract {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Requires(e) | Self::Ensures(e) | Self::Example(e, _) => pending.push((e, depth)),
            Self::Decreases(f0) => f0.children(pending, depth),
            Self::Cost { steps, alloc } => {
                steps.children(pending, depth);
                alloc.children(pending, depth);
            }
        }
    }
}

impl Children for Record {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.tparams.children(pending, depth);
        self.fields.children(pending, depth);
    }
}

impl Children for Field {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.attrs.children(pending, depth);
        pending.push((&self.ty, depth));
        self.default.children(pending, depth);
    }
}

impl Children for Sum {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.tparams.children(pending, depth);
        self.variants.children(pending, depth);
    }
}

impl Children for Variant {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        if let Some(v) = &self.fields {
            v.children(pending, depth);
        }
    }
}

impl Children for Newtype {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.tparams.children(pending, depth);
        pending.push((&self.ty, depth));
        self.pred.children(pending, depth);
    }
}

impl Children for Trait {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.tparams.children(pending, depth);
        self.supers.children(pending, depth);
        self.sigs.children(pending, depth);
        if let Some(v) = &self.derived {
            v.children(pending, depth);
        }
    }
}

impl Children for Impl {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.tparams.children(pending, depth);
        pending.push((&self.trait_, depth));
        pending.push((&self.for_ty, depth));
        for v in &self.assoc {
            pending.push((&v.1, depth));
        }
        self.fns.children(pending, depth);
    }
}

impl Children for Const {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        pending.push((&self.ty, depth));
        pending.push((&self.value, depth));
    }
}

impl Children for Lazy {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        pending.push((&self.ty, depth));
    }
}

impl Children for Test {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        pending.push((&self.body, depth));
    }
}

impl Children for Extern {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.items.children(pending, depth);
    }
}

impl Children for XItem {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Fn {
                attrs, params, ret, ..
            } => {
                attrs.children(pending, depth);
                params.children(pending, depth);
                pending.push((ret, depth));
            }
            Self::Static { ty, .. } => pending.push((ty, depth)),
            Self::Type { .. } => {}
        }
    }
}

impl Children for XParam {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Value { ty, .. } => pending.push((ty, depth)),
            Self::Callback { ty, .. } => pending.push((ty, depth)),
            Self::Count { ty, .. } => pending.push((ty, depth)),
        }
    }
}

impl Children for TParam {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.bounds.children(pending, depth);
    }
}

impl Children for TArg {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Type(f0) => pending.push((f0, depth)),
            Self::Nat(_) => {}
        }
    }
}

impl Children for Named {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.args.children(pending, depth);
    }
}

impl Children for Type {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Named(n) | Self::Dyn(n) => pending.push((n, depth)),
            Self::Tuple(ts) | Self::Union(ts) => ts.children(pending, depth),
            Self::Fn(f0) => pending.push((f0, depth)),
            Self::Refined { ty, pred, .. } => {
                ty.children(pending, depth);
                pending.push((pred, depth));
            }
        }
    }
}

impl Children for FnType {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        for v in &self.params {
            pending.push((&v.1, depth));
        }
        self.ret.children(pending, depth);
        if let Some(v) = &self.fail {
            v.children(pending, depth);
        }
    }
}

impl Children for Block {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.stmts.children(pending, depth);
    }

    fn hash_children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        let mut block = self;
        let mut links = 0;
        while let Some((
            Stmt {
                kind:
                    StmtKind::If {
                        then,
                        els: Some(next),
                        ..
                    },
                ..
            },
            prefix,
        )) = block.stmts.split_last()
        {
            // A tail if's else spine takes no recursive frames in the canonicalizer. Still
            // charge for its increasing indentation, and check each prefix and then branch.
            let level = depth + links / 2;
            pending.extend(prefix.iter().map(|stmt| (stmt as &dyn Children, level)));
            pending.push((then, level + 2));
            links += 1;
            block = next;
        }
        block.stmts.children(pending, depth + links / 2);
    }
}

impl Children for Stmt {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        pending.push((&self.kind, depth));
    }
}

impl Children for StmtKind {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Let { pat, ty, rhs, .. } => {
                pending.push((pat, depth));
                pending.push((ty, depth));
                pending.push((rhs, depth));
            }
            Self::Assign { rhs, .. } => pending.push((rhs, depth)),
            Self::If { then, els, .. } => {
                pending.push((then, depth));
                els.children(pending, depth);
            }
            Self::Match { arms, .. } => {
                for v in arms {
                    pending.push((&v.0, depth));
                    pending.push((&v.1, depth));
                }
            }
            Self::Loop {
                invariants,
                decreases,
                body,
                ..
            } => {
                invariants.children(pending, depth);
                decreases.children(pending, depth);
                pending.push((body, depth));
            }
            Self::Jp { params, body, .. } => {
                params.children(pending, depth);
                pending.push((body, depth));
            }
            Self::Become(f0) => pending.push((f0, depth)),
            Self::With { body, .. } => pending.push((body, depth)),
            Self::Deadline { body, .. } => pending.push((body, depth)),
            Self::Par { blocks, .. } => blocks.children(pending, depth),
            Self::ComptimeFor { ty, body, .. } => {
                pending.push((ty, depth));
                pending.push((body, depth));
            }
            Self::ComptimeIf { then, els, .. } => {
                pending.push((then, depth));
                els.children(pending, depth);
            }
            Self::Assert(f0) => pending.push((f0, depth)),
            Self::Unsafe(f0) => pending.push((f0, depth)),
            Self::Reuse { ctor, .. } => pending.push((ctor, depth)),
            Self::Rhs(f0) => pending.push((f0, depth)),
            Self::Break { .. }
            | Self::Continue { .. }
            | Self::Jump { .. }
            | Self::Ret(_)
            | Self::Fail(_)
            | Self::Yield(_)
            | Self::Unreachable
            | Self::Asm { .. }
            | Self::Drop(_) => {}
        }
    }
}

impl Children for Rhs {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Call(f0) => pending.push((f0, depth)),
            Self::Propagate { call, .. } => pending.push((call, depth)),
            Self::Try(f0) => pending.push((f0, depth)),
            Self::Ctor(f0) => pending.push((f0, depth)),
            Self::Closure(f0) => f0.children(pending, depth),
            Self::Atom(_)
            | Self::Rest { .. }
            | Self::Proj(_)
            | Self::Copy(_)
            | Self::Move(_)
            | Self::Dyn { .. }
            | Self::Widen { .. } => {}
        }
    }
}

impl Children for Call {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.targs.children(pending, depth);
    }
}

impl Children for Ctor {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Named { targs, .. } => targs.children(pending, depth),
            Self::Tuple(_) => {}
        }
    }
}

impl Children for Closure {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        self.params.children(pending, depth);
        pending.push((&self.ret, depth));
        self.fail.children(pending, depth);
        pending.push((&self.body, depth));
    }
}

impl Children for Pat {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Ctor { fields, .. } => {
                if let Some(v) = fields {
                    for v in &v.0 {
                        pending.push((&v.1, depth));
                    }
                }
            }
            Self::Tuple(f0) => f0.children(pending, depth),
            Self::Or(f0) => f0.children(pending, depth),
            Self::Slice { elems, .. } => elems.children(pending, depth),
            Self::Wild | Self::Lit(_) | Self::Bind(_) | Self::Range(_, _) => {}
        }
    }
}

impl Children for Expr {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Call(f0) => pending.push((f0, depth)),
            Self::Atom(_) => {}
        }
    }
}

impl Children for ConstVal {
    fn children<'a>(&'a self, pending: &mut Pending<'a>, depth: usize) {
        match self {
            Self::Path { fields, .. } => {
                if let Some(v) = fields {
                    for v in v {
                        pending.push((&v.1, depth));
                    }
                }
            }
            Self::List(f0) => f0.children(pending, depth),
            Self::Tuple(f0) => f0.children(pending, depth),
            Self::Call(_, f1) => f1.children(pending, depth),
            Self::Lit(_) => {}
        }
    }
}
