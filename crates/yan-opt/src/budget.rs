use yan_core::ast::{Block, Call, Ctor, FnDef, Param, Rhs, Stmt, StmtKind, TArg, Type};
use yan_core::budget::Work;

pub(crate) struct Instances {
    pub(crate) instances: Work,
    pub(crate) nodes: Work,
}

impl Instances {
    pub(crate) fn new() -> Self {
        Self {
            instances: Work::new(16_384),
            nodes: Work::new(1_000_000),
        }
    }

    pub(crate) fn admit(&mut self, nodes: usize) -> bool {
        self.instances.charge(1) && self.nodes.charge(nodes)
    }
}

pub(crate) fn arg_nodes(args: &[TArg]) -> usize {
    args.iter()
        .map(|a| match a {
            TArg::Type(t) => type_nodes(t),
            TArg::Nat(_) => 1,
        })
        .fold(0, usize::saturating_add)
}

pub(crate) fn type_nodes(ty: &Type) -> usize {
    1_usize.saturating_add(match ty {
        Type::Named(n) | Type::Dyn(n) => arg_nodes(&n.args),
        Type::Tuple(ts) | Type::Union(ts) => {
            ts.iter().map(type_nodes).fold(0, usize::saturating_add)
        }
        Type::Refined { ty, .. } => type_nodes(ty),
        Type::Fn(f) => f
            .params
            .iter()
            .map(|(_, t)| t)
            .chain([&*f.ret])
            .chain(f.fail.as_deref())
            .map(type_nodes)
            .fold(0, usize::saturating_add),
    })
}

pub(crate) fn fn_nodes(f: &FnDef) -> usize {
    f.params
        .iter()
        .map(param_nodes)
        .chain([
            type_nodes(&f.ret),
            f.fail.as_ref().map_or(0, type_nodes),
            f.body.as_ref().map_or(0, block_nodes),
        ])
        .fold(1, usize::saturating_add)
}

fn block_nodes(b: &Block) -> usize {
    b.stmts
        .iter()
        .map(stmt_nodes)
        .fold(0, usize::saturating_add)
}

fn call_nodes(c: &Call) -> usize {
    arg_nodes(&c.targs).saturating_add(c.args.len())
}

fn ctor_nodes(c: &Ctor) -> usize {
    match c {
        Ctor::Named { targs, fields, .. } => arg_nodes(targs).saturating_add(fields.len()),
        Ctor::Tuple(xs) => xs.len(),
    }
}

fn rhs_nodes(r: &Rhs) -> usize {
    match r {
        Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => call_nodes(c),
        Rhs::Ctor(c) => ctor_nodes(c),
        Rhs::Closure(c) => c
            .params
            .iter()
            .map(param_nodes)
            .chain([
                type_nodes(&c.ret),
                c.fail.as_ref().map_or(0, type_nodes),
                block_nodes(&c.body),
            ])
            .fold(0, usize::saturating_add),
        _ => 1,
    }
}

fn param_nodes(p: &Param) -> usize {
    match p {
        Param::Value { ty, .. } => type_nodes(ty),
        Param::Cap { ty, .. } => arg_nodes(&ty.args),
    }
}

pub(crate) fn stmt_nodes(s: &Stmt) -> usize {
    let nested = crate::joins::kids(&s.kind)
        .into_iter()
        .map(block_nodes)
        .fold(1, usize::saturating_add);
    let own = match &s.kind {
        StmtKind::Let { ty, rhs, .. } => type_nodes(ty).saturating_add(rhs_nodes(rhs)),
        StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => rhs_nodes(rhs),
        StmtKind::Jp { params, .. } => params
            .iter()
            .map(param_nodes)
            .fold(0, usize::saturating_add),
        StmtKind::ComptimeFor { ty, .. } => type_nodes(ty),
        StmtKind::Become(c) => call_nodes(c),
        StmtKind::Reuse { ctor, .. } => ctor_nodes(ctor),
        _ => 0,
    };
    nested.saturating_add(own)
}
