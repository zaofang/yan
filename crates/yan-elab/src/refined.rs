//! Newtypes with a `where` clause (14.1): the field `value` has the refined type
//! `{value: T | p}` of Yan Core, and `p` is a call of a generated function of the clause, which is
//! checked as any other function is. Whatever builds the newtype enters that type, so R340's
//! check is there (`yan_opt::refined`).

use super::*;

/// Give Core field `value` of newtype `name`, whose source field is `f`, its predicate `pred`.
pub(crate) fn field(
    g: &Globals,
    name: &str,
    f: &j::Field,
    pred: &j::Expr,
    value: &mut y::Field,
    cx: &mut Cx,
) -> R<()> {
    let h = j::FuncDef {
        unsafe_at: None,
        name: format!("__where_{name}"),
        name_span: pred.span,
        tparams: Vec::new(),
        params: vec![j::Param::Value {
            conv: None,
            name: f.name.clone(),
            span: pred.span,
            ty: f.ty.clone(),
            default: None,
        }],
        ret: Some(j::RetType {
            ty: Some(j::Type::Named {
                path: vec!["bool".into()],
                args: Vec::new(),
            }),
            fail: Vec::new(),
            from: Vec::new(),
        }),
        uses: None,
        body: Some(j::Body {
            doc: None,
            contracts: Vec::new(),
            stmts: vec![j::Stmt {
                kind: j::StmtKind::Return(Some(pred.clone())),
                span: pred.span,
            }],
        }),
        infer_fail: false,
    };
    // As a contract clause's helper, it has no source of its own and leaves no spelling marks.
    let kept = cx.spelling();
    let mut sig = crate::sig(g, &h, cx)?;
    sig.cond_ret = true;
    let seen = cx.diags.len();
    let made = lower::function(g, &h, &sig, false, cx);
    // What the function reports is about the clause of the type.
    for d in &mut cx.diags[seen..] {
        d.item = name.to_owned();
    }
    cx.restore_spelling(kept);
    let mut made = made?;
    let path = vec![lower::method::content_name(&h.name, &made)];
    made.path = path.clone();
    g.generated.borrow_mut().push(y::Item {
        attrs: Vec::new(),
        kind: y::ItemKind::Fn(made),
        span: pred.span,
    });
    let read = y::Atom::Name(f.name.clone(), pred.span);
    value.ty = y::Type::Refined {
        name: f.name.clone(),
        ty: Box::new(value.ty.clone()),
        pred: y::Expr::Call(y::Call {
            path,
            span: pred.span,
            targs: Vec::new(),
            args: vec![y::Arg::Value(y::Conv::Let, read, pred.span)],
        }),
    };
    Ok(())
}

impl Globals {
    /// The `where` clause of newtype `n` when the solver of 8.6 reads its value: an integer, or a
    /// value whose length the clause is about. A float is not a term of its linear facts.
    pub(crate) fn decidable(&self, n: &str) -> Option<&std::rc::Rc<j::Expr>> {
        let pred = self.wheres.get(n)?;
        let base = &self.records[n].first()?.ty;
        let float = matches!(base, Ty::Float)
            || matches!(base, Ty::Fixed(t) if t.contains('f') || t.starts_with("dec"));
        (!float).then_some(pred)
    }
}
