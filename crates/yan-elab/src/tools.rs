//! `yan mcp package` (RFC 0062): each public function of the served module, other than `main`
//! and tests, is a tool. Its schema rides to the server as a `tool` attribute on the Core item.

use serde_json::json;
use yan_core::ast as y;
use yan_hir as j;

use crate::{Cx, Field, Globals, jsonwire};

pub(crate) fn attach(g: &Globals, m: &j::Module, items: &mut [y::Item], cx: &mut Cx) {
    for it in &m.items {
        let j::ItemKind::Func(f) = &it.kind else {
            continue;
        };
        let name = f.name.as_str();
        let own = crate::package::own_name(name);
        if !it.vis.is_pub() || own == "main" || own.starts_with("test_") {
            continue;
        }
        let Some(sig) = g.fns.get(name) else {
            continue;
        };
        let refuse = |cx: &mut Cx, why: String| {
            cx.err(
                "E201",
                it.name_span,
                name,
                yan_diag::message("E201.served_tool_make", &[("name", name), ("why", &why)]),
            );
        };
        if !sig.tparams.is_empty() {
            refuse(cx, yan_diag::message("tools.generic", &[]));
            continue;
        }
        // The server checks operator grants against these names before binding handlers.
        let uses: Vec<_> = sig
            .caps
            .iter()
            .map(|c| crate::cap_binding(&sig.cap_trait(c)))
            .collect();
        if uses.iter().any(|c| c == "io") {
            refuse(cx, yan_diag::message("tools.uses_io_stdio", &[]));
            continue;
        }
        if let Some(p) = sig.params.iter().find(|p| p.conv == y::Conv::Inout) {
            refuse(
                cx,
                yan_diag::message("tools.parameter_inout", &[("name", &p.name.to_string())]),
            );
            continue;
        }
        let params: Vec<Field> = sig
            .params
            .iter()
            .map(|p| Field {
                vis: j::Vis::Private,
                name: p.name.clone(),
                ty: p.ty.clone(),
                ty_span: p.span,
                default: p.default.clone(),
                wire: None,
                attrs: Vec::new(),
            })
            .collect();
        let schema = match jsonwire::tool(g, &params, &sig.ret) {
            Ok(s) => s,
            Err(what) => {
                refuse(
                    cx,
                    yan_diag::message("tools.json_form_derive", &[("what", &what.to_string())]),
                );
                continue;
            }
        };
        let doc = f
            .body
            .as_ref()
            .and_then(|b| b.doc.as_ref())
            .map(|d| &d.text);
        let tool = json!({
            "doc": doc,
            "uses": uses,
            "params": sig.params.iter().map(|p| &p.name).collect::<Vec<_>>(),
            "schema": schema,
        });
        if let Some(item) = items
            .iter_mut()
            .find(|i| matches!(&i.kind, y::ItemKind::Fn(d) if d.path == [name]))
        {
            item.attrs.push(y::Attr {
                name: "tool".into(),
                args: Some(vec![y::AttrArg {
                    name: None,
                    value: y::ConstVal::Lit(y::Literal::Str(tool.to_string())),
                }]),
            });
        }
    }
}
