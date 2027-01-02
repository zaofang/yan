//! E320, E321: the `embedded` profile (17.1, R320, R321), which the manifest sets for every function
//! of the module. Each rule names the functions that break it, so a new rule adds a row, not a code
//! path. The `kernel` profile is the Yan Core checker's (R1712).

use std::collections::{HashMap, HashSet};

use yan_callgraph::{Cap, Edge, Graph};
use yan_hir as j;

use crate::{Cx, decorators, lower};

struct Facts<'a> {
    fns: HashMap<&'a str, &'a j::FuncDef>,
    /// Functions calling an extern function that carries no `@stack(bytes)` (R321).
    unstacked: HashSet<&'a str>,
    graph: Graph,
}

struct Rule {
    code: &'static str,
    name: &'static str,
    /// The functions of `reach` that break the rule, in name order.
    broken: fn(&Facts, &HashSet<&str>) -> Vec<String>,
}

struct Profile {
    name: &'static str,
    rules: &'static [Rule],
}

const EMBEDDED: Profile = Profile {
    name: "embedded",
    rules: &[
        Rule {
            code: "E320",
            name: "profile.rule_forbid_rc",
            broken: |f, reach| body_hits(f, reach, decorators::counts_rc),
        },
        Rule {
            code: "E321",
            name: "profile.rule_recursion_except_become",
            broken: |f, reach| named(reach, |k| f.graph.recursive(k, &[Edge::Become])),
        },
        Rule {
            code: "E321",
            name: "profile.rule_extern_stack",
            broken: |f, reach| named(reach, |k| f.unstacked.contains(k)),
        },
    ],
};

fn named(reach: &HashSet<&str>, pred: impl Fn(&str) -> bool) -> Vec<String> {
    let mut out: Vec<String> = reach
        .iter()
        .filter(|k| pred(k))
        .map(|k| (*k).to_owned())
        .collect();
    out.sort_unstable();
    out
}

fn body_hits(f: &Facts, reach: &HashSet<&str>, hit: fn(&j::Expr) -> bool) -> Vec<String> {
    named(reach, |k| {
        f.fns
            .get(k)
            .is_some_and(|d| !decorators::find(d, hit).is_empty())
    })
}

/// Positions of the calls that are the operand of a `become` statement in `f`.
fn tail_calls(f: &j::FuncDef) -> HashSet<(u32, u32)> {
    let mut out = HashSet::new();
    let mut stack: Vec<&[j::Stmt]> = f.body.iter().map(|b| b.stmts.as_slice()).collect();
    while let Some(stmts) = stack.pop() {
        for s in stmts {
            if let j::StmtKind::Become(c) = &s.kind {
                out.insert((c.span.line, c.span.col));
            }
            stack.extend(lower::sub_blocks(s));
        }
    }
    out
}

fn facts(items: &[j::Item]) -> Facts<'_> {
    let fns: HashMap<&str, &j::FuncDef> = items
        .iter()
        .filter_map(|it| match &it.kind {
            j::ItemKind::Func(f) => Some((f.name.as_str(), f)),
            _ => None,
        })
        .collect();
    let extern_fns: Vec<(&str, bool)> = items
        .iter()
        .filter_map(|it| match &it.kind {
            j::ItemKind::Extern(x) => Some(x),
            _ => None,
        })
        .flat_map(|x| &x.items)
        .filter_map(|x| match x {
            j::XItem::Fn { name, attrs, .. } => {
                Some((name.as_str(), attrs.iter().any(|d| d.path == ["stack"])))
            }
            _ => None,
        })
        .collect();
    let externs: HashSet<&str> = extern_fns.iter().map(|(n, _)| *n).collect();
    let stacked: HashSet<&str> = extern_fns
        .iter()
        .filter(|(_, s)| *s)
        .map(|(n, _)| *n)
        .collect();
    let mut unstacked = HashSet::new();
    let mut graph = Graph::default();
    for (name, f) in &fns {
        let tails = tail_calls(f);
        let edges = decorators::find(f, |x| matches!(x.kind, j::ExprKind::Call(..)))
            .into_iter()
            .filter_map(|x| match &x.kind {
                j::ExprKind::Call(c, _) => match &c.kind {
                    j::ExprKind::Name(n) if fns.contains_key(n.as_str()) => {
                        let kind = if tails.contains(&(x.span.line, x.span.col)) {
                            Edge::Become
                        } else {
                            Edge::Call
                        };
                        Some((n.clone(), kind))
                    }
                    j::ExprKind::Name(n) if externs.contains(n.as_str()) => {
                        if !stacked.contains(n.as_str()) {
                            unstacked.insert(*name);
                        }
                        Some((n.clone(), Edge::Extern))
                    }
                    _ => None,
                },
                _ => None,
            })
            .collect();
        let uses = match &f.uses {
            Some(j::Uses::Caps(c)) => c
                .iter()
                .map(|r| {
                    let ty = r.path.last().cloned().unwrap_or_default();
                    Cap {
                        name: r.alias.clone().unwrap_or_else(|| ty.clone()),
                        ty,
                    }
                })
                .collect(),
            _ => Vec::new(),
        };
        graph.add_fn(name, edges, uses);
    }
    Facts {
        fns,
        unstacked,
        graph,
    }
}

pub(crate) fn check(items: &[j::Item], profile: Option<&str>, cx: &mut Cx) {
    if profile != Some(EMBEDDED.name) {
        return;
    }
    let facts = facts(items);
    let reach: HashSet<&str> = facts.fns.keys().copied().collect();
    for rule in EMBEDDED.rules {
        for by in (rule.broken)(&facts, &reach) {
            let Some(it) = items
                .iter()
                .find(|it| matches!(it.kind, j::ItemKind::Func(_)) && it.kind.name() == by)
            else {
                continue;
            };
            cx.err(
                rule.code,
                it.name_span,
                &by,
                yan_diag::message(
                    "profile.breaks_profile_rule",
                    &[
                        ("by", &by.to_string()),
                        ("profile", EMBEDDED.name),
                        ("rule", &yan_diag::message(rule.name, &[])),
                    ],
                ),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{Options, elaborate, elaborate_pkg};

    /// E320 messages for a program with one `@kernel` function calling `helper`.
    fn e320(helper: &str, call: &str) -> Vec<String> {
        let src = format!(
            "{helper}\n\n@kernel(tile: 8, 8)\n@access(a: elementwise, out: elementwise)\n\
             scale(at: TileOrigin, a: Array[64, 64, float]) -> Array[64, 64, float] =\n\
             \x20 for i in range(0, 8)\n    for j in range(0, 8)\n      out[at.i0 + i, at.i1 + j] = {call}\n\nmain() = 0\n"
        );
        let (ast, d) = yan_yn::parse("t.yn", &src);
        assert!(d.is_empty(), "{d:?}");
        let (h, d) = yan_yn::lower("t.yn", &src, &ast).expect("lowers");
        assert!(d.is_empty(), "{d:?}");
        let opts = Options {
            yn: true,
            ..Options::default()
        };
        let (m, d) = elaborate("t.yn", &src, &h, opts).expect("supported");
        let error = |d: &yan_diag::Diagnostic| d.severity == yan_diag::Severity::Error;
        assert!(!d.iter().any(error), "{d:?}");
        (yan_check::check("t.yn", &src, &m).into_iter())
            .filter(error)
            .map(|d| {
                assert_eq!(d.code, "E320", "{d:?}");
                d.message
            })
            .collect()
    }

    #[test]
    fn a_callee_that_recurses_breaks_the_kernel_profile() {
        let m = e320(
            "spin(x: float) -> float =\n  spin(x)",
            "spin(a[at.i0 + i, at.i1 + j])",
        );
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(
            m[0].contains("`kernel` profile rule: no recursion"),
            "{m:?}"
        );
    }

    #[test]
    fn a_callee_that_allocates_breaks_the_kernel_profile() {
        let m = e320(
            "grow(x: float) -> float =\n  xs = [x]\n  x",
            "grow(a[at.i0 + i, at.i1 + j])",
        );
        assert!(m.iter().any(|s| s.contains("@forbid(alloc)")), "{m:?}");
    }

    #[test]
    fn a_pure_callee_passes() {
        let m = e320(
            "twice(x: float) -> float =\n  x + x",
            "twice(a[at.i0 + i, at.i1 + j])",
        );
        assert!(m.is_empty(), "{m:?}");
    }

    #[test]
    fn a_method_that_allocates_breaks_the_kernel_profile() {
        let m = e320(
            "trait Grow\n  grown(self) -> float\n\ntype P = { x: float }\n\n\
             impl Grow for P\n  grown(self) -> float =\n    xs = [self.x]\n    xs[0]",
            "P(x: a[at.i0 + i, at.i1 + j]).grown()",
        );
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("@forbid(alloc) (in `P.grown`"), "{m:?}");
    }

    /// The impl that the kernel does not use may do what it likes.
    #[test]
    fn a_method_through_a_bound_is_the_one_the_instance_runs() {
        let two = "trait Area\n  area(self) -> float\n\ntype P = { x: float }\n\ntype Q = { x: float }\n\n\
                   impl Area for P\n  area(self) -> float = self.x\n\n\
                   impl Area for Q\n  area(self) -> float =\n    xs = [self.x]\n    xs[0]\n\n\
                   of[T: Area](t: T) -> float = t.area()";
        let m = e320(two, "of(P(x: a[at.i0 + i, at.i1 + j]))");
        assert!(m.is_empty(), "{m:?}");
        let m = e320(two, "of(Q(x: a[at.i0 + i, at.i1 + j]))");
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("(in `Q.area`"), "{m:?}");
    }

    #[test]
    fn a_std_call_that_allocates_breaks_the_kernel_profile() {
        let m = e320(
            "joined(x: float) -> float =\n  s = \"a\".repeat(2)\n  x",
            "joined(a[at.i0 + i, at.i1 + j])",
        );
        assert!(m.iter().any(|s| s.contains("@forbid(alloc)")), "{m:?}");
    }

    #[test]
    fn a_type_given_to_a_generic_callee_is_asked_about() {
        let m = e320(
            "second[T](x: float, t: T) -> float = x",
            "second(a[at.i0 + i, at.i1 + j], \"k\")",
        );
        assert!(m.iter().any(|s| s.contains("GPU-representable")), "{m:?}");
    }

    #[test]
    fn a_function_value_breaks_the_kernel_profile() {
        let m = e320(
            "twice(x: float) -> float = x + x\n\napply(f: (float) -> float, x: float) -> float =\n  f(x)",
            "apply(twice, a[at.i0 + i, at.i1 + j])",
        );
        assert!(m.iter().any(|s| s.contains("no dyn")), "{m:?}");
    }

    #[test]
    fn a_non_gpu_type_breaks_the_kernel_profile() {
        let m = e320(
            "name(x: float, s: str) -> float =\n  x",
            "name(a[at.i0 + i, at.i1 + j], \"k\")",
        );
        assert!(
            m.iter().any(|s| s.contains("only GPU-representable types")),
            "{m:?}"
        );
    }

    #[test]
    fn a_record_of_scalars_is_gpu_representable() {
        let m = e320(
            "type P = { x: float, y: f32 }\n\nlen(p: P) -> float =\n  p.x",
            "len(P(x: a[at.i0 + i, at.i1 + j], y: 1.0))",
        );
        assert!(m.is_empty(), "{m:?}");
    }

    use crate::Manifest;

    /// `(code, message)` of every E320 and E321 for `src` under `profile = "embedded"`.
    fn embedded(src: &str, ffi: bool) -> Vec<(String, String)> {
        let (ast, d) = yan_yn::parse("t.yn", src);
        assert!(d.is_empty(), "{d:?}");
        let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
        assert!(d.is_empty(), "{d:?}");
        let opts = Options {
            yn: true,
            ffi,
            ..Options::default()
        };
        let manifest = Manifest {
            profile: Some("embedded".into()),
            ..Manifest::default()
        };
        let (_, _, d) =
            elaborate_pkg("t.yn", src, &h, opts, Some(manifest), None).expect("supported");
        d.into_iter()
            .filter(|d| d.code == "E320" || d.code == "E321")
            .map(|d| (d.code.to_string(), d.message))
            .collect()
    }

    #[test]
    fn a_cycle_breaks_the_embedded_stack_bound() {
        let m = embedded(
            "ping(n: int) -> int = pong(n)\n\npong(n: int) -> int = ping(n)\n\nmain() = 0\n",
            false,
        );
        assert_eq!(m.len(), 2, "{m:?}");
        assert!(
            m.iter()
                .all(|(c, s)| c == "E321" && s.contains("no recursion except")),
            "{m:?}"
        );
    }

    #[test]
    fn a_become_cycle_is_a_loop() {
        let m = embedded(
            "count(n: int, acc: int) -> int =\n  if n == 0\n    return acc\n  become count(n - 1, acc + 1)\n\nmain() = 0\n",
            false,
        );
        assert!(m.is_empty(), "{m:?}");
    }

    #[test]
    fn an_acyclic_program_passes() {
        let m = embedded("leaf(n: int) -> int = n\n\nmain() = leaf(1)\n", false);
        assert!(m.is_empty(), "{m:?}");
    }

    #[test]
    fn an_extern_callee_needs_a_stack_claim() {
        let m = embedded(
            "unsafe extern \"C\" lib m link \"m\"\n  safe cos(x: f64) -> f64\n\nf(x: f64) -> f64 uses m = cos(x)\n\nmain() = 0\n",
            true,
        );
        assert!(
            m.iter()
                .any(|(c, s)| c == "E321" && s.contains("`@stack(bytes)`")),
            "{m:?}"
        );
    }

    #[test]
    fn a_stack_claim_on_the_extern_item_passes() {
        let m = embedded(
            "unsafe extern \"C\" lib m link \"m\"\n  @stack(64)\n  safe cos(x: f64) -> f64\n\nf(x: f64) -> f64 uses m = cos(x)\n\nmain() = 0\n",
            true,
        );
        assert!(m.is_empty(), "{m:?}");
    }
}
