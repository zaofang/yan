//! E503: a `match` leaves no value of its scrutinee unmatched (R606, 14.1). Every match whose
//! scrutinee's values the module can name, a literal's and a pattern binder's among them
//! (RFC 0233), is checked by the usefulness check of [`crate::cover`]: a sum, `Option` and
//! `Result` by the variants it leaves out, any other type by a witness value, a tuple, record,
//! `bool`, list and integer among them (RFC 0223 D1). A `let` or `var` pattern covers every
//! value of its declared type by the same check (RFC 0232 D1).

use yan_core::ast::{Block, Field, Name, Named, Pat, TArg, TParam, Type};
use yan_core::facts::UNNAMED;
use yan_core::subst;
use yan_diag::Span;

use crate::cover::{self, Ctor, Form, Space};
use crate::{Cx, base};

impl Cx<'_, '_> {
    /// E503 at `at` when some value of the scrutinee's type `ty` matches none of `arms`: a
    /// name's declared or bound type, a literal's own (RFC 0233 D1). A scrutinee whose type is
    /// not known is not checked.
    pub(crate) fn exhaustive(&mut self, ty: Option<&Type>, arms: &[(Pat, Block)], at: Span) {
        let Some(ty) = ty else { return };
        let pats: Vec<&Pat> = arms.iter().map(|(p, _)| p).collect();
        if let Some((t, missing)) = self.uncovered(ty, &pats) {
            let message = match missing == UNNAMED {
                true => yan_diag::message("E503.c_enum", &[("t", &t)]),
                false => yan_diag::message(
                    "E503.match_does_handle",
                    &[("sum", &t), ("missing", &missing)],
                ),
            };
            self.err("E503", at, message);
        }
    }

    /// E503 at the pattern when a `let` or `var` pattern leaves a value of its declared type
    /// unmatched, by the coverage a one-case `match` has (RFC 0232 D1); a pattern of another
    /// type is E201 already (R1560) and is not checked again.
    pub(crate) fn let_covers(&mut self, pat: &Pat, ty: &Type, mutable: bool, at: Span) {
        if self.misfit(pat, ty).is_some() {
            return;
        }
        if let Some((t, missing)) = self.uncovered(ty, &[pat]) {
            let kw = if mutable { "var" } else { "let" };
            let message = yan_diag::message(
                "E503.let_does_cover",
                &[("kw", kw), ("ty", &t), ("missing", &missing)],
            );
            self.err("E503", at, message);
        }
    }

    /// The values of `ty` that none of `pats` matches, as E503 names them, with the type's
    /// name: a sum's missing variants, any other type's one witness pattern (R1545); `None`
    /// when every value matches or the module cannot name the type's values.
    fn uncovered(&self, ty: &Type, pats: &[&Pat]) -> Option<(String, String)> {
        let space = |t: &Type| self.space(t);
        let v = cover::Values {
            space: &space,
            variants: self.g.ctors.variants(),
        };
        if let Some(sum) = base(ty).filter(|s| self.g.sums.contains_key(*s)) {
            let ctors = self.ctor_space(ty)?;
            let mut missing = cover::unmatched(&ctors, pats, &v);
            if missing.len() > 1 && missing.last() == Some(&UNNAMED) {
                missing.pop();
                missing.push("_");
            }
            return (!missing.is_empty()).then(|| (sum.to_owned(), missing.join(", ")));
        }
        if matches!(self.space(ty), Space::Unknown) {
            return None;
        }
        let w = cover::witness(ty, pats, &v)?;
        let t = yan_core::type_text(ty).to_string();
        Some((t, format!("`{}`", yan_core::pat_text(&w))))
    }

    /// A type's values for match coverage: its constructors, a list's lengths, an integer's or
    /// string's open set, or unknown for a type whose declaration the module does not hold.
    fn space(&self, t: &Type) -> Space {
        if let Some(ctors) = self.ctor_space(t) {
            return Space::Ctors(ctors);
        }
        match t {
            Type::Refined { ty, .. } => self.space(ty),
            Type::Named(n) => match (n.path.last().map(String::as_str), n.args.as_slice()) {
                (Some("List" | "View" | "MutView"), [TArg::Type(e)]) if n.path.len() == 1 => {
                    Space::List(e.clone())
                }
                // `std.text.Str` beside a module's own `Str` is the built-in (RFC 0234 D1).
                (Some(s), [])
                    if n.path.len() == 1 && open(yan_core::std_copy::built_in(s).unwrap_or(s)) =>
                {
                    Space::Open
                }
                _ => Space::Unknown,
            },
            Type::Union(ts) => {
                let mut all = Vec::new();
                for t in ts {
                    match self.ctor_space(t) {
                        Some(cs) => all.extend(cs),
                        None => return Space::Unknown,
                    }
                }
                Space::Ctors(all)
            }
            _ => Space::Unknown,
        }
    }

    /// A type's constructors with their fields' types, for match coverage: a sum's variants,
    /// a record or tuple as one constructor, `bool` as `false` and `true`. `None` for a type
    /// whose values are no finite set of constructors.
    pub(crate) fn ctor_space(&self, t: &Type) -> Option<Vec<Ctor>> {
        match t {
            Type::Refined { ty, .. } => self.ctor_space(ty),
            Type::Tuple(ts) => Some(vec![Ctor {
                name: String::new(),
                fields: (ts.iter().enumerate())
                    .map(|(i, t)| (i.to_string(), t.clone()))
                    .collect(),
                form: Form::Tuple,
            }]),
            Type::Named(n) => self.named_space(n, t),
            _ => None,
        }
    }

    fn named_space(&self, n: &Named, t: &Type) -> Option<Vec<Ctor>> {
        let key = n.path.join(".");
        if key == "bool" {
            return Some(
                ["false", "true"]
                    .map(|b| Ctor {
                        name: b.to_owned(),
                        fields: Vec::new(),
                        form: Form::Bool,
                    })
                    .into(),
            );
        }
        if let Some(r) = self.g.records.get(&key) {
            return Some(vec![Ctor {
                name: key,
                fields: fields(&r.fields, &r.tparams, &n.args),
                form: Form::Named,
            }]);
        }
        let d =
            (self.g.sum_defs.get(&key)).or_else(|| base(t).and_then(|b| self.g.sum_defs.get(b)))?;
        let variants = d.variants.iter().map(|v| Ctor {
            name: v.name.clone(),
            fields: (v.fields.as_deref())
                .map(|fs| fields(fs, &d.tparams, &n.args))
                .unwrap_or_default(),
            form: Form::Named,
        });
        let mut ctors: Vec<Ctor> = variants.collect();
        // C may give an enum a value that no variant names (12.3); only a wildcard covers it.
        if self.g.c_enums.contains(&d.path.join(".")) && ctors.iter().all(|c| c.name != UNNAMED) {
            ctors.push(Ctor {
                name: UNNAMED.to_owned(),
                fields: Vec::new(),
                form: Form::Named,
            });
        }
        Some(ctors)
    }
}

/// A scalar or string type: its values are named by no constructor.
fn open(name: &str) -> bool {
    matches!(name, "Str" | "BigInt" | "char")
        || (name != "Unit" && name != "bool" && yan_core::facts::scalar(name).is_some())
}

/// Declared fields with their types at the type arguments `args`.
fn fields(fs: &[Field], ps: &[TParam], args: &[TArg]) -> Vec<(Name, Type)> {
    (fs.iter())
        .map(|f| (f.name.clone(), subst::apply(&f.ty, ps, args)))
        .collect()
}
