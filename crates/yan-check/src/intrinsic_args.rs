//! The types an intrinsic's arguments must have (#4574): each operand's type is the one
//! `intrinsics.toml` gives it (`yan_std::intrinsics::lookup`), the table the registry, the
//! interpreter and the lowering read, and an argument meets it as a std function's argument
//! meets its parameter (`Cx::std_args`), through the one comparison a binding's value meets
//! (`Cx::fits`): an argument of unknown type fits (R901), an integer literal fits where its value
//! is in range (R656), and E201 at the argument otherwise. An operand of any fixed-width integer
//! type, a shift or rotate amount or an index, takes a value of one of them, or an integer
//! literal one of them holds.

use yan_core::ast::{Arg, Call, TArg};
use yan_core::intrinsics::{self, Operand};

use crate::operand_ty::scalar;
use crate::{Cx, own_name};

impl Cx<'_, '_> {
    /// E201 at each value argument of `c`, a call of an intrinsic whose operand types are
    /// `params`, whose known type is not its operand's. A call of the wrong arity is E202 only.
    pub(crate) fn intrinsic_args(&mut self, c: &Call, params: &[Operand]) {
        if c.args.len() != params.len() {
            return;
        }
        // `exclusive_check[K](a, b)` tells two keys apart in place of two indices (4.3, RFC 0280).
        if c.path == ["exclusive_check"]
            && let [TArg::Type(k)] = &c.targs[..]
        {
            for arg in &c.args {
                let Arg::Value(_, atom, _) = arg else {
                    continue;
                };
                if let Some(got) = self.atom_text(atom) {
                    self.compatible(k, Some(got), atom.span());
                }
            }
            return;
        }
        for (arg, want) in c.args.iter().zip(params) {
            let Arg::Value(_, atom, _) = arg else {
                continue;
            };
            let Some(got) = self.atom_text(atom) else {
                continue;
            };
            match want {
                Operand::Ty(t) => self.compatible(&scalar(t), Some(got), atom.span()),
                Operand::AnyInt if any_int(&got) => {}
                Operand::AnyInt => {
                    let t = own_name::int_lits_spelled(&got.replace("{str}", "Str"))
                        .replace("{float}", "float");
                    let n = c.path.join(".");
                    let msg = yan_diag::message("E201.does_take", &[("n", &n), ("t", &t)]);
                    self.err("E201", atom.span(), msg);
                }
            }
        }
    }
}

/// Whether a value whose type `Cx::compatible` reads as `got` has a fixed-width integer type, or
/// is an integer literal one of them holds (R656). No value has type `Never`.
fn any_int(got: &str) -> bool {
    match own_name::int_lit(got) {
        Some(text) => ["i128", "u128"]
            .iter()
            .any(|t| yan_core::lit_fit::int_lit_fits(text, t) == Some(true)),
        None => got == "Never" || intrinsics::is_int(got),
    }
}
