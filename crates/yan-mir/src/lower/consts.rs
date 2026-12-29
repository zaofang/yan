//! Module constants (`let x: int = 1` at module level): each function binds them on entry, with
//! their declared types, so a later local of the same name shadows one as it does in the
//! interpreter.

use super::*;

impl<'m> Fn<'_, 'm> {
    pub(super) fn bind_consts(&mut self) -> R<()> {
        let consts: Vec<&'m y::Const> = self.mono.borrow().consts.clone();
        for c in consts {
            let name = c.path.join(".");
            if self.names.contains_key(&name) {
                continue;
            }
            let shape = self.shape(&c.ty)?;
            let value = match (&c.value, &shape) {
                (y::ConstVal::Lit(y::Literal::Int(s)), Shape::Scalar(Ty::F64)) => {
                    vec![Operand::F64(literal_at::int_at_f64(s)?)]
                }
                (y::ConstVal::Lit(l), _) => vec![self.literal(l)?.0],
                _ => {
                    return unsupported(format!("module constant `{name}` of this form"));
                }
            };
            let var = self.var(shape);
            self.copy_to(&var.locals.clone(), value);
            // Its declared type, as a `let`'s: an `assert` on it names it (R1492).
            self.tys.entry(name.clone()).or_insert(&c.ty);
            self.names.insert(name, var);
        }
        Ok(())
    }
}
