//! `std.array.site_line` and `std.array.site_col`: the position of the call in its module's
//! source, read from its span here as the interpreter's compiler reads it, so a position never
//! enters the hashed text of the calling item (16.5, law 4).

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// Lowers a call of `site_line` or `site_col` to a constant; false for any other call.
    pub(super) fn site_call(&mut self, id: registry::Id, c: &y::Call, dst: Option<Var>) -> R<bool> {
        let at = c.span.unlinked();
        let v = match id {
            id::STD_ARRAY_SITE_LINE => at.line,
            id::STD_ARRAY_SITE_COL => at.col,
            _ => return Ok(false),
        };
        if let Some(d) = &dst {
            self.copy_to(&d.locals.clone(), vec![Operand::Int(v.into())]);
        }
        Ok(true)
    }
}
