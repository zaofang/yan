//! A closure's capture list is complete (RFC 0121 D4): its body names no other local of the
//! enclosing function.

use super::{Cx, Kind, error};
use std::collections::HashSet;
use yan_core::ast::{Closure, Conv, Name};
use yan_diag::{Applicability, Span};

/// What the capture list of the closure being checked leaves out.
#[derive(Default)]
pub(super) struct Uncaptured {
    /// The bindings of the enclosing function that the list does not name. A capability is none
    /// of them: the closure's type says which it uses, in its `uses` set.
    left_out: HashSet<yan_flow::Binding>,
    /// Where the closure starts, and whether its list is empty.
    at: Span,
    empty: bool,
}

impl Cx<'_, '_> {
    /// Enters the body of `c`, a closure literal at `at`; returns what to restore after it.
    pub(super) fn enter_captures(&mut self, c: &Closure, at: Span) -> Uncaptured {
        let left_out = (self.env.iter())
            .filter(|(n, b)| b.kind != Kind::Cap && !c.captures.iter().any(|(_, m, _)| m == *n))
            .map(|(_, b)| b.id)
            .collect();
        for (cv, n, _) in &c.captures {
            // The body's own copy, or its own value: consuming it moves it out of the closure
            // (R816), whatever owns the name outside. A copy is read only (RFC 0121 D3).
            if let Some(b) = self.env.get_mut(n)
                && (*cv == Conv::Let && b.kind == Kind::Var
                    || *cv != Conv::Inout && matches!(b.kind, Kind::Param(_)))
            {
                b.kind = Kind::Let;
            }
        }
        std::mem::replace(
            &mut self.uncaptured,
            Uncaptured {
                left_out,
                at,
                empty: c.captures.is_empty(),
            },
        )
    }

    /// Reports `n` at `span` when the capture list leaves it out, once for each name.
    pub(super) fn left_out(&mut self, n: &Name, span: Span) -> bool {
        let Some(b) = self.env.get(n) else {
            return false;
        };
        if !self.uncaptured.left_out.remove(&b.id) {
            return false;
        }
        let msg = yan_diag::message("E430.uncaptured", &[("n", &n.to_string())]);
        let d =
            error(self.file, self.src, &self.item, "E430", span, msg).with_label(b.span, "bound");
        // A `var` or an `inout` parameter is captured by reference, any other name by copy.
        let by_ref = matches!(b.kind, Kind::Var | Kind::Param(Conv::Inout));
        let conv = if by_ref { "inout" } else { "let" };
        self.diags.push(self.capture_fix(d, &format!("{conv} {n}")));
        true
    }

    fn capture_fix(&self, d: yan_diag::Diagnostic, capture: &str) -> yan_diag::Diagnostic {
        let Uncaptured { at, empty, .. } = self.uncaptured;
        let line = (self.src.lines()).nth(at.line.saturating_sub(1) as usize);
        let from = at.col.saturating_sub(1) as usize;
        let Some(k) = line.and_then(|l| l.get(from..)).and_then(|l| l.find('[')) else {
            return d;
        };
        let col = (from + k + 2) as u32;
        let to = Span {
            line: at.line,
            col,
            end_line: at.line,
            end_col: col,
        };
        let sep = if empty { "" } else { " " };
        let text = format!("{capture}{sep}");
        d.with_fix_edits(
            Applicability::Auto,
            "add it to the capture list",
            &[(to, "", &text)],
        )
    }
}
