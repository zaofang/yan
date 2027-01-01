//! `[a, b, c]` is an empty list and one append for each element in Yan Core. Native code makes that list once, with its
//! elements, and writes each where it goes, so the program knows its length (#375).

use std::collections::HashMap;

use yan_core::ast as y;

#[derive(Default)]
pub(super) struct Literals {
    /// For each `let` of such a list, how many elements its text has.
    of: HashMap<*const y::Stmt, i128>,
    /// The elements of the one whose `std.list.new` is being lowered.
    now: Option<i128>,
    /// The one whose appends are being lowered: its name, how many elements it has, and how many are written.
    open: Option<(y::Name, i128, i128)>,
}

impl Literals {
    pub(super) fn scan(&mut self, b: &y::Block) {
        for (i, s) in b.stmts.iter().enumerate() {
            let y::StmtKind::Let {
                pat: y::Pat::Bind(n),
                rhs: y::Rhs::Call(c),
                ..
            } = &s.kind
            else {
                continue;
            };
            if is(c, "new") {
                let appends = b.stmts[i + 1..].iter().take_while(|s| appends(s, n));
                let count = appends.count() as i128;
                if count > 0 {
                    self.of.insert(s, count);
                }
            }
        }
    }

    /// The `let` of `s` is about to be lowered.
    pub(super) fn at(&mut self, s: &y::Stmt) {
        self.now = self.of.get(&std::ptr::from_ref(s)).copied();
        self.open = match (&s.kind, self.now) {
            (
                y::StmtKind::Let {
                    pat: y::Pat::Bind(n),
                    ..
                },
                Some(count),
            ) => Some((n.clone(), count, 0)),
            _ => None,
        };
    }

    /// How many elements the list has that `std.list.new` is to make, where its text says.
    pub(super) fn start(&mut self) -> Option<i128> {
        self.now.take()
    }

    /// Which element of the list `n` the append being lowered writes, where the list has it already.
    pub(super) fn next(&mut self, n: &y::Name) -> Option<i128> {
        let (name, count, written) = self.open.as_mut()?;
        if name != n || written == count {
            return None;
        }
        *written += 1;
        Some(*written - 1)
    }
}

fn is(c: &y::Call, name: &str) -> bool {
    c.path.iter().map(String::as_str).eq(["std", "list", name])
}

/// `std.list.append(inout n, sink x)`, for another `x`.
fn appends(s: &y::Stmt, n: &y::Name) -> bool {
    let y::StmtKind::Rhs(y::Rhs::Call(c)) = &s.kind else {
        return false;
    };
    matches!(&c.args[..], [y::Arg::Value(y::Conv::Inout, y::Atom::Name(l, _), _), y::Arg::Value(_, x, _)]
        if l == n && !matches!(x, y::Atom::Name(x, _) if x == n))
        && is(c, "append")
}
