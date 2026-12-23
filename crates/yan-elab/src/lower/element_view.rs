//! Names that view an element of a list (4.2, R1068): moving one out is E413. A view belongs to
//! the binding that made it, not to its name, so a later binding of the same name is not one
//! (#4134). The names a `for` target or a comprehension destructures an element into are
//! binders of a pattern on that element, so they view it, as a `match` binder does.

use super::*;

impl Lower<'_, '_, '_> {
    /// Where the binding `n` names now was bound to a list element, when it views one.
    pub(super) fn element_view(&self, n: &str) -> Option<Span> {
        let id = self.locals.get(n)?.id;
        self.index_views.get(&id).copied()
    }

    /// A non-copy `let` of `rhs` binds a view of an element: an indexed projection.
    pub(super) fn views_element(rhs: &Rhs, ty: &Ty) -> bool {
        matches!(rhs, Rhs::Proj(p) if p.projs.iter().any(|x| matches!(x, Proj::Index(_))))
            && !ty.is_copy()
    }

    /// The binding `n` names now views an element; its label points at `at`.
    pub(super) fn mark_element_view(&mut self, n: &str, at: Span) {
        if let Some(l) = self.locals.get(n) {
            self.index_views.insert(l.id, at);
        }
    }

    /// The label of the view `n` names now, when it is one, moved to `at`: the binder as the
    /// source writes it.
    pub(super) fn relabel_element_view(&mut self, n: &str, at: Span) {
        if self.element_view(n).is_some() {
            self.mark_element_view(n, at);
        }
    }

    /// Where the source writes each name of a loop's `target`: after the last `for` before the
    /// iterable at `iter`, in order. A name not found there has no span of its own.
    pub(super) fn target_spans(&self, target: &[String], iter: Span) -> Vec<Option<Span>> {
        let src = self.cx.src;
        let starts: Vec<usize> = std::iter::once(0)
            .chain(src.match_indices('\n').map(|(k, _)| k + 1))
            .collect();
        let offset = |line: u32, col: u32| {
            let start = *starts.get(line.saturating_sub(1) as usize)?;
            Some((start + col.saturating_sub(1) as usize).min(src.len()))
        };
        let mut found = vec![None; target.len()];
        let Some(end) = offset(iter.line, iter.col) else {
            return found;
        };
        let Some(mut from) = (0..end)
            .rev()
            .find(|&k| word_at(src, k, "for") && !in_comment(src, k))
            .map(|k| k + 3)
        else {
            return found;
        };
        for (slot, n) in found.iter_mut().zip(target) {
            let Some(k) = (from..end).find(|&k| word_at(src, k, n) && !in_comment(src, k)) else {
                break;
            };
            let line = starts.partition_point(|&s| s <= k) as u32;
            let col = (k - starts[line as usize - 1]) as u32 + 1;
            *slot = Some(Span {
                line,
                col,
                end_line: line,
                end_col: col + n.len() as u32,
            });
            from = k + n.len();
        }
        found
    }
}

/// Byte `k` of `src` is inside a `#` comment: its line has a `#` before it. A loop's target and
/// the `for` before it hold no string literal, so a `#` there starts a comment.
fn in_comment(src: &str, k: usize) -> bool {
    let start = src[..k].rfind('\n').map_or(0, |i| i + 1);
    src[start..k].contains('#')
}

/// `w` stands as a whole word at byte `k` of `src`.
fn word_at(src: &str, k: usize, w: &str) -> bool {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    src.is_char_boundary(k)
        && src[k..].starts_with(w)
        && !src[..k].chars().next_back().is_some_and(ident)
        && !src[k + w.len()..].chars().next().is_some_and(ident)
}

#[cfg(test)]
mod tests {
    use crate::{Options, elaborate};
    use yan_diag::Diagnostic;

    /// The elaborator's diagnostics, then the checker's when it reports none (as `yan check`).
    fn diags(src: &str) -> Vec<Diagnostic> {
        let (m, d) = yan_yag::parse("t.yag", src, false);
        assert!(d.is_empty(), "{d:?}");
        let (m, d) =
            elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
        let errors = d.iter().any(|d| d.code.starts_with('E'));
        if errors {
            d
        } else {
            yan_check::check("t.yag", src, &m)
        }
    }

    /// An E413's span, its labels' and its fixes' text, by line and column.
    type Found = ((u32, u32), Vec<(u32, u32)>, Vec<String>);

    fn e413(src: &str) -> Vec<Found> {
        (diags(src).iter())
            .filter(|d| d.code == "E413")
            .map(|d| {
                let labels = d.labels.iter().map(|l| (l.span.line, l.span.col)).collect();
                let fixes = (d.fixes.iter())
                    .filter_map(|f| f["edits"][0]["text"].as_str().map(str::to_owned))
                    .collect();
                ((d.span.line, d.span.col), labels, fixes)
            })
            .collect()
    }

    /// No message or label names a local the source does not write (`_t4`).
    fn no_temporaries(d: &[Diagnostic]) {
        let temp = |s: &str| s.contains("`_");
        assert!(
            d.iter()
                .all(|d| !temp(&d.message) && d.labels.iter().all(|l| !temp(&l.text))),
            "{d:?}"
        );
    }

    /// The comprehension's own `w` is the binder E413 labels, not the earlier loop's (#4134).
    #[test]
    fn e413_labels_the_comprehensions_own_binder() {
        let src = "def top_words(text: str, k: int) -> list[tuple[str, int]]:\n\
                   \x20   counts: dict[str, int] = {}\n\
                   \x20   for w in text.lower().split():\n\
                   \x20       counts[w] = (counts.get(w) else 0) + 1\n\
                   \x20   pairs = [(w, n) for w, n in counts.items()]\n\
                   \x20   return pairs[:k]\n";
        assert_eq!(
            e413(src),
            [((5, 15), vec![(5, 25)], vec!["w.copy()".to_owned()])]
        );
        no_temporaries(&diags(src));
    }

    /// Moving a destructured element binder is E413 at what the source wrote, never E401 on the
    /// elaborator's temporary (#4134).
    #[test]
    fn a_destructured_element_binder_is_a_view() {
        let comp = "def pairs(d: dict[str, int]) -> list[tuple[str, int]]:\n\
                    \x20   return [(w, n) for w, n in d.items()]\n";
        assert_eq!(
            e413(comp),
            [((2, 14), vec![(2, 24)], vec!["w.copy()".to_owned()])]
        );
        no_temporaries(&diags(comp));
        let looped = "def f(xs: list[tuple[str, int]]) -> list[str]:\n\
                      \x20   out: list[str] = []\n\
                      \x20   for w, n in xs:\n\
                      \x20       out.append(w)\n\
                      \x20   return out\n";
        assert_eq!(
            e413(looped),
            [((4, 20), vec![(3, 9)], vec!["w.copy()".to_owned()])]
        );
        let copied = "def pairs(d: dict[str, int]) -> list[tuple[str, int]]:\n\
                      \x20   return [(w.copy(), n) for w, n in d.items()]\n";
        assert!(diags(copied).is_empty(), "{:?}", diags(copied));
    }

    /// A `match` alias of a viewed element, and a guarded case's binders, view it too, whether
    /// or not the alias reuses the view's name (#4157 review).
    #[test]
    fn a_match_alias_or_guarded_binder_of_an_element_is_a_view() {
        let alias = "def f(xs: list[str]) -> list[str]:\n\
                     \x20   out: list[str] = []\n\
                     \x20   for w in xs:\n\
                     \x20       match w:\n\
                     \x20           case _ as w:\n\
                     \x20               out.append(w)\n\
                     \x20   return out\n";
        assert_eq!(e413(alias).len(), 1, "{:?}", diags(alias));
        let guarded = "def f(xs: list[tuple[str, int]], k: int) -> list[str]:\n\
                       \x20   out: list[str] = []\n\
                       \x20   for p in xs:\n\
                       \x20       match p:\n\
                       \x20           case (s, n) if n > k:\n\
                       \x20               out.append(s)\n\
                       \x20           case _:\n\
                       \x20               pass\n\
                       \x20   return out\n";
        assert_eq!(e413(guarded).len(), 1, "{:?}", diags(guarded));
    }

    /// A comment between `for` and the iterable never supplies the binder's label.
    #[test]
    fn a_comment_in_the_loop_header_is_not_the_binder() {
        let src = "def f(xs: list[str]) -> list[str]:\n\
                   \x20   out: list[str] = []\n\
                   \x20   for w in (  # for w\n\
                   \x20       xs\n\
                   \x20   ):\n\
                   \x20       out.append(w)\n\
                   \x20   return out\n";
        let found = e413(src);
        assert_eq!(found.len(), 1, "{:?}", diags(src));
        assert_eq!(found[0].1, vec![(3, 9)]);
    }

    /// A later binding of a name that viewed an element owns its value: moving it is no E413.
    #[test]
    fn a_rebound_name_is_not_the_view_it_hid() {
        let src = "def g(xs: list[str]) -> list[str]:\n\
                   \x20   for w in xs:\n\
                   \x20       pass\n\
                   \x20   out: list[str] = []\n\
                   \x20   w = \"a\" + \"b\"\n\
                   \x20   out.append(w)\n\
                   \x20   return out\n";
        assert!(e413(src).is_empty(), "{:?}", diags(src));
    }

    /// E401 on a part of an elaborator temporary names the call it holds and the part as the
    /// source writes it (#4134).
    #[test]
    fn e401_names_what_the_source_wrote() {
        let messages = |src: &str| -> Vec<String> {
            let d = diags(src);
            no_temporaries(&d);
            (d.into_iter())
                .filter(|d| d.code == "E401")
                .map(|d| d.message)
                .collect()
        };
        let pair = "def keys(d: dict[str, int]) -> list[str]:\n\
                    \x20   return [w for w, n in d.items()]\n";
        assert_eq!(
            messages(pair),
            ["`d.items()` is used after `w` was moved out of it"]
        );
        let field = "class P:\n    name: str\n    n: int\n\n\
                     def mk() -> list[P]:\n    return [P(name=\"a\" + \"b\", n=1)]\n\n\
                     def names() -> list[str]:\n    return [p.name for p in mk()]\n";
        assert_eq!(
            messages(field),
            ["`mk()` is used after `p.name` was moved out of it"]
        );
    }
}
