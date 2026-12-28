use super::*;

/// A spelling of `trivia` that `raised` did not consume: its item, and what it is with its path.
#[derive(Clone, Debug, PartialEq)]
pub struct Unused {
    pub item: String,
    pub what: String,
}

/// The spellings of `trivia` that `raised` did not consume.
pub fn unconsumed(trivia: &TriviaTable, raised: &Raised) -> Vec<Unused> {
    let consumed: HashSet<(&str, &[u32])> = raised
        .consumed
        .iter()
        .map(|(item, path)| (item.as_str(), path.as_slice()))
        .collect();
    trivia
        .entries()
        .filter_map(|(i, p, t)| {
            let used = consumed.contains(&(i, p));
            let what = match t {
                Trivia::Literal(_) if !used => format!("literal spelling at {i} {p:?}"),
                Trivia::Mark(mk) if !used => format!("{mk:?} at {i} {p:?}"),
                _ => return None,
            };
            Some(Unused {
                item: i.to_owned(),
                what,
            })
        })
        .chain(trivia.unplaced().iter().map(|u| {
            let what = match &u.trivia {
                Trivia::Literal(s) => format!("literal spelling {s}"),
                Trivia::Mark(mk) => format!("{mk:?}"),
                t => format!("{t:?}"),
            };
            Unused {
                item: u.item.clone(),
                what: format!("{what} for a {} at {} placed on no node", u.kind, u.at),
            }
        }))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unused_spellings_are_matched_by_item_and_path() {
        let mut trivia = TriviaTable::default();
        let mut consumed = Vec::new();
        for path in 0..512 {
            trivia.add("a", vec![path], Trivia::Literal("1".into()));
            consumed.push(("a".into(), vec![path]));
        }
        trivia.add("a", vec![512], Trivia::Mark(Mark::Parallel));
        trivia.add("b", vec![0], Trivia::Literal("1".into()));
        trivia.add("b", vec![0], Trivia::BlankLines(1));
        let raised = Raised {
            module: Module {
                header: vec![],
                attrs: vec![],
                doc: None,
                items: vec![],
                reexports: vec![],
            },
            consumed,
        };
        let unused = unconsumed(&trivia, &raised);
        assert_eq!(
            unused.iter().map(|u| u.what.as_str()).collect::<Vec<_>>(),
            ["Parallel at a [512]", "literal spelling at b [0]"]
        );
    }

    #[test]
    fn a_spelling_no_node_claimed_is_unused() {
        let mut trivia = TriviaTable::default();
        trivia.add_unplaced(yan_surface::Unplaced {
            item: "a".into(),
            trivia: Trivia::Mark(Mark::Parenthesized),
            kind: "Stmt".into(),
            at: "3:9-3:15".into(),
        });
        trivia.add_unplaced(yan_surface::Unplaced {
            item: "a".into(),
            trivia: Trivia::Literal("0x10".into()),
            kind: "Lit".into(),
            at: "4:12-4:16".into(),
        });
        let raised = Raised {
            module: Module {
                header: vec![],
                attrs: vec![],
                doc: None,
                items: vec![],
                reexports: vec![],
            },
            consumed: Vec::new(),
        };
        let unused = unconsumed(&trivia, &raised);
        assert_eq!(
            unused
                .iter()
                .map(|u| (u.item.as_str(), u.what.as_str()))
                .collect::<Vec<_>>(),
            [
                (
                    "a",
                    "Parenthesized for a Stmt at 3:9-3:15 placed on no node"
                ),
                (
                    "a",
                    "literal spelling 0x10 for a Lit at 4:12-4:16 placed on no node"
                ),
            ]
        );
        assert!(unconsumed(&trivia.bare(), &raised).is_empty());
    }
}
