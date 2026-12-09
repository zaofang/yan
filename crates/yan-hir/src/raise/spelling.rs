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
}
