//! Names assigned by optimization passes. Reserve the input's identifiers before assigning
//! compiler bindings, so that the printed Core retains the same binding relationships.

use std::{collections::HashSet, sync::Arc};

use yan_core::ast::{Module, Name};

#[derive(Clone)]
pub(crate) struct Names {
    input: Arc<HashSet<Name>>,
    assigned: HashSet<Name>,
}

impl Names {
    pub(crate) fn new(m: &Module) -> Self {
        let text = yan_core::print(m);
        // Only generated identifiers need matching; over-reserving words in trivia is harmless.
        Self {
            input: Arc::new(
                text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    .map(str::to_owned)
                    .collect(),
            ),
            assigned: HashSet::new(),
        }
    }

    pub(crate) fn fresh(&mut self, stem: &str, from: usize) -> Name {
        for i in from.. {
            let name = format!("{stem}{i}");
            if !self.input.contains(&name) && self.assigned.insert(name.clone()) {
                return name;
            }
        }
        unreachable!("exhausted generated names")
    }
}
