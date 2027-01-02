//! The call graph of a program with each function's direct capability uses, the functions a
//! task starts in, and the closures over it. One representation for every check that walks
//! calls (E602, E318, E714).

use std::collections::{HashMap, HashSet};

/// How a caller reaches a callee.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Edge {
    Call,
    /// A tail transfer: the caller's frame is replaced (6.5).
    Become,
    /// Through a trait object, a bound or a function value: one of several possible bodies.
    Dyn,
    /// Into foreign code.
    Extern,
}

/// A capability a function takes: its parameter name and its type's name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cap {
    pub name: String,
    pub ty: String,
}

#[derive(Default)]
pub struct Graph {
    edges: HashMap<String, HashSet<(String, Edge)>>,
    uses: HashMap<String, Vec<Cap>>,
    /// Functions a task other than the caller's runs: called in a `par` branch, or by a closure
    /// passed to a `par` parameter (6.3, R393).
    task_roots: HashSet<String>,
}

impl Graph {
    /// Adds function `f`: a function of the module, an impl method keyed `Type.m` or a trait's
    /// default body keyed `Trait.m` (#2739). A key added twice, such as two impls for one type
    /// with a method of the same name, is one node with both bodies' edges and uses.
    pub fn add_fn(&mut self, f: &str, edges: HashSet<(String, Edge)>, uses: Vec<Cap>) {
        self.edges.entry(f.to_owned()).or_default().extend(edges);
        self.uses.entry(f.to_owned()).or_default().extend(uses);
    }

    /// The graph without its edges of kind `kind`.
    pub fn without(&self, kind: Edge) -> Graph {
        let mut out = Graph::default();
        for (f, to) in &self.edges {
            let kept = to.iter().filter(|(_, e)| *e != kind).cloned().collect();
            out.add_fn(f, kept, Vec::new());
        }
        out
    }

    /// `f` is called in a task started by `par`, or by a closure passed to a `par` parameter.
    pub fn add_task_root(&mut self, f: &str) {
        self.task_roots.insert(f.to_owned());
    }

    /// The functions that run in a task started by `par`: the task roots and every function they
    /// reach, transitively (R393).
    pub fn in_tasks(&self) -> HashSet<&str> {
        self.reachable(self.task_roots.iter().map(String::as_str))
    }

    /// Does a path through the graph lead from `f` back to `f`? `skip` edge kinds are not
    /// followed.
    pub fn recursive(&self, f: &str, skip: &[Edge]) -> bool {
        self.walk(self.next(f, skip), Some(f), skip).1
    }

    /// `roots` and every function they reach, transitively.
    pub fn reachable<'a>(&'a self, roots: impl IntoIterator<Item = &'a str>) -> HashSet<&'a str> {
        self.walk(roots, None, &[]).0
    }

    /// The functions among `roots` and their callees with a capability satisfying `pred`, in name
    /// order.
    pub fn users<'a>(
        &'a self,
        roots: impl IntoIterator<Item = &'a str>,
        pred: impl Fn(&Cap) -> bool,
    ) -> Vec<&'a str> {
        let mut out: Vec<&str> = self
            .reachable(roots)
            .into_iter()
            .filter(|k| self.uses.get(*k).is_some_and(|u| u.iter().any(&pred)))
            .collect();
        out.sort_unstable();
        out
    }

    fn next<'a>(&'a self, f: &str, skip: &'a [Edge]) -> impl Iterator<Item = &'a str> + 'a {
        self.edges
            .get(f)
            .into_iter()
            .flatten()
            .filter(|(_, k)| !skip.contains(k))
            .map(|(g, _)| g.as_str())
    }

    fn walk<'a>(
        &'a self,
        start: impl IntoIterator<Item = &'a str>,
        target: Option<&str>,
        skip: &'a [Edge],
    ) -> (HashSet<&'a str>, bool) {
        let mut seen = HashSet::new();
        let mut stack: Vec<&str> = start.into_iter().collect();
        while let Some(g) = stack.pop() {
            if target == Some(g) {
                return (seen, true);
            }
            if seen.insert(g) {
                stack.extend(self.next(g, skip));
            }
        }
        (seen, false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type Fns<'a> = &'a [(&'a str, &'a [(&'a str, Edge)], &'a [&'a str])];

    fn graph(fns: Fns) -> Graph {
        let mut g = Graph::default();
        for (f, es, caps) in fns {
            let edges = es.iter().map(|(c, k)| ((*c).to_owned(), *k)).collect();
            let uses = caps
                .iter()
                .map(|c| Cap {
                    name: (*c).to_owned(),
                    ty: (*c).to_owned(),
                })
                .collect();
            g.add_fn(f, edges, uses);
        }
        g
    }

    #[test]
    fn a_cycle_is_recursive_unless_its_edge_is_skipped() {
        let g = graph(&[
            ("a", &[("b", Edge::Call)], &[]),
            ("b", &[("a", Edge::Become)], &[]),
        ]);
        assert!(g.recursive("a", &[]));
        assert!(!g.recursive("a", &[Edge::Become]));
    }

    #[test]
    fn users_follow_calls_from_the_roots_only() {
        let g = graph(&[
            ("main", &[("mid", Edge::Call)], &[]),
            ("mid", &[("leaf", Edge::Dyn)], &["io"]),
            ("leaf", &[], &["io"]),
            ("other", &[], &["io"]),
        ]);
        assert_eq!(g.users(["main"], |c| c.name == "io"), ["leaf", "mid"]);
    }

    #[test]
    fn a_key_added_twice_is_one_node_with_both_bodies_edges() {
        let mut g = graph(&[
            ("W.m", &[("a", Edge::Call)], &[]),
            ("W.m", &[("b", Edge::Call)], &["io"]),
            ("a", &[], &[]),
            ("b", &[], &[]),
        ]);
        g.add_task_root("W.m");
        let mut got: Vec<_> = g.in_tasks().into_iter().collect();
        got.sort_unstable();
        assert_eq!(got, ["W.m", "a", "b"]);
        assert_eq!(g.users(["W.m"], |c| c.name == "io"), ["W.m"]);
    }

    #[test]
    fn a_function_runs_in_a_task_when_a_task_root_reaches_it() {
        let mut g = graph(&[
            (
                "main",
                &[("spawned", Edge::Call), ("direct", Edge::Call)],
                &[],
            ),
            ("spawned", &[("mid", Edge::Call)], &[]),
            ("mid", &[("leaf", Edge::Dyn)], &[]),
            ("leaf", &[], &[]),
            ("direct", &[], &[]),
        ]);
        assert!(g.in_tasks().is_empty());
        g.add_task_root("spawned");
        let mut got: Vec<_> = g.in_tasks().into_iter().collect();
        got.sort_unstable();
        assert_eq!(got, ["leaf", "mid", "spawned"]);
    }
}
