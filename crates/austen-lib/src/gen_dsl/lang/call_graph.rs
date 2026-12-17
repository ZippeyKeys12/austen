use std::collections::BTreeMap;

use petgraph::algo::kosaraju_scc;
use petgraph::graphmap::DiGraphMap;

use super::sym::{Sym, SymMap};

pub(crate) struct CallGraph<'a> {
    components: Vec<Vec<&'a Sym>>,
    recursive_component: BTreeMap<&'a Sym, usize>,
}

impl<'a> CallGraph<'a> {
    pub(crate) fn new<C>(successors: &'a SymMap<C>) -> Self
    where
        &'a C: IntoIterator<Item = &'a Sym>,
    {
        let mut edges = DiGraphMap::<&Sym, ()>::new();
        for (caller, callees) in successors {
            edges.add_node(caller);
            for callee in callees {
                edges.add_edge(caller, callee, ());
            }
        }

        let components = kosaraju_scc(&edges);
        let mut recursive_component = BTreeMap::new();
        for (id, members) in components.iter().enumerate() {
            if members.len() > 1 || edges.contains_edge(members[0], members[0]) {
                recursive_component.extend(members.iter().map(|&name| (name, id)));
            }
        }
        Self {
            components,
            recursive_component,
        }
    }

    pub(crate) fn is_recursive(&self, name: &Sym) -> bool {
        self.recursive_component.contains_key(name)
    }

    pub(crate) fn recursive_names(&self) -> impl Iterator<Item = &'a Sym> + '_ {
        self.recursive_component.keys().copied()
    }

    pub(crate) fn recursive_component(&self, name: &Sym) -> Option<&[&'a Sym]> {
        self.recursive_component
            .get(name)
            .map(|&id| self.components[id].as_slice())
    }

    pub(crate) fn is_recursive_call(&self, caller: &Sym, callee: &Sym) -> bool {
        self.recursive_component
            .get(caller)
            .is_some_and(|id| self.recursive_component.get(callee) == Some(id))
    }

    pub(crate) fn callee_first_components(&self) -> impl Iterator<Item = &[&'a Sym]> {
        self.components.iter().map(Vec::as_slice)
    }
}
