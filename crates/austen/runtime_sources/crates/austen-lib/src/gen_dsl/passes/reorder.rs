use std::collections::{BTreeMap, BTreeSet};

use petgraph::Direction::Incoming;
use petgraph::algo::{DfsSpace, has_path_connecting};
use petgraph::graph::{DiGraph, NodeIndex};
use petgraph::visit::Visitable;

use crate::gen_dsl::lang::gen_term::{GenTerm, GenTermKind};
use crate::gen_dsl::lang::index_term::{BinOp, IndexTerm, Term};
use crate::gen_dsl::lang::logical_constraint::LogicalConstraint;
use crate::gen_dsl::lang::sctype::Sctype;
use crate::gen_dsl::lang::sym::{Sym, SymSet};
use crate::gen_dsl::passes::TransformError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Stmt {
    Asgn {
        addr: IndexTerm,
        ct: Sctype,
        value: IndexTerm,
    },
    LetStar {
        var: Sym,
        value: GenTerm,
    },
    WriteChoice {
        label: crate::gen_dsl::Label,
        value: IndexTerm,
    },
    Assert(LogicalConstraint),
}

pub(super) fn stmts_of(mut gt: GenTerm) -> (Vec<Stmt>, GenTerm) {
    let mut stmts = Vec::new();
    loop {
        let (term, bt) = gt.into_parts();
        gt = match term {
            GenTermKind::Asgn {
                addr,
                ct,
                value,
                rest,
            } => {
                stmts.push(Stmt::Asgn { addr, ct, value });
                *rest
            }
            GenTermKind::LetStar { var, value, rest } => {
                stmts.push(Stmt::LetStar { var, value: *value });
                *rest
            }
            GenTermKind::WriteChoice { label, value, rest } => {
                stmts.push(Stmt::WriteChoice { label, value });
                *rest
            }
            GenTermKind::Assert { constraint, rest } => {
                stmts.push(Stmt::Assert(constraint));
                *rest
            }
            term @ (GenTermKind::Arbitrary
            | GenTermKind::Call { .. }
            | GenTermKind::Return(_)
            | GenTermKind::Ite { .. }
            | GenTermKind::Map { .. }
            | GenTermKind::Scope { .. }) => return (stmts, GenTerm::from_parts(term, bt)),
        };
    }
}

pub(super) fn rebuild(stmts: Vec<Stmt>, last: GenTerm) -> GenTerm {
    stmts.into_iter().rev().fold(last, |rest, stmt| match stmt {
        Stmt::Asgn { addr, ct, value } => GenTerm::asgn(addr, ct, value, rest),
        Stmt::LetStar { var, value } => GenTerm::let_star((var, value), rest),
        Stmt::WriteChoice { label, value } => GenTerm::write_choice(label, value, rest),
        Stmt::Assert(constraint) => GenTerm::assert(constraint, rest),
    })
}

type SymbolGraph = DiGraph<Sym, ()>;

#[derive(Default)]
struct SpineDependencies {
    graph: SymbolGraph,
    by_number: BTreeMap<u64, NodeIndex>,
    search: DfsSpace<NodeIndex, <SymbolGraph as Visitable>::Map>,
}

impl SpineDependencies {
    fn ensure_vertex(&mut self, sym: &Sym) -> NodeIndex {
        *self
            .by_number
            .entry(sym.num)
            .or_insert_with(|| self.graph.add_node(sym.clone()))
    }

    fn require_before(&mut self, before: &Sym, after: &Sym) {
        let before = self.ensure_vertex(before);
        let after = self.ensure_vertex(after);
        self.graph.update_edge(before, after, ());
    }

    fn prefer_before(&mut self, before: &Sym, after: &Sym) {
        if before == after {
            return;
        }
        let before = self.ensure_vertex(before);
        let after = self.ensure_vertex(after);
        if !has_path_connecting(&self.graph, after, before, Some(&mut self.search)) {
            self.graph.update_edge(before, after, ());
        }
    }

    fn topo_sort(&self) -> Result<Vec<Sym>, Sym> {
        let mut indegree: Vec<_> = self
            .graph
            .node_indices()
            .map(|n| self.graph.neighbors_directed(n, Incoming).count())
            .collect();
        let mut ready: BTreeSet<_> = self
            .graph
            .externals(Incoming)
            .map(|n| (self.graph[n].num, n))
            .collect();
        let mut order = Vec::with_capacity(self.graph.node_count());
        while let Some((_, next)) = ready.pop_first() {
            order.push(self.graph[next].clone());
            for after in self.graph.neighbors(next) {
                let degree = &mut indegree[after.index()];
                *degree -= 1;
                if *degree == 0 {
                    ready.insert((self.graph[after].num, after));
                }
            }
        }
        if order.len() == self.graph.node_count() {
            return Ok(order);
        }
        let blocked = self
            .by_number
            .values()
            .find(|n| indegree[n.index()] > 0)
            .expect("a cyclic spine has a blocked symbol");
        Err(self.graph[*blocked].clone())
    }
}

fn collect_dependencies(iargs: &SymSet, stmts: &[Stmt], deps: &mut SpineDependencies) {
    for stmt in stmts {
        let Stmt::LetStar { var, value } = stmt else {
            continue;
        };
        deps.ensure_vertex(var);
        for read in value.free_vars() {
            if !iargs.contains(&read) {
                deps.require_before(&read, var);
            }
        }
    }
}

fn eq_target(side: &IndexTerm) -> Option<&Sym> {
    match &side.term {
        Term::Sym(x) => Some(x),
        Term::Cast(_, inner) => match &inner.term {
            Term::Sym(x) => Some(x),
            _ => None,
        },
        _ => None,
    }
}

fn consider_equalities(iargs: &SymSet, stmts: &[Stmt], deps: &mut SpineDependencies) {
    for stmt in stmts {
        match stmt {
            Stmt::LetStar { var, .. } => {
                deps.ensure_vertex(var);
            }
            Stmt::Assert(LogicalConstraint::T(it)) => {
                let Term::Binop(BinOp::Eq, lhs, rhs) = &it.term else {
                    continue;
                };
                let (x, expr) = match eq_target(lhs) {
                    Some(x) if !rhs.free_vars().contains(x) => (x, &**rhs),
                    _ => match eq_target(rhs) {
                        Some(x) if !lhs.free_vars().contains(x) => (x, &**lhs),
                        _ => continue,
                    },
                };
                for read in expr.free_vars() {
                    if iargs.contains(&read) || read == *x {
                        continue;
                    }
                    deps.prefer_before(&read, x);
                }
            }
            Stmt::Assert(LogicalConstraint::Forall { .. })
            | Stmt::Asgn { .. }
            | Stmt::WriteChoice { .. } => {}
        }
    }
}

fn contains_call(gt: &GenTerm) -> bool {
    gt.pre_order()
        .any(|node| matches!(node.term, GenTermKind::Call { .. }))
}

fn consider_constrained_calls(from_calls: &SymSet, stmts: &[Stmt], deps: &mut SpineDependencies) {
    let Some((first, rest)) = stmts.split_first() else {
        return;
    };
    match first {
        Stmt::LetStar { var, value } if contains_call(value) => {
            let mut grown = from_calls.clone();
            grown.insert(var.clone());
            consider_constrained_calls(&grown, rest, deps);
        }
        Stmt::LetStar { .. } | Stmt::Asgn { .. } | Stmt::WriteChoice { .. } => {
            consider_constrained_calls(from_calls, rest, deps)
        }
        Stmt::Assert(lc) => {
            consider_constrained_calls(from_calls, rest, deps);
            let reads: SymSet = lc.free_vars_bts().into_keys().collect();
            for constrained in reads.difference(from_calls) {
                for from_call in reads.intersection(from_calls) {
                    deps.prefer_before(from_call, constrained);
                }
            }
        }
    }
}

fn consider_original_ordering(stmts: &[Stmt], deps: &mut SpineDependencies) {
    let mut defined = SymSet::new();
    for stmt in stmts {
        let Stmt::LetStar { var, .. } = stmt else {
            continue;
        };
        for earlier in &defined {
            deps.prefer_before(earlier, var);
        }
        defined.insert(var.clone());
    }
}

fn variable_ordering(iargs: &SymSet, stmts: &[Stmt]) -> Result<Vec<Sym>, TransformError> {
    let mut deps = SpineDependencies::default();
    collect_dependencies(iargs, stmts, &mut deps);
    consider_equalities(iargs, stmts, &mut deps);
    consider_constrained_calls(&SymSet::new(), stmts, &mut deps);
    consider_original_ordering(stmts, &mut deps);
    deps.topo_sort()
        .map_err(|sym| TransformError::CyclicSpineDependency { sym })
}

pub(super) fn stmt_reads(stmt: &Stmt) -> SymSet {
    match stmt {
        Stmt::Asgn { addr, value, .. } => {
            let mut reads = addr.free_vars();
            reads.extend(value.free_vars());
            reads
        }
        Stmt::Assert(lc) => lc.free_vars(),
        Stmt::LetStar { value, .. } => value.free_vars(),
        Stmt::WriteChoice { value, .. } => value.free_vars(),
    }
}

pub(super) fn stmt_binds(stmt: &Stmt) -> Option<&Sym> {
    match stmt {
        Stmt::LetStar { var, .. } => Some(var),
        _ => None,
    }
}

fn pointer_order_operands(constraint: &LogicalConstraint) -> Option<(&Sym, &Sym)> {
    let LogicalConstraint::T(term) = constraint else {
        return None;
    };
    let Term::Binop(BinOp::LtPointer | BinOp::LePointer, lhs, rhs) = &term.term else {
        return None;
    };
    Some((lhs.as_sym()?, rhs.as_sym()?))
}

fn stmt_ready(stmt: &Stmt, vars: &SymSet) -> bool {
    !matches!(stmt, Stmt::LetStar { .. }) && stmt_reads(stmt).is_subset(vars)
}

enum Placement {
    Now,
    AfterClaims,
    Pending,
}

fn drain_schedulable(stmts: Vec<Stmt>, vars: &SymSet, out: &mut Vec<Stmt>) -> Vec<Stmt> {
    let ready: Vec<bool> = stmts.iter().map(|stmt| stmt_ready(stmt, vars)).collect();
    let mut claimed = BTreeSet::new();
    let mut blocked = BTreeSet::new();
    for (stmt, &ready) in stmts.iter().zip(&ready) {
        if let Stmt::Asgn { addr, .. } = stmt
            && let Some(pointer) = addr.as_sym()
        {
            claimed.insert(pointer);
            if !ready {
                blocked.insert(pointer);
            }
        }
    }
    let placements: Vec<Placement> = stmts
        .iter()
        .zip(&ready)
        .map(|(stmt, &ready)| {
            let operands = match stmt {
                Stmt::Assert(lc) => pointer_order_operands(lc),
                _ => None,
            };
            match operands {
                _ if !ready => Placement::Pending,
                Some((l, r)) if blocked.contains(l) || blocked.contains(r) => Placement::Pending,
                Some((l, r)) if claimed.contains(l) || claimed.contains(r) => {
                    Placement::AfterClaims
                }
                _ => Placement::Now,
            }
        })
        .collect();

    let mut pending = Vec::new();
    let mut after_claims = Vec::new();
    for (stmt, placement) in stmts.into_iter().zip(placements) {
        match placement {
            Placement::Now => out.push(stmt),
            Placement::AfterClaims => after_claims.push(stmt),
            Placement::Pending => pending.push(stmt),
        }
    }
    out.extend(after_claims);
    pending
}

fn statement_ordering(iargs: &SymSet, stmts: Vec<Stmt>) -> Result<Vec<Stmt>, TransformError> {
    let syms = variable_ordering(iargs, &stmts)?;
    let mut vars = iargs.clone();
    let mut out = Vec::with_capacity(stmts.len());
    let mut remaining = stmts;
    for sym in syms {
        remaining = drain_schedulable(remaining, &vars, &mut out);
        remaining = remaining
            .into_iter()
            .filter_map(|stmt| {
                let binds_sym = matches!(&stmt, Stmt::LetStar { var, .. } if *var == sym);
                if binds_sym {
                    out.push(stmt);
                    None
                } else {
                    Some(stmt)
                }
            })
            .collect();
        vars.insert(sym);
    }
    remaining = drain_schedulable(remaining, &vars, &mut out);
    if !remaining.is_empty() {
        let mut unbound = SymSet::new();
        for stmt in &remaining {
            unbound.extend(stmt_reads(stmt).difference(&vars).cloned());
        }
        return Err(TransformError::UnschedulableStatements {
            syms: unbound.into_iter().collect(),
        });
    }
    Ok(out)
}

pub fn reorder(iargs: &SymSet, term: GenTerm) -> Result<GenTerm, TransformError> {
    let (stmts, last) = stmts_of(term);
    let stmts = statement_ordering(iargs, stmts)?;
    walk_reordered(iargs, rebuild(stmts, last))
}

fn walk_reordered(iargs: &SymSet, gt: GenTerm) -> Result<GenTerm, TransformError> {
    let (term, bt) = gt.into_parts();
    Ok(match term {
        term @ (GenTermKind::Arbitrary | GenTermKind::Call { .. } | GenTermKind::Return(_)) => {
            GenTerm::from_parts(term, bt)
        }
        GenTermKind::WriteChoice { label, value, rest } => {
            GenTerm::write_choice(label, value, walk_reordered(iargs, *rest)?)
        }
        GenTermKind::Asgn {
            addr,
            ct,
            value,
            rest,
        } => GenTerm::asgn(addr, ct, value, walk_reordered(iargs, *rest)?),
        GenTermKind::Assert { constraint, rest } => {
            GenTerm::assert(constraint, walk_reordered(iargs, *rest)?)
        }
        GenTermKind::LetStar { var, value, rest } => {
            let mut inner = iargs.clone();
            inner.insert(var.clone());
            GenTerm::let_star(
                (var, reorder(&inner, *value)?),
                walk_reordered(&inner, *rest)?,
            )
        }
        GenTermKind::Ite { cond, then_, else_ } => {
            let then_ = reorder(iargs, *then_)?;
            let else_ = reorder(iargs, *else_)?;
            GenTerm::rebuild_ite(cond, then_, else_)
        }
        GenTermKind::Map {
            var,
            var_bt,
            perm,
            body,
        } => {
            let mut inner = iargs.clone();
            inner.insert(var.clone());
            GenTerm::map((var, var_bt, perm), reorder(&inner, *body)?)
        }
        GenTermKind::Scope { name, body } => GenTerm::scope(name, reorder(iargs, *body)?),
    })
}
