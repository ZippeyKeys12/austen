use serde::{Deserialize, Serialize};

use crate::gen_dsl::lang::base_type::BaseType;
use crate::gen_dsl::lang::call_graph::CallGraph;
use crate::gen_dsl::lang::free_vars::bound_by_pattern;
use crate::gen_dsl::lang::index_term::{IndexTerm, Term};
use crate::gen_dsl::lang::sym::{Sym, SymMap, SymSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FunctionBody {
    Def(IndexTerm),
    RecDef(IndexTerm),
}

impl FunctionBody {
    pub fn term(&self) -> &IndexTerm {
        match self {
            FunctionBody::Def(it) | FunctionBody::RecDef(it) => it,
        }
    }

    pub fn is_recursive(&self) -> bool {
        matches!(self, FunctionBody::RecDef(_))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LogicalFunctionDef {
    pub name: Sym,
    #[serde(default)]
    pub args: Vec<(Sym, BaseType)>,
    pub return_bt: BaseType,
    #[serde(default)]
    pub body: Option<FunctionBody>,
}

impl LogicalFunctionDef {
    pub fn is_recursive(&self) -> bool {
        self.body.as_ref().is_some_and(FunctionBody::is_recursive)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum FunctionTableError {
    #[error(
        "logical function {name:?} is declared `Def` but its unfolding reaches itself \
         (mutually recursive group: {group:?})"
    )]
    CyclicDef { name: Sym, group: Vec<Sym> },
}

pub fn well_formed(functions: &[(Sym, LogicalFunctionDef)]) -> Result<(), FunctionTableError> {
    let edges = def_calls(functions);
    let calls = CallGraph::new(&edges);
    for (name, _) in functions {
        if let Some(group) = calls.recursive_component(name) {
            let mut group: Vec<Sym> = group.iter().map(|&member| member.clone()).collect();
            group.sort();
            return Err(FunctionTableError::CyclicDef {
                name: name.clone(),
                group,
            });
        }
    }
    Ok(())
}

pub fn unfoldable_defs(functions: &[(Sym, LogicalFunctionDef)]) -> SymSet {
    let edges = def_calls(functions);
    let calls = CallGraph::new(&edges);
    edges
        .keys()
        .filter(|name| !calls.is_recursive(name))
        .cloned()
        .collect()
}

pub(in crate::gen_dsl) fn binders(it: &IndexTerm) -> SymSet {
    let mut applied = SymSet::new();
    let mut bound = SymSet::new();
    scan_body(it, &mut applied, &mut bound);
    bound
}

fn scan_body(it: &IndexTerm, applied: &mut SymSet, bound: &mut SymSet) {
    match &it.term {
        Term::Const(_)
        | Term::Sym(_)
        | Term::SizeOf(_)
        | Term::OffsetOf(_, _)
        | Term::Nil(_)
        | Term::CnNone(_) => {}
        Term::Unop(_, a)
        | Term::NthTuple(_, a)
        | Term::StructMember(a, _)
        | Term::RecordMember(a, _)
        | Term::MemberShift(a, _, _)
        | Term::HasAllocId(a)
        | Term::Head(a)
        | Term::Tail(a)
        | Term::Representable(_, a)
        | Term::Good(_, a)
        | Term::WrapI(_, a)
        | Term::MapConst(_, a)
        | Term::Cast(_, a)
        | Term::CnSome(a)
        | Term::IsSome(a)
        | Term::GetOpt(a) => scan_body(a, applied, bound),
        Term::Binop(_, a, b)
        | Term::ArrayShift {
            base: a, index: b, ..
        }
        | Term::CopyAllocId { addr: a, loc: b }
        | Term::Cons(a, b)
        | Term::Aligned { t: a, align: b }
        | Term::MapGet(a, b)
        | Term::StructUpdate {
            target: a,
            value: b,
            ..
        }
        | Term::RecordUpdate {
            target: a,
            value: b,
            ..
        } => {
            scan_body(a, applied, bound);
            scan_body(b, applied, bound);
        }
        Term::Ite(a, b, c) | Term::MapSet(a, b, c) => {
            scan_body(a, applied, bound);
            scan_body(b, applied, bound);
            scan_body(c, applied, bound);
        }
        Term::Tuple(ts) => {
            for t in ts {
                scan_body(t, applied, bound);
            }
        }
        Term::Struct(_, ms) | Term::Record(ms) | Term::Constructor(_, ms) => {
            for (_, t) in ms {
                scan_body(t, applied, bound);
            }
        }
        Term::EachI {
            var: (s, _), body, ..
        }
        | Term::MapDef((s, _), body) => {
            bound.insert(s.clone());
            scan_body(body, applied, bound);
        }
        Term::Let((s, value), body) => {
            bound.insert(s.clone());
            scan_body(value, applied, bound);
            scan_body(body, applied, bound);
        }
        Term::Match(scrutinee, arms) => {
            scan_body(scrutinee, applied, bound);
            for (pattern, arm) in arms {
                bound_by_pattern(pattern, bound);
                scan_body(arm, applied, bound);
            }
        }
        Term::Apply(name, args) => {
            applied.insert(name.clone());
            for arg in args {
                scan_body(arg, applied, bound);
            }
        }
    }
}

fn def_calls(functions: &[(Sym, LogicalFunctionDef)]) -> SymMap<Vec<Sym>> {
    let mut bodies: SymMap<&IndexTerm> = SymMap::new();
    for (name, def) in functions {
        if let Some(FunctionBody::Def(body)) = &def.body {
            bodies.entry(name.clone()).or_insert(body);
        }
    }
    bodies
        .iter()
        .map(|(name, body)| {
            let mut applied = SymSet::new();
            let mut bound = SymSet::new();
            scan_body(body, &mut applied, &mut bound);
            applied.retain(|callee| bodies.contains_key(callee));
            (name.clone(), applied.into_iter().collect())
        })
        .collect()
}
