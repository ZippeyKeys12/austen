use std::fmt;

use crate::gen_dsl::choice::interp::GenFailure;
use crate::gen_dsl::choice::translate::{
    MapDomainError, bounds_span, check_choice_type, choice_bits, limit_map_span,
    symbolic_map_domain,
};
use crate::gen_dsl::lang::base_type::{BaseType, Sign};
use crate::gen_dsl::lang::eval::{CertainDeclines, Evaluator, Unsupported};
use crate::gen_dsl::lang::gen_def::GenDef;
use crate::gen_dsl::lang::gen_module::GenModule;
use crate::gen_dsl::lang::gen_term::{GenTerm, GenTermKind, ScopeName};
use crate::gen_dsl::lang::index_term::{Const, IndexTerm, Term};
use crate::gen_dsl::lang::logical_constraint::LogicalConstraint;
use crate::gen_dsl::lang::sctype::Sctype;
use crate::gen_dsl::lang::struct_def::StructDef;
use crate::gen_dsl::lang::sym::{Sym, SymMap, SymSet};

use super::TransformError;
use super::branch_pruning::{failed, ite_from_arms};
use super::destruct_arbitrary::{base_type_of, struct_members};

stable_tokens! {
    pub enum BlockedSite {
        DrawType => "draw-type",
        Assert => "assert",
        ForallDomain => "forall-domain",
        ChoiceWrite => "choice-write",
        ChoiceType => "choice-type",
        IteCondition => "ite-condition",
        CallArgument => "call-argument",
        CallSignature => "call-signature",
        MapDomain => "map-domain",
        ScopeIndex => "scope-index",
        ReturnValue => "return-value",
        AsgnAddress => "asgn-address",
        AsgnValue => "asgn-value",
        AsgnType => "asgn-type",
    }
    no serde;
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BlockReason {
    Evaluation(Unsupported),
    Structural(GenFailure),
    Aggregate(TransformError),
    Domain(MapDomainError),
}

impl BlockReason {
    pub fn token(&self) -> &'static str {
        match self {
            Self::Evaluation(unsupported) => unsupported.token(),
            Self::Structural(GenFailure::UnsizedCtype { .. }) => "unsized-ctype",
            Self::Structural(GenFailure::UnsupportedBaseType { .. }) => "unsupported-base-type",
            Self::Structural(GenFailure::UnrepresentableWidth { .. }) => "unrepresentable-width",
            Self::Structural(GenFailure::UnknownGenerator { .. }) => "unknown-generator",
            Self::Structural(GenFailure::CallArityMismatch { .. }) => "generator-arity",
            Self::Structural(GenFailure::UnsupportedMapDomain) => "unsupported-map-domain",
            Self::Structural(GenFailure::Default(_)) => "undrawable-default",
            Self::Structural(_) => "structural-error",
            Self::Aggregate(_) => "unsupported-aggregate",
            Self::Domain(MapDomainError::Unsupported) => "unsupported-map-domain",
            Self::Domain(MapDomainError::Unevaluatable) => "unevaluatable-map-bound",
            Self::Domain(MapDomainError::TooLarge { .. }) => "map-domain-too-large",
        }
    }

    pub fn is_error(&self) -> bool {
        !matches!(self, Self::Evaluation(_))
    }
}

impl From<Unsupported> for BlockReason {
    fn from(unsupported: Unsupported) -> Self {
        match unsupported {
            Unsupported::UndrawableDefault(error) => Self::Structural(error.into()),
            unsupported => Self::Evaluation(unsupported),
        }
    }
}

impl fmt::Display for BlockReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Evaluation(unsupported) => fmt::Display::fmt(unsupported, f),
            Self::Structural(error) => fmt::Display::fmt(error, f),
            Self::Aggregate(error) => fmt::Display::fmt(error, f),
            Self::Domain(MapDomainError::Unsupported) => {
                f.write_str("permission has no recognized finite range")
            }
            Self::Domain(MapDomainError::Unevaluatable) => {
                f.write_str("range endpoints do not form a representable span")
            }
            Self::Domain(MapDomainError::TooLarge { lo, hi }) => {
                write!(f, "map domain {lo}..{hi} exceeds the iteration limit")
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Blocker {
    pub generator: Sym,
    pub site: BlockedSite,
    pub reason: BlockReason,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnsupportedPath {
    Branch {
        generator: Sym,
        condition: IndexTerm,
        when: bool,
        blocker: Blocker,
    },
    Generator {
        generator: Sym,
        blocker: Blocker,
    },
}

impl UnsupportedPath {
    pub fn generator(&self) -> &Sym {
        match self {
            Self::Branch { generator, .. } | Self::Generator { generator, .. } => generator,
        }
    }

    pub fn blocked_generator(&self) -> Option<&Sym> {
        match self {
            Self::Generator { generator, .. } => Some(generator),
            Self::Branch { .. } => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Flow {
    Blocked(Blocker),
    Open { absent: Option<Unsupported> },
}

impl Flow {
    const OPEN: Flow = Flow::Open { absent: None };

    fn rank(&self) -> u8 {
        match self {
            Flow::Open { absent: None } => 0,
            Flow::Open { absent: Some(_) } => 1,
            Flow::Blocked(_) => 2,
        }
    }
}

struct Walk<'a> {
    declines: &'a CertainDeclines<'a>,
    structs: &'a [(Sym, StructDef)],
    arities: &'a SymMap<usize>,
    summaries: &'a SymMap<Flow>,
    generator: &'a Sym,
    unstable: &'a SymSet,
    absent: SymMap<Unsupported>,
    journal: Vec<Sym>,
    found: Vec<UnsupportedPath>,
    folded_literal: bool,
}

impl<'a> Walk<'a> {
    fn new(
        declines: &'a CertainDeclines<'a>,
        structs: &'a [(Sym, StructDef)],
        arities: &'a SymMap<usize>,
        summaries: &'a SymMap<Flow>,
        generator: &'a Sym,
        unstable: &'a SymSet,
    ) -> Self {
        Self {
            declines,
            structs,
            arities,
            summaries,
            generator,
            unstable,
            absent: SymMap::new(),
            journal: Vec::new(),
            found: Vec::new(),
            folded_literal: false,
        }
    }

    fn declines(&self, it: &IndexTerm) -> Option<Unsupported> {
        self.declines.certain(it, &self.absent)
    }

    fn draw_type(&self, bt: &BaseType) -> Result<(), BlockReason> {
        match bt {
            BaseType::Struct(tag) => {
                self.aggregate_type(&Sctype::Struct(tag.clone()), true, &mut SymSet::new())
            }
            BaseType::Bits(Sign::Signed, bits @ 127..) => {
                Err(BlockReason::Structural(GenFailure::UnrepresentableWidth {
                    bits: *bits,
                }))
            }
            _ => choice_bits(bt).map(drop).map_err(BlockReason::Structural),
        }
    }

    fn aggregate_type(
        &self,
        ct: &Sctype,
        drawing: bool,
        active: &mut SymSet,
    ) -> Result<(), BlockReason> {
        match ct {
            Sctype::Struct(tag) => {
                let members = struct_members(tag, self.structs).map_err(BlockReason::Aggregate)?;
                if !active.insert(tag.clone()) {
                    return Err(BlockReason::Structural(GenFailure::UnsizedCtype {
                        ct: ct.clone(),
                    }));
                }
                for (_, member) in members {
                    self.aggregate_type(member, drawing, active)?;
                }
                active.remove(tag);
                Ok(())
            }
            Sctype::Array(_, None) => Err(BlockReason::Aggregate(TransformError::UnsizedArray)),
            Sctype::Array(_, Some(0)) if !drawing => Ok(()),
            Sctype::Array(elem, Some(_)) => self.aggregate_type(elem, drawing, active),
            _ => {
                let bt = base_type_of(ct).map_err(BlockReason::Aggregate)?;
                if drawing {
                    self.draw_type(&bt)
                } else {
                    check_choice_type(&bt).map_err(BlockReason::Structural)
                }
            }
        }
    }

    fn range(
        &self,
        permission: &IndexTerm,
        var: &Sym,
        bt: &BaseType,
        map: bool,
    ) -> Result<bool, BlockReason> {
        let domain = symbolic_map_domain(permission, var, bt).map_err(|error| match error {
            MapDomainError::Unsupported if map => {
                BlockReason::Structural(GenFailure::UnsupportedMapDomain)
            }
            error => BlockReason::Domain(error),
        })?;
        let endpoints = [&domain.bounds.lower, &domain.bounds.upper];
        if let Some(cause) = endpoints
            .iter()
            .find_map(|endpoint| self.declines(endpoint))
        {
            return Err(cause.into());
        }
        if endpoints
            .iter()
            .any(|endpoint| !matches!(endpoint.term, Term::Const(Const::Z(_) | Const::Bits(_, _))))
        {
            return Ok(false);
        }
        let mut span = bounds_span(
            &domain.bounds,
            domain.exact.then_some(bt),
            &SymMap::new(),
            &Evaluator::empty(),
        )
        .map_err(BlockReason::Domain)?;
        if map {
            span = limit_map_span(span).map_err(BlockReason::Domain)?;
        }
        Ok(domain.exact && !span.is_empty())
    }

    fn blocked(&self, site: BlockedSite, reason: BlockReason) -> (Flow, Option<GenTerm>) {
        (
            Flow::Blocked(Blocker {
                generator: self.generator.clone(),
                site,
                reason,
            }),
            None,
        )
    }

    fn bind(&mut self, var: &Sym, absent: Option<Unsupported>) {
        if let Some(cause) = absent.filter(|_| !self.unstable.contains(var)) {
            let earlier = self.absent.insert(var.clone(), cause);
            debug_assert!(earlier.is_none(), "a stable binder is bound once");
            self.journal.push(var.clone());
        }
    }

    fn visit<const BUILD: bool>(&mut self, term: &GenTerm) -> (Flow, Option<GenTerm>) {
        let journal = self.journal.len();
        let found = self.found.len();
        let (flow, rebuilt) = self.descend::<BUILD>(term);
        for var in self.journal.drain(journal..) {
            self.absent.remove(&var);
        }
        if matches!(flow, Flow::Blocked(_)) {
            self.found.truncate(found);
            return (flow, None);
        }
        (flow, rebuilt)
    }

    fn discard_dead_arm(&mut self, dead: &GenTerm) -> bool {
        let found = self.found.len();
        let already_folded = std::mem::take(&mut self.folded_literal);
        let (dead_flow, _) = self.visit::<false>(dead);
        let prune = matches!(dead_flow, Flow::Blocked(_))
            || self.found.len() > found
            || self.folded_literal;
        self.found.truncate(found);
        self.folded_literal = already_folded || prune;
        prune
    }

    fn descend<const BUILD: bool>(&mut self, term: &GenTerm) -> (Flow, Option<GenTerm>) {
        let rebuild = |kind| GenTerm::from_parts(kind, term.bt.clone());
        match &term.term {
            GenTermKind::Arbitrary => match self.draw_type(&term.bt) {
                Err(reason) => self.blocked(BlockedSite::DrawType, reason),
                Ok(()) => (Flow::OPEN, BUILD.then(|| term.clone())),
            },
            GenTermKind::Return(value) => {
                if let Some(error) = self.declines.certain_default_error(value) {
                    return self.blocked(
                        BlockedSite::ReturnValue,
                        BlockReason::Structural(error.into()),
                    );
                }
                (
                    Flow::Open {
                        absent: self.declines(value),
                    },
                    BUILD.then(|| term.clone()),
                )
            }
            GenTermKind::WriteChoice { label, value, rest } => {
                let carrier = match &value.bt {
                    BaseType::Struct(tag) => {
                        self.aggregate_type(&Sctype::Struct(tag.clone()), false, &mut SymSet::new())
                    }
                    bt => check_choice_type(bt).map_err(BlockReason::Structural),
                };
                if let Err(reason) = carrier {
                    return self.blocked(BlockedSite::ChoiceType, reason);
                }
                if let Some(cause) = self.declines(value) {
                    return self.blocked(BlockedSite::ChoiceWrite, cause.into());
                }
                let (flow, rest) = self.visit::<BUILD>(rest);
                let rebuilt = rest.map(|rest| {
                    rebuild(GenTermKind::WriteChoice {
                        label: *label,
                        value: value.clone(),
                        rest: Box::new(rest),
                    })
                });
                (flow, rebuilt)
            }
            GenTermKind::Assert { constraint, rest } => {
                match constraint {
                    LogicalConstraint::T(condition) => {
                        if let Some(cause) = self.declines(condition) {
                            return self.blocked(BlockedSite::Assert, cause.into());
                        }
                    }
                    LogicalConstraint::Forall {
                        var: (var, bt),
                        permission,
                        body,
                    } => match self.range(permission, var, bt, false) {
                        Err(reason) => return self.blocked(BlockedSite::ForallDomain, reason),
                        Ok(true) => {
                            if let Some(cause) =
                                self.declines.certain_under(body, &self.absent, var)
                            {
                                return self.blocked(BlockedSite::Assert, cause.into());
                            }
                        }
                        Ok(false) => {}
                    },
                }
                let (flow, rest) = self.visit::<BUILD>(rest);
                let rebuilt = rest.map(|rest| {
                    rebuild(GenTermKind::Assert {
                        constraint: constraint.clone(),
                        rest: Box::new(rest),
                    })
                });
                (flow, rebuilt)
            }
            GenTermKind::Asgn {
                addr,
                ct,
                value,
                rest,
            } => {
                if ct.byte_size_in(self.structs).is_none() {
                    return self.blocked(
                        BlockedSite::AsgnType,
                        BlockReason::Structural(GenFailure::UnsizedCtype { ct: ct.clone() }),
                    );
                }
                if let Some(cause) = self.declines(addr) {
                    return self.blocked(BlockedSite::AsgnAddress, cause.into());
                }
                if let Some(cause) = self.declines(value) {
                    return self.blocked(BlockedSite::AsgnValue, cause.into());
                }
                let (flow, rest) = self.visit::<BUILD>(rest);
                let rebuilt = rest.map(|rest| {
                    rebuild(GenTermKind::Asgn {
                        addr: addr.clone(),
                        ct: ct.clone(),
                        value: value.clone(),
                        rest: Box::new(rest),
                    })
                });
                (flow, rebuilt)
            }
            GenTermKind::LetStar { var, value, rest } => {
                let (flow, value) = self.visit::<BUILD>(value);
                let Flow::Open { absent } = flow else {
                    return (flow, None);
                };
                self.bind(var, absent);
                let (flow, rest) = self.visit::<BUILD>(rest);
                let rebuilt = value.zip(rest).map(|(value, rest)| {
                    rebuild(GenTermKind::LetStar {
                        var: var.clone(),
                        value: Box::new(value),
                        rest: Box::new(rest),
                    })
                });
                (flow, rebuilt)
            }
            GenTermKind::Ite { cond, then_, else_ } => {
                if let Some(cause) = self.declines(cond) {
                    return self.blocked(BlockedSite::IteCondition, cause.into());
                }
                if let Term::Const(Const::Bool(taken)) = &cond.term {
                    let (live, dead) = if *taken {
                        (then_, else_)
                    } else {
                        (else_, then_)
                    };
                    let (flow, live) = self.visit::<BUILD>(live);
                    if matches!(flow, Flow::Blocked(_)) || self.discard_dead_arm(dead) {
                        return (flow, live);
                    }
                    return (
                        flow,
                        live.map(|live| {
                            let dead = (**dead).clone();
                            let (then_, else_) = if *taken { (live, dead) } else { (dead, live) };
                            GenTerm::ite(cond.clone(), then_, else_)
                        }),
                    );
                }
                let (then_flow, then_term) = self.visit::<BUILD>(then_);
                let (else_flow, else_term) = self.visit::<BUILD>(else_);
                let (when, blocker, open) = match (then_flow, else_flow) {
                    (Flow::Blocked(then_), Flow::Blocked(else_)) => {
                        let blocker = if else_.reason.is_error() && !then_.reason.is_error() {
                            else_
                        } else {
                            then_
                        };
                        return (Flow::Blocked(blocker), None);
                    }
                    (Flow::Open { absent: then_ }, Flow::Open { absent: else_ }) => {
                        return (
                            Flow::Open {
                                absent: then_.filter(|_| else_.is_some()),
                            },
                            then_term.zip(else_term).map(|(then_, else_)| {
                                rebuild(GenTermKind::Ite {
                                    cond: cond.clone(),
                                    then_: Box::new(then_),
                                    else_: Box::new(else_),
                                })
                            }),
                        );
                    }
                    (Flow::Blocked(blocker), open) => (true, blocker, open),
                    (open, Flow::Blocked(blocker)) => (false, blocker, open),
                };
                self.found.push(UnsupportedPath::Branch {
                    generator: self.generator.clone(),
                    condition: cond.clone(),
                    when,
                    blocker,
                });
                (open, ite_from_arms(cond.clone(), then_term, else_term))
            }
            GenTermKind::Map {
                var,
                var_bt,
                perm,
                body,
            } => {
                let nonempty = match self.range(perm, var, var_bt, true) {
                    Ok(nonempty) => nonempty,
                    Err(reason) => return self.blocked(BlockedSite::MapDomain, reason),
                };
                let (flow, pruned) = self.visit::<BUILD>(body);
                let pruned = if let Flow::Blocked(blocker) = flow {
                    if nonempty {
                        return (Flow::Blocked(blocker), None);
                    }
                    self.found.push(UnsupportedPath::Branch {
                        generator: self.generator.clone(),
                        condition: perm.clone(),
                        when: true,
                        blocker,
                    });
                    BUILD.then(|| failed(body.bt.clone()))
                } else {
                    pruned
                };
                let rebuilt = BUILD.then(|| {
                    rebuild(GenTermKind::Map {
                        var: var.clone(),
                        var_bt: var_bt.clone(),
                        perm: perm.clone(),
                        body: Box::new(pruned.expect("a map body is rebuilt")),
                    })
                });
                (Flow::OPEN, rebuilt)
            }
            GenTermKind::Scope { name, body } => {
                if let ScopeName::Index(index) = name
                    && let Some(error) = self.declines.certain_default_error(index)
                {
                    return self.blocked(
                        BlockedSite::ScopeIndex,
                        BlockReason::Structural(error.into()),
                    );
                }
                let (flow, body) = self.visit::<BUILD>(body);
                let rebuilt = body.map(|body| {
                    rebuild(GenTermKind::Scope {
                        name: name.clone(),
                        body: Box::new(body),
                    })
                });
                (flow, rebuilt)
            }
            GenTermKind::Call { fsym, args } => {
                let error = match self.arities.get(fsym) {
                    None => Some(GenFailure::UnknownGenerator { fsym: fsym.clone() }),
                    Some(&expected) if expected != args.len() => {
                        Some(GenFailure::CallArityMismatch {
                            fsym: fsym.clone(),
                            expected,
                            actual: args.len(),
                        })
                    }
                    Some(_) => None,
                };
                if let Some(error) = error {
                    return self
                        .blocked(BlockedSite::CallSignature, BlockReason::Structural(error));
                }
                if let Some(cause) = args.iter().find_map(|arg| self.declines(arg)) {
                    return self.blocked(BlockedSite::CallArgument, cause.into());
                }
                (
                    self.summaries.get(fsym).cloned().unwrap_or(Flow::OPEN),
                    BUILD.then(|| term.clone()),
                )
            }
        }
    }
}

fn unstable_binders(def: &GenDef, globals: &SymSet) -> SymSet {
    fn scan(term: &GenTerm, seen: &mut SymSet, unstable: &mut SymSet) {
        let mut bind = |var: &Sym| {
            if !seen.insert(var.clone()) {
                unstable.insert(var.clone());
            }
        };
        match &term.term {
            GenTermKind::Arbitrary | GenTermKind::Return(_) | GenTermKind::Call { .. } => {}
            GenTermKind::WriteChoice { rest, .. }
            | GenTermKind::Assert { rest, .. }
            | GenTermKind::Asgn { rest, .. } => scan(rest, seen, unstable),
            GenTermKind::LetStar { var, value, rest } => {
                bind(var);
                scan(value, seen, unstable);
                scan(rest, seen, unstable);
            }
            GenTermKind::Ite { then_, else_, .. } => {
                scan(then_, seen, unstable);
                scan(else_, seen, unstable);
            }
            GenTermKind::Map { var, body, .. } => {
                bind(var);
                scan(body, seen, unstable);
            }
            GenTermKind::Scope { body, .. } => scan(body, seen, unstable),
        }
    }

    let mut unstable: SymSet = globals.clone();
    unstable.extend(def.iarg_syms());
    let mut seen = unstable.clone();
    scan(&def.body, &mut seen, &mut unstable);
    unstable
}

pub fn prune_unsupported(module: &mut GenModule) -> Vec<UnsupportedPath> {
    let mut defs = std::mem::take(&mut module.defs);
    let declarations = module.declarations();
    let declines = CertainDeclines::new(declarations);
    let globals: SymSet = declarations
        .globals()
        .iter()
        .map(|(global, _)| global.clone())
        .collect();
    let unstable: Vec<SymSet> = defs
        .iter()
        .map(|(_, def)| unstable_binders(def, &globals))
        .collect();
    let arities: SymMap<usize> = defs
        .iter()
        .map(|(name, def)| (name.clone(), def.iargs.len()))
        .collect();
    let mut summaries: SymMap<Flow> = SymMap::new();
    let mut prunable = vec![false; defs.len()];
    loop {
        let mut climbed = false;
        for (index, (name, def)) in defs.iter().enumerate() {
            let mut walk = Walk::new(
                &declines,
                declarations.structs(),
                &arities,
                &summaries,
                name,
                &unstable[index],
            );
            let (flow, _) = walk.visit::<false>(&def.body);
            prunable[index] = matches!(&flow, Flow::Open { .. })
                && (walk.folded_literal || !walk.found.is_empty());
            let known = summaries.get(name).map_or(0, Flow::rank);
            debug_assert!(flow.rank() >= known, "a verdict never retreats");
            if flow.rank() > known {
                summaries.insert(name.clone(), flow);
                climbed = true;
            }
        }
        if !climbed {
            break;
        }
    }

    let mut found = Vec::new();
    for (index, (name, def)) in defs.iter_mut().enumerate() {
        if prunable[index] {
            let mut walk = Walk::new(
                &declines,
                declarations.structs(),
                &arities,
                &summaries,
                name,
                &unstable[index],
            );
            let (_, rebuilt) = walk.visit::<true>(&def.body);
            def.body = rebuilt.expect("an open body is rebuilt");
            found.append(&mut walk.found);
        }
        if let Some(Flow::Blocked(blocker)) = summaries.get(name) {
            if def.spec {
                found.push(UnsupportedPath::Generator {
                    generator: name.clone(),
                    blocker: blocker.clone(),
                });
            }
            def.body = failed(def.body.bt.clone());
        }
    }

    module.defs = defs;
    found
}
