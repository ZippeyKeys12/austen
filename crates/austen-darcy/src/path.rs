use austen_bennet::BennetPrimitiveGenerator;
use austen_lib::gen_dsl::choice::translate::{
    MAX_CALL_DEPTH, choice_bits, choice_value, index_scalar, scalar_value, spent_rec_size,
};
use austen_lib::gen_dsl::rand_like::lemire;
use std::collections::HashMap;

use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, Env, Evaluator, GenFailure, GenModule, GenTerm, GenTermKind, Incoming,
    IndexTerm, LogicalConstraint, MapDomainError, MarkedHeap, PrimitiveContext, PrimitiveDraw,
    PrimitiveGenerator, RejectReason, Rng, Substitution, Sym, SymGen, SymMap, SymSet,
    SymbolicMapBounds, Term, TestCaseSize, Value, WriteSpans, eval_in, symbolic_map_domain,
};

use crate::map_plan::{MapPlan, bool_binop, negate};
use array::array_body;

mod array;
mod ownership;
mod skew;
pub(crate) use skew::Precheck;

fn word(n: impl Into<num_bigint::BigInt>) -> IndexTerm {
    IndexTerm::num_lit(n.into(), &austen_lib::gen_dsl::uintptr_bt())
        .expect("literal fits uintptr_t")
}

#[derive(Debug, Clone)]
pub struct DrawVar {
    pub sym: Sym,
    pub bt: BaseType,
    pub skew: i128,
}

#[derive(Debug, Clone)]
pub struct ResourceClaim {
    pub active: IndexTerm,
    pub first_addr: IndexTerm,
    pub last_addr: IndexTerm,
    pub tail_bytes: u64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum PathFact {
    Definition { sym: Sym, value: IndexTerm },
    Let { sym: Sym, value: IndexTerm },
    Assertion(LogicalConstraint),
}

impl PathFact {
    pub fn free_vars_bts(&self) -> SymMap<BaseType> {
        match self {
            Self::Definition { sym, value } => {
                let mut vars = value.free_vars_bts();
                vars.insert(sym.clone(), value.bt.clone());
                vars
            }
            Self::Let { value, .. } => value.free_vars_bts(),
            Self::Assertion(constraint) => constraint.free_vars_bts(),
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct SymbolicPath {
    pub defaults: austen_lib::gen_dsl::DefaultChoices,
    pub size: u64,
    pub draws: Vec<DrawVar>,
    pub facts: Vec<PathFact>,
    pub instantiated_quantifier: bool,
    pub pins: Vec<IndexTerm>,
    pub resources: Vec<ResourceClaim>,
    pub sites: PathSites,
}

#[derive(Debug, Clone, Default)]
pub struct PathSites {
    pub draws: Vec<Option<austen_lib::gen_dsl::SiteId>>,
    pub facts: Vec<Option<austen_lib::gen_dsl::SiteId>>,
    pub pins: Vec<Option<austen_lib::gen_dsl::SiteId>>,
    pub resources: Vec<Option<austen_lib::gen_dsl::SiteId>>,
}

#[derive(Debug, Clone, Copy)]
struct Mark {
    draws: usize,
    facts: usize,
    instantiated_quantifier: bool,
    pins: usize,
    resources: usize,
}

impl SymbolicPath {
    pub(crate) fn sited_facts(
        &self,
    ) -> impl Iterator<Item = (&PathFact, Option<&austen_lib::gen_dsl::SiteId>)> {
        self.facts
            .iter()
            .enumerate()
            .map(|(i, fact)| (fact, self.sites.facts.get(i).and_then(Option::as_ref)))
    }

    pub(crate) fn definitions(&self) -> impl Iterator<Item = (&Sym, &IndexTerm)> {
        self.facts.iter().filter_map(|fact| match fact {
            PathFact::Definition { sym, value } | PathFact::Let { sym, value } => {
                Some((sym, value))
            }
            PathFact::Assertion(_) => None,
        })
    }

    fn solver_terms(&self) -> impl Iterator<Item = &IndexTerm> {
        let facts = self.facts.iter().flat_map(|fact| match fact {
            PathFact::Definition { value, .. } | PathFact::Let { value, .. } => [Some(value), None],
            PathFact::Assertion(LogicalConstraint::T(term)) => [Some(term), None],
            PathFact::Assertion(LogicalConstraint::Forall {
                permission, body, ..
            }) => [Some(permission), Some(body)],
        });
        let resources = self
            .resources
            .iter()
            .flat_map(|r| [&r.active, &r.first_addr, &r.last_addr]);
        facts.flatten().chain(&self.pins).chain(resources)
    }

    pub fn default_types(&self, module: &GenModule) -> std::collections::BTreeSet<BaseType> {
        self.solver_terms()
            .flat_map(|term| austen_lib::gen_dsl::smt::input_default_types(term, &module.functions))
            .collect()
    }

    fn elide_unused_maps(&mut self) {
        let used: SymSet = self.solver_terms().flat_map(IndexTerm::free_vars).collect();
        let sites = std::mem::take(&mut self.sites.facts);
        debug_assert_eq!(
            sites.len(),
            self.facts.len(),
            "gather records one site per fact"
        );
        (self.facts, self.sites.facts) = std::mem::take(&mut self.facts)
            .into_iter()
            .zip(sites)
            .filter(|(fact, _)| {
                !matches!(fact, PathFact::Definition { sym, value }
                    if matches!(value.bt, BaseType::Map(_, _)) && !used.contains(sym))
            })
            .unzip();
    }

    fn mark(&self) -> Mark {
        Mark {
            draws: self.draws.len(),
            facts: self.facts.len(),
            instantiated_quantifier: self.instantiated_quantifier,
            pins: self.pins.len(),
            resources: self.resources.len(),
        }
    }

    fn rewind(&mut self, mark: Mark) {
        self.draws.truncate(mark.draws);
        self.facts.truncate(mark.facts);
        self.instantiated_quantifier = mark.instantiated_quantifier;
        self.pins.truncate(mark.pins);
        self.resources.truncate(mark.resources);
        self.sites.draws.truncate(mark.draws);
        self.sites.facts.truncate(mark.facts);
        self.sites.pins.truncate(mark.pins);
        self.sites.resources.truncate(mark.resources);
    }
}

pub enum Stop {
    Interrupted,
    Reject(RejectReason),
    Hard(GenFailure),
}

#[derive(Debug, Clone)]
struct Dual {
    sampled: Option<Value>,
    symbolic: IndexTerm,
}

#[derive(Default)]
struct ValueDemand {
    result: bool,
    bindings: HashMap<(*const GenTerm, bool), bool>,
}

impl ValueDemand {
    fn binding(&mut self, binder: &GenTerm, var: &Sym, rest: &GenTerm) -> bool {
        let key = (std::ptr::from_ref(binder), self.result);
        if let Some(needed) = self.bindings.get(&key) {
            return *needed;
        }
        let needed = self.inputs(rest, self.result).contains(var);
        self.bindings.insert(key, needed);
        needed
    }

    fn inputs(&mut self, term: &GenTerm, result: bool) -> SymSet {
        match &term.term {
            GenTermKind::Arbitrary => SymSet::new(),
            GenTermKind::Return(value) => {
                if result {
                    value.free_vars()
                } else {
                    SymSet::new()
                }
            }
            GenTermKind::WriteChoice { rest, .. } => self.inputs(rest, result),
            GenTermKind::Scope { body, .. } => self.inputs(body, result),
            GenTermKind::LetStar { var, value, rest } => {
                let mut inputs = self.inputs(rest, result);
                let needed = inputs.remove(var);
                self.bindings
                    .insert((std::ptr::from_ref(term), result), needed);
                inputs.extend(self.inputs(value, needed));
                inputs
            }
            GenTermKind::Assert { constraint, rest } => {
                let mut inputs = self.inputs(rest, result);
                inputs.extend(constraint.free_vars());
                inputs
            }
            GenTermKind::Asgn { addr, rest, .. } => {
                let mut inputs = self.inputs(rest, result);
                inputs.extend(addr.free_vars());
                inputs
            }
            GenTermKind::Ite { cond, then_, else_ } => {
                let mut inputs = self.inputs(then_, result);
                inputs.extend(self.inputs(else_, result));
                inputs.extend(cond.free_vars());
                inputs
            }
            GenTermKind::Call { args, .. } => args.iter().flat_map(IndexTerm::free_vars).collect(),
            GenTermKind::Map {
                var, perm, body, ..
            } => {
                let mut inputs = self.inputs(body, result);
                inputs.extend(perm.free_vars());
                inputs.remove(var);
                inputs
            }
        }
    }
}

struct MapElement {
    sampled_key: i128,
    symbolic_key: IndexTerm,
    sampled_active: bool,
    membership: IndexTerm,
    value: Option<Dual>,
}

fn map_dual(key_bt: &BaseType, elem_bt: &BaseType, elements: Vec<MapElement>) -> Option<Dual> {
    let map_bt = BaseType::make_map(key_bt.clone(), elem_bt.clone());
    let default = IndexTerm {
        term: Term::Const(Const::Unknown(elem_bt.clone())),
        bt: elem_bt.clone(),
    };
    let mut symbolic = IndexTerm {
        term: Term::MapConst(key_bt.clone(), Box::new(default.clone())),
        bt: map_bt.clone(),
    };
    let mut entries = Some(Vec::new());
    for element in elements {
        let dual = element.value?;
        if element.sampled_active {
            match (entries.as_mut(), dual.sampled) {
                (Some(es), Some(value)) => es.push((element.sampled_key, value)),
                _ => entries = None,
            }
        }
        let value = ite_term(element.membership, dual.symbolic, default.clone());
        symbolic = IndexTerm {
            term: Term::MapSet(
                Box::new(symbolic),
                Box::new(element.symbolic_key),
                Box::new(value),
            ),
            bt: map_bt.clone(),
        };
    }
    Some(Dual {
        sampled: entries.map(Value::iteration_map),
        symbolic,
    })
}

struct BoundedMap {
    bounds: SymbolicMapBounds,
    keys: Vec<IndexTerm>,
}

impl BoundedMap {
    fn instantiate(
        &self,
        var: &Sym,
        permission: &IndexTerm,
        body: &IndexTerm,
        map_definitions: &[(Sym, usize)],
        facts: &[PathFact],
    ) -> Vec<IndexTerm> {
        self.keys
            .iter()
            .map(|key| {
                let subst = Substitution::from([(var.clone(), key.clone())]);
                let guard = permission.subst(&subst);
                let body = body.subst(&subst).map_post(&mut |term| {
                    active_map_value(&term, &guard, map_definitions, facts).unwrap_or(term)
                });
                implies(guard, body)
            })
            .collect()
    }
}

fn active_map_value(
    term: &IndexTerm,
    guard: &IndexTerm,
    map_definitions: &[(Sym, usize)],
    facts: &[PathFact],
) -> Option<IndexTerm> {
    let Term::MapGet(map, key) = &term.term else {
        return None;
    };
    let Term::Const(Const::Z(key)) = &key.term else {
        return None;
    };
    let Term::Sym(map) = &map.term else {
        return None;
    };
    let index = map_definitions
        .binary_search_by(|(sym, _)| sym.cmp(map))
        .ok()?;
    let PathFact::Definition { value, .. } = &facts[map_definitions[index].1] else {
        unreachable!("gather indexes only map definitions")
    };
    let mut definition = value;
    while let Term::MapSet(previous, stored_key, value) = &definition.term {
        let Term::Const(Const::Z(stored_key)) = &stored_key.term else {
            return None;
        };
        if stored_key == key {
            let Term::Ite(active, value, _) = &value.term else {
                return None;
            };
            return (**active == *guard && value.bt == term.bt).then(|| *value.clone());
        }
        definition = previous;
    }
    None
}

pub struct Setup<'a> {
    pub term: &'a GenTerm,
    pub ctx: &'a GenModule,
    pub incoming: &'a Incoming,
    pub max_array_length: usize,
    pub deadline: Option<std::time::Instant>,
}

pub(crate) struct Request<'a, 'e> {
    pub evaluator: &'a Evaluator<'e>,
    pub stop: &'a dyn Fn() -> bool,
}

pub struct Gather<'a, 'e, R> {
    rng: &'a mut R,
    setup: &'a Setup<'a>,
    initial_size: TestCaseSize,
    skew_heap: MarkedHeap,
    syms: SymGen,
    active: IndexTerm,
    write_spans: &'a WriteSpans,
    steps: u64,
    out: SymbolicPath,
    bounded_maps: Vec<BoundedMap>,
    map_definitions: Vec<(Sym, usize)>,
    skew_check: skew::SkewCheck,
    demand: ValueDemand,
    site_index: &'a austen_lib::gen_dsl::SiteIndex,
    current_site: Option<&'a austen_lib::gen_dsl::SiteId>,
    evaluator: &'a Evaluator<'e>,
    stop: &'a dyn Fn() -> bool,
}

pub const MAX_GATHER_STEPS: u64 = 1 << 20;

impl<'a, 'e, R: Rng> Gather<'a, 'e, R> {
    pub(crate) fn run_with_evaluator(
        setup: &Setup<'_>,
        size: TestCaseSize,
        sym_seed: u64,
        rng: &mut R,
        site_index: &austen_lib::gen_dsl::SiteIndex,
        write_spans: &WriteSpans,
        Request { evaluator, stop }: Request<'_, '_>,
    ) -> Result<(SymbolicPath, Precheck), Stop> {
        let mut gather = Gather {
            stop,
            rng,
            setup,
            site_index,
            current_site: None,
            initial_size: size,
            skew_heap: MarkedHeap::with_base(setup.incoming.heap().base),
            syms: SymGen::starting_at(sym_seed),
            active: IndexTerm::boolean(true),
            write_spans,
            steps: 0,
            out: SymbolicPath {
                size: size.get(),
                ..SymbolicPath::default()
            },
            bounded_maps: Vec::new(),
            map_definitions: Vec::new(),
            skew_check: skew::SkewCheck::default(),
            demand: ValueDemand::default(),
            evaluator,
        };
        let mut sampled = Env::new();
        let mut symbolic = Substitution::new();
        setup.incoming.bind_globals(&mut sampled);
        for (sym, global) in &setup.ctx.globals {
            let Some(object) = setup.incoming.global(sym) else {
                continue;
            };
            symbolic.insert(
                sym.clone(),
                IndexTerm {
                    term: Term::Const(Const::Pointer {
                        alloc_id: num_bigint::BigInt::ZERO,
                        addr: num_bigint::BigInt::from(object.address()),
                    }),
                    bt: BaseType::loc_to(global.ty.clone()),
                },
            );
        }
        let result = gather
            .walk_root(setup.term, &mut sampled, &mut symbolic)
            .map(|spec| gather.check_source_ownership(spec));
        if let Some(error) = evaluator.default_error() {
            return Err(Stop::Hard(error.into()));
        }
        result?;
        if gather.out.instantiated_quantifier {
            gather.out.elide_unused_maps();
        }
        for ty in gather.out.default_types(setup.ctx) {
            evaluator
                .resolve_default(&ty)
                .map_err(|error| Stop::Hard(error.into()))?;
        }
        gather.out.defaults = evaluator.default_choices();
        Ok((gather.out, gather.skew_check.verdict()))
    }

    fn walk_root(
        &mut self,
        term: &'a GenTerm,
        sampled: &mut Env,
        symbolic: &mut Substitution,
    ) -> Result<bool, Stop> {
        let GenTermKind::Call { fsym, args } = &term.term else {
            return self.walk(0, term, sampled, symbolic).map(|_| false);
        };
        let def = self
            .setup
            .ctx
            .resolve_call(fsym, args.len())
            .map_err(|error| Stop::Hard(error.into()))?;
        let mut callee_sampled = Env::new();
        let mut callee_symbolic = Substitution::new();
        for ((param, _), arg) in def.iargs.iter().zip(args) {
            let value = self.eval_call_arg(arg, sampled)?;
            callee_sampled.insert(param, value.clone());
            let symbolic_arg = self.call_argument(
                arg,
                &value,
                symbolic,
                def.size_args().any(|size| size == param),
            );
            callee_symbolic.insert(param.clone(), symbolic_arg);
        }
        if spent_rec_size(def, &callee_sampled) {
            return Err(Stop::Reject(RejectReason::RecursionBudget));
        }
        self.walk(0, &def.body, &mut callee_sampled, &mut callee_symbolic)?;
        Ok(def.spec)
    }

    fn check_source_ownership(&mut self, spec: bool) {
        for (i, fact) in ownership::facts(
            &self.out,
            self.setup.incoming.heap(),
            self.write_spans.regions(),
            spec,
            &mut self.syms,
        ) {
            match &fact {
                PathFact::Let { sym, value } => {
                    self.skew_check.define(sym, value, self.evaluator);
                }
                PathFact::Definition { .. } => {
                    unreachable!("ownership only emits expression aliases")
                }
                PathFact::Assertion(c) => {
                    self.skew_check
                        .constraint_with_evaluator(c, self.setup.ctx, self.evaluator)
                }
            }
            self.out.facts.push(fact);
            self.out
                .sites
                .facts
                .push(self.out.sites.resources[i].clone());
        }
    }

    fn walk(
        &mut self,
        depth: usize,
        term: &'a GenTerm,
        sampled: &mut Env,
        symbolic: &mut Substitution,
    ) -> Result<Option<Dual>, Stop> {
        self.at_site(term, |this| this.walk_inner(depth, term, sampled, symbolic))
    }

    fn at_site<T>(&mut self, term: &'a GenTerm, f: impl FnOnce(&mut Self) -> T) -> T {
        let previous = std::mem::replace(&mut self.current_site, self.site_index.get(term));
        let result = f(self);
        self.current_site = previous;
        result
    }

    fn walk_inner(
        &mut self,
        depth: usize,
        term: &'a GenTerm,
        sampled: &mut Env,
        symbolic: &mut Substitution,
    ) -> Result<Option<Dual>, Stop> {
        self.charge_steps(1)?;
        match &term.term {
            GenTermKind::Arbitrary => self.arbitrary(&term.bt),
            GenTermKind::WriteChoice { rest, .. } => self.walk(depth, rest, sampled, symbolic),

            GenTermKind::LetStar { var, value, rest } => {
                let needed = self.demand.binding(term, var, rest);
                let previous = std::mem::replace(&mut self.demand.result, needed);
                let bound = self.walk(depth, value, sampled, symbolic);
                self.demand.result = previous;
                let Some(dual) = bound? else {
                    return self.walk(depth, rest, sampled, symbolic);
                };
                let named = self.name(dual.symbolic, dual.sampled.as_ref());
                let previous = symbolic.insert(var.clone(), named);
                let mark = sampled.mark();
                if let Some(value) = dual.sampled {
                    sampled.insert(var, value);
                }
                let out = self.walk(depth, rest, sampled, symbolic);
                sampled.rewind(mark);
                match previous {
                    Some(value) => symbolic.insert(var.clone(), value),
                    None => symbolic.remove(var),
                };
                out
            }

            GenTermKind::Return(value) => Ok(self.demand.result.then(|| Dual {
                sampled: self.evaluator.eval(value, sampled),
                symbolic: value.subst(symbolic),
            })),

            GenTermKind::Assert { constraint, rest } => {
                self.push_constraint(constraint.subst(symbolic))?;
                self.walk(depth, rest, sampled, symbolic)
            }

            GenTermKind::Scope { body, .. } => self.walk(depth, body, sampled, symbolic),

            GenTermKind::Ite { cond, then_, else_ } => {
                self.ite(depth, cond, then_, else_, sampled, symbolic)
            }

            GenTermKind::Call { fsym, args } => self.call(depth, fsym, args, sampled, symbolic),

            GenTermKind::Map {
                var,
                var_bt,
                perm,
                body,
            } => self.map(depth, (var, var_bt, perm, body), sampled, symbolic),

            GenTermKind::Asgn { addr, ct, rest, .. } => {
                let Some(bytes) = ct.byte_size_in(&self.setup.ctx.structs) else {
                    return Err(Stop::Hard(GenFailure::UnsizedCtype { ct: ct.clone() }));
                };
                let addr = addr.subst(symbolic);
                self.out.sites.resources.push(self.current_site.cloned());
                let claim = ResourceClaim {
                    active: self.active.clone(),
                    first_addr: addr.clone(),
                    last_addr: addr,
                    tail_bytes: bytes,
                };
                self.push_resource(claim);
                self.walk(depth, rest, sampled, symbolic)
            }
        }
    }

    fn push_constraint(&mut self, constraint: LogicalConstraint) -> Result<(), Stop> {
        let instances = if !self.bounded_maps.is_empty()
            && let LogicalConstraint::Forall {
                var: (var, BaseType::Integer),
                permission,
                body,
            } = &constraint
            && let Ok(domain) = symbolic_map_domain(permission, var, &BaseType::Integer)
            && domain.exact
            && let Some(index) = self
                .bounded_maps
                .iter()
                .rposition(|map| map.bounds == domain.bounds)
        {
            self.charge_steps(self.bounded_maps[index].keys.len())?;
            Some(self.bounded_maps[index].instantiate(
                var,
                permission,
                body,
                &self.map_definitions,
                &self.out.facts,
            ))
        } else {
            None
        };
        let constraint = match constraint {
            LogicalConstraint::T(body) => LogicalConstraint::T(implies(self.active.clone(), body)),
            LogicalConstraint::Forall {
                var,
                permission,
                body,
            } => LogicalConstraint::Forall {
                var,
                permission: and(self.active.clone(), permission),
                body,
            },
        };
        self.skew_check
            .constraint_with_evaluator(&constraint, self.setup.ctx, self.evaluator);
        if let Some(instances) = instances {
            self.out.instantiated_quantifier = true;
            for instance in instances {
                let guarded = implies(self.active.clone(), instance);
                self.record_constraint(LogicalConstraint::T(guarded));
            }
        } else {
            self.record_constraint(constraint);
        }
        Ok(())
    }

    fn record_constraint(&mut self, constraint: LogicalConstraint) {
        self.out.sites.facts.push(self.current_site.cloned());
        self.out.facts.push(PathFact::Assertion(constraint));
    }

    fn push_resource(&mut self, claim: ResourceClaim) {
        self.skew_check
            .resource_with_evaluator(&claim, self.write_spans, self.evaluator);
        self.out.resources.push(claim);
    }

    fn name(&mut self, term: IndexTerm, sampled: Option<&Value>) -> IndexTerm {
        if matches!(term.term, Term::Sym(_) | Term::Const(_))
            || !austen_lib::gen_dsl::smt::input_default_types(&term, &self.setup.ctx.functions)
                .is_empty()
        {
            return term;
        }
        let sym = self.syms.fresh("darcy-let");
        self.skew_check.bind(&sym, sampled);
        let named = IndexTerm::sym(sym.clone(), term.bt.clone());
        if matches!(term.bt, BaseType::Map(_, _)) {
            self.map_definitions
                .push((sym.clone(), self.out.facts.len()));
        }
        self.out.sites.facts.push(self.current_site.cloned());
        self.out
            .facts
            .push(PathFact::Definition { sym, value: term });
        named
    }

    fn eval_call_arg(&self, arg: &IndexTerm, sampled: &Env) -> Result<Value, Stop> {
        self.evaluator
            .eval(arg, sampled)
            .ok_or(Stop::Reject(RejectReason::CallArg))
    }

    fn call_argument(
        &mut self,
        arg: &IndexTerm,
        value: &Value,
        symbolic: &Substitution,
        is_size: bool,
    ) -> IndexTerm {
        let arg = arg.subst(symbolic);
        if is_size
            && austen_lib::gen_dsl::smt::input_default_types(&arg, &self.setup.ctx.functions)
                .is_empty()
        {
            word(
                value
                    .as_int()
                    .expect("a size argument evaluates to an integer"),
            )
        } else {
            self.name(arg, Some(value))
        }
    }

    fn arbitrary(&mut self, bt: &BaseType) -> Result<Option<Dual>, Stop> {
        choice_bits(bt).map_err(Stop::Hard)?;
        let outcome = {
            let mut context = PrimitiveContext {
                rng: &mut *self.rng,
                size: self.initial_size,
                heap: &mut self.skew_heap,
                heap_bounds: self.setup.incoming.heap(),
                declarations: self.setup.ctx.declarations(),
            };
            BennetPrimitiveGenerator.arbitrary(bt, &mut context)
        };
        let value = match outcome.map_err(Stop::Hard)? {
            PrimitiveDraw::Value(value) => value,
            PrimitiveDraw::Rejected(reason) => return Err(Stop::Reject(reason)),
        };
        let skew = choice_value(&value, bt)
            .expect("Bennet primitive draws inhabit their requested scalar type");
        let sym = self.syms.fresh("darcy");
        self.out.sites.draws.push(self.current_site.cloned());
        let draw = DrawVar {
            sym: sym.clone(),
            bt: bt.clone(),
            skew,
        };
        self.out.draws.push(draw);
        Ok(self.demand.result.then(|| {
            let sampled = scalar_value(skew, bt);
            self.skew_check.bind(&sym, sampled.as_ref());
            Dual {
                sampled,
                symbolic: IndexTerm::sym(sym, bt.clone()),
            }
        }))
    }

    fn ite(
        &mut self,
        depth: usize,
        cond: &'a IndexTerm,
        then_: &'a GenTerm,
        else_: &'a GenTerm,
        sampled: &mut Env,
        symbolic: &mut Substitution,
    ) -> Result<Option<Dual>, Stop> {
        let guard = cond.subst(symbolic);
        let sampled_default_route =
            (!austen_lib::gen_dsl::smt::input_default_types(&guard, &self.setup.ctx.functions)
                .is_empty())
            .then(|| {
                self.evaluator
                    .eval(cond, sampled)
                    .and_then(|value| value.as_bool())
            })
            .flatten();
        let first = sampled_default_route.unwrap_or_else(|| lemire::uniform_u64(self.rng, 2) == 1);
        let pick = |take_then: bool| {
            if take_then {
                (guard.clone(), then_)
            } else {
                (negate(guard.clone()), else_)
            }
        };
        let mark = self.out.mark();
        let bounded_maps_mark = self.bounded_maps.len();
        let map_definitions_mark = self.map_definitions.len();
        let skew_mark = self.skew_check.mark();
        let (pin, body) = pick(first);
        match self.arm(depth, pin, body, sampled, symbolic) {
            Err(Stop::Reject(RejectReason::RecursionBudget | RejectReason::CallDepth)) => {
                self.out.rewind(mark);
                self.bounded_maps.truncate(bounded_maps_mark);
                self.map_definitions.truncate(map_definitions_mark);
                self.skew_check.rewind(skew_mark);
                let (pin, body) = pick(!first);
                self.arm(depth, pin, body, sampled, symbolic)
            }
            out => out,
        }
    }

    fn arm(
        &mut self,
        depth: usize,
        pin: IndexTerm,
        body: &'a GenTerm,
        sampled: &mut Env,
        symbolic: &mut Substitution,
    ) -> Result<Option<Dual>, Stop> {
        self.out.sites.pins.push(self.current_site.cloned());
        self.skew_check
            .pin_with_evaluator(&pin, self.setup.ctx, self.evaluator);
        self.out.pins.push(pin);
        self.walk(depth, body, sampled, symbolic)
    }

    fn call(
        &mut self,
        depth: usize,
        fsym: &'a Sym,
        args: &'a [IndexTerm],
        sampled: &mut Env,
        symbolic: &mut Substitution,
    ) -> Result<Option<Dual>, Stop> {
        let def = self
            .setup
            .ctx
            .resolve_call(fsym, args.len())
            .map_err(|error| Stop::Hard(error.into()))?;
        if depth >= MAX_CALL_DEPTH {
            return Err(Stop::Reject(RejectReason::CallDepth));
        }
        let mut callee_sampled = Env::new();
        let mut callee_symbolic = Substitution::new();
        for ((param, _), arg) in def.iargs.iter().zip(args) {
            let value = self.eval_call_arg(arg, sampled)?;
            callee_sampled.insert(param, value.clone());
            let symbolic_arg = self.call_argument(
                arg,
                &value,
                symbolic,
                def.size_args().any(|size| size == param),
            );
            callee_symbolic.insert(param.clone(), symbolic_arg);
        }
        if spent_rec_size(def, &callee_sampled) {
            return Err(Stop::Reject(RejectReason::RecursionBudget));
        }
        self.walk(
            depth + 1,
            &def.body,
            &mut callee_sampled,
            &mut callee_symbolic,
        )
    }

    fn map(
        &mut self,
        depth: usize,
        (var, var_bt, perm, body): (&'a Sym, &'a BaseType, &'a IndexTerm, &'a GenTerm),
        sampled: &mut Env,
        symbolic: &mut Substitution,
    ) -> Result<Option<Dual>, Stop> {
        let plan = MapPlan::new(
            perm,
            var,
            var_bt,
            self.setup.ctx,
            self.setup.max_array_length,
        )
        .map_err(map_plan_stop)?;
        self.push_constraint(LogicalConstraint::T(
            plan.length_constraint().subst(symbolic),
        ))?;
        if self.active.is_true()
            && let Some((bounds, keys)) = plan.integer_quantifier_pool(self.setup.max_array_length)
        {
            let bounds = SymbolicMapBounds {
                lower: bounds.lower.subst(symbolic),
                upper: bounds.upper.subst(symbolic),
                ..bounds.clone()
            };
            self.bounded_maps.push(BoundedMap { bounds, keys });
        }

        if plan.is_contiguous()
            && let Some(array) = array_body(var, var_bt, body, self.setup.ctx, symbolic, depth)
        {
            let Some(bytes) = array.ct.byte_size_in(&self.setup.ctx.structs) else {
                return Err(Stop::Hard(GenFailure::UnsizedCtype {
                    ct: array.ct.clone(),
                }));
            };
            let span_fits = u64::try_from(plan.candidate_count().saturating_sub(1))
                .ok()
                .and_then(|offset| offset.checked_mul(bytes))
                .is_some();
            if bytes > 0 && span_fits && lower_is_nonnegative(&plan, var_bt, self.setup.ctx) {
                self.out
                    .sites
                    .resources
                    .push(self.site_index.get(array.asgn_term).cloned());
                let (first_addr, last_addr) = array.endpoints(plan.lower(), plan.upper(), symbolic);
                let claim = ResourceClaim {
                    active: and(self.active.clone(), plan.nonempty().subst(symbolic)),
                    first_addr,
                    last_addr,
                    tail_bytes: bytes,
                };
                self.push_resource(claim);

                self.charge_steps(plan.candidate_count())?;
                let mut elements = Vec::new();
                for offset in 0..plan.candidate_count() {
                    if (self.stop)() {
                        return Err(Stop::Interrupted);
                    }
                    let key = match array.call_args {
                        Some(args) => {
                            let key = self.map_key(&plan, perm, var, offset, sampled)?;
                            sampled.scoped(var, index_scalar(var_bt, key.sampled_key), |env| {
                                args.iter()
                                    .try_for_each(|arg| self.eval_call_arg(arg, env).map(drop))
                            })?;
                            Some(key)
                        }
                        None => None,
                    };
                    let value = self.at_site(array.draw, |this| this.arbitrary(&array.draw.bt))?;
                    if let Some(value) = value {
                        let key = match key {
                            Some(key) => key,
                            None => self.map_key(&plan, perm, var, offset, sampled)?,
                        };
                        elements.push(key.element(symbolic, Some(array.result(value))));
                    }
                }
                return Ok(self
                    .demand
                    .result
                    .then(|| map_dual(var_bt, &body.bt, elements))
                    .flatten());
            }
        }

        let parent_active = self.active.clone();
        let mut elements = Vec::with_capacity(plan.candidate_count());
        for offset in 0..plan.candidate_count() {
            let candidate = self.map_candidate(&plan, perm, var, offset, sampled, symbolic)?;
            let previous = symbolic.insert(var.clone(), candidate.symbolic_key.clone());
            self.active = and(parent_active.clone(), candidate.membership.clone());
            let value = sampled.scoped(
                var,
                index_scalar(var_bt, candidate.sampled_key),
                |sampled| self.walk(depth, body, sampled, symbolic),
            );
            self.active = parent_active.clone();
            match previous {
                Some(value) => symbolic.insert(var.clone(), value),
                None => symbolic.remove(var),
            };
            elements.push(MapElement {
                value: value?,
                ..candidate
            });
        }
        Ok(self
            .demand
            .result
            .then(|| map_dual(var_bt, &body.bt, elements))
            .flatten())
    }

    fn charge_steps(&mut self, additional: usize) -> Result<(), Stop> {
        if (self.stop)() {
            return Err(Stop::Interrupted);
        }
        if self
            .setup
            .deadline
            .is_some_and(|at| std::time::Instant::now() >= at)
        {
            return Err(Stop::Reject(RejectReason::GeneratorTimeout));
        }
        let additional =
            u64::try_from(additional).map_err(|_| Stop::Reject(RejectReason::SearchBudget))?;
        let steps = self
            .steps
            .checked_add(additional)
            .filter(|steps| *steps <= MAX_GATHER_STEPS)
            .ok_or(Stop::Reject(RejectReason::SearchBudget))?;
        self.steps = steps;
        Ok(())
    }

    fn map_candidate(
        &self,
        plan: &MapPlan,
        permission: &IndexTerm,
        var: &Sym,
        offset: usize,
        sampled: &Env,
        symbolic: &Substitution,
    ) -> Result<MapElement, Stop> {
        Ok(self
            .map_key(plan, permission, var, offset, sampled)?
            .element(symbolic, None))
    }

    fn map_key(
        &self,
        plan: &MapPlan,
        permission: &IndexTerm,
        var: &Sym,
        offset: usize,
        sampled: &Env,
    ) -> Result<MapKey, Stop> {
        let (source_key, source_permission) = plan
            .candidate_at(offset, permission, var)
            .map_err(map_plan_stop)?;
        let sampled_key = self
            .evaluator
            .eval(&source_key, sampled)
            .and_then(|value| value.as_int())
            .ok_or(Stop::Reject(RejectReason::MapBound))?;
        let sampled_active = self
            .evaluator
            .eval(&source_permission, sampled)
            .and_then(|value| value.as_bool())
            .ok_or(Stop::Reject(RejectReason::MapBound))?;
        Ok(MapKey {
            source_key,
            source_permission,
            sampled_key,
            sampled_active,
        })
    }
}

struct MapKey {
    source_key: IndexTerm,
    source_permission: IndexTerm,
    sampled_key: i128,
    sampled_active: bool,
}

impl MapKey {
    fn element(self, symbolic: &Substitution, value: Option<Dual>) -> MapElement {
        MapElement {
            sampled_key: self.sampled_key,
            symbolic_key: self.source_key.subst(symbolic),
            sampled_active: self.sampled_active,
            membership: self.source_permission.subst(symbolic),
            value,
        }
    }
}

fn map_plan_stop(error: MapDomainError) -> Stop {
    match error {
        MapDomainError::Unsupported => Stop::Hard(GenFailure::UnsupportedMapDomain),
        MapDomainError::Unevaluatable | MapDomainError::TooLarge { .. } => {
            Stop::Reject(RejectReason::MapBound)
        }
    }
}

fn lower_is_nonnegative(plan: &MapPlan, bt: &BaseType, ctx: &GenModule) -> bool {
    if matches!(bt, BaseType::Bits(austen_lib::gen_dsl::Sign::Unsigned, _)) {
        return true;
    }
    eval_in(&plan.lower(), &austen_lib::gen_dsl::SymMap::new(), ctx)
        .and_then(|value| value.as_int())
        .is_some_and(|lower| lower >= 0)
}

fn and(left: IndexTerm, right: IndexTerm) -> IndexTerm {
    if left.is_true() {
        return right;
    }
    if right.is_true() {
        return left;
    }
    IndexTerm::and2(left, right)
}

fn implies(left: IndexTerm, right: IndexTerm) -> IndexTerm {
    if left.is_true() {
        return right;
    }
    bool_binop(BinOp::Implies, left, right)
}

fn ite_term(cond: IndexTerm, then_: IndexTerm, else_: IndexTerm) -> IndexTerm {
    debug_assert_eq!(then_.bt, else_.bt, "ITE arms must have equal base types");
    let bt = then_.bt.clone();
    IndexTerm {
        term: Term::Ite(Box::new(cond), Box::new(then_), Box::new(else_)),
        bt,
    }
}
