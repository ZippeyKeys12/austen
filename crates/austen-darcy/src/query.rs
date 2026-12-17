use austen_lib::gen_dsl::{
    AddressLogic, BaseType, Const, GenModule, Incoming, IndexTerm, Region, Sym, SymMap, Term,
    WriteSpans,
};
use num_bigint::BigInt;
use std::collections::{BTreeSet, HashMap};
use z3::DeclKind;
use z3::ast::{Ast, BV, Bool, forall_const};

use crate::path::{DrawVar, PathFact, SymbolicPath};
use crate::smt::{
    ConstraintSolver, Env, MaxSatEngine, ModelValue, PointerEncoding, Program, SmtError,
    SolveStatus, SolverConfig, Translator,
};

mod reduce;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Model(Vec<ModelValue>),
    Unsat,
    Unknown { reason: Option<String> },
}

pub(crate) fn skew_values(gathered: &SymbolicPath) -> Option<Vec<ModelValue>> {
    gathered.draws.iter().map(skew_value).collect()
}

fn skew_value(draw: &DrawVar) -> Option<ModelValue> {
    match draw.bt {
        BaseType::Bool => Some(ModelValue::Bool(draw.skew != 0)),
        BaseType::Bits(sign, width) if width != 0 => Some(ModelValue::Bits {
            sign,
            width,
            unsigned: austen_lib::gen_dsl::normalise_to_range_big(
                austen_lib::gen_dsl::Sign::Unsigned,
                width,
                &BigInt::from(draw.skew),
            ),
        }),
        BaseType::Loc(_) => Some(ModelValue::Pointer {
            alloc_id: None,
            addr: u64::try_from(draw.skew).ok()?,
        }),
        _ => None,
    }
}

struct SolverDraws {
    wanted: SymMap<BaseType>,
    retained: Vec<Option<ModelValue>>,
}

fn solver_draws(gathered: &SymbolicPath) -> SolverDraws {
    let mut wanted = SymMap::new();
    for variables in gathered
        .facts
        .iter()
        .map(PathFact::free_vars_bts)
        .chain(gathered.pins.iter().map(|p| p.free_vars_bts()))
        .chain(gathered.resources.iter().flat_map(|r| {
            [
                r.active.free_vars_bts(),
                r.first_addr.free_vars_bts(),
                r.last_addr.free_vars_bts(),
            ]
        }))
    {
        wanted.extend(variables);
    }
    for fact in &gathered.facts {
        if let PathFact::Let { sym, .. } = fact {
            wanted.remove(sym);
        }
    }
    let mut retained = Vec::with_capacity(gathered.draws.len());
    for draw in &gathered.draws {
        let sample = (!wanted.contains_key(&draw.sym))
            .then(|| skew_value(draw))
            .flatten();
        if sample.is_none() {
            wanted.insert(draw.sym.clone(), draw.bt.clone());
        }
        retained.push(sample);
    }
    SolverDraws { wanted, retained }
}

pub fn solve(
    gathered: &SymbolicPath,
    gen_module: &GenModule,
    bounds: Region,
    config: &SolverConfig,
) -> Result<Outcome, SmtError> {
    let incoming = Incoming::from(bounds);
    solve_with_site(gathered, gen_module, &incoming, config, &mut None)
}

pub(crate) fn solve_with_site(
    gathered: &SymbolicPath,
    gen_module: &GenModule,
    incoming: &Incoming,
    config: &SolverConfig,
    site: &mut Option<austen_lib::gen_dsl::SiteId>,
) -> Result<Outcome, SmtError> {
    solve_with_engine(
        gathered,
        gen_module,
        &WriteSpans::new(incoming),
        config,
        MaxSatEngine::MaxRes,
        site,
    )
}

pub(crate) fn solve_with_engine(
    gathered: &SymbolicPath,
    gen_module: &GenModule,
    write_spans: &WriteSpans,
    config: &SolverConfig,
    engine: MaxSatEngine,
    site: &mut Option<austen_lib::gen_dsl::SiteId>,
) -> Result<Outcome, SmtError> {
    config.scope(|| solve_in_context(gathered, gen_module, write_spans, config, engine, site))
}

fn solve_in_context(
    gathered: &SymbolicPath,
    gen_module: &GenModule,
    write_spans: &WriteSpans,
    config: &SolverConfig,
    engine: MaxSatEngine,
    site: &mut Option<austen_lib::gen_dsl::SiteId>,
) -> Result<Outcome, SmtError> {
    let mut tr = Translator::with_pointers(
        Program::new(&gen_module.structs)
            .and_functions(&gen_module.functions)
            .and_datatypes(&gen_module.datatypes),
        PointerEncoding::Address,
    )
    .with_finite_integer_lowering(gathered.instantiated_quantifier);
    for ty in gathered.default_types(gen_module) {
        tr.input_default(&ty)?;
    }

    let SolverDraws { wanted, retained } = solver_draws(gathered);
    let mut vars = SymMap::new();
    for (sym, bt) in &wanted {
        let declared = tr.declare(sym, bt).inspect_err(|_| {
            *site = gathered
                .draws
                .iter()
                .position(|draw| &draw.sym == sym)
                .and_then(|i| gathered.sites.draws.get(i))
                .cloned()
                .flatten()
                .or_else(|| {
                    gathered
                        .sited_facts()
                        .find(|(fact, _)| fact.free_vars_bts().contains_key(sym))
                        .and_then(|(_, site)| site.cloned())
                })
                .or_else(|| {
                    gathered
                        .pins
                        .iter()
                        .position(|pin| pin.free_vars_bts().contains_key(sym))
                        .and_then(|i| gathered.sites.pins.get(i))
                        .cloned()
                        .flatten()
                })
                .or_else(|| {
                    gathered
                        .resources
                        .iter()
                        .position(|resource| {
                            [&resource.active, &resource.first_addr, &resource.last_addr]
                                .iter()
                                .any(|term| term.free_vars_bts().contains_key(sym))
                        })
                        .and_then(|i| gathered.sites.resources.get(i))
                        .cloned()
                        .flatten()
                });
        })?;
        vars.insert(sym.clone(), declared);
    }
    let solver = ConstraintSolver::with_skews_and_engine(config, engine);
    let mut reducer = (!gen_module.functions.is_empty()).then(|| reduce::Reducer::new(gen_module));

    let mut bound: BTreeSet<&Sym> = gathered.draws.iter().map(|draw| &draw.sym).collect();
    for (fact, fact_site) in gathered.sited_facts() {
        *site = fact_site.cloned();
        let env = Env::Root(&vars);
        match fact {
            PathFact::Definition { sym, value: source } => {
                let value = match &mut reducer {
                    Some(reducer) => reducer.translate_term(&mut tr, &env, source)?,
                    None => tr.term(&env, source)?,
                };
                let name = &vars[sym];
                assert_hard(&tr, &solver, &name.equality(&value)?);
                if name.bt() == value.bt() && bound.insert(sym) {
                    if let Some(reducer) = &mut reducer {
                        reducer.bind_definition(sym, source);
                    }
                    vars.insert(sym.clone(), value);
                }
            }
            PathFact::Let { sym, value } => {
                let value = tr.term(&env, value)?;
                vars.insert(sym.clone(), value);
            }
            PathFact::Assertion(c) => {
                let f = match &mut reducer {
                    Some(reducer) => reducer.translate_constraint(&mut tr, &env, c)?,
                    None => tr.constraint(&env, c)?,
                };
                assert_hard(&tr, &solver, &f);
            }
        }
    }
    let env = Env::Root(&vars);
    drop(reducer);
    for (i, p) in gathered.pins.iter().enumerate() {
        *site = gathered.sites.pins.get(i).cloned().flatten();
        let f = tr.boolean(&env, p)?;
        assert_hard(&tr, &solver, &f);
    }
    assert_resources(&mut tr, &env, &solver, gathered, write_spans, site)?;

    for (i, v) in solver_owned(gathered, &retained) {
        *site = gathered.sites.draws.get(i).cloned().flatten();
        let lit =
            literal_at(&v.bt, v.skew).ok_or_else(|| SmtError::UnsupportedBaseType(v.bt.clone()))?;
        let want = IndexTerm::eq(IndexTerm::sym(v.sym.clone(), v.bt.clone()), lit);
        let f = tr.boolean(&env, &want)?;
        solver.assert_soft(&f);
    }

    let (status, model) = solver.check_with_model();
    match status {
        SolveStatus::Unsat => Ok(Outcome::Unsat),
        SolveStatus::Unknown { reason } => Ok(Outcome::Unknown { reason }),
        SolveStatus::Sat => {
            let model = model.expect("a Sat check has a model");
            let mut out = Vec::with_capacity(gathered.draws.len());
            for (i, (draw, sample)) in gathered.draws.iter().zip(retained).enumerate() {
                *site = gathered.sites.draws.get(i).cloned().flatten();
                let value = match sample {
                    Some(sample) => sample,
                    None => {
                        let expr =
                            tr.term(&env, &IndexTerm::sym(draw.sym.clone(), draw.bt.clone()))?;
                        tr.decode(&model, &expr)?
                    }
                };
                out.push(value);
            }
            Ok(Outcome::Model(out))
        }
    }
}

fn assert_hard(tr: &Translator<'_>, solver: &ConstraintSolver, fact: &Bool) {
    let defaults = tr.input_default_variables();
    if defaults.is_empty() {
        solver.assert(fact);
    } else {
        let variables: Vec<&dyn Ast> = defaults.iter().map(|value| value as &dyn Ast).collect();
        solver.assert(&forall_const(&variables, &[], fact));
    }
}

struct Addresses;

impl AddressLogic for Addresses {
    type Addr = BV;
    type Bool = Bool;

    fn add(&self, addr: &BV, bytes: u64) -> BV {
        addr.bvadd(BV::from_u64(bytes, 64))
    }
    fn known_distance(&self, from: &BV, to: &BV) -> Option<u64> {
        if from == to {
            Some(0)
        } else {
            to.bvsub(from).simplify().as_u64()
        }
    }
    fn nonnull(&self, addr: &BV) -> Bool {
        addr.eq(BV::from_u64(0, 64)).not()
    }
    fn le(&self, left: &BV, right: &BV) -> Bool {
        left.bvule(right)
    }
    fn at_least(&self, addr: &BV, bound: u64) -> Bool {
        addr.bvuge(BV::from_u64(bound, 64))
    }
    fn at_most(&self, addr: &BV, bound: u64) -> Bool {
        addr.bvule(BV::from_u64(bound, 64))
    }
    fn congruent(&self, addr: &BV, value: u64, modulus: u64) -> Bool {
        addr.bvurem(BV::from_u64(modulus, 64))
            .eq(BV::from_u64(value % modulus, 64))
    }
    fn all(&self, conjuncts: impl IntoIterator<Item = Bool>) -> Bool {
        Bool::and(&conjuncts.into_iter().collect::<Vec<_>>())
    }
    fn any(&self, disjuncts: impl IntoIterator<Item = Bool>) -> Bool {
        let disjuncts: Vec<_> = disjuncts.into_iter().collect();
        if disjuncts.is_empty() {
            Bool::from_bool(false)
        } else {
            Bool::or(&disjuncts)
        }
    }
}

fn assert_resources(
    tr: &mut Translator<'_>,
    env: &Env<'_>,
    solver: &ConstraintSolver,
    gathered: &SymbolicPath,
    write_spans: &WriteSpans,
    site: &mut Option<austen_lib::gen_dsl::SiteId>,
) -> Result<(), SmtError> {
    let claims = &gathered.resources;
    if claims.is_empty() {
        return Ok(());
    }
    struct Interval {
        active: Bool,
        first: BV,
        end: BV,
        fixed: Option<FixedInterval>,
    }

    let mut intervals = Vec::with_capacity(claims.len());
    let mut bases = HashMap::new();
    for (i, claim) in claims.iter().enumerate() {
        *site = gathered.sites.resources.get(i).cloned().flatten();
        let active = tr.boolean(env, &claim.active)?;
        let first = tr.term(env, &claim.first_addr)?;
        let first = tr.as_address(&first)?;
        let translated_last;
        let last = if claim.first_addr == claim.last_addr {
            &first
        } else {
            let last = tr.term(env, &claim.last_addr)?;
            translated_last = tr.as_address(&last)?;
            &translated_last
        };

        let run = write_spans.admits(&Addresses, &first, last, claim.tail_bytes);
        assert_hard(tr, solver, &active.implies(&run.valid));
        if claim.tail_bytes == 0 {
            continue;
        }

        let fixed = run
            .length
            .filter(|&length| length != 0)
            .map(|length| FixedInterval::new(&first, length, &mut bases));
        intervals.push(Interval {
            active,
            first,
            end: run.end,
            fixed,
        });
    }

    for i in 0..intervals.len() {
        for j in (i + 1)..intervals.len() {
            let a = &intervals[i];
            let b = &intervals[j];
            if let (Some(a), Some(b)) = (&a.fixed, &b.fixed)
                && a.is_apart_from(b)
            {
                continue;
            }
            let both = Bool::and(&[&a.active, &b.active]);
            let apart = Bool::or(&[&a.end.bvule(&b.first), &b.end.bvule(&a.first)]);
            assert_hard(tr, solver, &both.implies(&apart));
        }
    }
    Ok(())
}

struct FixedInterval {
    base: usize,
    offset: u64,
    length: u64,
}

impl FixedInterval {
    fn new(start: &BV, length: u64, bases: &mut HashMap<Vec<BV>, usize>) -> Self {
        let start = start.simplify();
        let (base, offset) = if let Some(offset) = start.as_u64() {
            (Vec::new(), offset)
        } else if start
            .safe_decl()
            .is_ok_and(|decl| decl.kind() == DeclKind::Badd)
        {
            let mut base = Vec::new();
            let mut offset = 0u64;
            for term in start.children() {
                let term = term.as_bv().expect("bit-vector addend");
                if let Some(value) = term.as_u64() {
                    offset = offset.wrapping_add(value);
                } else {
                    base.push(term);
                }
            }
            base.sort_unstable_by_key(Ast::get_z3_ast);
            (base, offset)
        } else {
            (vec![start], 0)
        };
        let next_base = bases.len();
        let base = *bases.entry(base).or_insert(next_base);
        Self {
            base,
            offset,
            length,
        }
    }

    fn is_apart_from(&self, other: &Self) -> bool {
        if self.base != other.base {
            return false;
        }
        let distance = other.offset.wrapping_sub(self.offset);
        distance >= self.length && distance.wrapping_neg() >= other.length
    }
}

fn solver_owned<'a>(
    gathered: &'a SymbolicPath,
    retained: &'a [Option<ModelValue>],
) -> impl Iterator<Item = (usize, &'a DrawVar)> {
    gathered
        .draws
        .iter()
        .zip(retained)
        .enumerate()
        .filter_map(|(i, (draw, sample))| sample.is_none().then_some((i, draw)))
}

fn literal_at(bt: &BaseType, unsigned: i128) -> Option<IndexTerm> {
    match bt {
        BaseType::Bool => Some(IndexTerm::boolean(unsigned != 0)),
        BaseType::Bits(sign, width) => IndexTerm::num_lit(
            austen_lib::gen_dsl::normalise_to_range_big(*sign, *width, &BigInt::from(unsigned)),
            bt,
        ),
        BaseType::Loc(_) => Some(IndexTerm {
            term: Term::Const(Const::Pointer {
                alloc_id: BigInt::ZERO,
                addr: BigInt::from(unsigned),
            }),
            bt: bt.clone(),
        }),
        _ => None,
    }
}
