use std::collections::{BTreeMap, BTreeSet};

use austen_lib::gen_dsl::{
    BaseType, BinOp, IndexTerm, LogicalConstraint, Region, Sym, SymGen, Term, uintptr_bt,
};

use austen_lib::take_authority::{OwnershipLogic, extent_fits, owners_agree, root_fits};

use super::{PathFact, ResourceClaim, SymbolicPath, and, bool_binop, implies, ite_term, word};
use crate::map_plan::binop;

struct Terms;

impl OwnershipLogic for Terms {
    type Address = IndexTerm;
    type Owner = IndexTerm;
    type Condition = IndexTerm;

    fn le(&self, left: IndexTerm, right: IndexTerm) -> IndexTerm {
        IndexTerm::le(left, right)
    }

    fn lt(&self, left: IndexTerm, right: IndexTerm) -> IndexTerm {
        IndexTerm::lt(left, right)
    }

    fn same_owner(&self, left: IndexTerm, right: IndexTerm) -> IndexTerm {
        IndexTerm::eq(left, right)
    }

    fn and(&self, left: IndexTerm, right: IndexTerm) -> IndexTerm {
        and(left, right)
    }

    fn or(&self, left: IndexTerm, right: IndexTerm) -> IndexTerm {
        bool_binop(BinOp::Or, left, right)
    }
}

fn address(t: &IndexTerm) -> IndexTerm {
    IndexTerm::cast(uintptr_bt(), t.clone())
}

struct Sources<'a> {
    definitions: BTreeMap<&'a Sym, &'a IndexTerm>,
    draws: BTreeSet<&'a Sym>,
    heap: Region,
}

type Alternatives<'a> = BTreeMap<&'a IndexTerm, Vec<IndexTerm>>;

impl<'a> Sources<'a> {
    fn is_draw(&self, term: &IndexTerm) -> bool {
        term.as_sym().is_some_and(|sym| self.draws.contains(sym))
    }

    fn base(&self, mut term: &'a IndexTerm) -> &'a IndexTerm {
        loop {
            term = match &term.term {
                Term::Sym(sym) => match self.definitions.get(sym) {
                    Some(value) => value,
                    None => return term,
                },
                Term::ArrayShift { base, .. } | Term::MemberShift(base, ..) => base,
                Term::Cast(BaseType::Loc(_), base) if matches!(base.bt, BaseType::Loc(_)) => base,
                _ => return term,
            };
        }
    }

    fn pointer(&self, term: &'a IndexTerm, guard: IndexTerm, out: &mut Alternatives<'a>) {
        let base = self.base(term);
        match &base.term {
            Term::Ite(condition, yes, no) => {
                self.pointer(yes, and(guard.clone(), *condition.clone()), out);
                self.pointer(no, and(guard, IndexTerm::not_(*condition.clone())), out);
            }
            Term::Cast(BaseType::Loc(_), integer) => {
                let mut roots = Alternatives::new();
                self.integer_roots(integer, IndexTerm::boolean(true), &mut roots);
                if roots.is_empty() {
                    out.entry(base).or_default().push(guard);
                    return;
                }
                let addr = address(base);
                let in_heap = root_fits(
                    &Terms,
                    addr,
                    word(self.heap.base.max(1)),
                    word(self.heap.base + self.heap.size),
                    false,
                );
                let mut present = Vec::new();
                for (root, choices) in roots {
                    let tracked = and(in_heap.clone(), any(choices));
                    out.entry(root)
                        .or_default()
                        .push(and(guard.clone(), tracked.clone()));
                    present.push(tracked);
                }
                out.entry(base)
                    .or_default()
                    .push(and(guard, IndexTerm::not_(any(present))));
            }
            _ => out.entry(base).or_default().push(guard),
        }
    }

    fn integer_roots(&self, term: &'a IndexTerm, guard: IndexTerm, out: &mut Alternatives<'a>) {
        let base = self.base(term);
        match &base.term {
            Term::Sym(_) if self.is_draw(base) => out.entry(base).or_default().push(guard),
            Term::Cast(_, operand) | Term::Unop(_, operand) => {
                self.integer_roots(operand, guard, out);
            }
            Term::Binop(_, left, right) => {
                self.integer_roots(left, guard.clone(), out);
                self.integer_roots(right, guard, out);
            }
            Term::Ite(condition, yes, no) => {
                self.integer_roots(yes, and(guard.clone(), *condition.clone()), out);
                self.integer_roots(no, and(guard, IndexTerm::not_(*condition.clone())), out);
            }
            _ => {}
        }
    }
}

fn all(terms: Vec<IndexTerm>) -> IndexTerm {
    balanced(terms, true, and)
}

fn any(terms: Vec<IndexTerm>) -> IndexTerm {
    balanced(terms, false, |left, right| {
        bool_binop(BinOp::Or, left, right)
    })
}

fn balanced(
    mut terms: Vec<IndexTerm>,
    empty: bool,
    join: fn(IndexTerm, IndexTerm) -> IndexTerm,
) -> IndexTerm {
    match terms.len() {
        0 => IndexTerm::boolean(empty),
        1 => terms.pop().unwrap(),
        n => {
            let right = terms.split_off(n / 2);
            join(balanced(terms, empty, join), balanced(right, empty, join))
        }
    }
}

struct Claim<'a> {
    site: usize,
    extent: &'a ResourceClaim,
    active: IndexTerm,
}

struct Recovered<'a> {
    site: usize,
    base: &'a IndexTerm,
    root: IndexTerm,
    active: IndexTerm,
    owner: IndexTerm,
    claims: Vec<Claim<'a>>,
}

fn first_live(
    claims: &[Claim<'_>],
    syms: &mut SymGen,
    facts: &mut Vec<SitedFact>,
) -> (IndexTerm, IndexTerm) {
    if let [claim] = claims {
        return (claim.active.clone(), address(&claim.extent.first_addr));
    }
    let (left, right) = claims.split_at(claims.len() / 2);
    let (left_active, left_addr) = first_live(left, syms, facts);
    let (right_active, right_addr) = first_live(right, syms, facts);
    let left_active = bind(left[0].site, left_active, syms, facts);
    (
        bool_binop(BinOp::Or, left_active.clone(), right_active),
        ite_term(left_active, left_addr, right_addr),
    )
}

fn region_bound(regions: &[Region], addr: &IndexTerm, bound: fn(Region) -> u64) -> IndexTerm {
    if let [region] = regions {
        return word(bound(*region));
    }
    let (left, right) = regions.split_at(regions.len() / 2);
    ite_term(
        IndexTerm::lt(addr.clone(), word(right[0].base)),
        region_bound(left, addr, bound),
        region_bound(right, addr, bound),
    )
}

type SitedFact = (usize, PathFact);

fn assertion(site: usize, term: IndexTerm) -> SitedFact {
    (site, PathFact::Assertion(LogicalConstraint::T(term)))
}

fn bind(site: usize, value: IndexTerm, syms: &mut SymGen, facts: &mut Vec<SitedFact>) -> IndexTerm {
    if matches!(value.term, Term::Const(_) | Term::Sym(_)) {
        return value;
    }
    let sym = syms.fresh("darcy-owner");
    let name = IndexTerm::sym(sym.clone(), value.bt.clone());
    facts.push((site, PathFact::Let { sym, value }));
    name
}

fn or_zero(active: &IndexTerm, value: IndexTerm) -> IndexTerm {
    if active.is_true() {
        value
    } else {
        ite_term(active.clone(), value, word(0))
    }
}

pub(super) fn facts(
    path: &SymbolicPath,
    heap: Region,
    regions: &[Region],
    spec: bool,
    syms: &mut SymGen,
) -> Vec<SitedFact> {
    if path.resources.is_empty() || regions.is_empty() || regions == [heap] {
        return vec![];
    }
    if path.resources.iter().all(|claim| {
        claim.tail_bytes == 0
            || claim.active.is_false()
            || (claim.first_addr == claim.last_addr
                && matches!(claim.first_addr.term, Term::Const(_) | Term::Sym(_)))
    }) && path.definitions().next().is_none()
    {
        return vec![];
    }
    let sources = Sources {
        definitions: path.definitions().collect(),
        draws: path
            .draws
            .iter()
            .filter(|draw| matches!(draw.bt, BaseType::Loc(_)))
            .map(|draw| &draw.sym)
            .collect(),
        heap,
    };
    let mut groups: BTreeMap<&IndexTerm, Vec<Claim<'_>>> = BTreeMap::new();
    for (site, extent) in path.resources.iter().enumerate() {
        if extent.tail_bytes == 0 || extent.active.is_false() {
            continue;
        }
        let mut alternatives = Alternatives::new();
        sources.pointer(
            &extent.first_addr,
            IndexTerm::boolean(true),
            &mut alternatives,
        );
        for (base, guards) in alternatives {
            if !spec && !sources.is_draw(base) {
                continue;
            }
            groups.entry(base).or_default().push(Claim {
                site,
                extent,
                active: and(extent.active.clone(), any(guards)),
            });
        }
    }
    if groups.iter().all(|(base, claims)| {
        claims.iter().all(|claim| {
            *base == &claim.extent.first_addr && claim.extent.first_addr == claim.extent.last_addr
        })
    }) {
        return vec![];
    }
    let mut facts = Vec::new();
    let mut recovered = Vec::new();
    for (base, claims) in groups {
        let site = claims[0].site;
        let claims: Vec<_> = claims
            .into_iter()
            .map(|mut claim| {
                claim.active = bind(claim.site, claim.active, syms, &mut facts);
                claim
            })
            .collect();
        let (active, first) =
            if let Some(claim) = claims.iter().find(|claim| claim.active.is_true()) {
                (IndexTerm::boolean(true), address(&claim.extent.first_addr))
            } else {
                first_live(&claims, syms, &mut facts)
            };
        let active = bind(site, active, syms, &mut facts);
        let first = bind(site, or_zero(&active, first), syms, &mut facts);
        let lower = bind(
            site,
            region_bound(regions, &first, |region| region.base),
            syms,
            &mut facts,
        );
        let upper = bind(
            site,
            region_bound(regions, &first, |region| region.base + region.size),
            syms,
            &mut facts,
        );
        let root = address(base);
        let drawn = sources.is_draw(base);
        let root_in_region = root_fits(&Terms, root.clone(), lower.clone(), upper.clone(), drawn);
        let root_owned = if drawn && sources.heap.size != 0 {
            let heap_owned =
                IndexTerm::eq(upper.clone(), word(sources.heap.base + sources.heap.size));
            bool_binop(BinOp::Or, heap_owned, root_in_region)
        } else {
            root_in_region
        };
        facts.push(assertion(site, implies(active.clone(), root_owned)));

        let fits = all(claims
            .iter()
            .map(|claim| {
                let extent = claim.extent;
                let end = binop(
                    BinOp::Add,
                    address(&extent.last_addr),
                    word(extent.tail_bytes),
                    &uintptr_bt(),
                );
                implies(
                    claim.active.clone(),
                    extent_fits(
                        &Terms,
                        address(&extent.first_addr),
                        end,
                        lower.clone(),
                        upper.clone(),
                    ),
                )
            })
            .collect());
        facts.push(assertion(site, fits));
        if drawn {
            recovered.push(Recovered {
                site,
                base,
                root,
                active,
                owner: upper,
                claims,
            });
        }
    }

    check_recovered_aliases(&recovered, syms, &mut facts);
    facts
}

fn check_recovered_aliases(
    recovered: &[Recovered<'_>],
    syms: &mut SymGen,
    facts: &mut Vec<SitedFact>,
) {
    if recovered.len() < 2 {
        return;
    }
    let needs_final_table = recovered.iter().any(|group| {
        group.claims.iter().any(|claim| {
            let extent = claim.extent;
            extent.first_addr == extent.last_addr && group.base != &extent.first_addr
        })
    });
    let ty = BaseType::make_map(uintptr_bt(), uintptr_bt());
    let mut table = IndexTerm {
        bt: ty.clone(),
        term: Term::MapConst(uintptr_bt(), Box::new(word(0))),
    };
    for (i, group) in recovered.iter().enumerate() {
        if i != 0 {
            let nonnull = IndexTerm::not_(IndexTerm::eq(group.root.clone(), word(0)));
            let agrees = agrees_at(&table, &group.root, &group.owner);
            facts.push(assertion(
                group.site,
                implies(and(group.active.clone(), nonnull), agrees),
            ));
        }
        if i + 1 < recovered.len() || needs_final_table {
            let key = or_zero(&group.active, group.root.clone());
            let update = IndexTerm {
                bt: ty.clone(),
                term: Term::MapSet(
                    Box::new(table),
                    Box::new(key),
                    Box::new(group.owner.clone()),
                ),
            };
            table = bind(group.site, update, syms, facts);
        }
    }

    for group in recovered {
        for claim in &group.claims {
            let extent = claim.extent;
            if extent.first_addr == extent.last_addr {
                if group.base != &extent.first_addr {
                    let first = address(&extent.first_addr);
                    let agrees = agrees_at(&table, &first, &group.owner);
                    facts.push(assertion(claim.site, implies(claim.active.clone(), agrees)));
                }
            } else {
                let first = address(&extent.first_addr);
                let last = address(&extent.last_addr);
                let compatible = all(recovered
                    .iter()
                    .filter(|other| other.base != group.base)
                    .map(|other| {
                        let conflict = and(
                            other.active.clone(),
                            IndexTerm::not_(
                                Terms.same_owner(other.owner.clone(), group.owner.clone()),
                            ),
                        );
                        let in_span = and(
                            IndexTerm::le(first.clone(), other.root.clone()),
                            IndexTerm::le(other.root.clone(), last.clone()),
                        );
                        let at_start = if extent.tail_bytes == 1 {
                            in_span
                        } else {
                            let offset =
                                binop(BinOp::Sub, other.root.clone(), first.clone(), &uintptr_bt());
                            let remainder =
                                binop(BinOp::Rem, offset, word(extent.tail_bytes), &uintptr_bt());
                            and(in_span, IndexTerm::eq(remainder, word(0)))
                        };
                        implies(conflict, IndexTerm::not_(at_start))
                    })
                    .collect());
                facts.push(assertion(
                    claim.site,
                    implies(claim.active.clone(), compatible),
                ));
            }
        }
    }
}

fn agrees_at(table: &IndexTerm, address: &IndexTerm, owner: &IndexTerm) -> IndexTerm {
    let prior = IndexTerm::map_get(table.clone(), address.clone());
    owners_agree(
        &Terms,
        IndexTerm::eq(prior.clone(), word(0)),
        prior,
        owner.clone(),
    )
}
