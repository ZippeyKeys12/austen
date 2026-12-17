use num_bigint::BigInt;

use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, GenModule, IndexTerm, MapDomainError, Sign, Substitution, Sym, SymMap,
    SymbolicMapBounds, SymbolicMapDomain, Term, UnOp, Value, bits_range, eval_in,
    normalise_to_range_big, symbolic_map_domain,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct MapPlan {
    lower: IndexTerm,
    upper: IndexTerm,
    nonempty: IndexTerm,
    length_constraint: IndexTerm,
    key_bt: BaseType,
    candidates: Candidates,
    exact_bounds: Option<SymbolicMapBounds>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Candidates {
    Contiguous(usize),
    Mathematical(usize),
    Explicit(Vec<IndexTerm>),
}

impl MapPlan {
    pub(crate) fn new(
        permission: &IndexTerm,
        var: &Sym,
        var_bt: &BaseType,
        ctx: &GenModule,
        max_array_length: usize,
    ) -> Result<Self, MapDomainError> {
        let max_array_length = max_array_length.clamp(
            1,
            austen_lib::gen_dsl::choice::translate::MAX_MAP_ITERATIONS as usize,
        );
        let SymbolicMapDomain {
            bounds: source,
            exact,
        } = symbolic_map_domain(permission, var, var_bt)?;
        if !exact {
            return Self::static_bounded(permission, var, var_bt, source, ctx, max_array_length);
        }
        if !source.at_type(var_bt) {
            return Self::mathematical(source, var_bt, ctx, max_array_length);
        }
        let candidate_count =
            potential_count(numeric_endpoints(&source, ctx), var_bt, max_array_length);
        let lower = effective_lower(&source, var_bt)?;
        let upper = effective_upper(&source, var_bt)?;
        let nonempty = substitute_var(permission, var, lower.clone());
        let bounded_length = match type_cardinality(var_bt) {
            Some(cardinality) if cardinality <= max_array_length => IndexTerm::boolean(true),
            _ => {
                let first_past_cap = offset_from(lower.clone(), max_array_length, var_bt)?;
                negate(substitute_var(permission, var, first_past_cap))
            }
        };
        let length_constraint = bool_binop(BinOp::Implies, nonempty.clone(), bounded_length);

        Ok(Self {
            lower,
            upper,
            nonempty,
            length_constraint,
            key_bt: var_bt.clone(),
            candidates: Candidates::Contiguous(candidate_count),
            exact_bounds: Some(source),
        })
    }

    fn mathematical(
        mut source: SymbolicMapBounds,
        var_bt: &BaseType,
        ctx: &GenModule,
        max_array_length: usize,
    ) -> Result<Self, MapDomainError> {
        let integer = BaseType::Integer;
        let widen = |term| IndexTerm {
            term: Term::Cast(integer.clone(), Box::new(term)),
            bt: integer.clone(),
        };
        source.lower = widen(source.lower);
        source.upper = widen(source.upper);
        let mut lower = effective_lower(&source, &integer)?;
        let mut upper = effective_upper(&source, &integer)?;
        if let BaseType::Bits(sign, width) = *var_bt {
            let (min, max) = bits_range(sign, width);
            let min = IndexTerm::num_lit(min, &integer).unwrap();
            let max = IndexTerm::num_lit(max, &integer).unwrap();
            lower = integer_ite(IndexTerm::lt(lower.clone(), min.clone()), min, lower);
            upper = integer_ite(IndexTerm::lt(max.clone(), upper.clone()), max, upper);
        }
        let candidate_count = potential_count(
            (endpoint_value(&lower, ctx), endpoint_value(&upper, ctx)),
            var_bt,
            max_array_length,
        );
        let nonempty = IndexTerm::le(lower.clone(), upper.clone());
        let first_past_cap = offset_from(lower.clone(), max_array_length, &integer)?;
        let length_constraint = IndexTerm::lt(upper.clone(), first_past_cap);
        Ok(Self {
            lower,
            upper,
            nonempty,
            length_constraint,
            key_bt: var_bt.clone(),
            candidates: Candidates::Mathematical(candidate_count),
            exact_bounds: None,
        })
    }

    fn static_bounded(
        permission: &IndexTerm,
        var: &Sym,
        var_bt: &BaseType,
        SymbolicMapBounds { lower, upper, .. }: SymbolicMapBounds,
        ctx: &GenModule,
        max_array_length: usize,
    ) -> Result<Self, MapDomainError> {
        let lo = endpoint_value(&lower, ctx).ok_or(MapDomainError::Unevaluatable)?;
        let inclusive_hi = endpoint_value(&upper, ctx).ok_or(MapDomainError::Unevaluatable)?;
        let hi = inclusive_hi
            .checked_add(1)
            .ok_or(MapDomainError::Unevaluatable)?;
        let span = if hi <= lo {
            0
        } else {
            hi.checked_sub(lo).ok_or(MapDomainError::Unevaluatable)?
        };
        if span > max_array_length as i128 {
            return Err(MapDomainError::TooLarge { lo, hi });
        }

        let mut explicit_candidates = Vec::with_capacity(span as usize);
        for key in lo..hi {
            explicit_candidates.push(
                IndexTerm::num_lit(BigInt::from(key), var_bt)
                    .ok_or(MapDomainError::Unevaluatable)?,
            );
        }
        let nonempty = explicit_candidates
            .iter()
            .cloned()
            .map(|key| substitute_var(permission, var, key))
            .reduce(|left, right| bool_binop(BinOp::Or, left, right))
            .unwrap_or_else(|| IndexTerm::boolean(false));
        Ok(Self {
            lower,
            upper,
            nonempty,
            length_constraint: IndexTerm::boolean(true),
            key_bt: var_bt.clone(),
            candidates: Candidates::Explicit(explicit_candidates),
            exact_bounds: None,
        })
    }

    pub(crate) fn lower(&self) -> IndexTerm {
        IndexTerm::cast(self.key_bt.clone(), self.lower.clone())
    }

    pub(crate) fn upper(&self) -> IndexTerm {
        IndexTerm::cast(self.key_bt.clone(), self.upper.clone())
    }

    pub(crate) fn nonempty(&self) -> &IndexTerm {
        &self.nonempty
    }

    pub(crate) fn length_constraint(&self) -> &IndexTerm {
        &self.length_constraint
    }

    pub(crate) fn candidate_count(&self) -> usize {
        match &self.candidates {
            Candidates::Contiguous(count) | Candidates::Mathematical(count) => *count,
            Candidates::Explicit(keys) => keys.len(),
        }
    }

    pub(crate) fn is_contiguous(&self) -> bool {
        !matches!(self.candidates, Candidates::Explicit(_))
    }

    pub(crate) fn integer_quantifier_pool(
        &self,
        max_array_length: usize,
    ) -> Option<(&SymbolicMapBounds, Vec<IndexTerm>)> {
        let Candidates::Contiguous(count) = self.candidates else {
            return None;
        };
        if self.key_bt != BaseType::Integer
            || count != max_array_length.max(1)
            || count > austen_lib::gen_dsl::passes::DEFAULT_MAX_ARRAY_LENGTH
        {
            return None;
        }
        let bounds = self.exact_bounds.as_ref()?;
        if !matches!(self.lower.term, Term::Const(Const::Z(_))) {
            return None;
        }
        let keys = (0..count).map(|offset| self.candidate(offset).ok());
        Some((bounds, keys.collect::<Option<_>>()?))
    }

    fn candidate(&self, offset: usize) -> Result<IndexTerm, MapDomainError> {
        match &self.candidates {
            Candidates::Explicit(keys) => Ok(keys[offset].clone()),
            _ if offset == 0 => Ok(self.lower.clone()),
            _ => offset_from(self.lower.clone(), offset, &self.lower.bt),
        }
    }

    pub(crate) fn candidate_at(
        &self,
        offset: usize,
        permission: &IndexTerm,
        var: &Sym,
    ) -> Result<(IndexTerm, IndexTerm), MapDomainError> {
        if offset >= self.candidate_count() {
            return Err(MapDomainError::TooLarge {
                lo: 0,
                hi: i128::try_from(offset).unwrap_or(i128::MAX),
            });
        }
        let candidate = self.candidate(offset)?;
        if matches!(self.candidates, Candidates::Mathematical(_)) {
            let key = IndexTerm::cast(self.key_bt.clone(), candidate.clone());
            Ok((key, IndexTerm::le(candidate, self.upper.clone())))
        } else {
            let membership = substitute_var(permission, var, candidate.clone());
            Ok((candidate, membership))
        }
    }
}

fn integer_ite(cond: IndexTerm, then_: IndexTerm, else_: IndexTerm) -> IndexTerm {
    IndexTerm {
        term: Term::Ite(Box::new(cond), Box::new(then_), Box::new(else_)),
        bt: BaseType::Integer,
    }
}

fn effective_lower(bounds: &SymbolicMapBounds, bt: &BaseType) -> Result<IndexTerm, MapDomainError> {
    if bounds.lower_inclusive {
        Ok(bounds.lower.clone())
    } else {
        offset_from(bounds.lower.clone(), 1, bt)
    }
}

fn effective_upper(bounds: &SymbolicMapBounds, bt: &BaseType) -> Result<IndexTerm, MapDomainError> {
    if bounds.upper_inclusive {
        Ok(bounds.upper.clone())
    } else {
        let one = offset_literal(1, bt).ok_or(MapDomainError::Unevaluatable)?;
        Ok(binop(BinOp::Sub, bounds.upper.clone(), one, bt))
    }
}

fn offset_from(base: IndexTerm, offset: usize, bt: &BaseType) -> Result<IndexTerm, MapDomainError> {
    if *bt == BaseType::Integer
        && let Term::Const(Const::Z(value)) = &base.term
    {
        return IndexTerm::num_lit(value + offset, bt).ok_or(MapDomainError::Unevaluatable);
    }
    let offset = offset_literal(offset, bt).ok_or(MapDomainError::Unevaluatable)?;
    Ok(binop(BinOp::Add, base, offset, bt))
}

fn offset_literal(offset: usize, bt: &BaseType) -> Option<IndexTerm> {
    let value = BigInt::from(offset);
    let value = match bt {
        BaseType::Bits(sign, width) => normalise_to_range_big(*sign, *width, &value),
        BaseType::Integer => value,
        _ => return None,
    };
    IndexTerm::num_lit(value, bt)
}

pub(crate) fn binop(op: BinOp, left: IndexTerm, right: IndexTerm, bt: &BaseType) -> IndexTerm {
    IndexTerm {
        term: Term::Binop(op, Box::new(left), Box::new(right)),
        bt: bt.clone(),
    }
}

pub(crate) fn bool_binop(op: BinOp, left: IndexTerm, right: IndexTerm) -> IndexTerm {
    IndexTerm {
        term: Term::Binop(op, Box::new(left), Box::new(right)),
        bt: BaseType::Bool,
    }
}

pub(crate) fn negate(term: IndexTerm) -> IndexTerm {
    IndexTerm {
        term: Term::Unop(UnOp::Not, Box::new(term)),
        bt: BaseType::Bool,
    }
}

pub(crate) fn substitute_var(term: &IndexTerm, var: &Sym, value: IndexTerm) -> IndexTerm {
    let mut subst = Substitution::new();
    subst.insert(var.clone(), value);
    term.subst(&subst)
}

fn endpoint_value(term: &IndexTerm, ctx: &GenModule) -> Option<i128> {
    eval_in(term, &SymMap::<Value>::new(), ctx)?.as_int()
}

fn numeric_endpoints(bounds: &SymbolicMapBounds, ctx: &GenModule) -> (Option<i128>, Option<i128>) {
    let lower = endpoint_value(&bounds.lower, ctx).and_then(|n| {
        if bounds.lower_inclusive {
            Some(n)
        } else {
            n.checked_add(1)
        }
    });
    let upper = endpoint_value(&bounds.upper, ctx).and_then(|n| {
        if bounds.upper_inclusive {
            Some(n)
        } else {
            n.checked_sub(1)
        }
    });
    (lower, upper)
}

fn potential_count(
    endpoints: (Option<i128>, Option<i128>),
    bt: &BaseType,
    max_array_length: usize,
) -> usize {
    let cap = type_cardinality(bt)
        .unwrap_or(max_array_length)
        .min(max_array_length);
    let count = match endpoints {
        (Some(lower), Some(upper)) => upper.checked_sub(lower).and_then(|n| n.checked_add(1)),
        (None, Some(upper)) if matches!(bt, BaseType::Bits(Sign::Unsigned, _)) => {
            upper.checked_add(1)
        }
        _ => return cap,
    };
    match count {
        Some(count) if count <= 0 => 0,
        Some(count) => usize::try_from(count).unwrap_or(cap).min(cap),
        None => cap,
    }
}

fn type_cardinality(bt: &BaseType) -> Option<usize> {
    let BaseType::Bits(_, width) = bt else {
        return None;
    };
    1usize.checked_shl(u32::from(*width))
}
