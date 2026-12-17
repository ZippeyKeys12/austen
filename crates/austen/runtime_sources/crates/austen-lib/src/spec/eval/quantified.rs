use std::ops::Range;

use super::{
    Bindings, Context, MAX_DEPTH, bits, boolean, eval_at, finite_domain_with_defaults,
    resolve_calls,
};
use crate::spec::{
    BaseType, BinOp, DefaultChoices, IndexTerm, PointerOrigin, Scalar, SpecModule, Sym, SymMap,
    SymbolicMapDomain, Term, Value,
};

pub enum QuantifiedCandidates {
    Exact(Range<i128>),
    Sparse(Vec<Range<i128>>),
}

impl QuantifiedCandidates {
    pub fn indices(&self) -> impl Iterator<Item = i128> + '_ {
        let ranges = match self {
            Self::Exact(range) => std::slice::from_ref(range),
            Self::Sparse(ranges) => ranges.as_slice(),
        };
        ranges.iter().cloned().flatten()
    }
}

pub fn quantified_candidates_with_defaults(
    domain: &SymbolicMapDomain,
    permission: &IndexTerm,
    var: &(Sym, BaseType),
    env: &SymMap<Value>,
    module: &SpecModule,
    origins: &dyn Fn(u64) -> PointerOrigin,
    defaults: &DefaultChoices,
) -> Option<QuantifiedCandidates> {
    let span = finite_domain_with_defaults(
        &domain.bounds,
        domain.exact.then_some(&var.1),
        env,
        module,
        origins,
        defaults,
    )?;
    if domain.exact {
        return Some(QuantifiedCandidates::Exact(span));
    }
    if span.is_empty() {
        return Some(QuantifiedCandidates::Sparse(Vec::new()));
    }

    if let BaseType::Bits(sign, width) = var.1
        && [span.start, span.end - 1]
            .into_iter()
            .any(|key| bits(sign, width, key) != Some(Scalar::Bits(sign, width, key.into())))
    {
        return Some(QuantifiedCandidates::Sparse(vec![span]));
    }

    let env = Bindings::root(env);
    let ranges = resolve_calls(module, origins, defaults, |context| {
        Some(intervals(permission, var, &span, &env, context, 0).ranges)
    })?;
    Some(QuantifiedCandidates::Sparse(ranges))
}

struct Intervals {
    ranges: Vec<Range<i128>>,
    total: bool,
}

impl Intervals {
    fn whole(span: &Range<i128>) -> Self {
        Self {
            ranges: vec![span.clone()],
            total: false,
        }
    }
}

fn intervals(
    permission: &IndexTerm,
    var: &(Sym, BaseType),
    span: &Range<i128>,
    env: &Bindings,
    context: Context<'_>,
    depth: usize,
) -> Intervals {
    if depth >= MAX_DEPTH {
        return Intervals::whole(span);
    }
    let residual = || {
        if !permission.free_vars().contains(&var.0)
            && let Some(holds) = eval_at(permission, env, context, depth).and_then(boolean)
        {
            return Intervals {
                ranges: if holds {
                    vec![span.clone()]
                } else {
                    Vec::new()
                },
                total: true,
            };
        }
        Intervals::whole(span)
    };
    let Term::Binop(op, left, right) = &permission.term else {
        return residual();
    };
    match op {
        BinOp::And => {
            let left = intervals(left, var, span, env, context, depth + 1);
            if !left.total || left.ranges.is_empty() {
                return left;
            }
            let right = intervals(right, var, span, env, context, depth + 1);
            Intervals {
                ranges: intersect(&left.ranges, &right.ranges),
                total: right.total,
            }
        }
        BinOp::Or => {
            let left = intervals(left, var, span, env, context, depth + 1);
            if left.ranges.as_slice() == std::slice::from_ref(span) {
                return left;
            }
            let right = intervals(right, var, span, env, context, depth + 1);
            Intervals {
                ranges: union(left.ranges, right.ranges),
                total: left.total && right.total,
            }
        }
        BinOp::Eq | BinOp::Le | BinOp::Lt => {
            let is_index = |term: &IndexTerm| matches!(&term.term, Term::Sym(s) if s == &var.0);
            let (index_on_left, bound) = match (is_index(left), is_index(right)) {
                (true, false) => (true, right),
                (false, true) => (false, left),
                _ => return residual(),
            };
            if bound.free_vars().contains(&var.0) {
                return residual();
            }
            let endpoint = match (eval_at(bound, env, context, depth + 1), &var.1) {
                (Some(Value::Scalar(Scalar::Int(n))), BaseType::Integer) => n,
                (Some(Value::Scalar(Scalar::Bits(sign, width, n))), BaseType::Bits(s, w))
                    if (sign, width) == (*s, *w) =>
                {
                    n
                }
                _ => return residual(),
            };
            let Ok(endpoint) = i128::try_from(endpoint) else {
                return residual();
            };
            let after = endpoint.checked_add(1).unwrap_or(span.end);
            let range = match (op, index_on_left) {
                (BinOp::Eq, _) => span.start.max(endpoint)..span.end.min(after),
                (BinOp::Le, true) => span.start..span.end.min(after),
                (BinOp::Lt, true) => span.start..span.end.min(endpoint),
                (BinOp::Le, false) => span.start.max(endpoint)..span.end,
                (BinOp::Lt, false) => span.start.max(after)..span.end,
                _ => unreachable!(),
            };
            Intervals {
                ranges: (!range.is_empty()).then_some(range).into_iter().collect(),
                total: true,
            }
        }
        _ => residual(),
    }
}

fn intersect(left: &[Range<i128>], right: &[Range<i128>]) -> Vec<Range<i128>> {
    let mut ranges = Vec::new();
    let (mut l, mut r) = (0, 0);
    while let (Some(a), Some(b)) = (left.get(l), right.get(r)) {
        let overlap = a.start.max(b.start)..a.end.min(b.end);
        if !overlap.is_empty() {
            ranges.push(overlap);
        }
        if a.end < b.end {
            l += 1;
        } else {
            r += 1;
        }
    }
    ranges
}

fn union(mut left: Vec<Range<i128>>, right: Vec<Range<i128>>) -> Vec<Range<i128>> {
    left.extend(right);
    left.sort_unstable_by_key(|range| range.start);
    let mut ranges: Vec<Range<i128>> = Vec::new();
    for range in left {
        if let Some(last) = ranges.last_mut()
            && range.start <= last.end
        {
            last.end = last.end.max(range.end);
        } else {
            ranges.push(range);
        }
    }
    ranges
}
