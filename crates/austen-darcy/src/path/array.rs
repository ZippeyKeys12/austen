use austen_lib::gen_dsl::choice::translate::MAX_CALL_DEPTH;
use austen_lib::gen_dsl::{
    BaseType, Const, GenDef, GenModule, GenTerm, GenTermKind, IndexTerm, Scalar, Sctype, Sign,
    Substitution, Sym, Term, Value, uintptr_bt,
};

use austen_lib::gen_dsl::passes::size_generators::entry_assertion;

use super::Dual;

pub(super) struct ArrayBody<'a> {
    pub(super) draw: &'a GenTerm,
    pub(super) asgn_term: &'a GenTerm,
    base: &'a IndexTerm,
    pub(super) ct: &'a Sctype,
    pub(super) call_args: Option<&'a [IndexTerm]>,
    widen_to_integer: bool,
}

impl ArrayBody<'_> {
    pub(super) fn endpoints(
        &self,
        lower: IndexTerm,
        upper: IndexTerm,
        symbolic: &Substitution,
    ) -> (IndexTerm, IndexTerm) {
        let base = self.base.subst(symbolic);
        let at = |base, bound: IndexTerm| {
            IndexTerm::array_shift_cast(base, self.ct.clone(), bound.subst(symbolic))
        };
        (at(base.clone(), lower), at(base, upper))
    }

    pub(super) fn result(&self, draw: Dual) -> Dual {
        if self.widen_to_integer {
            Dual {
                sampled: draw
                    .sampled
                    .and_then(|v| v.as_integer())
                    .map(|n| Value::Scalar(Scalar::Int(n))),
                symbolic: IndexTerm::cast(BaseType::Integer, draw.symbolic),
            }
        } else {
            draw
        }
    }
}

fn returned_body(mut term: &GenTerm) -> &GenTerm {
    loop {
        term = match &term.term {
            GenTermKind::Scope { body, .. } => body,
            GenTermKind::LetStar { var, value, rest } => match &rest.term {
                GenTermKind::Return(it)
                    if it.as_sym() == Some(var)
                        && !matches!(value.term, GenTermKind::Arbitrary) =>
                {
                    value
                }
                _ => return term,
            },
            _ => return term,
        };
    }
}

pub(super) fn parameter_index(def: &GenDef, param: &Sym) -> Option<usize> {
    def.iargs.iter().rposition(|(p, _)| p == param)
}

fn helper_body<'a>(
    def: &'a GenDef,
    args: &[IndexTerm],
    map_var: &Sym,
    symbolic: &Substitution,
) -> Option<&'a GenTerm> {
    let GenTermKind::Assert { constraint, rest } = &def.body.term else {
        return Some(&def.body);
    };
    let size = def.size_arg.as_ref()?;
    let actual = &args[parameter_index(def, size)?];
    if actual.free_vars().contains(map_var) {
        return None;
    }
    let fixed = actual.subst(symbolic);
    let Term::Const(Const::Bits((Sign::Unsigned, 64), n)) = &fixed.term else {
        return None;
    };
    let size_value = u64::try_from(n).ok()?;
    (size_value > 0 && *constraint == entry_assertion(def)?).then_some(rest)
}

pub(super) fn array_body<'a>(
    map_var: &Sym,
    map_var_bt: &BaseType,
    mut body: &'a GenTerm,
    module: &'a GenModule,
    symbolic: &Substitution,
    depth: usize,
) -> Option<ArrayBody<'a>> {
    let element_type = &body.bt;
    body = returned_body(body);
    let call = if let GenTermKind::Call { fsym, args } = &body.term {
        let def = module.resolve_call(fsym, args.len()).ok()?;
        if depth >= MAX_CALL_DEPTH || def.rec_size_arg.is_some() {
            return None;
        }
        body = helper_body(def, args, map_var, symbolic)?;
        Some((def, args.as_slice()))
    } else {
        None
    };

    let mut assignment = None;
    body = returned_body(body);
    if let GenTermKind::Asgn {
        addr,
        ct,
        value,
        rest,
    } = &body.term
        && matches!(value.term, Term::Const(Const::InputDefault(_)))
    {
        assignment = Some((body, addr, ct));
        body = returned_body(rest);
    }
    let GenTermKind::LetStar {
        var: draw,
        value,
        rest,
    } = &body.term
    else {
        return None;
    };
    if !matches!(value.term, GenTermKind::Arbitrary) {
        return None;
    }

    let result = array_tail(rest, draw, &mut assignment)?;
    let (asgn_term, mut addr, ct) = assignment?;
    if result.bt != *element_type {
        return None;
    }
    let widen_to_integer = match &result.term {
        Term::Sym(sym) if sym == draw && result.bt == value.bt => false,
        Term::Cast(BaseType::Integer, inner)
            if result.bt == BaseType::Integer
                && inner.as_sym() == Some(draw)
                && inner.bt == value.bt
                && matches!(value.bt, BaseType::Bits(..)) =>
        {
            true
        }
        _ => return None,
    };
    if let Some((def, args)) = call {
        let ptr = addr.as_sym()?;
        if ptr == draw {
            return None;
        }
        let pointer_arg = parameter_index(def, ptr)?;
        addr = &args[pointer_arg];
        if args
            .iter()
            .enumerate()
            .any(|(i, arg)| i != pointer_arg && !simple_argument(arg))
        {
            return None;
        }
    }
    let Term::ArrayShift {
        base,
        ct: shifted_ct,
        index,
    } = &addr.term
    else {
        return None;
    };
    let free = base.free_vars();
    if shifted_ct != ct
        || !is_map_index(index, map_var, map_var_bt)
        || free.contains(map_var)
        || (call.is_some() && !simple_argument(base))
        || (call.is_none() && (draw == map_var || free.contains(draw)))
    {
        return None;
    }
    Some(ArrayBody {
        draw: value,
        asgn_term,
        base,
        ct,
        call_args: call.map(|(_, args)| args),
        widen_to_integer,
    })
}

fn simple_argument(arg: &IndexTerm) -> bool {
    match &arg.term {
        Term::Const(Const::InputDefault(_)) => false,
        Term::Sym(_) | Term::Const(_) => true,
        _ => false,
    }
}

fn array_tail<'a>(
    term: &'a GenTerm,
    draw: &Sym,
    assignment: &mut Option<(&'a GenTerm, &'a IndexTerm, &'a Sctype)>,
) -> Option<&'a IndexTerm> {
    match &term.term {
        GenTermKind::Asgn {
            addr,
            ct,
            value,
            rest,
        } if value.as_sym() == Some(draw) && assignment.is_none() => {
            *assignment = Some((term, addr, ct));
            array_tail(rest, draw, assignment)
        }
        GenTermKind::LetStar { var, value, rest }
            if recording_only(value, draw) && !rest.free_vars().contains(var) =>
        {
            array_tail(rest, draw, assignment)
        }
        GenTermKind::WriteChoice { value, rest, .. } if value.as_sym() == Some(draw) => {
            array_tail(rest, draw, assignment)
        }
        GenTermKind::Scope { body, .. } => array_tail(body, draw, assignment),
        GenTermKind::Return(value) => Some(value),
        _ => None,
    }
}

fn recording_only(term: &GenTerm, draw: &Sym) -> bool {
    match &term.term {
        GenTermKind::Return(value) => matches!(value.term, Term::Const(Const::Unit)),
        GenTermKind::WriteChoice { value, rest, .. } => {
            value.as_sym() == Some(draw) && recording_only(rest, draw)
        }
        GenTermKind::Scope { body, .. } => recording_only(body, draw),
        GenTermKind::LetStar { value, rest, .. } => {
            recording_only(value, draw) && recording_only(rest, draw)
        }
        _ => false,
    }
}

fn is_map_index(term: &IndexTerm, var: &Sym, var_bt: &BaseType) -> bool {
    match &term.term {
        Term::Sym(sym) => sym == var && term.bt == *var_bt && *var_bt == uintptr_bt(),
        Term::Cast(target, inner)
            if *target == uintptr_bt()
                && term.bt == *target
                && inner.bt == *var_bt
                && (matches!(var_bt, BaseType::Bits(_, width) if *width <= 64)
                    || *var_bt == BaseType::Integer) =>
        {
            matches!(&inner.term, Term::Sym(sym) if sym == var)
        }
        _ => false,
    }
}
