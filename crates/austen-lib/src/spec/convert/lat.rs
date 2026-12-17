use crate::gen_dsl::passes::destruct_arbitrary::arbitrary_of_sctype;
use crate::gen_dsl::{BaseType, GenTerm, IndexTerm, Sctype, SymMap, SymSet};
use crate::spec::{Lat, Request, RequestName};

use crate::spec::convert::{ConvertError, Cx};

type Draw<'l> = (crate::gen_dsl::Sym, BaseType, Option<&'l Sctype>);

fn transform_vars<'l>(generated: &SymSet, lat: &'l Lat<IndexTerm>) -> (SymSet, Vec<Draw<'l>>) {
    let mut owned = None;
    let (bound, mut mentioned): (SymSet, SymMap<BaseType>) = match lat {
        Lat::Define((x, it), _) => (SymSet::from([x.clone()]), it.free_vars_bts()),
        Lat::Resource((x, (req, bt)), _) => {
            let mut vars = req.free_vars_bts();
            if let Request::P {
                name: RequestName::Owned(ct, _),
                ..
            } = req
            {
                vars.insert(x.clone(), bt.clone());
                owned = Some((x, ct));
            }
            (SymSet::from([x.clone()]), vars)
        }
        Lat::Constraint(lc, _) => (SymSet::new(), lc.free_vars_bts()),
        Lat::I(it) => (SymSet::new(), it.free_vars_bts()),
    };
    mentioned.retain(|sym, _| !generated.contains(sym));
    let draws: Vec<Draw<'l>> = mentioned
        .into_iter()
        .map(|(sym, bt)| {
            let ct = owned.filter(|(x, _)| **x == sym).map(|(_, ct)| ct);
            (sym, bt, ct)
        })
        .collect();
    let mut generated = generated.clone();
    generated.extend(draws.iter().map(|(sym, _, _)| sym.clone()));
    generated.extend(bound);
    (generated, draws)
}

fn map_bt(bt: &BaseType) -> Result<(BaseType, BaseType), ConvertError> {
    match bt {
        BaseType::Map(key, value) => Ok(((**key).clone(), (**value).clone())),
        other => Err(ConvertError::NotAMapBaseType { bt: other.clone() }),
    }
}

fn predicate_global_actuals(cx: &Cx<'_>, name: &crate::gen_dsl::Sym) -> Vec<IndexTerm> {
    cx.predicate_global_iargs(name)
        .into_iter()
        .map(|(sym, bt)| IndexTerm::sym(sym, bt))
        .collect()
}

fn check_bool_binding(
    mut ct: &Sctype,
    binder: &crate::gen_dsl::Sym,
    bt: &BaseType,
) -> Result<(), ConvertError> {
    let object = ct;
    while let Sctype::Array(element, _) = ct {
        ct = element;
    }
    if matches!(ct, Sctype::Integer(crate::gen_dsl::IntegerType::Bool)) {
        let expected = object
            .to_base_type()
            .expect("a boolean object has a logical type");
        if *bt != expected {
            return Err(ConvertError::BoolBindingType {
                binder: binder.clone(),
                expected,
                actual: bt.clone(),
            });
        }
    }
    Ok(())
}

fn owned_value(cx: &mut Cx<'_>, ct: &Sctype, bt: BaseType) -> Result<GenTerm, ConvertError> {
    if matches!(ct, Sctype::Array(..)) {
        Ok(arbitrary_of_sctype(ct, &cx.structs, &mut cx.syms)?)
    } else {
        Ok(GenTerm::arbitrary(bt))
    }
}

pub fn transform_it_lat(
    cx: &mut Cx<'_>,
    generated: &SymSet,
    lat: &Lat<IndexTerm>,
) -> Result<GenTerm, ConvertError> {
    let (generated, draws) = transform_vars(generated, lat);
    let body = match lat {
        Lat::Define((x, it), rest) => {
            let rest = transform_it_lat(cx, &generated, rest)?;
            GenTerm::let_star((x.clone(), GenTerm::return_(it.clone())), rest)
        }

        Lat::Resource(
            (
                x,
                (
                    Request::P {
                        name: RequestName::Owned(ct, _),
                        pointer,
                        ..
                    },
                    bt,
                ),
            ),
            rest,
        ) => {
            check_bool_binding(ct, x, bt)?;
            let rest = transform_it_lat(cx, &generated, rest)?;
            GenTerm::asgn(
                pointer.clone(),
                ct.clone(),
                IndexTerm::sym(x.clone(), bt.clone()),
                rest,
            )
        }

        Lat::Resource(
            (
                x,
                (
                    Request::P {
                        name: RequestName::PName(fsym),
                        pointer,
                        iargs,
                    },
                    bt,
                ),
            ),
            rest,
        ) => {
            let rest = transform_it_lat(cx, &generated, rest)?;
            cx.request_predicate(fsym)?;
            let globals = predicate_global_actuals(cx, fsym);
            let args = std::iter::once(pointer.clone())
                .chain(iargs.iter().cloned())
                .chain(globals)
                .collect();
            GenTerm::let_star(
                (x.clone(), GenTerm::call(fsym.clone(), args, bt.clone())),
                rest,
            )
        }

        Lat::Resource(
            (
                x,
                (
                    Request::Q {
                        name: RequestName::Owned(ct, _),
                        pointer,
                        q,
                        step,
                        permission,
                        ..
                    },
                    bt,
                ),
            ),
            rest,
        ) => {
            let rest = transform_it_lat(cx, &generated, rest)?;
            let (key_bt, value_bt) = map_bt(bt)?;
            check_bool_binding(ct, x, &value_bt)?;
            let drawn = cx.syms.fresh_anon();
            let value = IndexTerm::sym(drawn.clone(), value_bt.clone());
            let addr = IndexTerm::array_shift_cast(
                pointer.clone(),
                step.clone(),
                IndexTerm::sym(q.0.clone(), key_bt.clone()),
            );
            let iteration = GenTerm::let_star(
                (drawn, owned_value(cx, ct, value_bt)?),
                GenTerm::asgn(addr, ct.clone(), value.clone(), GenTerm::return_(value)),
            );
            let gt_map = GenTerm::map((q.0.clone(), key_bt, permission.clone()), iteration);
            GenTerm::let_star((x.clone(), gt_map), rest)
        }

        Lat::Resource(
            (
                x,
                (
                    Request::Q {
                        name: RequestName::PName(fsym),
                        pointer,
                        q,
                        step,
                        permission,
                        iargs,
                    },
                    bt,
                ),
            ),
            rest,
        ) => {
            let rest = transform_it_lat(cx, &generated, rest)?;
            cx.request_predicate(fsym)?;
            let (_, value_bt) = map_bt(bt)?;
            let addr = IndexTerm::array_shift_cast(
                pointer.clone(),
                step.clone(),
                IndexTerm::sym(q.0.clone(), q.1.clone()),
            );
            let globals = predicate_global_actuals(cx, fsym);
            let args = std::iter::once(addr)
                .chain(iargs.iter().cloned())
                .chain(globals)
                .collect();
            let taken = cx.syms.fresh_anon();
            let iteration = GenTerm::let_star(
                (
                    taken.clone(),
                    GenTerm::call(fsym.clone(), args, value_bt.clone()),
                ),
                GenTerm::return_(IndexTerm::sym(taken, value_bt)),
            );
            let gt_map = GenTerm::map((q.0.clone(), q.1.clone(), permission.clone()), iteration);
            GenTerm::let_star((x.clone(), gt_map), rest)
        }

        Lat::Constraint(lc, rest) => {
            GenTerm::assert(lc.clone(), transform_it_lat(cx, &generated, rest)?)
        }

        Lat::I(it) => GenTerm::return_(it.clone()),
    };

    draws
        .into_iter()
        .rev()
        .try_fold(body, |rest, (x, bt, owned)| {
            let value = match owned {
                Some(ct) => owned_value(cx, ct, bt)?,
                None => GenTerm::arbitrary(bt),
            };
            Ok(GenTerm::let_star((x, value), rest))
        })
}
