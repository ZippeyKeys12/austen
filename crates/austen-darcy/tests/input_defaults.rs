use std::sync::Arc;

use austen_darcy::decode::DecodeError;
use austen_darcy::{
    Darcy, DrawVar, Outcome, PathFact, ResourceClaim, SolverConfig, SymbolicPath, query,
};
use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, DefaultError, DefaultTypes, Evaluator, FunctionBody, GenDef,
    GenFailure, GenModule, GenTerm, IndexTerm, LogicalConstraint, LogicalFunctionDef, Region, Sign,
    SplitMix64, Sym, Term, TestCaseSize, TreeProducer,
};

fn ty() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 8)
}
fn sym(num: u64) -> Sym {
    Sym { name: None, num }
}
fn default_at(bt: BaseType) -> IndexTerm {
    IndexTerm {
        term: Term::Const(Const::InputDefault(bt.clone())),
        bt,
    }
}
fn default() -> IndexTerm {
    default_at(ty())
}
fn number(n: u8) -> IndexTerm {
    IndexTerm::num_lit(n.into(), &ty()).unwrap()
}
fn heap() -> Region {
    Region {
        base: 0x1000,
        size: 0x1000,
    }
}
fn solve(path: &SymbolicPath, module: &GenModule) -> Outcome {
    query::solve(path, module, heap(), &SolverConfig::default()).unwrap()
}

#[test]
fn no_free_draw_can_equal_every_default_value() {
    let x = sym(1);
    let path = SymbolicPath {
        draws: vec![DrawVar {
            sym: x.clone(),
            bt: ty(),
            skew: 0,
        }],
        facts: vec![PathFact::Assertion(LogicalConstraint::T(IndexTerm::eq(
            IndexTerm::sym(x, ty()),
            default(),
        )))],
        ..SymbolicPath::default()
    };
    assert_eq!(solve(&path, &GenModule::default()), Outcome::Unsat);
}

#[test]
fn mathematical_integer_defaults_are_unbounded_and_universal() {
    let x = sym(1);
    let integer_default = default_at(BaseType::Integer);
    let path = SymbolicPath {
        draws: vec![DrawVar {
            sym: x.clone(),
            bt: ty(),
            skew: 0,
        }],
        facts: vec![PathFact::Assertion(LogicalConstraint::T(IndexTerm::eq(
            IndexTerm::cast(BaseType::Integer, IndexTerm::sym(x, ty())),
            integer_default.clone(),
        )))],
        ..SymbolicPath::default()
    };
    assert_eq!(solve(&path, &GenModule::default()), Outcome::Unsat);

    // Quantification ranges over all mathematical integers, including values
    // outside the runtime sampler's size or any machine-sized carrier.
    let magnitude = num_bigint::BigInt::from(1) << 200usize;
    for (lower_bound, bound) in [(false, magnitude.clone()), (true, -magnitude)] {
        let bound = IndexTerm::num_lit(bound, &BaseType::Integer).unwrap();
        let constraint = if lower_bound {
            IndexTerm::le(bound, integer_default.clone())
        } else {
            IndexTerm::le(integer_default.clone(), bound)
        };
        let path = SymbolicPath {
            facts: vec![PathFact::Assertion(LogicalConstraint::T(constraint))],
            ..SymbolicPath::default()
        };
        assert_eq!(solve(&path, &GenModule::default()), Outcome::Unsat);
    }
}

#[test]
fn branch_pins_are_universal_too() {
    let path = SymbolicPath {
        pins: vec![default_at(BaseType::Bool)],
        ..SymbolicPath::default()
    };
    assert_eq!(solve(&path, &GenModule::default()), Outcome::Unsat);
}

#[test]
fn resource_validity_and_separation_are_universal() {
    let address = |value: IndexTerm| IndexTerm {
        term: Term::Cast(BaseType::Loc(None), Box::new(value)),
        bt: BaseType::Loc(None),
    };
    let location = address(default_at(BaseType::Bits(Sign::Unsigned, 64)));
    let path = SymbolicPath {
        resources: vec![ResourceClaim {
            active: IndexTerm::boolean(true),
            first_addr: location.clone(),
            last_addr: location,
            tail_bytes: 1,
        }],
        ..SymbolicPath::default()
    };
    assert_eq!(solve(&path, &GenModule::default()), Outcome::Unsat);

    let wide = BaseType::Bits(Sign::Unsigned, 64);
    let base = IndexTerm::num_lit(0x1000u64.into(), &wide).unwrap();
    let offset = IndexTerm {
        term: Term::Cast(wide.clone(), Box::new(default())),
        bt: wide.clone(),
    };
    let location = address(IndexTerm {
        term: Term::Binop(BinOp::Add, Box::new(base), Box::new(offset)),
        bt: wide.clone(),
    });
    let fixed = address(IndexTerm::num_lit(0x1001u64.into(), &wide).unwrap());
    let path = SymbolicPath {
        resources: vec![
            ResourceClaim {
                active: IndexTerm::boolean(true),
                first_addr: location.clone(),
                last_addr: location,
                tail_bytes: 1,
            },
            ResourceClaim {
                active: IndexTerm::boolean(true),
                first_addr: fixed.clone(),
                last_addr: fixed,
                tail_bytes: 1,
            },
        ],
        ..SymbolicPath::default()
    };
    assert_eq!(solve(&path, &GenModule::default()), Outcome::Unsat);
}

#[test]
fn logical_function_defaults_are_bound_through_nested_and_recursive_calls() {
    for recursive in [false, true] {
        let f = sym(10);
        let g = sym(11);
        let n = sym(12);
        let call = |name: &Sym, arg| IndexTerm {
            term: Term::Apply(name.clone(), vec![arg]),
            bt: ty(),
        };
        let fbody = if recursive {
            let decrement = IndexTerm {
                term: Term::Binop(
                    BinOp::Sub,
                    Box::new(IndexTerm::sym(n.clone(), ty())),
                    Box::new(number(1)),
                ),
                bt: ty(),
            };
            IndexTerm {
                term: Term::Ite(
                    Box::new(IndexTerm::eq(IndexTerm::sym(n.clone(), ty()), number(0))),
                    Box::new(default()),
                    Box::new(call(&f, decrement)),
                ),
                bt: ty(),
            }
        } else {
            default()
        };
        let module = GenModule {
            functions: vec![
                (
                    f.clone(),
                    LogicalFunctionDef {
                        name: f.clone(),
                        args: vec![(n.clone(), ty())],
                        return_bt: ty(),
                        body: Some(if recursive {
                            FunctionBody::RecDef(fbody)
                        } else {
                            FunctionBody::Def(fbody)
                        }),
                    },
                ),
                (
                    g.clone(),
                    LogicalFunctionDef {
                        name: g.clone(),
                        args: vec![(n.clone(), ty())],
                        return_bt: ty(),
                        body: Some(FunctionBody::Def(call(&f, IndexTerm::sym(n, ty())))),
                    },
                ),
            ],
            ..GenModule::default()
        };
        let path = SymbolicPath {
            facts: vec![PathFact::Assertion(LogicalConstraint::T(IndexTerm::eq(
                call(&g, number(2)),
                number(0),
            )))],
            ..SymbolicPath::default()
        };
        assert_eq!(
            solve(&path, &module),
            Outcome::Unsat,
            "recursive={recursive}"
        );
        let tautology = SymbolicPath {
            facts: vec![PathFact::Assertion(LogicalConstraint::T(IndexTerm::eq(
                call(&g, number(2)),
                default(),
            )))],
            ..SymbolicPath::default()
        };
        assert!(matches!(solve(&tautology, &module), Outcome::Model(values) if values.is_empty()));
    }
}

fn module(body: GenTerm) -> Arc<GenModule> {
    let name = sym(20);
    Arc::new(GenModule::of_defs(vec![(
        name.clone(),
        GenDef {
            filename: "defaults.c".into(),
            recursive: false,
            spec: true,
            name,
            iargs: vec![],
            oarg: body.bt.clone(),
            c_types: None,
            size_arg: None,
            rec_size_arg: None,
            heap_base_arg: None,
            heap_size_arg: None,
            body,
        },
    )]))
}

#[test]
fn logical_integer_defaults_do_not_poison_guarded_paths() {
    let get_some = sym(60);
    let has_previous = sym(61);
    let previous = sym(62);
    let integer = |n| IndexTerm::num_lit(n, &BaseType::Integer).unwrap();
    for has_value in [false, true] {
        // The None branch's integer default is irrelevant when the caller's
        // implication is false, as in sorted_list_alt2's optional lower bound.
        let call = IndexTerm {
            term: Term::Apply(
                get_some.clone(),
                vec![IndexTerm::boolean(has_value), integer(7.into())],
            ),
            bt: BaseType::Integer,
        };
        let guard = IndexTerm {
            term: Term::Binop(
                BinOp::Implies,
                Box::new(IndexTerm::boolean(has_value)),
                Box::new(IndexTerm::le(call, integer(8.into()))),
            ),
            bt: BaseType::Bool,
        };
        let body = GenTerm::assert(LogicalConstraint::T(guard), GenTerm::return_(number(0)));
        let mut declarations = (*module(body.clone())).clone();
        declarations.functions.push((
            get_some.clone(),
            LogicalFunctionDef {
                name: get_some.clone(),
                args: vec![
                    (has_previous.clone(), BaseType::Bool),
                    (previous.clone(), BaseType::Integer),
                ],
                return_bt: BaseType::Integer,
                body: Some(FunctionBody::Def(IndexTerm {
                    term: Term::Ite(
                        Box::new(IndexTerm::sym(has_previous.clone(), BaseType::Bool)),
                        Box::new(IndexTerm::sym(previous.clone(), BaseType::Integer)),
                        Box::new(default_at(BaseType::Integer)),
                    ),
                    bt: BaseType::Integer,
                })),
            },
        ));
        let declarations = Arc::new(declarations);
        let evaluator = Evaluator::sampled(
            &declarations,
            TestCaseSize::new(8).unwrap(),
            7,
            &DefaultTypes::default(),
        )
        .unwrap();
        let mut engine =
            Darcy::new(Arc::clone(&declarations), heap(), 1, SplitMix64::new(9)).unwrap();
        let tree = engine
            .produce_with_evaluator_until(&body, &evaluator, &|| false)
            .unwrap()
            .unwrap();
        assert_eq!(tree.defaults, evaluator.default_choices());
        assert!(tree.defaults.get(&BaseType::Integer).is_some());
    }
}

#[test]
fn a_passing_sample_still_requires_the_universal_query() {
    let body = GenTerm::assert(
        LogicalConstraint::T(IndexTerm::eq(default(), number(0))),
        GenTerm::return_(number(0)),
    );
    let module = module(body.clone());
    let evaluator =
        Evaluator::sampled(&module, TestCaseSize::MIN, 0, &DefaultTypes::default()).unwrap();
    // Seed zero misses the extrema coin at size one, so the concrete zero check passes.
    assert_eq!(evaluator.resolve_default(&ty()).unwrap().as_int(), Some(0));
    let mut engine = Darcy::new(Arc::clone(&module), heap(), 1, SplitMix64::new(9)).unwrap();
    assert_eq!(
        engine.produce_with_evaluator_until(&body, &evaluator, &|| false),
        Err(GenFailure::RetriesExhausted { attempts: 1 })
    );
}

#[test]
fn default_dependent_size_arguments_stay_universal_at_root_and_nested_calls() {
    let wide = austen_lib::gen_dsl::uintptr_bt();
    let global_size = sym(40);
    let recursive_size = sym(41);
    let callee = sym(42);
    let one = IndexTerm::num_lit(1.into(), &wide).unwrap();
    let sampled_one = IndexTerm {
        term: Term::Binop(
            BinOp::Add,
            Box::new(default_at(wide.clone())),
            Box::new(one.clone()),
        ),
        bt: wide.clone(),
    };
    let module = Arc::new(GenModule::of_defs(vec![(
        callee.clone(),
        GenDef {
            filename: "imported-default-size.c".into(),
            recursive: true,
            spec: true,
            name: callee.clone(),
            iargs: vec![
                (global_size.clone(), wide.clone()),
                (recursive_size.clone(), wide.clone()),
            ],
            oarg: ty(),
            c_types: None,
            size_arg: Some(global_size),
            rec_size_arg: Some(recursive_size.clone()),
            heap_base_arg: None,
            heap_size_arg: None,
            body: GenTerm::assert(
                LogicalConstraint::T(IndexTerm::eq(
                    IndexTerm::sym(recursive_size, wide.clone()),
                    one.clone(),
                )),
                GenTerm::return_(number(0)),
            ),
        },
    )]));
    let call = GenTerm::call(callee, vec![one, sampled_one], ty());
    for root in [true, false] {
        let term = if root {
            call.clone()
        } else {
            GenTerm::assert(LogicalConstraint::T(IndexTerm::boolean(true)), call.clone())
        };
        let evaluator =
            Evaluator::sampled(&module, TestCaseSize::MIN, 0, &DefaultTypes::default()).unwrap();
        assert_eq!(evaluator.resolve_default(&wide).unwrap().as_int(), Some(0));
        let mut engine = Darcy::new(Arc::clone(&module), heap(), 1, SplitMix64::new(9)).unwrap();
        assert_eq!(
            engine.produce_with_evaluator_until(&term, &evaluator, &|| false),
            Err(GenFailure::RetriesExhausted { attempts: 1 }),
            "root={root}: sampled size one must not erase default dependence"
        );
    }
}

#[test]
fn sampled_empty_maps_do_not_hide_universal_limits_or_body_assertions() {
    for check_length in [true, false] {
        let i = sym(50);
        let upper = if check_length {
            default()
        } else {
            IndexTerm {
                term: Term::Binop(BinOp::BwAnd, Box::new(default()), Box::new(number(1))),
                bt: ty(),
            }
        };
        let index = IndexTerm::sym(i.clone(), ty());
        let permission = IndexTerm::and2(
            IndexTerm::le(number(0), index.clone()),
            IndexTerm::lt(index, upper),
        );
        let body = GenTerm::map(
            (i, ty(), permission),
            GenTerm::assert(
                LogicalConstraint::T(IndexTerm::boolean(check_length)),
                GenTerm::return_(number(0)),
            ),
        );
        let module = module(body.clone());
        let evaluator =
            Evaluator::sampled(&module, TestCaseSize::MIN, 0, &DefaultTypes::default()).unwrap();
        assert_eq!(evaluator.resolve_default(&ty()).unwrap().as_int(), Some(0));
        let mut engine = Darcy::new(Arc::clone(&module), heap(), 1, SplitMix64::new(9)).unwrap();
        assert_eq!(
            engine.produce_with_evaluator_until(&body, &evaluator, &|| false),
            Err(GenFailure::RetriesExhausted { attempts: 1 }),
            "check_length={check_length}: the sampled empty map is not universal evidence"
        );
    }
}

#[test]
fn derived_default_values_are_not_fixed_free_solver_variables() {
    let derived = IndexTerm {
        term: Term::Binop(BinOp::Add, Box::new(default()), Box::new(number(1))),
        bt: ty(),
    };
    let y = sym(30);
    let body = GenTerm::let_star(
        (y.clone(), GenTerm::return_(derived.clone())),
        GenTerm::assert(
            LogicalConstraint::T(IndexTerm::eq(IndexTerm::sym(y, ty()), derived)),
            GenTerm::return_(default()),
        ),
    );
    let module = module(body.clone());
    let evaluator = Evaluator::sampled(
        &module,
        TestCaseSize::new(8).unwrap(),
        7,
        &DefaultTypes::default(),
    )
    .unwrap();
    let mut engine = Darcy::new(Arc::clone(&module), heap(), 1, SplitMix64::new(9)).unwrap();
    let tree = engine
        .produce_with_evaluator_until(&body, &evaluator, &|| false)
        .unwrap()
        .unwrap();
    assert_eq!(tree.defaults, evaluator.default_choices());
    assert_eq!(tree.defaults.len(), 1);
}

#[test]
fn standalone_concretisation_samples_a_default_only_the_retained_wire_reads() {
    let production = module(GenTerm::return_(number(0)));
    let mut wire = (*production).clone();
    wire.defs[0].1.body = GenTerm::assert(
        LogicalConstraint::T(IndexTerm::eq(default(), default())),
        GenTerm::return_(number(0)),
    );
    let tree = austen_darcy::decode::concretise(
        SymbolicPath {
            size: 4,
            ..SymbolicPath::default()
        },
        &[],
        &GenTerm::call(sym(20), vec![], ty()),
        &production,
        &wire,
        heap(),
        50,
    )
    .unwrap();
    assert_eq!(tree.defaults.len(), 1);
}

/// A default that only the retained wire reads is resolved while that wire
/// validates the tree. A type no default supports is a structural failure of
/// the request, as it is in the shared tape writer, and not a retryable
/// model rejection.
#[test]
fn an_unsupported_default_only_the_retained_wire_reads_is_structural() {
    let map = BaseType::Map(Box::new(BaseType::Bool), Box::new(BaseType::Bool));
    let unsupported = DefaultError::UnsupportedBaseType { bt: map.clone() };
    let production = module(GenTerm::return_(number(0)));
    let mut wire = (*production).clone();
    wire.defs[0].1.body = GenTerm::assert(
        LogicalConstraint::T(IndexTerm::eq(default_at(map.clone()), default_at(map))),
        GenTerm::return_(number(0)),
    );
    let wire = Arc::new(wire);
    let root = GenTerm::call(sym(20), vec![], ty());

    let decoded = austen_darcy::decode::concretise(
        SymbolicPath {
            size: 4,
            ..SymbolicPath::default()
        },
        &[],
        &root,
        &production,
        &wire,
        heap(),
        50,
    );
    assert_eq!(decoded, Err(DecodeError::Default(unsupported.clone())));

    let evaluator = Evaluator::sampled(
        &wire,
        TestCaseSize::new(8).unwrap(),
        7,
        &DefaultTypes::default(),
    )
    .unwrap();
    let mut engine = Darcy::new(Arc::clone(&production), heap(), 1, SplitMix64::new(9))
        .unwrap()
        .with_validator(Arc::clone(&wire))
        .unwrap();
    assert_eq!(
        engine.produce_with_evaluator_until(&root, &evaluator, &|| false),
        Err(GenFailure::Default(unsupported))
    );
}

#[test]
fn imported_wire_validation_and_structural_fallback_share_input_defaults() {
    let mut production = (*module(GenTerm::return_(number(0)))).clone();
    let imported_entry = sym(90);
    production.defs[0].0 = imported_entry.clone();
    production.defs[0].1.name = imported_entry.clone();
    let production = Arc::new(production);
    for checked_passes in [true, false] {
        let wire = module(GenTerm::assert(
            LogicalConstraint::T(IndexTerm::boolean(checked_passes)),
            GenTerm::assert(
                LogicalConstraint::T(IndexTerm::eq(default(), default())),
                GenTerm::return_(number(0)),
            ),
        ));
        let evaluator = Evaluator::sampled(
            &wire,
            TestCaseSize::new(8).unwrap(),
            7,
            &DefaultTypes::default(),
        )
        .unwrap();
        let mut engine = Darcy::new(Arc::clone(&production), heap(), 1, SplitMix64::new(9))
            .unwrap()
            .with_validator_entry(Arc::clone(&wire), sym(20))
            .unwrap();
        let result = engine.produce_with_evaluator_until(
            &GenTerm::call(imported_entry.clone(), vec![], ty()),
            &evaluator,
            &|| false,
        );
        if checked_passes {
            let tree = result.unwrap().unwrap();
            assert_eq!(tree.defaults, evaluator.default_choices());
        } else {
            assert_eq!(
                result,
                Err(GenFailure::RetriesExhausted { attempts: 1 }),
                "a failed assertion is retryable, not an incompatible imported tree"
            );
        }
        assert_eq!(
            evaluator.default_choices().len(),
            1,
            "both the checked and structural wire walks sample through the same evaluator"
        );
    }
}
