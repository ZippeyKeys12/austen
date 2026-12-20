//! Differential tests for value AND definedness, including failing executions.

#![cfg(feature = "smt")]

use austen_lib::gen_dsl::smt::{
    Env, PointerEncoding, Program, Prover, SmtError, SolverConfig, Translator,
};
use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, FunctionBody, GenModule, Id, IndexTerm, LogicalFunctionDef, Sign, Sym,
    SymMap, Term, UnOp, eval, eval_in,
};
use num_bigint::BigInt;

fn at(term: Term, bt: BaseType) -> IndexTerm {
    IndexTerm { term, bt }
}

fn sym(num: u64) -> Sym {
    Sym { num, name: None }
}

fn bits(sign: Sign, width: u16, value: impl Into<BigInt>) -> IndexTerm {
    at(
        Term::Const(Const::Bits((sign, width), value.into())),
        BaseType::Bits(sign, width),
    )
}

fn integer(value: impl Into<BigInt>) -> IndexTerm {
    at(Term::Const(Const::Z(value.into())), BaseType::Integer)
}

fn bin(op: BinOp, a: IndexTerm, b: IndexTerm) -> IndexTerm {
    let bt = if matches!(
        op,
        BinOp::Eq | BinOp::Lt | BinOp::Le | BinOp::And | BinOp::Or | BinOp::Implies
    ) {
        BaseType::Bool
    } else {
        a.bt.clone()
    };
    at(Term::Binop(op, Box::new(a), Box::new(b)), bt)
}

fn ite(c: IndexTerm, a: IndexTerm, b: IndexTerm) -> IndexTerm {
    let bt = a.bt.clone();
    at(Term::Ite(Box::new(c), Box::new(a), Box::new(b)), bt)
}

fn partial() -> IndexTerm {
    bin(
        BinOp::Div,
        bits(Sign::Unsigned, 8, 1),
        bits(Sign::Unsigned, 8, 0),
    )
}

fn partial_bool() -> IndexTerm {
    bin(BinOp::Eq, partial(), bits(Sign::Unsigned, 8, 0))
}

fn agrees(terms: &[IndexTerm], module: &GenModule) {
    let config = SolverConfig::default();
    config.scope(|| {
        let mut translator = Translator::with_pointers(
            Program::new(&[]).and_functions(&module.functions),
            PointerEncoding::Address,
        );
        let prover = Prover::new(&config);
        assert!(prover.check().is_sat());
        let model = prover.model().unwrap();
        for term in terms {
            let expected = eval_in(term, &SymMap::new(), module);
            let checked = translator.checked(&Env::Empty, term).unwrap();
            let defined = model
                .eval(&checked.defined, true)
                .unwrap()
                .as_bool()
                .unwrap();
            assert_eq!(defined, expected.is_some(), "definedness of {term:?}");
            if defined {
                let actual = translator
                    .decode(&model, &checked.value)
                    .unwrap()
                    .to_const();
                let actual = eval(&at(Term::Const(actual), term.bt.clone()), &SymMap::new());
                assert_eq!(actual, expected, "value of {term:?}");
            }
        }
    });
}

#[test]
fn lazy_branches_and_connectives_preserve_definedness_in_both_directions() {
    let mut terms = Vec::new();
    for condition in [false, true] {
        let c = IndexTerm::boolean(condition);
        for op in [BinOp::And, BinOp::Or, BinOp::Implies] {
            terms.push(bin(op, c.clone(), partial_bool()));
            terms.push(bin(op, partial_bool(), c.clone()));
        }
        terms.push(ite(c.clone(), partial(), bits(Sign::Unsigned, 8, 3)));
        terms.push(ite(c, bits(Sign::Unsigned, 8, 3), partial()));
    }
    terms.push(ite(
        partial_bool(),
        bits(Sign::Unsigned, 8, 3),
        bits(Sign::Unsigned, 8, 3),
    ));
    agrees(&terms, &GenModule::default());
}

#[test]
fn strict_bindings_and_whole_record_evaluation_retain_discarded_failures() {
    let strict_let = at(
        Term::Let(
            (sym(1), Box::new(partial())),
            Box::new(IndexTerm::boolean(true)),
        ),
        BaseType::Bool,
    );
    let record = IndexTerm::record(vec![
        (Id("used".into()), IndexTerm::boolean(true)),
        (Id("unused".into()), partial()),
    ])
    .unwrap();
    let projection = at(
        Term::RecordMember(Box::new(record), Id("used".into())),
        BaseType::Bool,
    );
    agrees(&[strict_let, projection], &GenModule::default());
}

#[test]
fn exhaustive_small_bitvectors_include_zero_divisors_negative_shifts_and_width_edges() {
    let mut terms = Vec::new();
    for sign in [Sign::Unsigned, Sign::Signed] {
        for width in [1, 4] {
            for a in 0..(1 << width) {
                terms.push(at(
                    Term::Unop(UnOp::Negate, Box::new(bits(sign, width, a))),
                    BaseType::Bits(sign, width),
                ));
                for b in 0..(1 << width) {
                    for op in [
                        BinOp::Div,
                        BinOp::Rem,
                        BinOp::Mod,
                        BinOp::ShiftLeft,
                        BinOp::ShiftRight,
                    ] {
                        terms.push(bin(op, bits(sign, width, a), bits(sign, width, b)));
                    }
                }
            }
        }
    }
    agrees(&terms, &GenModule::default());
}

#[test]
fn integer_division_family_preserves_signs_and_zero_divisor_definedness() {
    let mut terms = Vec::new();
    for a in -8..=8 {
        for b in -4..=4 {
            for op in [BinOp::Div, BinOp::Rem, BinOp::Mod] {
                terms.push(bin(op, integer(a), integer(b)));
            }
        }
    }
    for op in [BinOp::Div, BinOp::Rem] {
        let partial = bin(op, integer(-7), integer(0));
        for condition in [false, true] {
            terms.push(ite(
                IndexTerm::boolean(condition),
                partial.clone(),
                integer(9),
            ));
        }
    }
    agrees(&terms, &GenModule::default());
}

#[test]
fn wide_arithmetic_scans_and_casts_do_not_narrow_to_machine_carriers() {
    let big: BigInt = BigInt::from(1u8) << 200;
    let mut terms = vec![
        bin(BinOp::Mul, integer(big.clone()), integer(-&big)),
        bin(BinOp::Mod, integer(-&big - 5), integer(BigInt::from(-7))),
        bin(BinOp::Mod, integer(big.clone()), integer(BigInt::ZERO)),
    ];
    for op in [BinOp::Div, BinOp::Rem] {
        for divisor in [-7, 0, 7] {
            terms.push(bin(op, integer(-&big - 5), integer(BigInt::from(divisor))));
        }
    }
    for sign in [Sign::Signed, Sign::Unsigned] {
        for width in [129, 257] {
            let a = bits(sign, width, &big + 7);
            for op in [
                BinOp::Add,
                BinOp::Sub,
                BinOp::Mul,
                BinOp::Div,
                BinOp::Rem,
                BinOp::Mod,
            ] {
                terms.push(bin(op, a.clone(), bits(sign, width, -3)));
            }
            for op in [
                UnOp::Negate,
                UnOp::BwCompl,
                UnOp::BwClz,
                UnOp::BwCtz,
                UnOp::BwFfs,
                UnOp::BwFls,
            ] {
                terms.push(at(Term::Unop(op, Box::new(a.clone())), a.bt.clone()));
            }
            terms.push(IndexTerm::cast(BaseType::Integer, a.clone()));
            terms.push(IndexTerm::cast(BaseType::Bits(sign, 9), a));
            terms.push(IndexTerm::cast(BaseType::Bits(sign, width), integer(-&big)));
        }
    }
    terms.push(IndexTerm::cast(
        BaseType::Loc(None),
        bits(Sign::Signed, 8, -3),
    ));
    terms.push(IndexTerm::cast(
        BaseType::Bits(Sign::Signed, 129),
        IndexTerm::null(),
    ));
    agrees(&terms, &GenModule::default());
}

#[test]
fn pointer_to_integer_cast_uses_the_unsigned_address_in_both_encodings() {
    let pointer = |alloc_id: u64, addr: u64| {
        at(
            Term::Const(Const::Pointer {
                alloc_id: alloc_id.into(),
                addr: addr.into(),
            }),
            BaseType::Loc(None),
        )
    };
    let cast = |pointer| IndexTerm::cast(BaseType::Integer, pointer);
    let null = cast(IndexTerm::null());
    let high = cast(pointer(1, u64::MAX));
    let same_address = cast(pointer(2, u64::MAX));
    let different_address = cast(pointer(1, u64::MAX - 1));
    let env = SymMap::new();
    assert_eq!(eval(&null, &env), eval(&integer(0), &env));
    assert_eq!(eval(&high, &env), eval(&integer(u64::MAX), &env));
    let terms = [
        null,
        high.clone(),
        bin(BinOp::Eq, high.clone(), same_address),
        bin(BinOp::Eq, high.clone(), different_address),
        IndexTerm::cast(BaseType::Bits(Sign::Unsigned, 80), high),
    ];
    agrees(&terms, &GenModule::default());

    let config = SolverConfig::default();
    config.scope(|| {
        let mut translator =
            Translator::with_pointers(Program::new(&[]), PointerEncoding::Provenance);
        let prover = Prover::new(&config);
        assert!(prover.check().is_sat());
        let model = prover.model().unwrap();
        for term in &terms {
            let translated = translator.term(&Env::Empty, term).unwrap();
            let decoded = translator.decode(&model, &translated).unwrap().to_const();
            let actual = eval(&at(Term::Const(decoded), term.bt.clone()), &env);
            assert_eq!(actual, eval(term, &env), "value of {term:?}");
        }
    });
}

#[test]
fn narrowed_integer_modulo_preserves_euclidean_residues_and_zero_divisor_definedness() {
    let mut terms = Vec::new();
    for sign in [Sign::Signed, Sign::Unsigned] {
        for a in 0..16 {
            for b in 0..16 {
                let widen = |value| IndexTerm::cast(BaseType::Integer, bits(sign, 4, value));
                let modulo = bin(BinOp::Mod, widen(a), widen(b));
                for width in [3, 8] {
                    terms.push(IndexTerm::cast(
                        BaseType::Bits(Sign::Unsigned, width),
                        modulo.clone(),
                    ));
                }
            }
        }
    }
    agrees(&terms, &GenModule::default());
}

fn helper(name: Sym, args: Vec<(Sym, BaseType)>, body: IndexTerm) -> (Sym, LogicalFunctionDef) {
    let return_bt = body.bt.clone();
    (
        name.clone(),
        LogicalFunctionDef {
            name,
            args,
            return_bt,
            body: Some(FunctionBody::Def(body)),
        },
    )
}

#[test]
fn helpers_have_strict_actuals_closed_scopes_and_transparent_definedness() {
    let u8t = BaseType::Bits(Sign::Unsigned, 8);
    let x = sym(1);
    let y = sym(2);
    let f = sym(20);
    let g = sym(21);
    let module = GenModule {
        functions: vec![
            helper(
                f.clone(),
                vec![(x.clone(), u8t.clone()), (y.clone(), u8t.clone())],
                bin(
                    BinOp::Div,
                    IndexTerm::sym(x, u8t.clone()),
                    IndexTerm::sym(y, u8t.clone()),
                ),
            ),
            helper(
                g.clone(),
                vec![(sym(1), u8t.clone())],
                IndexTerm::boolean(true),
            ),
        ],
        ..GenModule::default()
    };
    let call = |a, b| {
        at(
            Term::Apply(
                f.clone(),
                vec![bits(Sign::Unsigned, 8, a), bits(Sign::Unsigned, 8, b)],
            ),
            u8t.clone(),
        )
    };
    agrees(
        &[
            call(6, 2),
            call(6, 0),
            ite(IndexTerm::boolean(false), call(6, 0), call(6, 2)),
            at(Term::Apply(g, vec![partial()]), BaseType::Bool),
        ],
        &module,
    );

    SolverConfig::default().scope(|| {
        let table = vec![helper(
            sym(99),
            vec![],
            IndexTerm::sym(sym(42), BaseType::Bool),
        )];
        let mut translator = Translator::with_pointers(
            Program::new(&[]).and_functions(&table),
            PointerEncoding::Address,
        );
        let value = translator
            .term(&Env::Empty, &IndexTerm::boolean(true))
            .unwrap();
        let caller = SymMap::from([(sym(42), value)]);
        let call = at(Term::Apply(sym(99), vec![]), BaseType::Bool);
        assert!(matches!(
            translator.checked(&Env::Root(&caller), &call),
            Err(SmtError::UnboundSymbol { .. })
        ));
    });
}

#[test]
fn unsupported_semantics_never_turn_into_false_definedness_even_in_inactive_branches() {
    SolverConfig::default().scope(|| {
        let mut translator = Translator::with_pointers(Program::new(&[]), PointerEncoding::Address);
        let unsupported = bin(BinOp::Exp, integer(3), integer(1));
        assert!(matches!(
            translator.checked(
                &Env::Empty,
                &ite(IndexTerm::boolean(false), unsupported, integer(0))
            ),
            Err(SmtError::UnsupportedCheckedSemantics { .. }),
        ));
        for term in [
            at(Term::Const(Const::Unknown(BaseType::Bool)), BaseType::Bool),
            at(
                Term::Cast(BaseType::Bool, Box::new(IndexTerm::boolean(true))),
                BaseType::Bool,
            ),
        ] {
            assert!(translator.checked(&Env::Empty, &term).is_err());
        }
    });
}

#[test]
fn recursive_helpers_and_malformed_record_names_are_structured_refusals() {
    SolverConfig::default().scope(|| {
        let f = sym(1);
        let g = sym(2);
        let call = |f| at(Term::Apply(f, vec![]), BaseType::Bool);
        let table = vec![
            helper(f.clone(), vec![], call(g.clone())),
            helper(g, vec![], call(f.clone())),
        ];
        let mut translator = Translator::with_pointers(
            Program::new(&[]).and_functions(&table),
            PointerEncoding::Address,
        );
        assert!(matches!(
            translator.checked(&Env::Empty, &call(f)),
            Err(SmtError::RecursiveCheckedFunction { .. })
        ));
        assert!(
            translator
                .checked(&Env::Empty, &IndexTerm::boolean(true))
                .is_ok()
        );

        let left = IndexTerm::record(vec![(Id("left".into()), IndexTerm::boolean(true))]).unwrap();
        let right =
            IndexTerm::record(vec![(Id("right".into()), IndexTerm::boolean(true))]).unwrap();
        assert!(matches!(
            translator.checked(&Env::Empty, &bin(BinOp::Eq, left, right)),
            Err(SmtError::TypeMismatch { .. })
        ));
    });
}

#[test]
fn term_depth_exhaustion_is_a_refusal_and_leaves_the_translator_reusable() {
    let mut deep = IndexTerm::boolean(true);
    for _ in 0..300 {
        deep = at(Term::Unop(UnOp::Not, Box::new(deep)), BaseType::Bool);
    }
    SolverConfig::default().scope(|| {
        let mut translator = Translator::with_pointers(Program::new(&[]), PointerEncoding::Address);
        assert!(matches!(
            translator.checked(&Env::Empty, &deep),
            Err(SmtError::ExpansionLimit { .. })
        ));
        assert!(
            translator
                .checked(&Env::Empty, &IndexTerm::boolean(true))
                .is_ok()
        );
    });
}

#[test]
fn repeated_helper_fanout_reuses_checked_bodies() {
    let call = |n| at(Term::Apply(sym(n), vec![]), BaseType::Bool);
    let mut table = vec![helper(sym(1), vec![], IndexTerm::boolean(true))];
    for n in 2..=20 {
        table.push(helper(
            sym(n),
            vec![],
            bin(BinOp::And, call(n - 1), call(n - 1)),
        ));
    }
    SolverConfig::default().scope(|| {
        let mut translator = Translator::with_pointers(
            Program::new(&[]).and_functions(&table),
            PointerEncoding::Address,
        );
        let checked = translator.checked(&Env::Empty, &call(20)).unwrap();
        assert_eq!(checked.defined.as_bool(), Some(true));
        assert!(translator.checked(&Env::Empty, &call(1)).is_ok());
    });
}

#[test]
fn distinct_helper_actual_fanout_still_obeys_the_expansion_budget() {
    let call = |n, value| at(Term::Apply(sym(n), vec![value]), BaseType::Bool);
    let formal = sym(100);
    let value = IndexTerm::sym(formal.clone(), BaseType::Integer);
    let mut table = vec![helper(
        sym(1),
        vec![(formal.clone(), BaseType::Integer)],
        bin(BinOp::Eq, value.clone(), value.clone()),
    )];
    for n in 2..=20 {
        let doubled = bin(BinOp::Mul, value.clone(), integer(2));
        table.push(helper(
            sym(n),
            vec![(formal.clone(), BaseType::Integer)],
            bin(
                BinOp::And,
                call(n - 1, doubled.clone()),
                call(n - 1, bin(BinOp::Add, doubled, integer(1))),
            ),
        ));
    }
    SolverConfig::default().scope(|| {
        let mut translator = Translator::with_pointers(
            Program::new(&[]).and_functions(&table),
            PointerEncoding::Address,
        );
        assert!(matches!(
            translator.checked(&Env::Empty, &call(20, integer(0))),
            Err(SmtError::ExpansionLimit {
                what: "checked expression expansion",
                ..
            })
        ));
        assert!(
            translator
                .checked(&Env::Empty, &call(1, integer(0)))
                .is_ok()
        );
    });
}

#[test]
fn cached_helpers_preserve_strict_actuals_partial_bodies_and_lexical_values() {
    let ty = BaseType::Bits(Sign::Unsigned, 8);
    let x = sym(1);
    let f = sym(20);
    let g = sym(21);
    let identity = sym(22);
    let argument = IndexTerm::sym(x.clone(), ty.clone());
    let zero = bits(Sign::Unsigned, 8, 0);
    let call = |name: &Sym, actual| at(Term::Apply(name.clone(), vec![actual]), ty.clone());
    let module = GenModule {
        functions: vec![
            helper(f.clone(), vec![(x.clone(), ty.clone())], zero.clone()),
            helper(
                g.clone(),
                vec![(x.clone(), ty.clone())],
                bin(BinOp::Div, bits(Sign::Unsigned, 8, 1), argument.clone()),
            ),
            helper(identity.clone(), vec![(x.clone(), ty.clone())], argument),
        ],
        ..GenModule::default()
    };
    // Both actuals translate to the exact same SMT zero, but the second is
    // undefined because its discarded strict binding divides by zero.
    let bad_zero = at(
        Term::Let((sym(50), Box::new(partial())), Box::new(zero.clone())),
        ty.clone(),
    );
    let strict = IndexTerm::record(vec![
        (Id("warm".into()), call(&f, zero.clone())),
        (Id("bad".into()), call(&f, bad_zero)),
    ])
    .unwrap();
    // An inactive first call warms the cache with partial body-definedness;
    // the active second call must retain that undefinedness.
    let partial_body = IndexTerm::record(vec![
        (
            Id("inactive".into()),
            ite(IndexTerm::boolean(false), call(&g, zero.clone()), zero),
        ),
        (Id("active".into()), call(&g, bits(Sign::Unsigned, 8, 0))),
    ])
    .unwrap();
    let scoped = |n| {
        at(
            Term::Let(
                (x.clone(), Box::new(bits(Sign::Unsigned, 8, n))),
                Box::new(call(&identity, IndexTerm::sym(x.clone(), ty.clone()))),
            ),
            ty.clone(),
        )
    };
    let lexical_values = bin(BinOp::Eq, scoped(1), scoped(2));
    agrees(&[strict, partial_body, lexical_values], &module);
}

#[test]
fn cached_siblings_do_not_hide_recursive_calls_or_ill_typed_actuals() {
    let ty = BaseType::Bits(Sign::Unsigned, 8);
    let f = sym(20);
    let recursive = sym(21);
    let call = |name: &Sym, args| at(Term::Apply(name.clone(), args), BaseType::Bool);
    let table = vec![
        helper(f.clone(), vec![(sym(1), ty)], IndexTerm::boolean(true)),
        helper(recursive.clone(), vec![], call(&recursive, vec![])),
    ];
    SolverConfig::default().scope(|| {
        let mut translator = Translator::with_pointers(
            Program::new(&[]).and_functions(&table),
            PointerEncoding::Address,
        );
        let warm = call(&f, vec![bits(Sign::Unsigned, 8, 0)]);
        let recursion = bin(BinOp::And, warm.clone(), call(&recursive, vec![]));
        assert!(matches!(
            translator.checked(&Env::Empty, &recursion),
            Err(SmtError::RecursiveCheckedFunction { .. })
        ));
        // Signed and unsigned constants share their SMT sort and numeral,
        // but cache hits cannot bypass their distinct source type tags.
        let malformed = bin(BinOp::And, warm, call(&f, vec![bits(Sign::Signed, 8, 0)]));
        assert!(matches!(
            translator.checked(&Env::Empty, &malformed),
            Err(SmtError::TypeMismatch { .. })
        ));
    });
}
