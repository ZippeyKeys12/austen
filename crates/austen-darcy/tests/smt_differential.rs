//! The translation against `austen_lib::gen_dsl::eval`, on the fragment both
//! interpret.
//!
//! This is the strongest check available, because `eval` is an *independent*
//! interpreter of the same `IndexTerm`s written against the same CN sources:
//! agreement between them is evidence about the semantics, where agreement
//! between a translation and its own unit tests is evidence about the tests.
//!
//! The comparison is one-directional by construction: a case counts only when
//! `eval` answers. `eval` is deliberately partial — C's shift rules, `None`
//! for division by zero — and where it declines, Z3 still answers, which is
//! not a disagreement. Every generated numeric operator is compared,
//! including the distinct integer and bitvector division families.

mod common;

use austen_lib::gen_dsl::smt::PointerEncoding;
use austen_lib::gen_dsl::{
    BaseType, BinOp, IndexTerm, Scalar, Sign, SymMap, UnOp, Value, eval, eval_in,
};
use common::terms::{Pool, Universe, cast_term, pointer_prop, pointer_term, prop_term, value_term};
use common::*;
use num_bigint::BigInt;
use proptest::prelude::*;
use proptest::test_runner::FileFailurePersistence;

/// What `eval` says, when it says anything.
fn evaluated(t: &IndexTerm) -> Option<Value> {
    evaluated_in(t, &[])
}

/// The same, with a struct table — which the layout-dependent terms need, and
/// which **must be the one the SMT side is opened on**. Handing `eval` an empty
/// context while the translator has the real table would make every `Good`,
/// `MemberShift` and `ArrayShift` decline, and a declining case is a skipped
/// case: the properties would pass without ever comparing the arms they exist
/// to compare.
fn evaluated_in(
    t: &IndexTerm,
    structs: &[(austen_lib::gen_dsl::Sym, austen_lib::gen_dsl::StructDef)],
) -> Option<Value> {
    let ctx: austen_lib::gen_dsl::GenModule = austen_lib::gen_dsl::GenModule {
        defs: vec![],
        structs: structs.to_vec(),
        functions: vec![],
        datatypes: vec![],
        globals: vec![],
    };
    eval_in(t, &SymMap::new(), &ctx)
}

/// Do the two interpreters agree on this term? `None` when `eval` declines,
/// which is not an answer either way.
fn agreement(t: &IndexTerm) -> Option<bool> {
    let expected = evaluated(t)?;
    let actual = value_at(t, &[], PointerEncoding::Address)
        .unwrap_or_else(|e| panic!("SMT refused {t:?}: {e}"));
    Some(agreed(&expected, &actual))
}

fn check(t: &IndexTerm) {
    if let Some(agreed) = agreement(t) {
        assert!(
            agreed,
            "eval says {:?}, Z3 says {:?}, for {t:?}",
            evaluated(t),
            value_at(t, &[], PointerEncoding::Address)
        );
    }
}

// ---- generators ----------------------------------------------------------

// The generators are `common::terms`', drawn over an empty variable pool.
//
// Closed terms are all this file can use: it decides a case by *computing*
// both sides — Z3's model value against `eval`'s — and a term with a free
// variable has no single value to decode. That is the one axis on which it
// differs from `smt_soundness.rs`, which asks the same fragment a validity
// question and so can open the pool.
//
// Sharing the operator lists keeps both tests exercising the same fragment.

// ---- the properties ------------------------------------------------------

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 96,
        ..ProptestConfig::with_failure_persistence(FileFailurePersistence::WithSource("proptest-regressions"))
    })]

    #[test]
    fn agrees_with_eval_on_unsigned_bitvectors(
        t in value_term(Pool::closed(Universe::Bits(Sign::Unsigned, 8)), 3)
    ) {
        check(&t);
    }

    #[test]
    fn agrees_with_eval_on_signed_bitvectors(
        t in value_term(Pool::closed(Universe::Bits(Sign::Signed, 8)), 3)
    ) {
        check(&t);
    }

    #[test]
    fn agrees_with_eval_on_wide_bitvectors(
        t in value_term(Pool::closed(Universe::Bits(Sign::Signed, 64)), 3)
    ) {
        check(&t);
    }

    #[test]
    fn agrees_with_eval_on_math_integers(
        t in value_term(Pool::closed(Universe::Integer), 3)
    ) {
        check(&t);
    }

    #[test]
    fn agrees_with_eval_on_propositions(
        t in prop_term(Pool::closed(Universe::Bits(Sign::Signed, 32)), 3)
    ) {
        check(&t);
    }
}

// ---- casts, pointer arithmetic, and the C-type predicates ----------------
//
// These landed one commit ahead of the `eval` arms they compare, when they
// could only assert that the SMT side read every generated term. That half
// caught its own first bug immediately — a cast whose operand was a
// `MemberShift`, translated against no struct table — which is the argument
// for writing a guard before the thing it guards rather than beside it.
//
// Both halves are live now. Measured over 900 generated terms: **872 compared
// and 28 skipped**, and the 28 are `eval`'s documented partiality (`Negate` at
// an unsigned type, division by zero) rather than a missing arm. That ratio is
// the thing to re-check if an arm is ever changed — a property that silently
// stops comparing still passes.
//
// Both sides are opened on the *same* struct table, which is load-bearing
// rather than tidy: `eval` under an empty context declines every `Good`,
// `MemberShift` and `ArrayShift`, and a declining case is a skipped one.

/// Both halves: the SMT side must read it, and where `eval` also answers the
/// two must agree.
fn accepted_and_agrees(
    t: &IndexTerm,
    structs: &[(austen_lib::gen_dsl::Sym, austen_lib::gen_dsl::StructDef)],
) {
    let actual = value_at(t, structs, PointerEncoding::Address)
        .unwrap_or_else(|e| panic!("the SMT side refused a generated term {t:?}: {e}"));
    let Some(expected) = evaluated_in(t, structs) else {
        return;
    };
    assert!(
        agreed(&expected, &actual),
        "eval says {expected:?}, Z3 says {actual:?}, for {t:?}"
    );
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 96,
        ..ProptestConfig::with_failure_persistence(FileFailurePersistence::WithSource("proptest-regressions"))
    })]

    /// `bv_cast` extends by the **source's** sign and never the target's.
    ///
    /// Translated against the struct table like the two below it, because a
    /// cast's operand may itself be a `MemberShift` — which is how the first
    /// run of this property failed, and the reason `accepted` exists at all.
    #[test]
    fn casts_translate_and_will_agree(t in cast_term(2)) {
        accepted_and_agrees(&t, &list_table().1);
    }

    /// `MemberShift`/`ArrayShift` over the shared `struct List` table, whose
    /// offsets three other test files already assert against.
    #[test]
    fn pointer_arithmetic_translates_and_will_agree(t in pointer_term(3)) {
        accepted_and_agrees(&t, &list_table().1);
    }

    /// `LtPointer`/`LePointer` (unsigned), `Eq` at `Loc`, `Aligned`, and
    /// `Good<T *>` — the shape every one of the corpus's 66 `Good`s has.
    #[test]
    fn pointer_propositions_translate_and_will_agree(t in pointer_prop(2)) {
        accepted_and_agrees(&t, &list_table().1);
    }
}

/// The other direction the plan calls for: a term with a *free* variable, a
/// concrete binding, and a refutation query.
///
/// Where the closed-term properties above compare two computed values, this
/// asks the solver to *disprove* the evaluator — assert the variable's value
/// and that the translation differs from what `eval` computed, and require
/// UNSAT. It is the same claim reached from the opposite side, and it
/// exercises the declared-variable path the closed terms never touch.
#[test]
fn no_model_disagrees_with_eval_under_a_concrete_binding() {
    use austen_darcy::smt::Env;

    let u8_ = BaseType::Bits(Sign::Unsigned, 8);
    // (x * 3 + 7) & 0x1F, and a clz beside it — enough shape that a wrong
    // operator would show.
    let x = var(1, u8_.clone());
    let body = binop(
        BinOp::BwAnd,
        binop(BinOp::Add, binop(BinOp::Mul, x.clone(), u8t(3)), u8t(7)),
        u8t(0x1F),
    );
    let term = binop(BinOp::Add, body, unop(UnOp::BwClz, x.clone()));

    for v in [0i128, 1, 42, 200, 255] {
        let mut bindings = SymMap::new();
        bindings.insert(
            sym(1),
            Value::Scalar(Scalar::bits(Sign::Unsigned, 8, v).unwrap()),
        );
        let expected = eval(&term, &bindings).expect("in the fragment");
        let expected = expected.as_scalar().unwrap().as_int().unwrap();

        in_address(&[], |tr, prover| {
            let mut vars = SymMap::new();
            vars.insert(sym(1), tr.declare(&sym(1), &u8_).unwrap());
            let env = Env::Root(&vars);

            let pinned = tr
                .boolean(&env, &binop(BinOp::Eq, x.clone(), u8t(v)))
                .unwrap();
            let differs = tr
                .boolean(
                    &env,
                    &unop(UnOp::Not, binop(BinOp::Eq, term.clone(), u8t(expected))),
                )
                .unwrap();

            prover.assert(&pinned);
            prover.assert(&differs);
            assert!(
                prover.check().is_unsat(),
                "a model disagrees with eval at x = {v}"
            );
        })
    }
}

/// `eval`'s map-with-defaults equality is the extensional reading Z3's exact
/// `store`/`const-array` translation already had, checked at the
/// canonicalization corner an entry-list carrier could get wrong: writing a
/// map's own default back at a key changes nothing, so both interpreters call
/// `store(const(5), 3, 5)` and `const(5)` one function.
#[test]
fn map_equality_with_defaults_agrees_with_the_arrays() {
    use austen_lib::gen_dsl::Term;
    let map_bt = || BaseType::make_map(BaseType::Integer, BaseType::Integer);
    let map_const =
        |v: IndexTerm| common::at(Term::MapConst(BaseType::Integer, Box::new(v)), map_bt());
    let map_set = |m: IndexTerm, k: IndexTerm, v: IndexTerm| {
        common::at(
            Term::MapSet(Box::new(m), Box::new(k), Box::new(v)),
            map_bt(),
        )
    };
    let answers = |t: &IndexTerm, expected: bool| {
        assert_eq!(
            evaluated(t),
            Some(Value::Scalar(Scalar::Bool(expected))),
            "{t:?}"
        );
        assert_eq!(agreement(t), Some(true), "{t:?}");
    };
    let eq = |l: IndexTerm, r: IndexTerm| binop(BinOp::Eq, l, r);
    let ne = |l: IndexTerm, r: IndexTerm| unop(UnOp::Not, binop(BinOp::Eq, l, r));

    // A written-back default is the canonicalization hazard: same function,
    // two spellings.
    answers(
        &eq(
            map_set(map_const(int(5)), int(3), int(5)),
            map_const(int(5)),
        ),
        true,
    );
    // A real overwrite, and two different defaults, both differ.
    answers(
        &eq(
            map_set(map_const(int(5)), int(3), int(9)),
            map_const(int(5)),
        ),
        false,
    );
    answers(&eq(map_const(int(5)), map_const(int(6))), false);
    // The `ne_` spelling delegates, so it agrees wherever `Eq` does.
    answers(
        &ne(
            map_set(map_const(int(5)), int(3), int(5)),
            map_const(int(5)),
        ),
        false,
    );
    answers(&ne(map_const(int(5)), map_const(int(6))), true);
}

/// Include the negative operands that distinguish SMT arithmetic from C,
/// and retain the definedness boundary for division by zero and shifts.
#[test]
fn cn_scalar_arithmetic_agrees_where_concrete_evaluation_is_defined() {
    let agrees = |t: &IndexTerm| assert_eq!(agreement(t), Some(true), "{t:?}");

    for (a, b) in [(7, 3), (-7, 3), (7, -3), (-7, -3), (-6, -3), (127, -128)] {
        for op in [BinOp::Div, BinOp::Rem, BinOp::Mod] {
            agrees(&binop(op, int(a), int(b)));
            agrees(&binop(op, i8t(a), i8t(b)));
        }
    }
    agrees(&unop(UnOp::Negate, u8t(1)));

    // And the benign direction, which is not a disagreement at all: `eval`
    // declines and Z3 answers.
    let declines = |t: &IndexTerm| {
        assert_eq!(agreement(t), None, "expected eval to decline for {t:?}");
        assert!(
            value_at(t, &[], PointerEncoding::Address).is_ok(),
            "...but Z3 to answer"
        );
    };
    declines(&binop(BinOp::Div, u8t(1), u8t(0)));
    declines(&binop(BinOp::ShiftLeft, u8t(1), u8t(8)));
    agrees(&big_int((BigInt::from(1) << 200) + 1));
}

/// These cases must be evaluated, so a carrier refusal cannot pass by
/// becoming one of the deliberately skipped differential cases above.
#[test]
fn mathematical_execution_and_numeric_casts_agree_beyond_machine_widths() {
    let z = |n: BigInt| IndexTerm::num_lit(n, &BaseType::Integer).unwrap();
    let huge = BigInt::from(1u8) << 4096usize;
    for op in [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Div,
        BinOp::Rem,
        BinOp::Mod,
    ] {
        let term = binop(op, z(&huge + 17), z(BigInt::from(3u8)));
        assert_eq!(agreement(&term), Some(true), "{op:?} on huge integers");
    }
    for width in [1, 64, 127, 128, 129, 256, 4096] {
        for sign in [Sign::Signed, Sign::Unsigned] {
            let bt = BaseType::Bits(sign, width);
            let high = BigInt::from(1u8) << usize::from(width - 1);
            for n in [high.clone(), &high - 1, -(&high + 1u8), &huge + 255] {
                let literal = big_bits(sign, width, n.clone());
                assert_eq!(agreement(&literal), Some(true));
                let embedded = IndexTerm::cast(BaseType::Integer, literal.clone());
                assert_eq!(agreement(&embedded), Some(true), "embedding {bt:?}");
                let narrowed = IndexTerm::cast(bt.clone(), z(n));
                assert_eq!(agreement(&narrowed), Some(true), "narrowing {bt:?}");
                for op in [BinOp::Add, BinOp::Sub, BinOp::Mul] {
                    let one = big_bits(sign, width, 1.into());
                    assert_eq!(agreement(&binop(op, literal.clone(), one)), Some(true));
                }
            }
        }
    }
}

#[test]
fn integer_array_offsets_agree_with_concrete_wrapping_arithmetic() {
    let wide: BigInt = BigInt::from(1) << 200;
    let modulus: BigInt = BigInt::from(1) << 64;
    let indices = [
        BigInt::from(0),
        BigInt::from(3),
        BigInt::from(-1),
        &modulus - 1,
        modulus.clone(),
        &modulus + 1,
        -&modulus - 1,
        &wide + 3,
        -&wide - 3,
    ];
    for base in [0, 0x1000, u64::MAX] {
        for element in [c_char(), c_int()] {
            for index in &indices {
                let term =
                    IndexTerm::array_shift_cast(ptr(base), element.clone(), big_int(index.clone()));
                // Require an independent concrete result: a declined evaluation
                // must not silently skip a signed or oversized integer case.
                let expected = evaluated(&term).expect("concrete integer offset");
                let actual =
                    value_at(&term, &[], PointerEncoding::Address).expect("SMT integer offset");
                assert!(
                    agreed(&expected, &actual),
                    "{term:?}: {expected:?}, {actual:?}"
                );
            }
        }
    }
}

/// `Good`/`Representable` at `_Bool` over a `Bool`, which is how a `_Bool`
/// object reads, are `true` on both sides. Under any other C integer type a
/// `Bool` operand is ill-typed, and both sides refuse it rather than agree on
/// a vacuous `true`.
#[test]
fn bool_value_checks_agree_and_refuse_a_bool_under_another_integer_type() {
    use austen_lib::gen_dsl::{IntegerBaseType, IntegerType, Sctype, Term};

    let check = |good: bool, ct: Sctype, b: bool| {
        let about = Box::new(IndexTerm::boolean(b));
        IndexTerm {
            term: if good {
                Term::Good(ct, about)
            } else {
                Term::Representable(ct, about)
            },
            bt: BaseType::Bool,
        }
    };
    let bool_ct = Sctype::Integer(IntegerType::Bool);
    let int_ct = Sctype::Integer(IntegerType::Signed(IntegerBaseType::Int));
    for good in [true, false] {
        for b in [true, false] {
            let at_bool = check(good, bool_ct.clone(), b);
            assert_eq!(
                evaluated(&at_bool),
                Some(Value::Scalar(Scalar::Bool(true))),
                "{at_bool:?}"
            );
            assert_eq!(agreement(&at_bool), Some(true), "{at_bool:?}");

            let at_int = check(good, int_ct.clone(), b);
            assert_eq!(evaluated(&at_int), None, "{at_int:?}");
            assert!(
                value_at(&at_int, &[], PointerEncoding::Address).is_err(),
                "{at_int:?}"
            );
        }
    }
}
