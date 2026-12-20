//! Model decoding: a value asserted into a solver comes back out of the model
//! byte for byte, at every width and sign.
//!
//! The widths past 64 are the point. `BV::as_u64` and `Int::as_i64` are the
//! only accessors the `z3` crate offers, so a decoder written the obvious way
//! truncates silently — which is the failure mode a round-trip test at 8 and
//! 32 bits would never see.

mod common;

use austen_darcy::smt::{Env, ModelValue};
use austen_lib::gen_dsl::{BaseType, BinOp, Const, Sign, Term};
use common::*;
use num_bigint::BigInt;
use num_rational::BigRational;

/// Declare `x : bt`, assert `x == value`, solve, and decode `x`.
fn round_trip(bt: BaseType, value: &austen_lib::gen_dsl::IndexTerm) -> ModelValue {
    in_context(&[], |tr, prover| {
        let x = tr.declare(&sym(1), &bt).expect("declares");
        let mut vars = austen_lib::gen_dsl::SymMap::new();
        vars.insert(sym(1), x.clone());
        let env = Env::Root(&vars);
        let eq = tr
            .boolean(&env, &binop(BinOp::Eq, var(1, bt.clone()), value.clone()))
            .expect("translates");
        prover.assert(&eq);
        let (status, model) = prover.check_with_model();
        assert!(
            status.is_sat(),
            "asserting one equality must be satisfiable"
        );
        tr.decode(&model.expect("a model"), &x).expect("decodes")
    })
}

#[test]
fn every_scalar_width_round_trips_through_a_model() {
    for width in [1u16, 8, 16, 32, 64, 65, 96, 128] {
        for sign in [Sign::Unsigned, Sign::Signed] {
            let (min, max) = austen_lib::gen_dsl::bits_range(sign, width);
            let interesting: Vec<BigInt> = vec![
                BigInt::ZERO,
                min.clone(),
                max.clone(),
                // A value straddling the 64-bit accessor boundary, where it
                // exists.
                if width > 64 {
                    (BigInt::from(1) << 64) + 1
                } else {
                    max.clone()
                },
            ];
            for n in interesting {
                if n < min || n > max {
                    continue;
                }
                let bt = BaseType::Bits(sign, width);
                let decoded = round_trip(bt, &big_bits(sign, width, n.clone()));
                assert_eq!(
                    decoded.signed_value(),
                    Some(n.clone()),
                    "{sign:?} {width}-bit value {n}"
                );
                // The choice-facing reading is the unsigned pattern.
                let modulus = BigInt::from(1) << width;
                let pattern = ((&n % &modulus) + &modulus) % &modulus;
                assert_eq!(
                    decoded.choice_bits(),
                    Some((width, pattern)),
                    "{sign:?} {width}-bit pattern of {n}"
                );
            }
        }
    }
}

#[test]
fn a_math_integer_round_trips_past_every_carrier() {
    // `austen_lib::gen_dsl::Value` is `i128` on purpose; `ModelValue` is not, and this
    // is the difference.
    for n in [
        BigInt::ZERO,
        BigInt::from(i128::MAX),
        BigInt::from(i128::MIN),
        (BigInt::from(1) << 300) + 7,
        BigInt::from(-7) - (BigInt::from(1) << 300),
    ] {
        let decoded = round_trip(BaseType::Integer, &big_int(n.clone()));
        assert_eq!(decoded, ModelValue::Int(n.clone()), "integer {n}");
        assert_eq!(decoded.to_const(), Const::Z(n));
    }
}

#[test]
fn a_boolean_round_trips() {
    for b in [true, false] {
        assert_eq!(round_trip(BaseType::Bool, &boolean(b)), ModelValue::Bool(b));
    }
}

#[test]
fn a_rational_round_trips() {
    for q in [
        BigRational::from_integer(0.into()),
        BigRational::from_integer(3.into()),
        BigRational::new(1.into(), 3.into()),
        BigRational::new((-22).into(), 7.into()),
        BigRational::new((BigInt::from(1) << 100) + 1, 7.into()),
    ] {
        let t = at(Term::Const(Const::Q(q.clone())), BaseType::Real);
        let decoded = round_trip(BaseType::Real, &t);
        assert_eq!(decoded, ModelValue::Real(q.clone()), "rational {q}");
        assert_eq!(decoded.to_const(), Const::Q(q));
    }
}

#[test]
fn a_pointer_round_trips_with_its_allocation_identity() {
    for addr in [0u64, 1, 0x2000_0000_0000, u64::MAX] {
        let decoded = round_trip(BaseType::Loc(None), &ptr(addr));
        assert_eq!(
            decoded,
            ModelValue::Pointer {
                alloc_id: Some(7.into()),
                addr
            },
            "address {addr:#x}"
        );
        // The pointer's choice-facing reading is its 64-bit pattern.
        assert_eq!(
            decoded.choice_bits(),
            Some((64, BigInt::from(addr))),
            "address {addr:#x}"
        );
        // Reconstruction preserves both the address and allocation identity.
        assert_eq!(
            decoded.to_const(),
            Const::Pointer {
                alloc_id: 7.into(),
                addr: BigInt::from(addr),
            }
        );
    }
}

#[test]
fn decoding_a_model_value_reproduces_the_constant_it_came_from() {
    // `to_const` is what lets a decoded model be substituted back into a
    // term; a value that does not round-trip through it would silently change
    // meaning on the way back.
    for (bt, term) in [
        (BaseType::Bits(Sign::Signed, 32), i32t(-7)),
        (BaseType::Bits(Sign::Unsigned, 8), u8t(200)),
        (BaseType::Bool, boolean(true)),
        (BaseType::Integer, int(-99)),
        (BaseType::Loc(None), ptr(0x1000)),
    ] {
        let decoded = round_trip(bt.clone(), &term);
        let reconstructed = at(Term::Const(decoded.to_const()), bt.clone());
        assert_eq!(
            round_trip(bt, &reconstructed),
            decoded,
            "{decoded:?} does not survive to_const"
        );
    }
}

#[test]
fn an_aggregate_declines_to_decode_rather_than_guessing() {
    let bt = BaseType::Tuple(vec![BaseType::Bool]);
    in_context(&[], |tr, prover| {
        let x = tr.declare(&sym(1), &bt).expect("declares");
        let model = prover.model().expect("satisfiable");
        let e = tr.decode(&model, &x).unwrap_err();
        assert!(
            matches!(e, austen_darcy::smt::SmtError::ModelDecode { .. }),
            "{e:?}"
        );
    })
}

#[test]
fn a_model_is_only_offered_after_a_satisfiable_check() {
    // Z3 hands back a *populated* model after an unsatisfiable check under
    // `assert_and_track`, so reading one without checking the status reads
    // plausible values out of a query with no solutions. The facade makes
    // that unreachable.
    in_context(&[], |_, prover| {
        let p = z3::ast::Bool::new_const("p");
        prover.assert_tracked(&p, "yes");
        prover.assert_tracked(&p.not(), "no");
        assert!(prover.check().is_unsat());
        assert!(prover.model().is_none());
        let (status, model) = prover.check_with_model();
        assert!(status.is_unsat());
        assert!(model.is_none());
    })
}

#[test]
fn proving_is_three_valued() {
    use austen_darcy::smt::Proof;
    in_context(&[], |tr, prover| {
        let vars = tr.declare_all(&Default::default()).unwrap();
        let env = Env::Root(&vars);

        let truth = tr.boolean(&env, &boolean(true)).unwrap();
        let falsehood = tr.boolean(&env, &boolean(false)).unwrap();
        assert_eq!(prover.prove(&truth), Proof::Proved);
        assert_eq!(prover.prove(&falsehood), Proof::Refuted);

        // A proof under assumptions leaves nothing behind: after proving `x == 1`
        // under `x == 1`, `x == 2` is still refutable.
        let u8_ = BaseType::Bits(Sign::Unsigned, 8);
        let mut vars = austen_lib::gen_dsl::SymMap::new();
        vars.insert(sym(1), tr.declare(&sym(1), &u8_).unwrap());
        let env = Env::Root(&vars);
        let is_one = tr
            .boolean(&env, &binop(BinOp::Eq, var(1, u8_.clone()), u8t(1)))
            .unwrap();
        let is_two = tr
            .boolean(&env, &binop(BinOp::Eq, var(1, u8_), u8t(2)))
            .unwrap();
        assert_eq!(prover.prove_under(&[&is_one], &is_one), Proof::Proved);
        assert_eq!(prover.prove(&is_two), Proof::Refuted);
    })
}
