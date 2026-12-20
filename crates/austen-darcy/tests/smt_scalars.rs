//! The scalar fragment: constants, operators, casts, and the semantics that
//! had to be *measured* rather than assumed.
//!
//! Every assertion here is a question put to Z3, not a snapshot of generated
//! SMT text. That is deliberate: the claims worth pinning are about what an
//! operator means, and a pretty-printed term proves nothing about that.

mod common;

use austen_darcy::smt::SmtError;
use austen_lib::gen_dsl::{BaseType, BinOp, Const, IndexTerm, Sign, Term, UnOp};
use common::*;
use num_bigint::BigInt;

const WIDTHS: [u16; 6] = [1, 8, 16, 32, 64, 128];

#[test]
fn constants_round_trip_at_every_width_and_sign() {
    for width in WIDTHS {
        let (min, max) = austen_lib::gen_dsl::bits_range(Sign::Signed, width);
        let (_, umax) = austen_lib::gen_dsl::bits_range(Sign::Unsigned, width);
        // Zero, all bits set, and both signed extremes.
        for n in [BigInt::ZERO, umax.clone(), min.clone(), max.clone()] {
            let unsigned = big_bits(Sign::Unsigned, width, n.clone());
            let signed = big_bits(Sign::Signed, width, n.clone());
            // The bit pattern is `n mod 2^width` whichever sign the tag has —
            // signedness is not part of the sort.
            let modulus = BigInt::from(1) << width;
            let residue = ((&n % &modulus) + &modulus) % &modulus;
            assert_eq!(pattern_of(&unsigned), residue, "u{width} pattern of {n}");
            assert_eq!(pattern_of(&signed), residue, "i{width} pattern of {n}");
            // ...and the *value* differs by the tag.
            assert_eq!(number_of(&unsigned), residue, "u{width} value of {n}");
            let signed_value = if residue >= (&modulus >> 1) {
                &residue - &modulus
            } else {
                residue.clone()
            };
            assert_eq!(number_of(&signed), signed_value, "i{width} value of {n}");
        }
    }
}

#[test]
fn a_128_bit_value_survives_the_64_bit_accessors() {
    // The decoder reads a wide vector as 64-bit slices of itself; a value
    // straddling the boundary is what catches a decoder that stops at 64.
    let n: BigInt = (BigInt::from(1) << 100) + 42;
    assert_eq!(pattern_of(&big_bits(Sign::Unsigned, 128, n.clone())), n);
    // The signed minimum at 128 bits has no `i128`-free shortcut either.
    let (min, max) = austen_lib::gen_dsl::bits_range(Sign::Signed, 128);
    assert_eq!(number_of(&big_bits(Sign::Signed, 128, min.clone())), min);
    assert_eq!(number_of(&big_bits(Sign::Signed, 128, max.clone())), max);
}

#[test]
fn a_math_integer_is_unbounded() {
    // `austen_lib::gen_dsl::eval` declines here — its carrier is `i128`. The whole
    // point of `Int` is that this is exact.
    let huge: BigInt = (BigInt::from(1) << 200) + 7;
    assert_eq!(number_of(&big_int(huge.clone())), huge);
    assert_eq!(number_of(&big_int(-huge.clone())), -huge);
}

#[test]
fn a_zero_width_bitvector_has_no_sort() {
    assert_eq!(
        translation_error(&bits(Sign::Unsigned, 0, 0)),
        SmtError::ZeroWidthBitvector
    );
    // ...including as a cast *target*, which is the one position where the
    // width reaches arithmetic before anything has asked for a sort:
    // `bv_cast` narrows with `extract(to_width - 1, 0)`, so a zero target
    // underflows — a panic in debug, and in release a wrapped width that Z3
    // answers with a null AST and a process abort.
    assert_eq!(
        translation_error(&cast(BaseType::Bits(Sign::Unsigned, 0), u8t(1))),
        SmtError::ZeroWidthBitvector
    );
    assert_eq!(
        translation_error(&cast(BaseType::Bits(Sign::Signed, 0), ptr(8))),
        SmtError::ZeroWidthBitvector
    );
    // A zero-width *source* was already unreachable: it has no sort, so no
    // constant and no declared variable can carry one.
    assert_eq!(
        translation_error(&cast(BaseType::Integer, bits(Sign::Unsigned, 0, 0))),
        SmtError::ZeroWidthBitvector
    );
}

#[test]
fn bit_scans_match_their_documented_values_at_every_width() {
    use UnOp::{BwClz, BwCtz, BwFfs, BwFls};
    for width in WIDTHS {
        let w = i128::from(width);
        let all_ones: BigInt = (BigInt::from(1) << width) - 1;
        let top_bit = BigInt::from(1) << (width - 1);

        let scan = |op, n: BigInt| number_of(&unop(op, big_bits(Sign::Unsigned, width, n)));

        // Zero: clz and ctz are the width, ffs and fls are zero.
        assert_eq!(
            scan(BwClz, BigInt::ZERO),
            BigInt::from(w),
            "clz(0) u{width}"
        );
        assert_eq!(
            scan(BwCtz, BigInt::ZERO),
            BigInt::from(w),
            "ctz(0) u{width}"
        );
        assert_eq!(scan(BwFfs, BigInt::ZERO), BigInt::ZERO, "ffs(0) u{width}");
        assert_eq!(scan(BwFls, BigInt::ZERO), BigInt::ZERO, "fls(0) u{width}");

        // One: the lowest bit set.
        assert_eq!(
            scan(BwCtz, BigInt::from(1)),
            BigInt::ZERO,
            "ctz(1) u{width}"
        );
        assert_eq!(
            scan(BwClz, BigInt::from(1)),
            BigInt::from(w - 1),
            "clz(1) u{width}"
        );
        assert_eq!(
            scan(BwFfs, BigInt::from(1)),
            BigInt::from(1),
            "ffs(1) u{width}"
        );
        assert_eq!(
            scan(BwFls, BigInt::from(1)),
            BigInt::from(1),
            "fls(1) u{width}"
        );

        // The top bit alone.
        assert_eq!(
            scan(BwClz, top_bit.clone()),
            BigInt::ZERO,
            "clz(msb) u{width}"
        );
        assert_eq!(
            scan(BwCtz, top_bit.clone()),
            BigInt::from(w - 1),
            "ctz(msb) u{width}"
        );
        assert_eq!(scan(BwFls, top_bit), BigInt::from(w), "fls(msb) u{width}");

        // All bits set.
        assert_eq!(
            scan(BwClz, all_ones.clone()),
            BigInt::ZERO,
            "clz(~0) u{width}"
        );
        assert_eq!(
            scan(BwCtz, all_ones.clone()),
            BigInt::ZERO,
            "ctz(~0) u{width}"
        );
        assert_eq!(
            scan(BwFfs, all_ones.clone()),
            BigInt::from(1),
            "ffs(~0) u{width}"
        );
        assert_eq!(scan(BwFls, all_ones), BigInt::from(w), "fls(~0) u{width}");
    }
}

#[test]
fn a_bit_scan_is_a_function_of_its_operand_not_a_duplicate_of_it() {
    // The encodings duplicate the operand across branches; if that ever
    // stopped being one shared sub-DAG the *answer* would still have to be
    // this, which is what the property is here to say.
    let x = var(1, BaseType::Bits(Sign::Unsigned, 8));
    let clz = |t: IndexTerm| unop(UnOp::BwClz, t);
    assert!(is_valid(&binop(BinOp::Eq, clz(x.clone()), clz(x))));
}

#[test]
fn casts_extend_by_the_sources_sign_and_narrow_by_truncation() {
    let u8_ = BaseType::Bits(Sign::Unsigned, 8);
    let i8_ = BaseType::Bits(Sign::Signed, 8);
    let u32_ = BaseType::Bits(Sign::Unsigned, 32);
    let i32_ = BaseType::Bits(Sign::Signed, 32);

    // Widening reads the *source* sign; the target's never enters into it.
    assert_eq!(
        pattern_of(&cast(u32_.clone(), u8t(0xFF))),
        BigInt::from(0xFFu32)
    );
    assert_eq!(
        pattern_of(&cast(i32_.clone(), u8t(0xFF))),
        BigInt::from(0xFFu32)
    );
    assert_eq!(
        pattern_of(&cast(u32_.clone(), i8t(-1))),
        BigInt::from(0xFFFF_FFFFu32)
    );
    assert_eq!(
        pattern_of(&cast(i32_.clone(), i8t(-1))),
        BigInt::from(0xFFFF_FFFFu32)
    );

    // Narrowing keeps the low bits, sign or not.
    assert_eq!(
        pattern_of(&cast(u8_.clone(), u32t(0x1234_5678))),
        BigInt::from(0x78)
    );
    assert_eq!(
        pattern_of(&cast(i8_, u32t(0x1234_5678))),
        BigInt::from(0x78)
    );

    // Equal widths are the identity even across a sign change.
    assert_eq!(
        pattern_of(&cast(i32_, u32t(0xFFFF_FFFFu32 as i128))),
        BigInt::from(0xFFFF_FFFFu32)
    );
    assert_eq!(pattern_of(&cast(u8_, i8t(-1))), BigInt::from(0xFF));
}

#[test]
fn integer_and_real_casts_are_z3s_own() {
    assert_eq!(
        value_of(&cast(BaseType::Real, int(3))).unwrap().to_const(),
        Const::Q(num_rational::BigRational::from_integer(3.into()))
    );
    // `real2int` floors, which is Z3's semantics and not a rounding choice
    // this port made.
    let third = at(
        Term::Const(Const::Q(num_rational::BigRational::new(
            (-7).into(),
            2.into(),
        ))),
        BaseType::Real,
    );
    assert_eq!(number_of(&cast(BaseType::Integer, third)), BigInt::from(-4));
}

#[test]
fn integer_and_bits_casts_preserve_signed_values_and_modular_narrowing() {
    // Embedding a vector into mathematical integers reads its declared sign.
    assert_eq!(
        number_of(&cast(BaseType::Integer, i8t(-128))),
        BigInt::from(-128)
    );
    assert_eq!(
        number_of(&cast(BaseType::Integer, u8t(128))),
        BigInt::from(128)
    );
    // Narrowing takes the modular residue and then the target's signed view.
    assert_eq!(
        number_of(&cast(BaseType::Bits(Sign::Unsigned, 8), int(-257))),
        BigInt::from(255)
    );
    assert_eq!(
        number_of(&cast(BaseType::Bits(Sign::Signed, 8), int(-257))),
        BigInt::from(-1)
    );
    assert_eq!(
        number_of(&cast(BaseType::Bits(Sign::Signed, 8), int(257))),
        BigInt::from(1)
    );

    let minimum = -(BigInt::from(1u8) << 128usize);
    let embedded = cast(
        BaseType::Integer,
        big_bits(Sign::Signed, 129, minimum.clone()),
    );
    assert_eq!(number_of(&embedded), minimum);
    assert_eq!(
        number_of(&cast(BaseType::Bits(Sign::Signed, 257), embedded)),
        minimum
    );

    let huge: BigInt = (BigInt::from(1) << 200) + 129;
    let narrowed = cast(BaseType::Bits(Sign::Unsigned, 129), big_int(huge));
    assert_eq!(
        number_of(&cast(BaseType::Integer, narrowed)),
        BigInt::from(129)
    );
}

/// The measured Z3 semantics of the division family, which concrete
/// evaluation also follows wherever its operands are defined.
#[test]
fn division_family_semantics_are_measured_not_assumed() {
    let n = |t: &IndexTerm| number_of(t);

    // Math integers: SMT-LIB `div`/`mod` are Euclidean, so `div` rounds away
    // from zero for a negative dividend where C truncates toward it.
    assert_eq!(n(&binop(BinOp::Div, int(7), int(2))), BigInt::from(3));
    assert_eq!(n(&binop(BinOp::Div, int(-7), int(2))), BigInt::from(-4));
    assert_eq!(n(&binop(BinOp::Div, int(-7), int(-2))), BigInt::from(4));
    assert_eq!(n(&binop(BinOp::Mod, int(-7), int(2))), BigInt::from(1));
    assert_eq!(n(&binop(BinOp::Mod, int(7), int(-2))), BigInt::from(1));
    assert_eq!(n(&binop(BinOp::Mod, int(-7), int(-3))), BigInt::from(2));
    // Z3's `rem` takes the sign of the **divisor** — neither C's `%` nor
    // Euclidean `mod`.
    assert_eq!(n(&binop(BinOp::Rem, int(7), int(2))), BigInt::from(1));
    assert_eq!(n(&binop(BinOp::Rem, int(-7), int(2))), BigInt::from(1));
    assert_eq!(n(&binop(BinOp::Rem, int(7), int(-2))), BigInt::from(-1));
    assert_eq!(n(&binop(BinOp::Rem, int(-7), int(-2))), BigInt::from(-1));

    // Signed bitvectors: `bvsdiv` truncates toward zero, `bvsrem` takes the
    // dividend's sign, `bvsmod` the divisor's.
    assert_eq!(n(&binop(BinOp::Div, i8t(-7), i8t(2))), BigInt::from(-3));
    assert_eq!(n(&binop(BinOp::Rem, i8t(-7), i8t(2))), BigInt::from(-1));
    assert_eq!(n(&binop(BinOp::Mod, i8t(-7), i8t(2))), BigInt::from(1));
    // A negative divisor distinguishes bvsmod from integer mod.
    assert_eq!(n(&binop(BinOp::Mod, i8t(-7), i8t(-3))), BigInt::from(-1));
    // `INT_MIN / -1` wraps back to `INT_MIN`, as the hardware does.
    assert_eq!(
        n(&binop(BinOp::Div, i8t(-128), i8t(-1))),
        BigInt::from(-128)
    );

    // Unsigned bitvectors: `Mod` is `bvurem`, the same term as `Rem`.
    assert_eq!(n(&binop(BinOp::Div, u8t(200), u8t(3))), BigInt::from(66));
    assert_eq!(n(&binop(BinOp::Rem, u8t(200), u8t(3))), BigInt::from(2));
    assert_eq!(n(&binop(BinOp::Mod, u8t(200), u8t(3))), BigInt::from(2));
}

#[test]
fn division_by_zero_is_total_where_eval_declines() {
    // SMT-LIB makes these total functions with unspecified-but-fixed values.
    // `eval` answers `None`; a caller that wants that must guard the divisor.
    let n = |t: &IndexTerm| number_of(t);
    assert_eq!(n(&binop(BinOp::Div, u8t(5), u8t(0))), BigInt::from(255));
    assert_eq!(n(&binop(BinOp::Rem, u8t(5), u8t(0))), BigInt::from(5));
    // `bvsdiv x 0` is -1 for a non-negative x and +1 for a negative one.
    assert_eq!(n(&binop(BinOp::Div, i8t(5), i8t(0))), BigInt::from(-1));
    assert_eq!(n(&binop(BinOp::Div, i8t(-5), i8t(0))), BigInt::from(1));
    // At `Integer`, division by zero is uninterpreted rather than valued: the
    // solver may pick anything, but it must pick *one* thing.
    let d = binop(BinOp::Div, int(1), int(0));
    assert!(is_valid(&binop(BinOp::Eq, d.clone(), d)));
}

#[test]
fn shifts_past_the_width_are_defined_where_eval_calls_them_undefined() {
    let n = |t: &IndexTerm| number_of(t);
    assert_eq!(n(&binop(BinOp::ShiftLeft, u8t(1), u8t(8))), BigInt::ZERO);
    assert_eq!(
        n(&binop(BinOp::ShiftRight, u8t(0x80), u8t(9))),
        BigInt::ZERO
    );
    // An arithmetic shift fills with the sign, so a negative value saturates
    // at -1 rather than 0.
    assert_eq!(
        n(&binop(BinOp::ShiftRight, i8t(-8), i8t(99))),
        BigInt::from(-1)
    );
    assert_eq!(
        n(&binop(BinOp::ShiftRight, i8t(-8), i8t(1))),
        BigInt::from(-4)
    );
    assert_eq!(
        n(&binop(BinOp::ShiftRight, u8t(0x80), u8t(7))),
        BigInt::from(1)
    );
}

#[test]
fn arithmetic_wraps_at_the_width() {
    let n = |t: &IndexTerm| number_of(t);
    assert_eq!(n(&binop(BinOp::Add, u8t(255), u8t(1))), BigInt::ZERO);
    assert_eq!(n(&binop(BinOp::Add, i8t(127), i8t(1))), BigInt::from(-128));
    assert_eq!(n(&binop(BinOp::Sub, u8t(0), u8t(1))), BigInt::from(255));
    // A 64×64 product overflows any 128-bit carrier; the bitvector does not
    // care.
    let umax = u64t(i128::from(u64::MAX));
    assert_eq!(n(&binop(BinOp::Mul, umax.clone(), umax)), BigInt::from(1));
    assert_eq!(n(&unop(UnOp::Negate, i8t(-128))), BigInt::from(-128));
    assert_eq!(n(&unop(UnOp::BwCompl, u8t(0))), BigInt::from(255));
}

#[test]
fn comparisons_read_the_operands_sign() {
    // The same bit pattern compares differently by tag: 0xFF is 255 unsigned
    // and -1 signed.
    assert!(bool_of(&binop(BinOp::Lt, i8t(-1), i8t(0))));
    assert!(!bool_of(&binop(BinOp::Lt, u8t(255), u8t(0))));
    assert!(bool_of(&binop(BinOp::Le, u8t(255), u8t(255))));
    assert!(bool_of(&binop(BinOp::Lt, int(-1), int(0))));
}

#[test]
fn min_and_max_keep_the_operand_type() {
    assert_eq!(
        number_of(&binop(BinOp::Min, i8t(-1), i8t(1))),
        BigInt::from(-1)
    );
    assert_eq!(
        number_of(&binop(BinOp::Max, i8t(-1), i8t(1))),
        BigInt::from(1)
    );
    // Unsigned, the same operands go the other way.
    assert_eq!(
        number_of(&binop(BinOp::Min, u8t(255), u8t(1))),
        BigInt::from(1)
    );
    assert_eq!(
        number_of(&binop(BinOp::Max, u8t(255), u8t(1))),
        BigInt::from(255)
    );
    assert_eq!(
        number_of(&binop(BinOp::Min, int(-9), int(3))),
        BigInt::from(-9)
    );
}

#[test]
fn operands_must_agree_on_a_type() {
    let e = translation_error(&binop(BinOp::Add, u8t(1), u32t(1)));
    assert!(matches!(e, SmtError::TypeMismatch { .. }), "{e:?}");
    let e = translation_error(&binop(BinOp::Add, u8t(1), i8t(1)));
    assert!(matches!(e, SmtError::TypeMismatch { .. }), "{e:?}");
    let e = translation_error(&binop(BinOp::Add, u8t(1), int(1)));
    assert!(matches!(e, SmtError::TypeMismatch { .. }), "{e:?}");
    // An `ite` whose arms disagree is the same failure.
    let e = translation_error(&ite(boolean(true), u8t(1), u32t(1)));
    assert!(matches!(e, SmtError::TypeMismatch { .. }), "{e:?}");
}

#[test]
fn a_mis_annotated_term_is_refused_rather_than_mis_translated() {
    // The annotation says `Integer`; the operands are bitvectors. Dispatch
    // reads the operands, so this is well-typed and translates — the
    // annotation being wrong changes nothing.
    let sum = at(
        Term::Binop(BinOp::Add, Box::new(u8t(1)), Box::new(u8t(2))),
        BaseType::Real,
    );
    assert_eq!(number_of(&sum), BigInt::from(3));
    // But a *genuine* type error still is one.
    let bad = at(
        Term::Binop(BinOp::Add, Box::new(u8t(1)), Box::new(boolean(true))),
        BaseType::Bits(Sign::Unsigned, 8),
    );
    assert!(matches!(
        translation_error(&bad),
        SmtError::TypeMismatch { .. }
    ));
}

#[test]
fn bitwise_operators_are_bits_only() {
    for op in [BinOp::BwAnd, BinOp::BwOr, BinOp::BwXor, BinOp::ShiftLeft] {
        let e = translation_error(&binop(op, int(1), int(1)));
        assert!(
            matches!(e, SmtError::UnsupportedOperator { .. }),
            "{op:?}: {e:?}"
        );
    }
    assert!(matches!(
        translation_error(&unop(UnOp::BwCompl, int(1))),
        SmtError::UnsupportedOperator { .. }
    ));
    assert!(matches!(
        translation_error(&unop(UnOp::Not, u8t(1))),
        SmtError::UnsupportedOperator { .. }
    ));
}

#[test]
fn the_connectives_are_strict_where_eval_short_circuits() {
    // `eval` answers `false` without looking right; there is no lazy Z3
    // `and`, so an untranslatable right operand is an error here.
    let unsupported = at(
        Term::WrapI(austen_lib::gen_dsl::IntegerType::Bool, Box::new(int(1))),
        BaseType::Bool,
    );
    let e = translation_error(&binop(BinOp::And, boolean(false), unsupported));
    assert!(matches!(e, SmtError::UnsupportedTerm { .. }), "{e:?}");
    // Where both sides translate, the answers agree.
    assert!(!bool_of(&binop(BinOp::And, boolean(false), boolean(true))));
    assert!(bool_of(&binop(BinOp::Or, boolean(true), boolean(false))));
    assert!(bool_of(&binop(
        BinOp::Implies,
        boolean(false),
        boolean(false)
    )));
}

#[test]
fn an_internal_unknown_is_stable_per_smt_sort() {
    let default = |bt: BaseType| at(Term::Const(Const::Unknown(bt.clone())), bt);
    let u8_ = BaseType::Bits(Sign::Unsigned, 8);

    // Two occurrences at one type are the same unknown — this is the
    // property, not an optimization: a fresh constant per occurrence would
    // make the equality satisfiably false.
    assert!(is_valid(&binop(
        BinOp::Eq,
        default(u8_.clone()),
        default(u8_.clone())
    )));

    // A pointee is not part of a type's identity, so a pointer's default is
    // one unknown whatever it points at.
    let bare = default(BaseType::Loc(None));
    let annotated = default(BaseType::loc_to(austen_lib::gen_dsl::Sctype::Byte));
    assert!(is_valid(&binop(BinOp::Eq, bare, annotated)));

    // CN's bitvector sort erases signedness, so these are the same unknown
    // even though arithmetic continues to read the source sign.
    let signed = default(BaseType::Bits(Sign::Signed, 8));
    let eq = binop(BinOp::Eq, cast(u8_.clone(), signed), default(u8_.clone()));
    assert!(is_valid(&eq));
    for value in [0, 1] {
        assert!(is_satisfiable(&binop(
            BinOp::Eq,
            default(u8_.clone()),
            u8t(value)
        )));
    }
}

#[test]
fn an_internal_unknown_is_cns_option_selector_applied_to_none() {
    for bt in [
        BaseType::Bool,
        BaseType::Integer,
        u8_(),
        BaseType::Unit,
        BaseType::Record(vec![(id("field"), u8_())]),
    ] {
        let default = at(Term::Const(Const::Unknown(bt.clone())), bt.clone());
        let none = at(
            Term::CnNone(bt.clone()),
            BaseType::Option(Box::new(bt.clone())),
        );
        let selected = at(Term::GetOpt(Box::new(none)), bt);
        assert!(is_valid(&binop(BinOp::Eq, default, selected)));
    }
}

#[test]
fn source_defaults_share_exact_types_but_not_signedness_aliases() {
    let default = |bt: BaseType| at(Term::Const(Const::InputDefault(bt.clone())), bt);
    let unsigned = u8_();
    let signed = BaseType::Bits(Sign::Signed, 8);
    assert!(is_valid(&binop(
        BinOp::Eq,
        default(unsigned.clone()),
        default(unsigned.clone())
    )));
    assert!(!is_valid(&binop(
        BinOp::Eq,
        cast(unsigned.clone(), default(signed)),
        default(unsigned)
    )));
    assert!(matches!(
        translation_error(&default(BaseType::Loc(None))),
        SmtError::UnsupportedBaseType(_)
    ));
}

#[test]
fn sharing_a_sort_does_not_make_mixed_signed_arithmetic_well_typed() {
    for op in [BinOp::Add, BinOp::Div, BinOp::Lt] {
        assert!(matches!(
            translation_error(&binop(op, i8t(-1), u8t(1))),
            SmtError::TypeMismatch { .. }
        ));
    }
}

#[test]
fn exp_folds_two_literals_and_expands_a_symbolic_base() {
    // Both literal: computed, and wrapped to the type.
    assert_eq!(
        number_of(&binop(BinOp::Exp, int(2), int(10))),
        BigInt::from(1024)
    );
    assert_eq!(
        number_of(&binop(BinOp::Exp, u8t(3), u8t(5))),
        BigInt::from(243)
    );
    // 2^200 ≡ 0 (mod 2^8), and the modular power means the exponent's size is
    // not a budget question at a fixed width.
    assert_eq!(
        number_of(&binop(BinOp::Exp, u8t(2), u8t(200))),
        BigInt::ZERO
    );
    assert_eq!(
        number_of(&binop(BinOp::Exp, u8t(2), u8t(0))),
        BigInt::from(1)
    );

    // A symbolic base with a literal exponent expands — CN refuses this
    // outright, so it is a deviation that can only add capability.
    let x = var(1, BaseType::Bits(Sign::Unsigned, 8));
    let cubed = binop(BinOp::Exp, x.clone(), u8t(3));
    let by_hand = binop(BinOp::Mul, binop(BinOp::Mul, x.clone(), x.clone()), x);
    assert!(is_valid(&binop(BinOp::Eq, cubed, by_hand)));

    // A symbolic exponent is still refused: Z3's `power` is a `Real`
    // operation and using it would silently change the type.
    let e = translation_error(&binop(
        BinOp::Exp,
        u8t(2),
        var(1, BaseType::Bits(Sign::Unsigned, 8)),
    ));
    assert!(
        matches!(e, SmtError::UnsupportedSymbolicExponent { .. }),
        "{e:?}"
    );
    // As is a negative one.
    assert!(matches!(
        translation_error(&binop(BinOp::Exp, i8t(2), i8t(-1))),
        SmtError::UnsupportedSymbolicExponent { .. }
    ));
    // And an expansion past the budget.
    let e = translation_error(&binop(
        BinOp::Exp,
        var(1, BaseType::Integer),
        int(i128::from(austen_darcy::smt::EXP_EXPANSION_LIMIT as u64) + 1),
    ));
    assert!(matches!(e, SmtError::ExpansionLimit { .. }), "{e:?}");
}

#[test]
fn default_pointers_retain_cns_constructor_identity() {
    // CN projects NULL to address zero while keeping it distinct from AiA.
    assert_eq!(pattern_of(&null()), BigInt::ZERO);
    assert_eq!(pattern_of(&ptr(0x1000)), BigInt::from(0x1000));
    assert!(!bool_of(&binop(BinOp::Eq, null(), ptr(0))));
    assert!(bool_of(&binop(BinOp::Eq, ptr(0x1000), ptr(0x1000))));
    assert!(!bool_of(&binop(BinOp::Eq, ptr(0x1000), ptr(0x2000))));

    // Ordering is unsigned, so a high address is *above* a low one rather
    // than negative.
    let high = ptr(0xFFFF_FFFF_FFFF_FFFF);
    assert!(bool_of(&binop(BinOp::LtPointer, ptr(1), high.clone())));
    assert!(bool_of(&binop(BinOp::LePointer, high.clone(), high)));

    // Plain `Lt`/`Le` stay refused on pointers, as in CN and in `eval`.
    let e = translation_error(&binop(BinOp::Lt, ptr(1), ptr(2)));
    assert!(matches!(e, SmtError::UnsupportedOperator { .. }), "{e:?}");
}

#[test]
fn a_pointer_casts_to_and_from_its_address() {
    let u64_ = BaseType::Bits(Sign::Unsigned, 64);
    assert_eq!(
        pattern_of(&cast(u64_.clone(), ptr(0x1000))),
        BigInt::from(0x1000)
    );
    assert_eq!(
        pattern_of(&cast(BaseType::Loc(None), u64t(0x1000))),
        BigInt::from(0x1000)
    );
    // Narrowing to 32 bits keeps the low half.
    assert_eq!(
        pattern_of(&cast(
            BaseType::Bits(Sign::Unsigned, 32),
            ptr(0x1_0000_0000 + 0x20)
        )),
        BigInt::from(0x20)
    );
    // A pointee-only cast changes nothing at all.
    let annotated = BaseType::loc_to(austen_lib::gen_dsl::Sctype::Byte);
    assert_eq!(pattern_of(&cast(annotated, ptr(0x40))), BigInt::from(0x40));
}

#[test]
fn provenance_terms_name_the_encoding_they_need() {
    // The explicit executable-address encoding refuses allocation identity;
    // CN's default provenance encoding can answer these same terms.
    let address_error = |term: &IndexTerm| {
        in_address(&[], |tr, _| {
            tr.term(&austen_darcy::smt::Env::Empty, term).unwrap_err()
        })
    };
    let e = address_error(&has_alloc_id(ptr(1)));
    assert!(
        matches!(e, SmtError::NeedsProvenance { what: "HasAllocId" }),
        "{e:?}"
    );
    let e = address_error(&copy_alloc_id(u64t(1), ptr(1)));
    assert!(
        matches!(
            e,
            SmtError::NeedsProvenance {
                what: "CopyAllocId"
            }
        ),
        "{e:?}"
    );
    assert!(matches!(
        address_error(&at(
            Term::Const(Const::AllocId(BigInt::from(1))),
            BaseType::AllocId
        )),
        SmtError::NeedsProvenance { what: "AllocId" }
    ));
}

#[test]
fn deep_nesting_is_refused_rather_than_overflowing_the_stack() {
    // A stack overflow *aborts* rather than unwinding, so it is the one
    // failure this module could not report. An `IndexTerm` is untrusted
    // deserialized input, so the depth is bounded and the bound is an
    // ordinary error.
    let nest = |n: usize| {
        let mut t = u8t(1);
        for _ in 0..n {
            t = binop(BinOp::Add, t, u8t(1));
        }
        t
    };
    let limit = austen_darcy::smt::MAX_TERM_DEPTH;

    // Just inside the budget still translates...
    in_context(&[], |tr, _| {
        let inside = nest(limit - 1);
        assert!(
            tr.term(&austen_darcy::smt::Env::Empty, &inside).is_ok(),
            "a term inside the budget must translate"
        );

        // ...and past it is an error, not a crash.
        //
        // The depths used to stop at 2000 because *building and dropping* a
        // deeper term overflowed the stack in `IndexTerm`'s derived recursive
        // `Drop` before the translator was ever called. That drop is an
        // iterative drain now, so the sweep reaches a million — the depth is
        // constructible, droppable, and the walks over it are heap-bounded. The
        // guard here stays depth-blind *and* recursive by design: it fires on
        // the counter as it descends, so the translator never recurses past
        // `MAX_TERM_DEPTH` frames whatever the term's actual depth, which is
        // what lets the million-deep case answer with an error rather than
        // needing an iterative translator.
        for n in [limit, limit + 1, 2000, 1_000_000] {
            let t = nest(n);
            let e = tr
                .term(&austen_darcy::smt::Env::Empty, &t)
                .expect_err("past the budget");
            assert!(
                matches!(
                    e,
                    SmtError::ExpansionLimit {
                        what: "term nesting",
                        ..
                    }
                ),
                "depth {n}: {e:?}"
            );
            // The counter unwinds, so the translator is still usable afterwards.
            assert!(tr.term(&austen_darcy::smt::Env::Empty, &u8t(1)).is_ok());
        }
    })
}

#[test]
fn an_unbound_symbol_is_never_invented() {
    // A silently declared variable satisfies whatever it appears in, so the
    // refusal is the safety property.
    in_context(&[], |tr, _| {
        let e = tr
            .term(&austen_darcy::smt::Env::Empty, &var(9, BaseType::Bool))
            .unwrap_err();
        assert!(matches!(e, SmtError::UnboundSymbol { .. }), "{e:?}");
    })
}

#[test]
fn unit_is_a_singleton() {
    let unit = at(Term::Const(Const::Unit), BaseType::Unit);
    assert!(is_valid(&binop(BinOp::Eq, unit.clone(), unit)));
    assert_eq!(
        value_of(&at(Term::Const(Const::Unit), BaseType::Unit)).unwrap(),
        austen_darcy::smt::ModelValue::Unit
    );
}
