//! The layout-derived terms: `SizeOf`, `OffsetOf`, the two pointer shifts,
//! `Aligned`, and the `Representable`/`Good` desugaring.
//!
//! All of it is sized by `austen_lib::gen_dsl`'s own LP64 layout — `Sctype::byte_size_in`,
//! `Sctype::align_in`, `StructDef::layout_in` — rather than by a ported
//! Cerberus memory table, so a size here and a size an `asgn` write is
//! measured with cannot disagree.

mod common;

use austen_darcy::smt::{PointerEncoding, SmtError};
use austen_lib::gen_dsl::{
    BaseType, BinOp, IndexTerm, IntegerBaseType, IntegerType, Sctype, Sign, StructDef, Sym, Term,
};
use common::*;
use num_bigint::BigInt;

fn size_of(ct: Sctype, bt: BaseType) -> IndexTerm {
    at(Term::SizeOf(ct), bt)
}

fn offset_of(tag: Sym, member: &str, bt: BaseType) -> IndexTerm {
    at(Term::OffsetOf(tag, id(member)), bt)
}

#[test]
fn sizeof_takes_its_type_from_the_annotation() {
    // The one place the `bt` annotation is load-bearing rather than
    // cross-checked, exactly as in CN.
    assert_eq!(pattern_of(&size_of(c_int(), u64_())), BigInt::from(4));
    assert_eq!(
        number_of(&size_of(c_int(), BaseType::Integer)),
        BigInt::from(4)
    );
    assert_eq!(
        pattern_of(&size_of(Sctype::Pointer(Box::new(Sctype::Void)), u64_())),
        BigInt::from(8)
    );
    // Arrays multiply out.
    assert_eq!(
        pattern_of(&size_of(Sctype::Array(Box::new(c_int()), Some(3)), u64_())),
        BigInt::from(12)
    );
}

#[test]
fn sizeof_a_struct_needs_the_layout_table() {
    let (tag, structs) = list_table();
    let ct = Sctype::Struct(tag);
    // 4 for `int`, 4 of padding, 8 for the pointer.
    assert_eq!(
        value_of_in(&size_of(ct.clone(), u64_()), &structs)
            .unwrap()
            .choice_bits()
            .unwrap()
            .1,
        BigInt::from(16)
    );
    // Without the table there is no size, and no guess either.
    let e = translation_error_in(&size_of(ct, u64_()), &[]);
    assert!(matches!(e, SmtError::UnsizedCtype(_)), "{e:?}");
}

#[test]
fn an_unsizeable_type_is_refused_rather_than_guessed() {
    for ct in [
        Sctype::Void,
        Sctype::Array(Box::new(c_int()), None),
        Sctype::Integer(IntegerType::Enum(named("e", 9))),
    ] {
        let e = translation_error(&size_of(ct.clone(), u64_()));
        assert!(matches!(e, SmtError::UnsizedCtype(_)), "{ct:?}: {e:?}");
    }
}

#[test]
fn offsetof_reads_the_padded_layout() {
    let (tag, structs) = list_table();
    let off = |m: &str| {
        value_of_in(&offset_of(tag.clone(), m, u64_()), &structs)
            .unwrap()
            .choice_bits()
            .unwrap()
            .1
    };
    assert_eq!(off("value"), BigInt::ZERO);
    // 4 bytes of `int` then 4 of padding, because the pointer aligns to 8.
    assert_eq!(off("next"), BigInt::from(8));

    let e = translation_error_in(&offset_of(tag.clone(), "ghost", u64_()), &structs);
    assert!(matches!(e, SmtError::UnknownStructMember { .. }), "{e:?}");
}

#[test]
fn a_member_shift_adds_the_members_offset() {
    let (tag, structs) = list_table();
    let shift = |base: IndexTerm, m: &str| {
        at(
            Term::MemberShift(Box::new(base), tag.clone(), id(m)),
            BaseType::Loc(None),
        )
    };
    let addr = |t: &IndexTerm| value_of_in(t, &structs).unwrap().choice_bits().unwrap().1;
    assert_eq!(addr(&shift(ptr(0x1000), "value")), BigInt::from(0x1000));
    assert_eq!(addr(&shift(ptr(0x1000), "next")), BigInt::from(0x1008));

    // The explicit execution encoding shifts NULL as numeric address zero.
    // CN's default uses the raw datatype selectors on NULL instead.
    assert_eq!(
        value_at(
            &shift(null(), "next"),
            &structs,
            austen_darcy::smt::PointerEncoding::Address,
        )
        .unwrap()
        .choice_bits()
        .unwrap()
        .1,
        BigInt::from(8)
    );
}

#[test]
fn an_array_shift_scales_by_the_element_size() {
    assert_eq!(
        pattern_of(&IndexTerm::array_shift(ptr(0x1000), c_int(), u64t(3))),
        BigInt::from(0x100C)
    );
    assert_eq!(
        pattern_of(&IndexTerm::array_shift(ptr(0x1000), c_char(), u64t(3))),
        BigInt::from(0x1003)
    );

    // An explicit cast preserves the sign of a signed index.
    assert_eq!(
        pattern_of(&IndexTerm::array_shift_cast(ptr(0x1000), c_int(), i32t(-1))),
        BigInt::from(0x0FFC)
    );
    for index in [
        boolean(true),
        ptr(0),
        int(1),
        u32t(1),
        i32t(-1),
        bits(Sign::Signed, 64, 1),
    ] {
        let error = translation_error(&IndexTerm::array_shift(ptr(0), c_int(), index));
        assert!(matches!(error, SmtError::TypeMismatch { .. }), "{error:?}");
    }
}

#[test]
fn a_pointer_shift_wraps_rather_than_overflowing() {
    let top = ptr(u64::MAX);
    let shifted = at(
        Term::ArrayShift {
            base: Box::new(top),
            ct: c_char(),
            index: Box::new(u64t(1)),
        },
        BaseType::Loc(None),
    );
    assert_eq!(pattern_of(&shifted), BigInt::ZERO);
}

#[test]
fn symbolic_integer_array_offsets_preserve_address_arithmetic_and_allocation() {
    let base = var(1, BaseType::Loc(None));
    let index = var(2, BaseType::Integer);
    let shifted = IndexTerm::array_shift_cast(base.clone(), c_int(), index.clone());
    let expected_address = binop(
        BinOp::Add,
        cast(u64_(), base.clone()),
        binop(BinOp::Mul, u64t(4), cast(u64_(), index)),
    );
    let address_law = IndexTerm::eq(cast(u64_(), shifted.clone()), expected_address);
    assert!(valid_at(&address_law, &[], PointerEncoding::Address));
    // NULL has unspecified raw selectors in the provenance encoding, whereas
    // casting it to an address yields zero. Compare addresses only for AiA.
    assert!(is_valid_with_provenance(&binop(
        BinOp::Implies,
        has_alloc_id(base.clone()),
        address_law,
    )));
    // Shifting preserves the original allocation even when the address wraps
    // to zero; provenance pointers do not become the NULL constructor.
    assert!(is_valid_with_provenance(&IndexTerm::eq(
        cast(BaseType::AllocId, shifted.clone()),
        cast(BaseType::AllocId, base),
    )));
    assert!(is_valid_with_provenance(&has_alloc_id(shifted)));
}

#[test]
fn aligned_is_divisibility_of_the_address() {
    let aligned = |p: IndexTerm, align: i128| {
        at(
            Term::Aligned {
                t: Box::new(p),
                align: Box::new(u64t(align)),
            },
            BaseType::Bool,
        )
    };
    assert!(bool_of(&aligned(ptr(0x1000), 8)));
    assert!(bool_of(&aligned(ptr(0x1004), 4)));
    assert!(!bool_of(&aligned(ptr(0x1004), 8)));
    assert!(bool_of(&aligned(null(), 8)));

    // The alignment must be at `uintptr_t`, which is CN's own assertion
    // turned into an error.
    let bad = at(
        Term::Aligned {
            t: Box::new(ptr(0)),
            align: Box::new(u32t(8)),
        },
        BaseType::Bool,
    );
    assert!(matches!(
        translation_error(&bad),
        SmtError::TypeMismatch { .. }
    ));
}

#[test]
fn representable_at_an_integer_folds_away_when_the_type_already_implies_it() {
    // An `i32`-typed value is always representable as `int`, so the check has
    // no comparison in it at all and costs the solver nothing. CN's
    // `in_z_range` does the same folding.
    let x = var(1, BaseType::Bits(Sign::Signed, 32));
    let check = at(
        Term::Representable(c_int(), Box::new(x.clone())),
        BaseType::Bool,
    );
    assert!(is_valid(&check));

    // A wider value is not: `Representable<int>` on an i64 is a real bound.
    let y = var(1, BaseType::Bits(Sign::Signed, 64));
    let check = at(
        Term::Representable(c_int(), Box::new(y.clone())),
        BaseType::Bool,
    );
    assert!(!is_valid(&check));
    assert!(is_satisfiable(&check));
    // ...and it is the *right* bound.
    let in_range = binop(
        BinOp::And,
        binop(BinOp::Le, bits(Sign::Signed, 64, -2147483648), y.clone()),
        binop(BinOp::Le, y, bits(Sign::Signed, 64, 2147483647)),
    );
    assert!(is_valid(&binop(BinOp::Eq, check, in_range)));
}

#[test]
fn representable_at_an_unrepresentable_pairing_is_simply_false() {
    // A `u8` can never hold every `int`, and CN folds an impossible bound to
    // `false` rather than emitting a comparison that cannot hold.
    let x = var(1, BaseType::Bits(Sign::Unsigned, 8));
    let check = at(
        Term::Representable(
            Sctype::Integer(IntegerType::Signed(IntegerBaseType::Ichar)),
            Box::new(x),
        ),
        BaseType::Bool,
    );
    // `signed char` is [-128, 127]; a `u8` is [0, 255], so the lower bound is
    // implied and the upper is a real constraint.
    assert!(!is_valid(&check));
    assert!(is_satisfiable(&check));
}

#[test]
fn good_adds_alignment_where_representable_does_not() {
    // Under CN's bitvector mode the *only* difference between the two modes
    // is the pointer case's alignment conjunct.
    let p = var(1, BaseType::Loc(None));
    let ct = Sctype::Pointer(Box::new(c_int()));
    let repr = at(
        Term::Representable(ct.clone(), Box::new(p.clone())),
        BaseType::Bool,
    );
    let good = at(Term::Good(ct, Box::new(p.clone())), BaseType::Bool);

    // `Representable` on a pointer is vacuous.
    assert!(is_valid(&repr));
    // `Good` is 4-byte alignment, since it points at an `int`.
    assert!(!is_valid(&good));
    let aligned = at(
        Term::Aligned {
            t: Box::new(p),
            align: Box::new(u64t(4)),
        },
        BaseType::Bool,
    );
    assert!(is_valid(&binop(BinOp::Eq, good, aligned)));
}

#[test]
fn good_on_a_pointer_with_no_sizeable_pointee_is_vacuous() {
    // CN's `Memory.align_of_ctype` (`memory.ml:60-63`) special-cases `Void`
    // and `Function` to alignment 1 — deliberately, since `size_of_ctype`
    // right above it *errors* on `Void`. So `Good<void *>(p)` is
    // `divisible(addr, 1)`, which every address satisfies. Asking the layout
    // table instead would refuse, and `void *` is idiomatic in CN specs.
    let p = var(1, BaseType::Loc(None));
    let good_ptr_to = |pointee: Sctype| {
        at(
            Term::Good(Sctype::Pointer(Box::new(pointee)), Box::new(p.clone())),
            BaseType::Bool,
        )
    };
    let fn_ty = Sctype::Function {
        return_type: (
            austen_lib::gen_dsl::Qualifiers::default(),
            Box::new(Sctype::Void),
        ),
        args: vec![],
        variadic: false,
    };
    assert!(is_valid(&good_ptr_to(Sctype::Void)), "void *");
    assert!(is_valid(&good_ptr_to(fn_ty)), "function pointer");

    // ...and the refusal does not propagate through a struct that carries
    // one, which is how this would actually be met in a specification.
    let tag = named("Holder", 31);
    let structs = vec![(
        tag.clone(),
        StructDef {
            members: vec![
                (id("n"), c_int()),
                (id("p"), Sctype::Pointer(Box::new(Sctype::Void))),
            ],
        },
    )];
    let holder = var(1, BaseType::Struct(tag.clone()));
    let good = at(
        Term::Good(Sctype::Struct(tag), Box::new(holder)),
        BaseType::Bool,
    );
    assert!(
        is_valid_in(&good, &structs),
        "a struct with a `void *` member must still be Good-checkable"
    );
}

#[test]
fn good_over_a_struct_is_the_conjunction_over_its_members() {
    let (tag, structs) = list_table();
    let tag = tag.clone();
    let node = var(1, BaseType::Struct(tag.clone()));
    let good = at(
        Term::Good(Sctype::Struct(tag.clone()), Box::new(node.clone())),
        BaseType::Bool,
    );
    // `value` is an `int` held in an `i32`, so its half folds away; `next`
    // points at a whole `struct List`, which aligns to 8.
    let next = at(
        Term::StructMember(Box::new(node), id("next")),
        BaseType::Loc(None),
    );
    let aligned = at(
        Term::Aligned {
            t: Box::new(next),
            align: Box::new(u64t(8)),
        },
        BaseType::Bool,
    );
    assert!(is_valid_in(&binop(BinOp::Eq, good, aligned), &structs));
}

#[test]
fn good_over_a_cyclic_struct_table_is_refused_rather_than_aborting() {
    // `struct A { struct A inner; }` is illegal C, but the struct table is
    // untrusted input and nothing has checked that. The desugaring recurses
    // on member `Sctype`s without going through `layout_at`, so
    // `MAX_STRUCT_DEPTH` never applies — it shares the translator's own term
    // budget instead. Without that, this overflowed the stack, which aborts
    // rather than unwinding and so cannot be reported at all.
    let tag = named("A", 31);
    let structs = vec![(
        tag.clone(),
        StructDef {
            members: vec![(id("inner"), Sctype::Struct(tag.clone()))],
        },
    )];
    let a = var(1, BaseType::Struct(tag.clone()));
    let good = at(Term::Good(Sctype::Struct(tag), Box::new(a)), BaseType::Bool);
    let e = translation_error_in(&good, &structs);
    assert!(
        matches!(e, SmtError::CyclicDeclaration(_)),
        "expected the cycle to be named, got {e:?}"
    );
}

#[test]
fn good_over_an_array_quantifies_over_its_elements() {
    // `int[3]` is a map from `uintptr_t` to `i32`; the check is an `each` over
    // 0..=2, and every element is representable by its own type, so the whole
    // thing folds to true.
    let arr_bt = BaseType::make_map(u64_(), BaseType::Bits(Sign::Signed, 32));
    let a = var(1, arr_bt);
    let good = at(
        Term::Good(
            Sctype::Array(Box::new(c_int()), Some(3)),
            Box::new(a.clone()),
        ),
        BaseType::Bool,
    );
    assert!(is_valid(&good));

    // Widen the element type and the check becomes a real per-element bound.
    let arr_bt = BaseType::make_map(u64_(), BaseType::Bits(Sign::Signed, 64));
    let a = var(1, arr_bt);
    let good = at(
        Term::Good(
            Sctype::Array(Box::new(c_int()), Some(2)),
            Box::new(a.clone()),
        ),
        BaseType::Bool,
    );
    assert!(!is_valid(&good));
    // Element 0 out of `int` range refutes it; element 2 (past the end) does
    // not, since the range is 0..=1.
    let element = |i: i128| {
        at(
            Term::MapGet(Box::new(a.clone()), Box::new(u64t(i))),
            BaseType::Bits(Sign::Signed, 64),
        )
    };
    let too_big = bits(Sign::Signed, 64, 1 << 40);
    let breaks = binop(BinOp::Eq, element(0), too_big.clone());
    assert!(is_valid(&binop(
        BinOp::Implies,
        breaks,
        unop(austen_lib::gen_dsl::UnOp::Not, good.clone())
    )));
    let past_end = binop(BinOp::Eq, element(2), too_big);
    assert!(is_satisfiable(&binop(BinOp::And, past_end, good)));
}

#[test]
fn a_good_over_an_unbounded_array_is_refused() {
    let arr_bt = BaseType::make_map(u64_(), BaseType::Bits(Sign::Signed, 32));
    let a = var(1, arr_bt);
    let good = at(
        Term::Good(Sctype::Array(Box::new(c_int()), None), Box::new(a)),
        BaseType::Bool,
    );
    assert!(matches!(
        translation_error(&good),
        SmtError::UnsizedCtype(_)
    ));
}

#[test]
fn representable_over_void_and_byte_is_vacuous() {
    for ct in [Sctype::Void, Sctype::Byte] {
        let t = at(
            Term::Representable(ct.clone(), Box::new(u8t(1))),
            BaseType::Bool,
        );
        assert!(bool_of(&t), "{ct:?}");
        let t = at(Term::Good(ct.clone(), Box::new(u8t(1))), BaseType::Bool);
        assert!(bool_of(&t), "{ct:?}");
    }
}
