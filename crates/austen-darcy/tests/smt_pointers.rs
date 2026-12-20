//! CN's default pointer semantics and the explicit address encoding used by
//! concrete execution. The reference is `lib/solver.ml` at CN cc8ccbaa:
//! `NULL | AiA(alloc_id, addr)`, including its raw selectors on `NULL`.
//!
//! Everything is a question put to Z3, as in `smt_scalars.rs`: a claim about
//! what an encoding means is not provable from generated text.

mod common;

use austen_darcy::smt::{ModelValue, PointerEncoding, SmtError};
use austen_lib::gen_dsl::{BaseType, BinOp, Const, IndexTerm, Sctype, Sign, Sym, Term};
use common::*;
use num_bigint::BigInt;

/// `p->next` on the shared `struct List` fixture: offset 8.
fn next_of(p: IndexTerm, tag: &Sym) -> IndexTerm {
    at(
        Term::MemberShift(Box::new(p), tag.clone(), id("next")),
        BaseType::Loc(None),
    )
}

fn alloc_id_of(p: IndexTerm) -> IndexTerm {
    cast(BaseType::AllocId, p)
}

fn eq(a: IndexTerm, b: IndexTerm) -> IndexTerm {
    binop(BinOp::Eq, a, b)
}

fn implies(a: IndexTerm, b: IndexTerm) -> IndexTerm {
    binop(BinOp::Implies, a, b)
}

// ---- the cost: NULL stops being an address -------------------------------

#[test]
fn null_is_the_zero_address_under_one_encoding_and_its_own_value_under_the_other() {
    // The concrete evaluator compares addresses, while CN's solver also
    // distinguishes the pointer constructors and allocation identities.
    // `ptr(0)` is an `AiA` at address zero — the whole point of the case.
    let zero = ptr(0);
    let same = eq(null(), zero);

    assert!(
        bool_at(&same, PointerEncoding::Address),
        "flat: NULL and address zero are one value"
    );
    assert!(
        !bool_of_with_provenance(&same),
        "provenance: NULL is a constructor, not an address"
    );
}

#[test]
fn a_pointer_constant_at_address_zero_is_not_null() {
    // CN's `translate_const` builds `AiA` directly (`solver.ml:580-581`)
    // rather than routing through `bits_to_ptr`, so a `Pointer` constant is
    // an `AiA` whatever its address. Only a *cast* from bits collapses zero.
    let zero = ptr(0);
    assert!(bool_of_with_provenance(&has_alloc_id(zero)));
    assert!(!bool_of_with_provenance(&has_alloc_id(null())));
}

// ---- what the encoding buys ----------------------------------------------

#[test]
fn provenance_only_terms_answer_only_under_provenance() {
    // The three `smt_scalars.rs::provenance_terms_name_the_encoding_they_need`
    // refuses, each now answered. That pairing is the whole claim: the
    // refusal upstream is about *this translator*, not about the port.
    assert!(bool_of_with_provenance(&has_alloc_id(ptr(8))));
    assert!(
        value_of_with_provenance(&copy_alloc_id(u64t(0x40), ptr(8))).is_ok(),
        "CopyAllocId translates"
    );
    let id_const = at(
        Term::Const(Const::AllocId(BigInt::from(3))),
        BaseType::AllocId,
    );
    assert_eq!(
        value_of_with_provenance(&id_const).expect("translates"),
        ModelValue::AllocId(BigInt::from(3))
    );
}

#[test]
fn a_shift_keeps_the_allocation_and_moves_the_address() {
    // CN's `ptr_shift` (`solver.ml:335-349`). This is the property the
    // encoding exists for: `&p->next` is inside `p`'s allocation, which is
    // exactly what a flat address cannot say.
    let (tag, structs) = list_table();
    let p = var(1, BaseType::Loc(None));
    let shifted = next_of(p.clone(), &tag);

    assert!(
        is_valid_with_provenance_in(
            &implies(
                has_alloc_id(p.clone()),
                eq(alloc_id_of(shifted.clone()), alloc_id_of(p.clone())),
            ),
            &structs,
        ),
        "a shifted pointer is in the allocation it started in"
    );

    // ...and the address moves by the member's offset, which the fixture puts
    // at 8 (`int value` then 4 of padding).
    let addr = |t: IndexTerm| cast(u64_(), t);
    assert!(
        is_valid_with_provenance_in(
            &implies(
                has_alloc_id(p.clone()),
                eq(addr(shifted), binop(BinOp::Add, addr(p), u64t(8))),
            ),
            &structs,
        ),
        "the address moves by offsetof(List, next)"
    );
}

#[test]
fn shifting_null_constructs_aia_from_shared_raw_selectors() {
    // CN always constructs AiA(alloc_id(p), addr(p) + offset), including
    // when the selectors are applied to NULL (solver.ml:347-358).
    let (tag, structs) = list_table();
    let shifted = || next_of(null(), &tag);

    assert!(
        is_valid_with_provenance_in(&eq(shifted(), shifted()), &structs),
        "repeated selector applications denote the same values"
    );
    assert!(is_valid_with_provenance_in(
        &has_alloc_id(shifted()),
        &structs
    ));
    assert!(is_valid_with_provenance_in(
        &eq(alloc_id_of(shifted()), alloc_id_of(null())),
        &structs,
    ));
    let base = at(
        Term::MemberShift(Box::new(null()), tag.clone(), id("value")),
        BaseType::loc(),
    );
    assert!(is_valid_with_provenance_in(
        &eq(
            cast(u64_(), shifted()),
            binop(BinOp::Add, cast(u64_(), base), u64t(8)),
        ),
        &structs,
    ));
    let is_the_offset = eq(cast(u64_(), shifted()), u64t(8));
    assert!(
        !is_valid_with_provenance_in(&is_the_offset, &structs),
        "provenance: NULL + 8 is unspecified, not the address 8"
    );

    // Under the flat encoding it *is* the address 8 — the honest reading when
    // there is no allocation to keep, and what the harness would compute.
    assert!(
        valid_at(&is_the_offset, &structs, PointerEncoding::Address),
        "flat: NULL + 8 is the address 8"
    );
}

#[test]
fn copy_alloc_id_takes_the_address_and_keeps_the_allocation() {
    // CN's `copy_alloc_id` (`solver.ml:351-358`), and the reason it is not
    // just a store: the *allocation* comes from one operand and the address
    // from the other.
    let p = var(1, BaseType::Loc(None));
    let moved = copy_alloc_id(u64t(0x40), p.clone());
    assert!(is_valid_with_provenance(&implies(
        has_alloc_id(p.clone()),
        eq(alloc_id_of(moved.clone()), alloc_id_of(p.clone())),
    )));
    assert!(is_valid_with_provenance(&implies(
        has_alloc_id(p),
        eq(cast(u64_(), moved), u64t(0x40)),
    )));
}

#[test]
fn null_allocation_ids_are_the_raw_selector_in_casts_and_copies() {
    // `alloc_id_of` is the raw selector (solver.ml:390). Copying it into
    // another pointer must preserve the same value even on NULL.
    assert!(is_valid_with_provenance(&eq(
        alloc_id_of(null()),
        alloc_id_of(null()),
    )));
    let copied = copy_alloc_id(u64t(0), null());
    assert!(is_valid_with_provenance(&has_alloc_id(copied.clone())));
    assert!(is_valid_with_provenance(&eq(
        alloc_id_of(copied.clone()),
        alloc_id_of(null()),
    )));
    assert!(is_valid_with_provenance(&eq(
        cast(u64_(), copied.clone()),
        u64t(0)
    )));
    assert!(!bool_of_with_provenance(&eq(copied, null())));
    // NULL's selector is not a distinguished allocation identity.
    let p = var(1, BaseType::Loc(None));
    assert!(!is_valid_with_provenance(&eq(
        alloc_id_of(null()),
        alloc_id_of(p),
    )));
}

// ---- what the two encodings agree on -------------------------------------

#[test]
fn address_projections_of_corresponding_pointer_constants_agree() {
    // `addr_of(NULL) == 0` (solver.ml:376-382). Corresponding constants
    // project equally; computations such as NULL shifts need not.
    let (_tag, structs) = list_table();
    let cases: Vec<(&str, IndexTerm)> = vec![
        ("cast to bits", eq(cast(u64_(), ptr(0x1000)), u64t(0x1000))),
        ("cast of NULL", eq(cast(u64_(), null()), u64t(0))),
        (
            "narrowing cast",
            eq(
                cast(BaseType::Bits(Sign::Unsigned, 32), ptr(0x1_0000_0020)),
                bits(Sign::Unsigned, 32, 0x20),
            ),
        ),
        (
            "LtPointer",
            binop(BinOp::LtPointer, ptr(1), ptr(0xFFFF_FFFF_FFFF_FFFF)),
        ),
        (
            "LePointer on itself",
            binop(BinOp::LePointer, ptr(8), ptr(8)),
        ),
        (
            "LtPointer against NULL",
            binop(BinOp::LtPointer, null(), ptr(1)),
        ),
        (
            "Aligned",
            at(
                Term::Aligned {
                    t: Box::new(ptr(0x40)),
                    align: Box::new(u64t(8)),
                },
                BaseType::Bool,
            ),
        ),
        (
            "Good on a pointer",
            at(
                Term::Good(Sctype::Pointer(Box::new(c_int())), Box::new(ptr(0x40))),
                BaseType::Bool,
            ),
        ),
    ];

    for (name, t) in cases {
        assert!(
            valid_at(&t, &structs, PointerEncoding::Address),
            "flat encoding disagrees about {name}"
        );
        assert!(
            is_valid_with_provenance_in(&t, &structs),
            "provenance encoding disagrees about {name}"
        );
    }
}

#[test]
fn casting_bits_to_a_pointer_sends_zero_to_null() {
    // `bits_to_ptr` (`solver.ml:368-375`) is `ite(bits == 0, NULL, AiA(...))`,
    // so the two casts do *not* compose to the identity in both directions:
    // an address round-trips, an allocation does not.
    assert!(bool_of_with_provenance(&eq(
        cast(BaseType::Loc(None), u64t(0)),
        null(),
    )));
    assert!(bool_of_with_provenance(&has_alloc_id(cast(
        BaseType::Loc(None),
        u64t(8)
    ))));

    // Address out and back is the identity...
    assert!(bool_of_with_provenance(&eq(
        cast(u64_(), cast(BaseType::Loc(None), u64t(0x1000))),
        u64t(0x1000),
    )));
    // ...but a pointer at address zero loses its allocation on the way round,
    // because the address alone is what survives the trip.
    // `ptr(0)` is an `AiA` at address zero — the whole point of the case.
    let zero = ptr(0);
    assert!(bool_of_with_provenance(&eq(
        cast(BaseType::Loc(None), cast(u64_(), zero.clone())),
        null(),
    )));
    assert!(!bool_of_with_provenance(&eq(
        cast(BaseType::Loc(None), cast(u64_(), zero.clone())),
        zero,
    )));
}

// ---- decoding ------------------------------------------------------------

#[test]
fn a_model_decodes_both_constructors() {
    // CN reads the same two shapes back by constructor name
    // (`solver.ml:492-496`).
    assert_eq!(
        value_of_with_provenance(&null()).expect("translates"),
        ModelValue::Null
    );
    assert_eq!(
        value_of_with_provenance(&ptr(0x2000)).expect("translates"),
        ModelValue::Pointer {
            alloc_id: Some(BigInt::from(7)),
            addr: 0x2000,
        }
    );
}

#[test]
fn a_decoded_pointer_reaches_a_tape_as_its_address_under_either_encoding() {
    // The boundary provenance stops at: a `Choice` is an unsigned quantity
    // and a width, so an allocation identity has nowhere to go. A repair may
    // reason with one; the tape never sees it.
    let bits = |v: ModelValue| v.choice_bits().expect("a fixed-width value").1;
    assert_eq!(
        bits(value_of_with_provenance(&ptr(0x2000)).expect("translates")),
        BigInt::from(0x2000)
    );
    assert_eq!(
        bits(value_of_with_provenance(&null()).expect("translates")),
        BigInt::ZERO
    );
    assert_eq!(
        bits(value_at(&null(), &[], PointerEncoding::Address).expect("translates")),
        BigInt::ZERO,
        "and the flat encoding agrees on the number"
    );
}

// ---- declarations --------------------------------------------------------

#[test]
fn a_declared_pointer_variable_is_comparable_to_a_pointer_constant() {
    // The two paths into the declaration cache, met in one term:
    // `declare_all` asks `Sorts` for a *sort* and `Const::Null` asks it for a
    // *datatype*. They have to agree on one Z3 sort or this is a
    // `TypeMismatch` rather than a formula.
    //
    // It holds for a reason worth writing down, because it is not the
    // obvious one: Z3 interns a datatype sort by name, so even the rebuild
    // the cache used to force produced an equal sort (measured — a probe
    // building `pointer` twice returns `sorts equal: true`). The cache keeps
    // one entry now because rebuilding is waste, not because this would
    // otherwise break.
    let t = eq(var(1, BaseType::Loc(None)), null());
    assert!(
        is_satisfiable_with_provenance(&t),
        "a declared pointer can be compared to NULL"
    );
    assert!(
        !is_valid_with_provenance(&t),
        "...and is not forced to be NULL"
    );
}

#[test]
fn the_encoding_is_fixed_at_construction_and_reported() {
    use austen_darcy::smt::PointerEncoding;
    in_context(&[], |tr, _| {
        assert_eq!(tr.pointers(), PointerEncoding::Provenance);
        assert_eq!(PointerEncoding::default(), PointerEncoding::Provenance);
    });
    in_address(&[], |tr, _| {
        assert_eq!(tr.pointers(), PointerEncoding::Address);
    });
}

#[test]
fn the_allocation_sort_exists_only_under_provenance() {
    in_address(&[], |tr, _| {
        // The *sort* layer refuses in the same vocabulary the term layer
        // does, so "this translator cannot" reads the same at both depths —
        // and stays distinct from `MemByte`/`CType`, which are walls under
        // either encoding.
        assert!(matches!(
            tr.sort(&BaseType::AllocId),
            Err(SmtError::NeedsProvenance { .. })
        ));
        assert!(matches!(
            tr.sort(&BaseType::MemByte),
            Err(SmtError::UnsupportedBaseType(BaseType::MemByte))
        ));
    });
    in_provenance(&[], |tr, _| {
        assert!(tr.sort(&BaseType::AllocId).is_ok());
        // `Loc` is a datatype here and a bitvector there, which is why the
        // encoding cannot be chosen per term: the two are different sorts.
        let loc = tr.sort(&BaseType::Loc(None)).expect("has a sort");
        assert_eq!(loc.kind(), z3::SortKind::Datatype);
    });
    in_address(&[], |tr, _| {
        let loc = tr.sort(&BaseType::Loc(None)).expect("has a sort");
        assert_eq!(loc.kind(), z3::SortKind::Bv);
    });
}

#[test]
fn sharing_a_solver_sort_does_not_add_source_casts() {
    // CN uses Int for both Integer and AllocId and one nullary tuple for
    // Unit and Tuple([]), but its cast dispatcher does not convert these
    // source types into each other (solver.ml:963-1012).
    for (source, target) in [
        (int(3), BaseType::AllocId),
        (
            at(Term::Const(Const::AllocId(3.into())), BaseType::AllocId),
            BaseType::Integer,
        ),
        (
            at(Term::Const(Const::Unit), BaseType::Unit),
            BaseType::Tuple(vec![]),
        ),
        (
            at(Term::Tuple(vec![]), BaseType::Tuple(vec![])),
            BaseType::Unit,
        ),
    ] {
        let from = source.bt.clone();
        let term = cast(target.clone(), source);
        assert_eq!(
            translation_error(&term),
            SmtError::UnsupportedCast { from, to: target },
        );
    }
}

#[test]
fn a_pointee_still_does_not_reach_the_sort() {
    // `Loc(Some(ct))` and `Loc(None)` are one sort under both encodings —
    // the pointee is generation metadata, not part of a pointer value.
    let annotated = BaseType::loc_to(Sctype::Byte);
    in_provenance(&[], |tr, _| {
        let a = tr.sort(&BaseType::Loc(None)).expect("has a sort");
        let b = tr.sort(&annotated).expect("has a sort");
        assert_eq!(a, b);
    });
    // ...so a cast that changes only the pointee is the identity, and a
    // pointer keeps its allocation across one.
    let p = var(1, BaseType::Loc(None));
    assert!(is_valid_with_provenance(&eq(
        cast(BaseType::loc_to(Sctype::Byte), p.clone()),
        p,
    )));
}

// ---- the fragment is otherwise unchanged ---------------------------------

#[test]
fn choosing_the_encoding_changes_nothing_that_is_not_a_pointer() {
    // A guard against the encoding leaking: `Loc` is the only sort that
    // moves, so every non-pointer claim in the fragment must be untouched.
    let cases: Vec<(&str, IndexTerm)> = vec![
        (
            "arithmetic",
            eq(binop(BinOp::Add, u32t(2), u32t(3)), u32t(5)),
        ),
        (
            "signed division",
            eq(binop(BinOp::Div, i32t(-7), i32t(2)), i32t(-3)),
        ),
        (
            "a struct member",
            eq(
                at(
                    Term::StructMember(
                        Box::new(at(
                            Term::Struct(
                                named("List", 30),
                                vec![(id("value"), i32t(9)), (id("next"), null())],
                            ),
                            BaseType::Struct(named("List", 30)),
                        )),
                        id("value"),
                    ),
                    i32_(),
                ),
                i32t(9),
            ),
        ),
        (
            "an each",
            each_i(
                0,
                1,
                BaseType::Bits(Sign::Unsigned, 32),
                3,
                binop(
                    BinOp::Le,
                    var(1, BaseType::Bits(Sign::Unsigned, 32)),
                    u32t(3),
                ),
            ),
        ),
    ];
    let (_, structs) = list_table();
    for (name, t) in cases {
        assert!(
            valid_at(&t, &structs, PointerEncoding::Address),
            "flat: {name}"
        );
        assert!(
            is_valid_with_provenance_in(&t, &structs),
            "provenance: {name}"
        );
    }
}
