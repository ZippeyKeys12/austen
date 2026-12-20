//! The support matrix, as a test.
//!
//! The support matrix classifies every `BaseType`,
//! `UnOp`, `BinOp` and `Term`. This test checks those classifications. The
//! point is not the coverage — the other test files do that — but the
//! **totality**: the `match`es below have no `_` arm, so a variant added to
//! `austen_lib::gen_dsl` fails to compile here until someone writes down what it does.
//!
//! That is the same forcing function `austen_wickham`'s `cn_blockers`
//! example uses for its head-constructor predicate, and for the same reason:
//! a support matrix nobody is required to update is a support matrix that
//! silently goes stale.

mod common;

use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, ConstructorDef, DatatypeDef, IndexTerm, IntegerType, Pattern,
    PatternKind, Sctype, Sign, StructDef, Sym, Term, UnOp,
};
use common::*;
use num_bigint::BigInt;
use strum::IntoEnumIterator;

/// The documented support for one construct.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Support {
    /// Translates: exact, desugared, or uninterpreted — the distinction is
    /// documented rather than observable from outside.
    Translates,
    /// A structured `SmtError`, whatever the operands.
    Refused,
}

use Support::{Refused, Translates};

fn structs() -> Vec<(Sym, StructDef)> {
    vec![(
        named("S", 30),
        StructDef {
            members: vec![(id("m"), Sctype::Integer(IntegerType::Char))],
        },
    )]
}

fn datatypes() -> Vec<(Sym, DatatypeDef)> {
    let tag = named("d", 40);
    vec![(
        tag.clone(),
        DatatypeDef {
            name: tag,
            constructors: vec![ConstructorDef {
                name: named("C", 41),
                params: vec![],
            }],
        },
    )]
}

#[test]
fn every_unop_is_classified() {
    // At `Bits`, which is where every unary operator that has a reading has
    // one. `Not` is the exception and is `Bool`-only, which is itself the
    // classification.
    for op in UnOp::iter() {
        let (at_bits, at_bool) = match op {
            UnOp::Not => (Refused, Translates),
            UnOp::Negate
            | UnOp::BwClz
            | UnOp::BwCtz
            | UnOp::BwFfs
            | UnOp::BwFls
            | UnOp::BwCompl => (Translates, Refused),
        };
        assert_eq!(
            classify(&unop(op, u8t(1))),
            at_bits,
            "{op:?} at Bits(Unsigned, 8)"
        );
        assert_eq!(
            classify(&unop(op, boolean(true))),
            at_bool,
            "{op:?} at Bool"
        );
    }
}

#[test]
fn every_binop_is_classified_at_every_scalar_type() {
    let set_bt = BaseType::Set(Box::new(u8_()));
    let set = || var(1, set_bt.clone());
    let ptr_ = || ptr(0x1000);

    for op in BinOp::iter() {
        // (Bits unsigned, Bits signed, Integer, Real, Bool, Loc, Set)
        let expected = match op {
            BinOp::And | BinOp::Or | BinOp::Implies => [
                Refused, Refused, Refused, Refused, Translates, Refused, Refused,
            ],
            BinOp::Add | BinOp::Sub | BinOp::Mul => [
                Translates, Translates, Translates, Translates, Refused, Refused, Refused,
            ],
            // `Div` is the one arithmetic operator CN gives a `Real` arm.
            BinOp::Div => [
                Translates, Translates, Translates, Translates, Refused, Refused, Refused,
            ],
            BinOp::Rem | BinOp::Mod => [
                Translates, Translates, Translates, Refused, Refused, Refused, Refused,
            ],
            // A literal exponent at a numeric type; `Real` has no `num_lit`.
            BinOp::Exp => [
                Translates, Translates, Translates, Refused, Refused, Refused, Refused,
            ],
            BinOp::BwXor | BinOp::BwAnd | BinOp::BwOr | BinOp::ShiftLeft | BinOp::ShiftRight => [
                Translates, Translates, Refused, Refused, Refused, Refused, Refused,
            ],
            BinOp::Lt | BinOp::Le | BinOp::Min | BinOp::Max => [
                Translates, Translates, Translates, Translates, Refused, Refused, Refused,
            ],
            // Generic equality holds at every sort.
            BinOp::Eq => [
                Translates, Translates, Translates, Translates, Translates, Translates, Translates,
            ],
            BinOp::LtPointer | BinOp::LePointer => [
                Refused, Refused, Refused, Refused, Refused, Translates, Refused,
            ],
            BinOp::SetUnion | BinOp::SetIntersection | BinOp::SetDifference | BinOp::Subset => [
                Refused, Refused, Refused, Refused, Refused, Refused, Translates,
            ],
            // The one operator whose operands deliberately differ, so it is
            // classified by the *set* column alone.
            BinOp::SetMember => [
                Refused, Refused, Refused, Refused, Refused, Refused, Refused,
            ],
        };
        let operands: [IndexTerm; 7] = [
            u8t(3),
            i8t(3),
            int(3),
            at(
                Term::Const(Const::Q(num_rational::BigRational::from_integer(3.into()))),
                BaseType::Real,
            ),
            boolean(true),
            ptr_(),
            set(),
        ];
        for (i, operand) in operands.iter().enumerate() {
            assert_eq!(
                classify(&binop(op, operand.clone(), operand.clone())),
                expected[i],
                "{op:?} at column {i} ({:?})",
                operand.bt
            );
        }
    }
    // `SetMember`'s real classification, with the operands it actually takes.
    assert_eq!(
        classify(&binop(BinOp::SetMember, u8t(1), set())),
        Translates
    );
}

#[test]
fn every_term_constructor_is_classified() {
    let structs = structs();
    let datatypes = datatypes();
    let tag = named("S", 30);
    let u8b = u8_();
    let map_bt = BaseType::make_map(u8b.clone(), u8b.clone());
    let list_bt = BaseType::List(Box::new(u8b.clone()));
    let opt_bt = BaseType::Option(Box::new(u8b.clone()));

    // One representative of every `Term` variant, with the support this
    // module claims. The `match` in `term_name_of` below is what makes the
    // list total.
    let cases: Vec<(&str, IndexTerm, Support)> = vec![
        ("Const", u8t(1), Translates),
        ("Sym", var(1, u8b.clone()), Translates),
        ("Unop", unop(UnOp::BwCompl, u8t(1)), Translates),
        ("Binop", binop(BinOp::Add, u8t(1), u8t(2)), Translates),
        ("Ite", ite(boolean(true), u8t(1), u8t(2)), Translates),
        (
            "EachI",
            each_i(0, 2, u8b.clone(), 1, boolean(true)),
            Translates,
        ),
        (
            "Tuple",
            at(
                Term::Tuple(vec![u8t(1)]),
                BaseType::Tuple(vec![u8b.clone()]),
            ),
            Translates,
        ),
        (
            "NthTuple",
            at(
                Term::NthTuple(
                    0,
                    Box::new(at(
                        Term::Tuple(vec![u8t(1)]),
                        BaseType::Tuple(vec![u8b.clone()]),
                    )),
                ),
                u8b.clone(),
            ),
            Translates,
        ),
        (
            "Struct",
            at(
                Term::Struct(tag.clone(), vec![(id("m"), i8t(1))]),
                BaseType::Struct(tag.clone()),
            ),
            Translates,
        ),
        (
            "StructMember",
            at(
                Term::StructMember(Box::new(var(1, BaseType::Struct(tag.clone()))), id("m")),
                BaseType::Bits(Sign::Signed, 8),
            ),
            Translates,
        ),
        (
            "StructUpdate",
            at(
                Term::StructUpdate {
                    target: Box::new(var(1, BaseType::Struct(tag.clone()))),
                    member: id("m"),
                    value: Box::new(i8t(2)),
                },
                BaseType::Struct(tag.clone()),
            ),
            Translates,
        ),
        (
            "Record",
            at(
                Term::Record(vec![(id("a"), u8t(1))]),
                BaseType::Record(vec![(id("a"), u8b.clone())]),
            ),
            Translates,
        ),
        (
            "RecordMember",
            at(
                Term::RecordMember(
                    Box::new(var(1, BaseType::Record(vec![(id("a"), u8b.clone())]))),
                    id("a"),
                ),
                u8b.clone(),
            ),
            Translates,
        ),
        (
            "RecordUpdate",
            at(
                Term::RecordUpdate {
                    target: Box::new(var(1, BaseType::Record(vec![(id("a"), u8b.clone())]))),
                    member: id("a"),
                    value: Box::new(u8t(2)),
                },
                BaseType::Record(vec![(id("a"), u8b.clone())]),
            ),
            Translates,
        ),
        (
            "Constructor",
            at(
                Term::Constructor(named("C", 41), vec![]),
                BaseType::Datatype(named("d", 40)),
            ),
            Translates,
        ),
        (
            "MemberShift",
            at(
                Term::MemberShift(Box::new(ptr(0)), tag.clone(), id("m")),
                BaseType::Loc(None),
            ),
            Translates,
        ),
        (
            "ArrayShift",
            at(
                Term::ArrayShift {
                    base: Box::new(ptr(0)),
                    ct: Sctype::Integer(IntegerType::Char),
                    index: Box::new(u64t(1)),
                },
                BaseType::Loc(None),
            ),
            Translates,
        ),
        ("CopyAllocId", copy_alloc_id(u64t(1), ptr(0)), Translates),
        ("HasAllocId", has_alloc_id(ptr(0)), Translates),
        (
            "SizeOf",
            at(
                Term::SizeOf(Sctype::Integer(IntegerType::Char)),
                BaseType::Bits(Sign::Unsigned, 64),
            ),
            Translates,
        ),
        (
            "OffsetOf",
            at(
                Term::OffsetOf(tag.clone(), id("m")),
                BaseType::Bits(Sign::Unsigned, 64),
            ),
            Translates,
        ),
        (
            "Nil",
            at(Term::Nil(u8b.clone()), list_bt.clone()),
            Translates,
        ),
        (
            "Cons",
            at(
                Term::Cons(
                    Box::new(u8t(1)),
                    Box::new(at(Term::Nil(u8b.clone()), list_bt.clone())),
                ),
                list_bt.clone(),
            ),
            Translates,
        ),
        (
            "Head",
            at(Term::Head(Box::new(var(1, list_bt.clone()))), u8b.clone()),
            Translates,
        ),
        (
            "Tail",
            at(
                Term::Tail(Box::new(var(1, list_bt.clone()))),
                list_bt.clone(),
            ),
            Translates,
        ),
        (
            "Representable",
            at(
                Term::Representable(
                    Sctype::Integer(IntegerType::Char),
                    Box::new(var(1, BaseType::Bits(Sign::Signed, 8))),
                ),
                BaseType::Bool,
            ),
            Translates,
        ),
        (
            "Good",
            at(
                Term::Good(
                    Sctype::Integer(IntegerType::Char),
                    Box::new(var(1, BaseType::Bits(Sign::Signed, 8))),
                ),
                BaseType::Bool,
            ),
            Translates,
        ),
        (
            "Aligned",
            at(
                Term::Aligned {
                    t: Box::new(ptr(0)),
                    align: Box::new(u64t(8)),
                },
                BaseType::Bool,
            ),
            Translates,
        ),
        (
            "WrapI",
            at(
                Term::WrapI(IntegerType::Char, Box::new(u8t(1))),
                u8b.clone(),
            ),
            Refused,
        ),
        (
            "MapConst",
            at(
                Term::MapConst(u8b.clone(), Box::new(u8t(0))),
                map_bt.clone(),
            ),
            Translates,
        ),
        (
            "MapSet",
            at(
                Term::MapSet(
                    Box::new(var(1, map_bt.clone())),
                    Box::new(u8t(0)),
                    Box::new(u8t(1)),
                ),
                map_bt.clone(),
            ),
            Translates,
        ),
        (
            "MapGet",
            at(
                Term::MapGet(Box::new(var(1, map_bt.clone())), Box::new(u8t(0))),
                u8b.clone(),
            ),
            Translates,
        ),
        (
            "MapDef",
            at(
                Term::MapDef((sym(2), u8b.clone()), Box::new(u8t(0))),
                map_bt.clone(),
            ),
            Refused,
        ),
        // Refused *for want of a table*, not for want of an arm — this
        // translator is built by `Program::new`, which carries no functions.
        // The arm itself is exercised in `smt_functions.rs`, which is also
        // where the claim that a populated table translates is pinned; the
        // row here is the `Loc`-shaped one `UnknownStruct` has beside it.
        (
            "Apply",
            at(Term::Apply(named("f", 50), vec![]), u8b.clone()),
            Refused,
        ),
        ("Let", let_(1, u8t(1), var(1, u8b.clone())), Translates),
        (
            "Match",
            at(
                Term::Match(
                    Box::new(at(
                        Term::Constructor(named("C", 41), vec![]),
                        BaseType::Datatype(named("d", 40)),
                    )),
                    vec![(
                        Pattern {
                            pattern: PatternKind::Wild,
                            bt: BaseType::Datatype(named("d", 40)),
                        },
                        u8t(1),
                    )],
                ),
                u8b.clone(),
            ),
            Translates,
        ),
        (
            "Cast",
            cast(BaseType::Bits(Sign::Unsigned, 32), u8t(1)),
            Translates,
        ),
        (
            "CnNone",
            at(Term::CnNone(u8b.clone()), opt_bt.clone()),
            Translates,
        ),
        (
            "CnSome",
            at(Term::CnSome(Box::new(u8t(1))), opt_bt.clone()),
            Translates,
        ),
        (
            "IsSome",
            at(
                Term::IsSome(Box::new(var(1, opt_bt.clone()))),
                BaseType::Bool,
            ),
            Translates,
        ),
        (
            "GetOpt",
            at(Term::GetOpt(Box::new(var(1, opt_bt))), u8b),
            Translates,
        ),
    ];

    for (name, term, expected) in &cases {
        assert_eq!(
            classify_in_with_datatypes(term, &structs, &datatypes),
            *expected,
            "{name} is classified {expected:?} in the support matrix"
        );
        assert_eq!(
            term_name_of(&term.term),
            *name,
            "the case list and the term disagree"
        );
    }

    // Totality: every variant appears exactly once.
    let mut names: Vec<&str> = cases.iter().map(|(n, _, _)| *n).collect();
    names.sort_unstable();
    let before = names.len();
    names.dedup();
    assert_eq!(before, names.len(), "a Term variant is listed twice");
    assert_eq!(
        names.len(),
        ALL_TERM_NAMES.len(),
        "every Term variant must be classified: missing {:?}",
        ALL_TERM_NAMES
            .iter()
            .filter(|n| !names.contains(n))
            .collect::<Vec<_>>()
    );
}

#[test]
fn every_base_type_is_classified() {
    let cases: Vec<(BaseType, Support)> = vec![
        (BaseType::Unit, Translates),
        (BaseType::Bool, Translates),
        (BaseType::Integer, Translates),
        (BaseType::Real, Translates),
        (BaseType::Bits(Sign::Unsigned, 8), Translates),
        (BaseType::Loc(None), Translates),
        (BaseType::loc_to(Sctype::Byte), Translates),
        (BaseType::make_map(u8_(), BaseType::Bool), Translates),
        (BaseType::Set(Box::new(u8_())), Translates),
        (BaseType::List(Box::new(u8_())), Translates),
        (BaseType::Option(Box::new(u8_())), Translates),
        (BaseType::Tuple(vec![u8_()]), Translates),
        (BaseType::Record(vec![(id("a"), u8_())]), Translates),
        (BaseType::Struct(named("S", 30)), Translates),
        // Byte-level memory and the whole-program C-type table have no analogue.
        (BaseType::MemByte, Refused),
        (BaseType::AllocId, Translates),
        (BaseType::CType, Refused),
        // Conditional on the declaration table supplied below.
        (BaseType::Datatype(named("d", 40)), Translates),
    ];

    let structs = structs();
    let datatypes = datatypes();
    in_program(
        austen_darcy::smt::Program::new(&structs).and_datatypes(&datatypes),
        |tr, _| {
            for (bt, expected) in &cases {
                let got = if tr.sort(bt).is_ok() {
                    Translates
                } else {
                    Refused
                };
                assert_eq!(got, *expected, "{bt:?}");
            }
        },
    );
    assert_eq!(
        cases.len(),
        base_type_variant_count(),
        "every BaseType variant must be classified"
    );
}

#[test]
fn the_address_encoding_refuses_exactly_these_provenance_constructs() {
    // The tables above use CN's default Provenance encoding. Runtime
    // consumers explicitly select Address; this pins the support they lose.
    let u64b = BaseType::Bits(Sign::Unsigned, 64);
    let terms: Vec<(&str, IndexTerm)> = vec![
        ("HasAllocId", has_alloc_id(ptr(1))),
        ("CopyAllocId", copy_alloc_id(u64t(1), ptr(1))),
        (
            "Const::AllocId",
            at(
                Term::Const(Const::AllocId(BigInt::from(1))),
                BaseType::AllocId,
            ),
        ),
        (
            "Cast(Loc -> AllocId)",
            at(
                Term::Cast(BaseType::AllocId, Box::new(ptr(1))),
                BaseType::AllocId,
            ),
        ),
        (
            "Const::Unknown(AllocId)",
            at(
                Term::Const(Const::Unknown(BaseType::AllocId)),
                BaseType::AllocId,
            ),
        ),
    ];
    let structs = structs();
    // One reading of the two-column table, so the three groups below differ
    // only in the polarity they claim.
    let both = |name: &str, t: &IndexTerm, address: bool, provenance: bool| {
        assert_eq!(
            translates_at(t, &structs, austen_darcy::smt::PointerEncoding::Address),
            address,
            "{name}, address"
        );
        assert_eq!(translates_in(t, &structs), provenance, "{name}, provenance");
    };
    for (name, t) in &terms {
        both(name, t, false, true);
    }

    // The `AllocId` sort behind all five is pinned by
    // `smt_pointers.rs::the_allocation_sort_exists_only_under_provenance`,
    // which names the error and checks both `Loc` sort kinds beside it.

    // Address shifts, casts to bits, and pointer comparisons remain
    // supported, while `MemByte`/`CType` are walls under both encodings.
    let unchanged: Vec<(&str, IndexTerm)> = vec![
        (
            "MemberShift",
            at(
                Term::MemberShift(Box::new(ptr(0)), named("S", 30), id("m")),
                BaseType::Loc(None),
            ),
        ),
        (
            "Cast(Loc -> Bits)",
            at(Term::Cast(u64b.clone(), Box::new(ptr(1))), u64b.clone()),
        ),
        (
            "LtPointer",
            at(
                Term::Binop(BinOp::LtPointer, Box::new(ptr(1)), Box::new(ptr(2))),
                BaseType::Bool,
            ),
        ),
    ];
    for (name, t) in &unchanged {
        both(name, t, true, true);
    }
    let walls: Vec<(&str, IndexTerm)> = vec![
        (
            "Const::CTypeConst",
            at(
                Term::Const(Const::CTypeConst(Sctype::Byte)),
                BaseType::CType,
            ),
        ),
        (
            "Const::MemByte",
            at(
                Term::Const(Const::MemByte {
                    alloc_id: Some(BigInt::ZERO),
                    value: BigInt::ZERO,
                }),
                BaseType::MemByte,
            ),
        ),
    ];
    for (name, t) in &walls {
        both(name, t, false, false);
    }
}

// ---- the totality machinery ---------------------------------------------

fn classify(t: &IndexTerm) -> Support {
    classify_in(t, &[])
}

fn classify_in(t: &IndexTerm, structs: &[(Sym, StructDef)]) -> Support {
    if translates_in(t, structs) {
        Translates
    } else {
        Refused
    }
}

fn classify_in_with_datatypes(
    t: &IndexTerm,
    structs: &[(Sym, StructDef)],
    datatypes: &[(Sym, DatatypeDef)],
) -> Support {
    let program = austen_darcy::smt::Program::new(structs).and_datatypes(datatypes);
    if translates_with_program(t, program) {
        Translates
    } else {
        Refused
    }
}

const ALL_TERM_NAMES: [&str; 41] = [
    "Const",
    "Sym",
    "Unop",
    "Binop",
    "Ite",
    "EachI",
    "Tuple",
    "NthTuple",
    "Struct",
    "StructMember",
    "StructUpdate",
    "Record",
    "RecordMember",
    "RecordUpdate",
    "Constructor",
    "MemberShift",
    "ArrayShift",
    "CopyAllocId",
    "HasAllocId",
    "SizeOf",
    "OffsetOf",
    "Nil",
    "Cons",
    "Head",
    "Tail",
    "Representable",
    "Good",
    "Aligned",
    "WrapI",
    "MapConst",
    "MapSet",
    "MapGet",
    "MapDef",
    "Apply",
    "Let",
    "Match",
    "Cast",
    "CnNone",
    "CnSome",
    "IsSome",
    "GetOpt",
];

/// **The forcing function.** No `_` arm, so a `Term` variant added upstream
/// is a compile error here until it is given a name — and `ALL_TERM_NAMES`
/// then fails the count until it is classified.
fn term_name_of(term: &Term) -> &'static str {
    match term {
        Term::Const(_) => "Const",
        Term::Sym(_) => "Sym",
        Term::Unop(_, _) => "Unop",
        Term::Binop(_, _, _) => "Binop",
        Term::Ite(_, _, _) => "Ite",
        Term::EachI { .. } => "EachI",
        Term::Tuple(_) => "Tuple",
        Term::NthTuple(_, _) => "NthTuple",
        Term::Struct(_, _) => "Struct",
        Term::StructMember(_, _) => "StructMember",
        Term::StructUpdate { .. } => "StructUpdate",
        Term::Record(_) => "Record",
        Term::RecordMember(_, _) => "RecordMember",
        Term::RecordUpdate { .. } => "RecordUpdate",
        Term::Constructor(_, _) => "Constructor",
        Term::MemberShift(_, _, _) => "MemberShift",
        Term::ArrayShift { .. } => "ArrayShift",
        Term::CopyAllocId { .. } => "CopyAllocId",
        Term::HasAllocId(_) => "HasAllocId",
        Term::SizeOf(_) => "SizeOf",
        Term::OffsetOf(_, _) => "OffsetOf",
        Term::Nil(_) => "Nil",
        Term::Cons(_, _) => "Cons",
        Term::Head(_) => "Head",
        Term::Tail(_) => "Tail",
        Term::Representable(_, _) => "Representable",
        Term::Good(_, _) => "Good",
        Term::Aligned { .. } => "Aligned",
        Term::WrapI(_, _) => "WrapI",
        Term::MapConst(_, _) => "MapConst",
        Term::MapSet(_, _, _) => "MapSet",
        Term::MapGet(_, _) => "MapGet",
        Term::MapDef(_, _) => "MapDef",
        Term::Apply(_, _) => "Apply",
        Term::Let(_, _) => "Let",
        Term::Match(_, _) => "Match",
        Term::Cast(_, _) => "Cast",
        Term::CnNone(_) => "CnNone",
        Term::CnSome(_) => "CnSome",
        Term::IsSome(_) => "IsSome",
        Term::GetOpt(_) => "GetOpt",
    }
}

/// The same forcing function for `BaseType`.
fn base_type_variant_count() -> usize {
    let sample = BaseType::Unit;
    // Exhaustive, no `_` arm: a new variant fails to compile here.
    match sample {
        BaseType::Unit
        | BaseType::Bool
        | BaseType::Integer
        | BaseType::MemByte
        | BaseType::Bits(_, _)
        | BaseType::Real
        | BaseType::AllocId
        | BaseType::Loc(_)
        | BaseType::CType
        | BaseType::Struct(_)
        | BaseType::Datatype(_)
        | BaseType::Record(_)
        | BaseType::Map(_, _)
        | BaseType::List(_)
        | BaseType::Tuple(_)
        | BaseType::Set(_)
        | BaseType::Option(_) => (),
    }
    // 17 variants, plus the annotated `Loc` the table lists beside the bare
    // one to show a pointee never changes the answer.
    17 + 1
}

/// Every `Const` variant, classified.
#[test]
fn every_constant_is_classified() {
    let cases: Vec<(Const, BaseType, Support)> = vec![
        (Const::Z(BigInt::from(1)), BaseType::Integer, Translates),
        (
            Const::Bits((Sign::Unsigned, 8), BigInt::from(1)),
            u8_(),
            Translates,
        ),
        (
            Const::Q(num_rational::BigRational::from_integer(1.into())),
            BaseType::Real,
            Translates,
        ),
        (Const::Bool(true), BaseType::Bool, Translates),
        (Const::Unit, BaseType::Unit, Translates),
        (Const::Null, BaseType::Loc(None), Translates),
        (
            Const::Pointer {
                alloc_id: BigInt::ZERO,
                addr: BigInt::from(8),
            },
            BaseType::Loc(None),
            Translates,
        ),
        (Const::InputDefault(u8_()), u8_(), Translates),
        (Const::Unknown(u8_()), u8_(), Translates),
        (
            Const::MemByte {
                alloc_id: None,
                value: BigInt::ZERO,
            },
            BaseType::MemByte,
            Refused,
        ),
        (Const::AllocId(BigInt::ZERO), BaseType::AllocId, Translates),
        (Const::CTypeConst(Sctype::Void), BaseType::CType, Refused),
    ];
    for (c, bt, expected) in &cases {
        assert_eq!(
            classify(&at(Term::Const(c.clone()), bt.clone())),
            *expected,
            "{c:?}"
        );
    }
    // No `_` arm: a new `Const` variant fails to compile here.
    match &cases[0].0 {
        Const::Z(_)
        | Const::Bits(_, _)
        | Const::Q(_)
        | Const::MemByte { .. }
        | Const::Pointer { .. }
        | Const::AllocId(_)
        | Const::Bool(_)
        | Const::Unit
        | Const::Null
        | Const::CTypeConst(_)
        | Const::InputDefault(_)
        | Const::Unknown(_) => (),
    }
    assert_eq!(cases.len(), 12, "every Const variant must be classified");
}
