//! Tuples, records, structs, maps, sets, lists and options — the sorts that
//! are declared on demand rather than built in.

mod common;

use austen_darcy::smt::{Env, PointerEncoding, Program, Proof, SmtError, Translator};
use austen_lib::gen_dsl::{BaseType, BinOp, Const, IndexTerm, Sign, Term};
use common::*;

fn tuple(components: Vec<IndexTerm>) -> IndexTerm {
    let bt = BaseType::Tuple(components.iter().map(|c| c.bt.clone()).collect());
    at(Term::Tuple(components), bt)
}

#[test]
fn a_tuple_projects_back_what_it_was_built_from() {
    let t = tuple(vec![u8t(7), boolean(true), int(-3)]);
    let nth = |n: usize, bt: BaseType| at(Term::NthTuple(n, Box::new(t.clone())), bt);
    assert_eq!(number_of(&nth(0, u8_())), 7.into());
    assert!(bool_of(&nth(1, BaseType::Bool)));
    assert_eq!(number_of(&nth(2, BaseType::Integer)), (-3).into());

    let e = translation_error(&nth(3, u8_()));
    assert!(
        matches!(e, SmtError::TupleIndexOutOfRange { index: 3, arity: 3 }),
        "{e:?}"
    );
}

#[test]
fn tuples_of_different_shapes_are_different_sorts() {
    // Two components of the same type are one sort; a different type is not.
    let a = tuple(vec![u8t(1), u8t(2)]);
    let b = tuple(vec![u8t(1), u8t(2)]);
    assert!(bool_of(&binop(BinOp::Eq, a, b)));
    let c = tuple(vec![u8t(1), u32t(2)]);
    let d = tuple(vec![u8t(1), u8t(2)]);
    let e = translation_error(&binop(BinOp::Eq, c, d));
    assert!(matches!(e, SmtError::TypeMismatch { .. }), "{e:?}");
}

#[test]
fn cn_sort_aliases_share_nested_declarations_and_defaults() {
    let i8_ = || BaseType::Bits(Sign::Signed, 8);
    let aliases = [
        (i8_(), u8_()),
        (BaseType::Unit, BaseType::Tuple(vec![])),
        (BaseType::Unit, BaseType::Record(vec![])),
        (BaseType::AllocId, BaseType::Integer),
        (
            BaseType::Record(vec![(id("signed"), i8_()), (id("unit"), BaseType::Unit)]),
            BaseType::Tuple(vec![u8_(), BaseType::Tuple(vec![])]),
        ),
    ];
    in_context(&[], |tr, prover| {
        for (left, right) in aliases {
            let wrapped = |bt: BaseType| {
                BaseType::Option(Box::new(BaseType::List(Box::new(BaseType::make_map(
                    BaseType::Set(Box::new(bt.clone())),
                    bt,
                )))))
            };
            for (left, right) in [
                (left.clone(), right.clone()),
                (wrapped(left), wrapped(right)),
            ] {
                assert_eq!(tr.sort(&left).unwrap(), tr.sort(&right).unwrap());
                let default = |bt: BaseType| at(Term::Const(Const::Unknown(bt.clone())), bt);
                let lhs = tr.term(&Env::Empty, &default(left.clone())).unwrap();
                let rhs = tr.term(&Env::Empty, &default(right.clone())).unwrap();
                assert_eq!(lhs.bt(), &left);
                assert_eq!(rhs.bt(), &right);
                assert_eq!(prover.prove(&lhs.ast().eq(rhs.ast())), Proof::Proved);
            }
        }
    });
}

#[test]
fn integer_sort_aliases_do_not_bypass_the_address_encodings_alloc_id_refusal() {
    in_context(&[], |_, _| {
        let mut tr = Translator::with_pointers(Program::default(), PointerEncoding::Address);
        let option = |bt| BaseType::Option(Box::new(bt));
        for (supported, refused) in [
            (BaseType::Integer, BaseType::AllocId),
            (option(BaseType::Integer), option(BaseType::AllocId)),
        ] {
            tr.sort(&supported).unwrap();
            assert!(matches!(
                tr.sort(&refused),
                Err(SmtError::NeedsProvenance { .. })
            ));
            let default = at(Term::Const(Const::Unknown(refused.clone())), refused);
            assert!(matches!(
                tr.term(&Env::Empty, &default),
                Err(SmtError::NeedsProvenance { .. })
            ));
        }
    });
}

#[test]
fn a_record_projects_by_name_and_keeps_declaration_order() {
    // Order is semantic in Austen — `ParseOutput::args` reads a record
    // positionally, which is why conversion does *not* sort members the way
    // CN's `record_` does.
    let r = record(vec![(id("xs"), ptr(0x1000)), (id("n"), u8t(4))]);
    let member =
        |name: &str, bt: BaseType| at(Term::RecordMember(Box::new(r.clone()), id(name)), bt);
    assert_eq!(
        pattern_of(&member("xs", BaseType::Loc(None))),
        0x1000.into()
    );
    assert_eq!(number_of(&member("n", u8_())), 4.into());

    let e = translation_error(&member("missing", u8_()));
    assert!(matches!(e, SmtError::UnknownRecordMember { .. }), "{e:?}");

    // A permuted record is a *different* type, and its members still resolve
    // by name rather than by position.
    let swapped = record(vec![(id("n"), u8t(4)), (id("xs"), ptr(0x1000))]);
    let m = at(
        Term::RecordMember(Box::new(swapped), id("xs")),
        BaseType::Loc(None),
    );
    assert_eq!(pattern_of(&m), 0x1000.into());
}

#[test]
fn a_record_update_replaces_one_member_and_keeps_the_rest() {
    let r = record(vec![(id("a"), u8t(1)), (id("b"), u8t(2))]);
    let updated = at(
        Term::RecordUpdate {
            target: Box::new(r.clone()),
            member: id("a"),
            value: Box::new(u8t(9)),
        },
        r.bt.clone(),
    );
    let member = |t: IndexTerm, name: &str| at(Term::RecordMember(Box::new(t), id(name)), u8_());
    assert_eq!(number_of(&member(updated.clone(), "a")), 9.into());
    assert_eq!(number_of(&member(updated, "b")), 2.into());
}

#[test]
fn a_struct_is_built_by_name_not_by_position() {
    // CN applies the constructor positionally and *assumes* the fields
    // arrived in declaration order. Resolving by name is a hardening: a
    // permuted specification would otherwise compile to a well-sorted term
    // meaning something else.
    let (tag, structs) = list_table();
    let build = |fields: Vec<(austen_lib::gen_dsl::Id, IndexTerm)>| {
        at(
            Term::Struct(tag.clone(), fields),
            BaseType::Struct(tag.clone()),
        )
    };
    let node = build(vec![(id("value"), i32t(7)), (id("next"), ptr(0x2000))]);
    let permuted = build(vec![(id("next"), ptr(0x2000)), (id("value"), i32t(7))]);

    let member =
        |t: IndexTerm, name: &str, bt: BaseType| at(Term::StructMember(Box::new(t), id(name)), bt);
    for n in [node, permuted] {
        let v = member(n.clone(), "value", i32_());
        let p = member(n, "next", BaseType::Loc(None));
        in_context(&structs, |tr, prover| {
            let value = tr.term(&austen_darcy::smt::Env::Empty, &v).unwrap();
            let next = tr.term(&austen_darcy::smt::Env::Empty, &p).unwrap();
            let model = prover.model().unwrap();
            assert_eq!(
                tr.decode(&model, &value).unwrap().signed_value(),
                Some(7.into())
            );
            assert_eq!(
                tr.decode(&model, &next).unwrap(),
                austen_darcy::smt::ModelValue::Pointer {
                    alloc_id: Some(7.into()),
                    addr: 0x2000,
                }
            );
        })
    }
}

#[test]
fn a_struct_refuses_a_missing_or_unknown_member() {
    let (tag, structs) = list_table();
    let build = |fields: Vec<(austen_lib::gen_dsl::Id, IndexTerm)>| {
        at(
            Term::Struct(tag.clone(), fields),
            BaseType::Struct(tag.clone()),
        )
    };
    // Missing `next`.
    let e = translation_error_in(&build(vec![(id("value"), i32t(1))]), &structs);
    assert!(matches!(e, SmtError::UnknownStructMember { .. }), "{e:?}");
    // A member the struct does not declare.
    let e = translation_error_in(
        &build(vec![
            (id("value"), i32t(1)),
            (id("next"), ptr(0)),
            (id("ghost"), u8t(0)),
        ]),
        &structs,
    );
    assert!(matches!(e, SmtError::UnknownStructMember { .. }), "{e:?}");
    // An unknown tag.
    let e = translation_error_in(&build(vec![]), &[]);
    assert!(matches!(e, SmtError::UnknownStruct { .. }), "{e:?}");
    // A member of the wrong type. This has to be an *error*: `FuncDecl::apply`
    // does no sort check, so leaving it to Z3 means a NULL AST and a process
    // abort rather than a refused specification.
    let e = translation_error_in(
        &build(vec![(id("value"), boolean(true)), (id("next"), ptr(0))]),
        &structs,
    );
    assert!(matches!(e, SmtError::TypeMismatch { .. }), "{e:?}");
}

#[test]
fn an_ill_typed_set_membership_is_an_error_not_an_abort() {
    // `Set::member` accepts any `Ast` and checks nothing, so the element type
    // has to be checked here — the alternative is not a wrong answer but a
    // crash inside Z3's C API.
    let set_bt = BaseType::Set(Box::new(u8_()));
    let s = var(1, set_bt.clone());
    let e = translation_error(&binop(BinOp::SetMember, u32t(1), s.clone()));
    assert!(matches!(e, SmtError::TypeMismatch { .. }), "{e:?}");
    let e = translation_error(&binop(BinOp::SetMember, s.clone(), s));
    assert!(matches!(e, SmtError::TypeMismatch { .. }), "{e:?}");
}

#[test]
fn a_struct_update_replaces_one_member() {
    let (tag, structs) = list_table();
    let node = at(
        Term::Struct(
            tag.clone(),
            vec![(id("value"), i32t(7)), (id("next"), ptr(0x2000))],
        ),
        BaseType::Struct(tag.clone()),
    );
    let updated = at(
        Term::StructUpdate {
            target: Box::new(node),
            member: id("value"),
            value: Box::new(i32t(9)),
        },
        BaseType::Struct(tag),
    );
    let value = at(
        Term::StructMember(Box::new(updated.clone()), id("value")),
        i32_(),
    );
    let next = at(
        Term::StructMember(Box::new(updated), id("next")),
        BaseType::Loc(None),
    );
    assert_eq!(
        value_of_in(&value, &structs).unwrap().signed_value(),
        Some(9.into())
    );
    assert_eq!(
        value_of_in(&next, &structs).unwrap(),
        austen_darcy::smt::ModelValue::Pointer {
            alloc_id: Some(7.into()),
            addr: 0x2000,
        }
    );
}

#[test]
fn maps_store_and_select() {
    let map_bt = BaseType::make_map(u8_(), u8_());
    let base = at(Term::MapConst(u8_(), Box::new(u8t(0))), map_bt.clone());
    let stored = at(
        Term::MapSet(Box::new(base.clone()), Box::new(u8t(3)), Box::new(u8t(42))),
        map_bt,
    );
    let get = |m: IndexTerm, k: IndexTerm| at(Term::MapGet(Box::new(m), Box::new(k)), u8_());
    assert_eq!(number_of(&get(stored.clone(), u8t(3))), 42.into());
    // Everything else is still the constant's value.
    assert_eq!(number_of(&get(stored, u8t(4))), 0.into());
    assert_eq!(number_of(&get(base, u8t(3))), 0.into());
}

#[test]
fn a_map_key_and_value_must_match_the_maps_type() {
    let map_bt = BaseType::make_map(u8_(), u8_());
    let base = at(Term::MapConst(u8_(), Box::new(u8t(0))), map_bt);
    let bad_key = at(
        Term::MapGet(Box::new(base.clone()), Box::new(u32t(3))),
        u8_(),
    );
    assert!(matches!(
        translation_error(&bad_key),
        SmtError::TypeMismatch { .. }
    ));
}

#[test]
fn map_def_is_refused() {
    let t = at(
        Term::MapDef((sym(1), u8_()), Box::new(u8t(0))),
        BaseType::make_map(u8_(), u8_()),
    );
    assert!(matches!(
        translation_error(&t),
        SmtError::UnsupportedTerm { term: "MapDef", .. }
    ));
}

#[test]
fn sets_are_extensional() {
    let set_bt = BaseType::Set(Box::new(u8_()));
    let s = var(1, set_bt.clone());
    let t = var(2, set_bt.clone());
    let member = |x: IndexTerm, s: IndexTerm| binop(BinOp::SetMember, x, s);

    // `x ∈ s ∪ t  ↔  x ∈ s ∨ x ∈ t`
    let union = binop(BinOp::SetUnion, s.clone(), t.clone());
    let lhs = member(u8t(3), union);
    let rhs = binop(
        BinOp::Or,
        member(u8t(3), s.clone()),
        member(u8t(3), t.clone()),
    );
    assert!(is_valid(&binop(BinOp::Eq, lhs, rhs)));

    // `s ⊆ s ∪ t`
    let union = binop(BinOp::SetUnion, s.clone(), t.clone());
    assert!(is_valid(&binop(BinOp::Subset, s.clone(), union)));

    // `s ∩ t ⊆ s`, and difference removes.
    let inter = binop(BinOp::SetIntersection, s.clone(), t.clone());
    assert!(is_valid(&binop(BinOp::Subset, inter, s.clone())));
    let diff = binop(BinOp::SetDifference, s.clone(), t.clone());
    let in_diff = member(u8t(3), diff);
    let in_t = member(u8t(3), t);
    assert!(is_valid(&binop(
        BinOp::Implies,
        in_diff,
        unop(austen_lib::gen_dsl::UnOp::Not, in_t)
    )));
}

#[test]
fn set_membership_takes_the_element_on_the_left() {
    // The operand types deliberately differ, so this is the one binop that
    // does not go through the agreement rule.
    let set_bt = BaseType::Set(Box::new(u8_()));
    let s = var(1, set_bt);
    assert!(translates(&binop(BinOp::SetMember, u8t(1), s.clone())));
    // ...and the other way round is a sort error, not a silent flip.
    assert!(!translates(&binop(BinOp::SetMember, s, u8t(1))));
}

#[test]
fn lists_cons_and_project() {
    let list_bt = BaseType::List(Box::new(u8_()));
    let nil = at(Term::Nil(u8_()), list_bt.clone());
    let cons =
        |h: IndexTerm, t: IndexTerm| at(Term::Cons(Box::new(h), Box::new(t)), list_bt.clone());
    let xs = cons(u8t(1), cons(u8t(2), nil.clone()));
    let head = |l: IndexTerm| at(Term::Head(Box::new(l)), u8_());
    let tail = |l: IndexTerm| at(Term::Tail(Box::new(l)), list_bt.clone());

    assert_eq!(number_of(&head(xs.clone())), 1.into());
    assert_eq!(number_of(&head(tail(xs.clone()))), 2.into());
    assert!(bool_of(&binop(BinOp::Eq, tail(tail(xs)), nil.clone())));

    // A recursive datatype really is recursive: nil is not a one-element
    // list.
    let one = cons(u8t(1), nil.clone());
    assert!(!bool_of(&binop(BinOp::Eq, one, nil)));
}

#[test]
fn options_carry_a_value_or_do_not() {
    let opt_bt = BaseType::Option(Box::new(u8_()));
    let none = at(Term::CnNone(u8_()), opt_bt.clone());
    let some = at(Term::CnSome(Box::new(u8t(5))), opt_bt.clone());
    let is_some = |o: IndexTerm| at(Term::IsSome(Box::new(o)), BaseType::Bool);
    let get = |o: IndexTerm| at(Term::GetOpt(Box::new(o)), u8_());

    assert!(bool_of(&is_some(some.clone())));
    assert!(!bool_of(&is_some(none.clone())));
    assert_eq!(number_of(&get(some)), 5.into());
    assert!(!bool_of(&binop(
        BinOp::Eq,
        none.clone(),
        at(Term::CnSome(Box::new(u8t(0))), opt_bt)
    )));
    // `none` at one element type is one value.
    assert!(bool_of(&binop(BinOp::Eq, none.clone(), none)));
}

#[test]
fn the_declaration_gap_is_reported_as_such() {
    // Datatypes, constructors and matches have known encodings; what is
    // missing is the table, and the error says so.
    let tag = named("tree", 40);
    let e = translation_error(&at(
        Term::Constructor(named("Leaf", 41), vec![]),
        BaseType::Datatype(tag.clone()),
    ));
    assert!(matches!(e, SmtError::UnknownDatatype { .. }), "{e:?}");
    assert!(e.to_string().contains("no datatype table"), "{e}");

    // `Apply` has left the declaration gap entirely: there is an arm, and
    // `Program` carries the table it reads. What is left is an ordinary
    // lookup, so the refusal is `UnknownStruct`-shaped — a table consulted
    // and a symbol missing from it — and the message says *declaration*
    // rather than *encoding*. A message still blaming a missing encoding
    // would send a reader to write one that is already there.
    //
    // `smt_functions.rs` is where the populated table is exercised.
    let e = translation_error(&at(
        Term::Apply(named("len", 42), vec![]),
        BaseType::Integer,
    ));
    assert!(
        matches!(e, SmtError::UnknownLogicalFunction { .. }),
        "{e:?}"
    );
    assert!(
        e.to_string()
            .contains("no declaration for logical function"),
        "{e}"
    );

    let scrutinee = var(1, BaseType::Datatype(tag));
    let e = translation_error(&at(
        Term::Match(Box::new(scrutinee), vec![]),
        BaseType::Integer,
    ));
    assert!(matches!(e, SmtError::UnknownDatatype { .. }), "{e:?}");

    // The base type alone is enough to refuse.
    assert!(matches!(
        translation_error(&var(1, BaseType::MemByte)),
        SmtError::UnsupportedBaseType(BaseType::MemByte)
    ));
}
