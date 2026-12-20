//! Declared algebraic datatypes: recursive sort declarations, constructors,
//! matches, and their use from a recursive logical function.

mod common;

use austen_darcy::smt::{Env, ModelValue, Program, SmtError};
use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, ConstructorDef, DatatypeDef, IndexTerm, Pattern, PatternKind, Sign,
    Sym, Term,
};
use common::{at, id, in_program, named, rec_def, sym, u32t, value_with_program};
use num_bigint::BigInt;

fn u32_() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 32)
}

fn u32_value(n: u64) -> ModelValue {
    ModelValue::Bits {
        sign: Sign::Unsigned,
        width: 32,
        unsigned: BigInt::from(n),
    }
}

struct IntList {
    tag: Sym,
    nil: Sym,
    cons: Sym,
    table: Vec<(Sym, DatatypeDef)>,
}

impl IntList {
    fn new() -> Self {
        let tag = named("IntList", 100);
        let nil = named("Nil", 101);
        let cons = named("Cons", 102);
        let declaration = DatatypeDef {
            name: tag.clone(),
            constructors: vec![
                ConstructorDef {
                    name: nil.clone(),
                    params: vec![],
                },
                ConstructorDef {
                    name: cons.clone(),
                    params: vec![
                        (id("head"), u32_()),
                        (id("tail"), BaseType::Datatype(tag.clone())),
                    ],
                },
            ],
        };
        IntList {
            tag: tag.clone(),
            nil,
            cons,
            table: vec![(tag, declaration)],
        }
    }

    fn bt(&self) -> BaseType {
        BaseType::Datatype(self.tag.clone())
    }

    fn nil(&self) -> IndexTerm {
        at(Term::Constructor(self.nil.clone(), vec![]), self.bt())
    }

    fn cons(&self, head: IndexTerm, tail: IndexTerm) -> IndexTerm {
        // Deliberately backwards: declaration order, not source spelling,
        // determines Z3 constructor argument order.
        at(
            Term::Constructor(
                self.cons.clone(),
                vec![(id("tail"), tail), (id("head"), head)],
            ),
            self.bt(),
        )
    }

    fn pattern(&self, pattern: PatternKind) -> Pattern {
        Pattern {
            pattern,
            bt: self.bt(),
        }
    }

    fn arms(&self, nil_value: IndexTerm, cons_value: IndexTerm) -> Vec<(Pattern, IndexTerm)> {
        vec![
            (
                self.pattern(PatternKind::Constructor(self.nil.clone(), vec![])),
                nil_value,
            ),
            (
                self.pattern(PatternKind::Constructor(
                    self.cons.clone(),
                    vec![
                        (
                            id("head"),
                            Pattern {
                                pattern: PatternKind::Sym(sym(110)),
                                bt: u32_(),
                            },
                        ),
                        (
                            id("tail"),
                            Pattern {
                                pattern: PatternKind::Wild,
                                bt: self.bt(),
                            },
                        ),
                    ],
                )),
                cons_value,
            ),
        ]
    }
}

#[test]
fn a_recursive_constructor_is_matched_and_bound_by_name() {
    let list = IntList::new();
    let value = list.cons(u32t(7), list.nil());
    let matched = at(
        Term::Match(
            Box::new(value),
            list.arms(u32t(0), IndexTerm::sym(sym(110), u32_())),
        ),
        u32_(),
    );

    assert_eq!(
        value_with_program(&matched, Program::new(&[]).and_datatypes(&list.table),)
            .expect("declared recursive datatype translates"),
        u32_value(7),
    );
}

#[test]
fn a_match_keeps_first_matching_arm_semantics() {
    let list = IntList::new();
    let matched = at(
        Term::Match(
            Box::new(list.nil()),
            vec![
                (list.pattern(PatternKind::Wild), u32t(1)),
                (
                    list.pattern(PatternKind::Constructor(list.nil.clone(), vec![])),
                    u32t(2),
                ),
            ],
        ),
        u32_(),
    );

    assert_eq!(
        value_with_program(&matched, Program::new(&[]).and_datatypes(&list.table),)
            .expect("match translates"),
        u32_value(1),
    );
}

#[test]
fn a_recursive_logical_function_matches_a_declared_datatype() {
    let list = IntList::new();
    let length = named("length", 120);
    let xs = sym(121);
    let tail = sym(122);
    let recursive = at(
        Term::Apply(
            length.clone(),
            vec![IndexTerm::sym(tail.clone(), list.bt())],
        ),
        u32_(),
    );
    let plus_one = at(
        Term::Binop(BinOp::Add, Box::new(u32t(1)), Box::new(recursive)),
        u32_(),
    );
    let body = at(
        Term::Match(
            Box::new(IndexTerm::sym(xs.clone(), list.bt())),
            vec![
                (
                    list.pattern(PatternKind::Constructor(list.nil.clone(), vec![])),
                    u32t(0),
                ),
                (
                    list.pattern(PatternKind::Constructor(
                        list.cons.clone(),
                        vec![
                            (
                                id("head"),
                                Pattern {
                                    pattern: PatternKind::Wild,
                                    bt: u32_(),
                                },
                            ),
                            (
                                id("tail"),
                                Pattern {
                                    pattern: PatternKind::Sym(tail),
                                    bt: list.bt(),
                                },
                            ),
                        ],
                    )),
                    plus_one,
                ),
            ],
        ),
        u32_(),
    );
    let functions = vec![rec_def(&length, vec![(xs, list.bt())], u32_(), body)];
    let call = at(
        Term::Apply(
            length,
            vec![list.cons(u32t(8), list.cons(u32t(9), list.nil()))],
        ),
        u32_(),
    );

    assert_eq!(
        value_with_program(
            &call,
            Program::new(&[])
                .and_functions(&functions)
                .and_datatypes(&list.table),
        )
        .expect("recursive datatype function translates"),
        u32_value(2),
    );
}

#[test]
fn a_partial_match_uses_cns_typed_default_fallback() {
    let list = IntList::new();
    let partial = at(
        Term::Match(
            Box::new(list.cons(u32t(1), list.nil())),
            vec![(
                list.pattern(PatternKind::Constructor(list.nil.clone(), vec![])),
                u32t(0),
            )],
        ),
        u32_(),
    );
    let eval_ctx: austen_lib::gen_dsl::GenModule = austen_lib::gen_dsl::GenModule {
        datatypes: list.table.clone(),
        ..austen_lib::gen_dsl::GenModule::default()
    };
    assert!(
        austen_lib::gen_dsl::eval_in(&partial, &austen_lib::gen_dsl::SymMap::new(), &eval_ctx)
            .is_none(),
        "the concrete evaluator declines when no pattern matches"
    );
    let default = at(Term::Const(Const::Unknown(u32_())), u32_());
    let equals_default = at(
        Term::Binop(BinOp::Eq, Box::new(partial), Box::new(default)),
        BaseType::Bool,
    );

    assert_eq!(
        value_with_program(
            &equals_default,
            Program::new(&[]).and_datatypes(&list.table),
        )
        .expect("CN's partial-match fallback translates"),
        ModelValue::Bool(true),
    );
}

#[test]
fn an_unconditional_arm_does_not_translate_unreachable_later_arms() {
    let list = IntList::new();
    let matched = at(
        Term::Match(
            Box::new(list.nil()),
            vec![
                (list.pattern(PatternKind::Wild), u32t(1)),
                (
                    list.pattern(PatternKind::Constructor(list.nil.clone(), vec![])),
                    IndexTerm::sym(sym(999), u32_()),
                ),
            ],
        ),
        u32_(),
    );

    assert_eq!(
        value_with_program(&matched, Program::new(&[]).and_datatypes(&list.table),)
            .expect("CN stops at an unconditional pattern"),
        u32_value(1),
    );
}

#[test]
fn complementary_nested_patterns_follow_cns_source_order_lowering() {
    let inner_tag = named("Inner", 160);
    let left = named("Left", 161);
    let right = named("Right", 162);
    let outer_tag = named("Outer", 163);
    let wrap = named("Wrap", 164);
    let table = vec![
        (
            inner_tag.clone(),
            DatatypeDef {
                name: inner_tag.clone(),
                constructors: vec![
                    ConstructorDef {
                        name: left.clone(),
                        params: vec![],
                    },
                    ConstructorDef {
                        name: right.clone(),
                        params: vec![],
                    },
                ],
            },
        ),
        (
            outer_tag.clone(),
            DatatypeDef {
                name: outer_tag.clone(),
                constructors: vec![ConstructorDef {
                    name: wrap.clone(),
                    params: vec![(id("value"), BaseType::Datatype(inner_tag.clone()))],
                }],
            },
        ),
    ];
    let inner_bt = BaseType::Datatype(inner_tag.clone());
    let outer_bt = BaseType::Datatype(outer_tag.clone());
    let right_value = at(Term::Constructor(right.clone(), vec![]), inner_bt.clone());
    let wrapped = at(
        Term::Constructor(wrap.clone(), vec![(id("value"), right_value)]),
        outer_bt.clone(),
    );
    let nested = |constructor: Sym| Pattern {
        pattern: PatternKind::Constructor(
            wrap.clone(),
            vec![(
                id("value"),
                Pattern {
                    pattern: PatternKind::Constructor(constructor, vec![]),
                    bt: inner_bt.clone(),
                },
            )],
        ),
        bt: outer_bt.clone(),
    };
    let matched = at(
        Term::Match(
            Box::new(wrapped),
            vec![(nested(left), u32t(1)), (nested(right), u32t(2))],
        ),
        u32_(),
    );

    assert_eq!(
        value_with_program(&matched, Program::new(&[]).and_datatypes(&table))
            .expect("nested constructor patterns translate"),
        u32_value(2),
    );
}

#[test]
fn an_empty_declared_datatype_is_a_structured_refusal_not_a_z3_panic() {
    let tag = named("Void", 130);
    let table = vec![(
        tag.clone(),
        DatatypeDef {
            name: tag.clone(),
            constructors: vec![],
        },
    )];
    let variable = IndexTerm::sym(sym(131), BaseType::Datatype(tag.clone()));

    assert!(matches!(
        in_program(Program::new(&[]).and_datatypes(&table), |tr, _| {
            tr.declare_all(&variable.free_vars_bts()).map(|_| ())
        }),
        Err(SmtError::EmptyDatatype { tag: found }) if found == tag
    ));
}

#[test]
fn non_well_founded_recursive_datatypes_are_refused_before_z3() {
    let loop_tag = named("Loop", 132);
    let next = named("Next", 133);
    let table = vec![(
        loop_tag.clone(),
        DatatypeDef {
            name: loop_tag.clone(),
            constructors: vec![ConstructorDef {
                name: next,
                params: vec![(id("next"), BaseType::Datatype(loop_tag.clone()))],
            }],
        },
    )];
    assert!(matches!(
        in_program(Program::new(&[]).and_datatypes(&table), |tr, _| tr
            .sort(&BaseType::Datatype(loop_tag.clone()))
            .map(|_| ())),
        Err(SmtError::NonWellFoundedDatatype { tag }) if tag == loop_tag
    ));
}

#[test]
fn non_well_founded_mutual_recursion_is_refused_before_z3() {
    let left = named("Left", 134);
    let right = named("Right", 135);
    let table = vec![
        (
            left.clone(),
            DatatypeDef {
                name: left.clone(),
                constructors: vec![ConstructorDef {
                    name: named("ToRight", 136),
                    params: vec![(id("right"), BaseType::Datatype(right.clone()))],
                }],
            },
        ),
        (
            right.clone(),
            DatatypeDef {
                name: right,
                constructors: vec![ConstructorDef {
                    name: named("ToLeft", 137),
                    params: vec![(id("left"), BaseType::Datatype(left.clone()))],
                }],
            },
        ),
    ];
    assert!(matches!(
        in_program(Program::new(&[]).and_datatypes(&table), |tr, _| tr
            .sort(&BaseType::Datatype(left))
            .map(|_| ())),
        Err(SmtError::NonWellFoundedDatatype { .. })
    ));
}

#[test]
fn grounded_mutually_recursive_datatypes_share_one_z3_group() {
    let left = named("GroundLeft", 170);
    let right = named("GroundRight", 171);
    let table = vec![
        (
            left.clone(),
            DatatypeDef {
                name: left.clone(),
                constructors: vec![ConstructorDef {
                    name: named("LeftStep", 173),
                    params: vec![(id("right"), BaseType::Datatype(right.clone()))],
                }],
            },
        ),
        (
            right.clone(),
            DatatypeDef {
                name: right.clone(),
                constructors: vec![
                    ConstructorDef {
                        name: named("RightEnd", 174),
                        params: vec![],
                    },
                    ConstructorDef {
                        name: named("RightStep", 175),
                        params: vec![(id("left"), BaseType::Datatype(left.clone()))],
                    },
                ],
            },
        ),
    ];
    in_program(Program::new(&[]).and_datatypes(&table), |tr, _| {
        tr.sort(&BaseType::Datatype(left))
            .expect("grounded mutual recursion translates");
        tr.sort(&BaseType::Datatype(right))
            .expect("the whole recursive group is cached");
    });
}

#[test]
fn recursion_through_a_synthesized_aggregate_is_refused() {
    let tag = named("Indirect", 180);
    let table = vec![(
        tag.clone(),
        DatatypeDef {
            name: tag.clone(),
            constructors: vec![
                ConstructorDef {
                    name: named("Stop", 181),
                    params: vec![],
                },
                ConstructorDef {
                    name: named("Wrap", 182),
                    params: vec![(
                        id("next"),
                        BaseType::Option(Box::new(BaseType::Datatype(tag.clone()))),
                    )],
                },
            ],
        },
    )];
    assert!(matches!(
        in_program(Program::new(&[]).and_datatypes(&table), |tr, _| tr
            .sort(&BaseType::Datatype(tag))
            .map(|_| ())),
        Err(SmtError::CyclicDeclaration(_))
    ));
}

#[test]
fn constructor_fields_are_checked_before_z3_application() {
    let list = IntList::new();
    let wrong = list.cons(
        at(
            Term::Const(austen_lib::gen_dsl::Const::Bits(
                (Sign::Unsigned, 8),
                7.into(),
            )),
            BaseType::Bits(Sign::Unsigned, 8),
        ),
        list.nil(),
    );
    assert!(matches!(
        in_program(Program::new(&[]).and_datatypes(&list.table), |tr, _| tr
            .term(&Env::Empty, &wrong)
            .map(|_| ())),
        Err(SmtError::TypeMismatch { .. })
    ));
}

#[test]
fn duplicate_constructor_and_member_names_are_refused_before_z3() {
    let tag = named("Bad", 140);
    let constructor = named("BadCon", 141);
    let duplicate_constructor = vec![(
        tag.clone(),
        DatatypeDef {
            name: tag.clone(),
            constructors: vec![
                ConstructorDef {
                    name: constructor.clone(),
                    params: vec![],
                },
                ConstructorDef {
                    name: constructor.clone(),
                    params: vec![],
                },
            ],
        },
    )];
    assert!(matches!(
        in_program(
            Program::new(&[]).and_datatypes(&duplicate_constructor),
            |tr, _| tr.sort(&BaseType::Datatype(tag.clone())).map(|_| ())
        ),
        Err(SmtError::DuplicateConstructor { .. })
    ));

    let duplicate_member = vec![(
        tag.clone(),
        DatatypeDef {
            name: tag.clone(),
            constructors: vec![ConstructorDef {
                name: constructor,
                params: vec![(id("x"), u32_()), (id("x"), u32_())],
            }],
        },
    )];
    assert!(matches!(
        in_program(
            Program::new(&[]).and_datatypes(&duplicate_member),
            |tr, _| tr.sort(&BaseType::Datatype(tag)).map(|_| ())
        ),
        Err(SmtError::DuplicateConstructorMember { .. })
    ));

    let tag = named("CrossCase", 142);
    let cross_constructor_member = vec![(
        tag.clone(),
        DatatypeDef {
            name: tag.clone(),
            constructors: vec![
                ConstructorDef {
                    name: named("First", 143),
                    params: vec![(id("shared"), u32_())],
                },
                ConstructorDef {
                    name: named("Second", 144),
                    params: vec![(id("shared"), u32_())],
                },
            ],
        },
    )];
    assert!(matches!(
        in_program(
            Program::new(&[]).and_datatypes(&cross_constructor_member),
            |tr, _| tr.sort(&BaseType::Datatype(tag)).map(|_| ())
        ),
        Err(SmtError::DuplicateConstructorMember { .. })
    ));
}

#[test]
fn a_match_result_must_have_its_enclosing_annotation() {
    let list = IntList::new();
    let mismatched = at(
        Term::Match(
            Box::new(list.nil()),
            vec![(list.pattern(PatternKind::Wild), u32t(0))],
        ),
        BaseType::Bool,
    );
    assert!(matches!(
        in_program(Program::new(&[]).and_datatypes(&list.table), |tr, _| tr
            .term(&Env::Empty, &mismatched)
            .map(|_| ())),
        Err(SmtError::TypeMismatch { .. })
    ));
}

#[test]
fn recursive_references_use_symbol_identity_not_cosmetic_spelling() {
    let canonical = named("Canonical", 150);
    let renamed_reference = named("RenamedReference", 150);
    let use_site = named("UseSite", 150);
    let end = named("End", 151);
    let step = named("Step", 152);
    let table = vec![(
        canonical.clone(),
        DatatypeDef {
            name: canonical,
            constructors: vec![
                ConstructorDef {
                    name: end,
                    params: vec![],
                },
                ConstructorDef {
                    name: step,
                    params: vec![(id("next"), BaseType::Datatype(renamed_reference))],
                },
            ],
        },
    )];
    in_program(Program::new(&[]).and_datatypes(&table), |tr, _| {
        tr.sort(&BaseType::Datatype(use_site))
            .expect("equal symbols share the canonical recursive declaration");
    });
}
