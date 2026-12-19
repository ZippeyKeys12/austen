//! Converting CN's canonical linked-list fixture from the specification
//! language, and checking the result against the definitions
//! `austen-wickham/tests/linked_list.rs` writes by hand.
//!
//! ```c
//! struct List { unsigned int value; struct List *next; };
//! predicate [rec] IntList ListSegment(pointer from, pointer to) {
//!   if (ptr_eq(from, to)) { return Nil {}; }
//!   else {
//!     take head = Owned<struct List>(from);
//!     take tail = ListSegment(head.next, to);
//!     return Cons { head: head.value, tail: tail };
//!   }
//! }
//! ```
//!
//! Two versions of it appear below. The first takes the same two documented
//! simplifications the hand-written fixture does — a unary predicate returning
//! the head pointer rather than a `Cons`/`Nil` datatype value — and its
//! conversion is asserted term for term. The second is the predicate as CN
//! actually writes it, and only converts: datatype values are outside the
//! evaluator, so it pins that limitation rather than papering over it.

use austen_lib::gen_dsl::passes::{InlineMode, PassOptions, PassProfile};
use austen_lib::gen_dsl::{
    BaseType, BinOp, GenDef, GenTerm, GenTermKind, Id, IndexTerm, IntegerBaseType, IntegerType,
    Label, LogicalConstraint, ScopeId, ScopeName, Sctype, Sign, StructDef, Sym, Term, Value, eval,
    eval_in,
};
use austen_lib::spec::{
    ArgType, CType, Clause, ConstructorDef, Conversion, ConvertError, DatatypeDef, Ensures, Field,
    FunctionSpec, Init, Lat, OBSERVED_STAGES, PackingFt, PredicateDef, Request, RequestName,
    SpecModule, TypeDef, transform, transform_observed, transform_observed_with_options,
    transform_with_options,
};

fn s(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn u32t() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 32)
}

fn list_tag() -> Sym {
    s("List", 40)
}

/// A minted scope identity by number — the tag is never compared, so the
/// expected terms name only the identity.
fn sid(num: u32) -> ScopeId {
    ScopeId { tag: None, num }
}

fn list_sym() -> Sym {
    s("IntList", 100)
}

/// A minted scope identity with its human-readable tag — equal to `sid` of
/// the same number, kept for the reader.
fn sid_tagged(tag: &str, num: u32) -> ScopeId {
    ScopeId {
        tag: Some(tag.into()),
        num,
    }
}

fn node_bt() -> BaseType {
    BaseType::Struct(list_tag())
}

// --- the sizing shell (CN stage 5, `size_generators`) ----------------------
//
// Minted in definition order from the shared supply, right after the
// boundary: the spec's global first, then the predicate's global and local.

fn u64t() -> BaseType {
    // The type the sizing pass declares its arguments at.
    austen_lib::gen_dsl::uintptr_bt()
}

fn spec_size() -> Sym {
    s("size", 202)
}

fn pred_size() -> Sym {
    s("size", 203)
}
/// The heap pass runs last over the production table, so its symbols follow
/// every other pass's — the spec generator's pair first, the predicate's
/// after it, in definition order.
fn spec_heap_base() -> Sym {
    s("heap_base", 210)
}
fn spec_heap_size() -> Sym {
    s("heap_size", 211)
}
fn pred_heap_base() -> Sym {
    s("heap_base", 212)
}
fn pred_heap_size() -> Sym {
    s("heap_size", 213)
}

fn pred_rec_size() -> Sym {
    s("rec_size", 204)
}

fn size_term(sym: &Sym) -> IndexTerm {
    IndexTerm::sym(sym.clone(), u64t())
}

/// `assert (0 < s); rest` — the entry assert every sized definition opens
/// with, on its governing size.
fn assert_size(sym: &Sym, rest: GenTerm) -> GenTerm {
    GenTerm::assert(
        LogicalConstraint::T(IndexTerm::lt(
            IndexTerm::num_lit(0.into(), &u64t()).unwrap(),
            size_term(sym),
        )),
        rest,
    )
}

/// `rec_size - 1` — the one recursive call in its branch spends one.
fn rec_size_minus_one() -> IndexTerm {
    IndexTerm {
        term: Term::Binop(
            BinOp::Sub,
            Box::new(size_term(&pred_rec_size())),
            Box::new(IndexTerm::num_lit(1.into(), &u64t()).unwrap()),
        ),
        bt: u64t(),
    }
}

/// The pointer the predicate is taken at.
fn p() -> Sym {
    s("p", 1)
}

// --- the specification-language input ------------------------------------

/// `struct List { unsigned int value; struct List *next; }`.
fn list_type() -> TypeDef {
    TypeDef {
        name: "List".into(),
        // Pinned so the converted table is reproducible.
        tag: Some(list_tag()),
        fields: vec![
            Field {
                name: "value".into(),
                ty: CType::Int {
                    bits: 32,
                    signed: false,
                },
            },
            Field {
                name: "next".into(),
                ty: CType::Pointer {
                    pointee: Box::new(CType::Named {
                        name: "List".into(),
                    }),
                },
            },
        ],
    }
}

/// `take H = Owned<struct List>(p); take tail = IntList(H.next); <rest>`
fn take_node_then_recurse(rest: PackingFt) -> PackingFt {
    let h = s("H", 4);
    let h_next = IndexTerm::struct_member(
        IndexTerm::sym(h.clone(), node_bt()),
        Id("next".into()),
        BaseType::Loc(None),
    );
    Lat::Resource(
        (
            h,
            (
                Request::P {
                    name: RequestName::Owned(Sctype::Struct(list_tag()), Init::Init),
                    pointer: IndexTerm::sym(p(), BaseType::Loc(None)),
                    iargs: vec![],
                },
                node_bt(),
            ),
        ),
        Box::new(Lat::Resource(
            (
                s("tail", 5),
                (
                    Request::P {
                        name: RequestName::PName(list_sym()),
                        pointer: h_next,
                        iargs: vec![],
                    },
                    BaseType::Loc(None),
                ),
            ),
            Box::new(rest),
        )),
    )
}

/// The predicate, with the fixture's two documented simplifications: unary,
/// and yielding the head pointer instead of a `Cons`/`Nil` value.
fn int_list_predicate() -> PredicateDef {
    let returns_p: PackingFt = Lat::I(IndexTerm::sym(p(), BaseType::Loc(None)));
    PredicateDef {
        name: list_sym(),
        pointer: p(),
        iargs: vec![],
        oarg: BaseType::Loc(None),
        clauses: Some(vec![
            Clause {
                guard: IndexTerm::eq(IndexTerm::sym(p(), BaseType::Loc(None)), IndexTerm::null()),
                packing_ft: returns_p.clone(),
            },
            Clause {
                guard: IndexTerm::boolean(true),
                packing_ft: take_node_then_recurse(returns_p),
            },
        ]),
    }
}

/// `void sum(struct List *xs)` with `requires take l = IntList(xs);`.
fn sum_spec() -> FunctionSpec {
    let xs = s("xs", 10);
    FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "sum".into(),
        params: vec![Field {
            name: "xs".into(),
            ty: CType::Pointer {
                pointee: Box::new(CType::Named {
                    name: "List".into(),
                }),
            },
        }],
        ret: CType::Void,
        internal: Some(ArgType::Computational(
            (xs.clone(), BaseType::Loc(None)),
            Box::new(ArgType::L(Lat::Resource(
                (
                    s("l", 11),
                    (
                        Request::P {
                            name: RequestName::PName(list_sym()),
                            pointer: IndexTerm::sym(xs, BaseType::Loc(None)),
                            iargs: vec![],
                        },
                        BaseType::Loc(None),
                    ),
                ),
                Box::new(Lat::I(())),
            ))),
        )),
        ensures: Ensures::assert_true(s("return", 200)),
    }
}

fn list_module() -> SpecModule {
    SpecModule {
        filename: String::new(),
        // Pinned so the symbols destructuring allocates are reproducible: the
        // The explicit return binder takes 200, the specification takes 201,
        // then the sizing and node-member binders follow.
        next_sym: Some(201),
        types: vec![list_type()],
        predicates: vec![int_list_predicate()],
        functions: vec![sum_spec()],
        ..SpecModule::default()
    }
}

/// The pointer [`option_module`] binds for its predicate. One author for the
/// number: a caller naming it as the clause result has to agree with what the
/// helper mints, and nothing in the signature says so.
fn option_pointer_sym() -> Sym {
    s("pointer", 301)
}

/// [`option_pointer_sym`] as a clause result — the common case, where the
/// predicate returns the pointer it was given.
fn option_pointer() -> IndexTerm {
    IndexTerm::sym(option_pointer_sym(), BaseType::Loc(None))
}

/// A tiny one-predicate module for exercising the whole-context stage-1
/// options through the specification front end. The specification ignores the
/// predicate's return, which also makes it the minimal return-pruning case.
fn option_module(
    iargs: Vec<(Sym, BaseType)>,
    actual_iargs: Vec<IndexTerm>,
    result: IndexTerm,
) -> SpecModule {
    let predicate = s("OptionPredicate", 300);
    let pointer = option_pointer_sym();
    let oarg = result.bt.clone();
    SpecModule {
        next_sym: Some(400),
        predicates: vec![PredicateDef {
            name: predicate.clone(),
            pointer,
            iargs,
            oarg: oarg.clone(),
            clauses: Some(vec![Clause {
                guard: IndexTerm::boolean(true),
                packing_ft: Lat::I(result),
            }]),
        }],
        functions: vec![FunctionSpec {
            generator: None,
            linkage: Default::default(),
            name: "exercise_option".into(),
            params: vec![],
            ret: CType::Void,
            internal: Some(ArgType::L(Lat::Resource(
                (
                    s("ignored", 302),
                    (
                        Request::P {
                            name: RequestName::PName(predicate),
                            pointer: IndexTerm::null(),
                            iargs: actual_iargs,
                        },
                        oarg,
                    ),
                ),
                Box::new(Lat::I(())),
            ))),
            ensures: Ensures::assert_true(s("return", 303)),
        }],
        ..SpecModule::default()
    }
}

fn option_predicate(conversion: &Conversion) -> &GenDef {
    conversion
        .wire
        .defs
        .iter()
        .find_map(|(_, def)| (!def.spec).then_some(def))
        .expect("the option fixture's predicate was converted")
}

// --- what the conversion should produce ----------------------------------

/// `struct List`'s layout, as `linked_list.rs` writes it.
fn expected_struct() -> StructDef {
    StructDef {
        members: vec![
            (
                Id("value".into()),
                Sctype::Integer(IntegerType::Unsigned(IntegerBaseType::Int)),
            ),
            (
                Id("next".into()),
                Sctype::Pointer(Box::new(Sctype::Struct(list_tag()))),
            ),
        ],
    }
}

/// ```text
/// IntList(p) = if (p == NULL) { return p }
///              else {
///                let* n = arbitrary<struct List *>();
///                let* v = arbitrary<u32>();
///                struct List p := struct List { value: v, next: n };
///                let* _ = scope else#1 {
///                  write_choice<struct List>(2, struct List { value: v, next: n });
///                  return void };
///                let* tail = scope else#1 {
///                  scope IntList#3 { IntList(n) } };
///                return p }
/// ```
fn expected_int_list_def() -> GenDef {
    // The boundary assigns every identity in pre-order from one supply: the
    // ite arms' scopes (#0, #1), the aggregate draw's one recorded write
    // (label 2), and the recursive call's scope (#3). Destructuring then
    // rewrites the draw into a producer-only recipe: one bare (unrecorded)
    // draw per member, rebuilt into the struct value recorded by the existing
    // write. Scope normalization keeps both draws direct, moves the assignment
    // out, and splits the retained `else#1` namespace into a Unit-valued write
    // fragment and the recursive-call fragment. Its fresh Unit binder is 207,
    // before destructuring's two producer-only member binders.
    let (next, value) = (s("flat", 208), s("flat", 209));
    let next_bt = BaseType::loc_to(Sctype::Struct(list_tag()));
    let node = IndexTerm::struct_(
        list_tag(),
        vec![
            (Id("value".into()), IndexTerm::sym(value.clone(), u32t())),
            (
                Id("next".into()),
                // `Surface.of_sct` on the declared `struct List *next`.
                IndexTerm::sym(next.clone(), next_bt.clone()),
            ),
        ],
    );
    // Bare member draws, last member outermost. The pointer member draws at
    // the pointer-to-node type its declared C type gives it, which is what
    // sizes a fresh node.
    let else_ = GenTerm::let_star(
        (next.clone(), GenTerm::arbitrary(next_bt)),
        GenTerm::let_star(
            (value, GenTerm::arbitrary(u32t())),
            GenTerm::asgn(
                IndexTerm::sym(p(), BaseType::Loc(None)),
                Sctype::Struct(list_tag()),
                node.clone(),
                GenTerm::let_star(
                    (
                        s("scope_write", 207),
                        GenTerm::scope(
                            sid_tagged("else", 1),
                            GenTerm::write_choice(
                                Label(2),
                                node,
                                GenTerm::return_(IndexTerm::unit()),
                            ),
                        ),
                    ),
                    GenTerm::let_star(
                        (
                            s("tail", 5),
                            GenTerm::scope(
                                sid_tagged("else", 1),
                                GenTerm::scope(
                                    sid_tagged("IntList", 3),
                                    GenTerm::call(
                                        list_sym(),
                                        vec![
                                            IndexTerm::sym(next, BaseType::Loc(None)),
                                            // The recursive edge: the global
                                            // passes through, the local spends.
                                            size_term(&pred_size()),
                                            rec_size_minus_one(),
                                            // The buffer does not shrink with
                                            // depth; it is one process fact.
                                            size_term(&pred_heap_base()),
                                            size_term(&pred_heap_size()),
                                        ],
                                        BaseType::Loc(None),
                                    ),
                                ),
                            ),
                        ),
                        GenTerm::return_(IndexTerm::sym(p(), BaseType::Loc(None))),
                    ),
                ),
            ),
        ),
    );
    GenDef {
        filename: String::new(),
        recursive: true,
        spec: false,
        name: list_sym(),
        iargs: vec![
            (p(), BaseType::Loc(None)),
            (pred_size(), u64t()),
            (pred_rec_size(), u64t()),
            (pred_heap_base(), u64t()),
            (pred_heap_size(), u64t()),
        ],
        oarg: BaseType::Loc(None),
        c_types: None,
        size_arg: Some(pred_size()),
        rec_size_arg: Some(pred_rec_size()),
        heap_base_arg: Some(pred_heap_base()),
        heap_size_arg: Some(pred_heap_size()),
        body: assert_size(
            &pred_rec_size(),
            GenTerm::ite(
                IndexTerm::eq(IndexTerm::sym(p(), BaseType::Loc(None)), IndexTerm::null()),
                GenTerm::return_(IndexTerm::sym(p(), BaseType::Loc(None))),
                else_,
            ),
        ),
    }
}

/// ```text
/// sum() = let* xs = arbitrary<struct List *>();
///         write_choice<struct List *>(0, xs);
///         let* l = IntList(xs);
///         return { xs: xs }
/// ```
fn expected_spec_def() -> GenDef {
    let xs = s("xs", 10);
    let record = IndexTerm::record(vec![(
        Id("xs".into()),
        IndexTerm::sym(xs.clone(), BaseType::Loc(None)),
    )])
    .unwrap();
    let oarg = record.bt.clone();
    GenDef {
        filename: String::new(),
        recursive: false,
        spec: true,
        name: s("sum", 201),
        iargs: vec![
            (spec_size(), u64t()),
            (spec_heap_base(), u64t()),
            (spec_heap_size(), u64t()),
        ],
        oarg,
        c_types: None,
        size_arg: Some(spec_size()),
        rec_size_arg: None,
        heap_base_arg: Some(spec_heap_base()),
        heap_size_arg: Some(spec_heap_size()),
        body: assert_size(
            &spec_size(),
            GenTerm::let_star(
                (
                    xs.clone(),
                    GenTerm::arbitrary(BaseType::loc_to(Sctype::Struct(list_tag()))),
                ),
                GenTerm::write_choice(
                    Label(0),
                    IndexTerm::sym(xs.clone(), BaseType::Loc(None)),
                    GenTerm::let_star(
                        (
                            s("l", 11),
                            GenTerm::scope(
                                sid(1),
                                GenTerm::call(
                                    list_sym(),
                                    vec![
                                        IndexTerm::sym(xs, BaseType::Loc(None)),
                                        // A cross-cycle call to a recursive
                                        // callee: its local resets to the
                                        // caller's global.
                                        size_term(&spec_size()),
                                        size_term(&spec_size()),
                                        size_term(&spec_heap_base()),
                                        size_term(&spec_heap_size()),
                                    ],
                                    BaseType::Loc(None),
                                ),
                            ),
                        ),
                        GenTerm::return_(record),
                    ),
                ),
            ),
        ),
    }
}

// --- the assertions -------------------------------------------------------

#[test]
fn the_specification_round_trips_through_json() {
    let module = list_module();
    let back = SpecModule::from_json(&module.to_json().expect("serialize")).expect("parse");
    assert_eq!(back, module);
}

#[test]
fn converting_list_segment_reproduces_the_hand_written_definitions() {
    let conversion = transform(&list_module(), PassProfile::NONE).expect("convert");
    let ctx = &conversion.production;

    assert_eq!(
        ctx.structs,
        vec![(list_tag(), expected_struct())],
        "the struct table comes from the module's named types"
    );
    assert_eq!(
        ctx.defs
            .iter()
            .map(|(sym, _)| sym.clone())
            .collect::<Vec<_>>(),
        vec![s("sum", 201), list_sym()],
        "specifications first, then the predicates they reach"
    );
    assert_eq!(ctx.defs[0].1, expected_spec_def());
    assert_eq!(ctx.defs[1].1, expected_int_list_def());
}

#[test]
fn conversion_observes_the_complete_wire_before_production() {
    let module = list_module();
    let mut wire = Vec::new();
    let mut stage_order = Vec::new();
    let conversion = transform_observed(&module, PassProfile::NONE, &mut |stage, name, def| {
        stage_order.push(stage);
        if stage == "wire" {
            wire.push((name.clone(), def.clone()));
        }
    })
    .expect("convert");

    assert_eq!(
        conversion.wire.defs, wire,
        "the wire log includes exactly the definitions used for replay"
    );
    let wire_slot = OBSERVED_STAGES
        .iter()
        .position(|stage| *stage == "wire")
        .expect("the wire is an observed stage");
    let fork = OBSERVED_STAGES[wire_slot + 1];
    let last_wire = stage_order
        .iter()
        .rposition(|stage| *stage == "wire")
        .expect("the wire was observed");
    let first_production = stage_order
        .iter()
        .position(|stage| *stage == fork)
        .expect("the production fork was observed");
    assert!(
        last_wire < first_production,
        "every definition must be frozen before a production-only pass can advance the shared symbol supply"
    );
    assert_ne!(
        conversion.wire.defs, conversion.production.defs,
        "later production passes must not leak into the wire context"
    );
    assert_eq!(conversion.wire.structs, conversion.production.structs);
    assert_eq!(conversion.wire.functions, conversion.production.functions);
    assert_eq!(conversion.wire.datatypes, conversion.production.datatypes);
    assert_eq!(
        conversion
            .wire
            .defs
            .iter()
            .map(|(name, _)| name)
            .collect::<Vec<_>>(),
        conversion
            .production
            .defs
            .iter()
            .map(|(name, _)| name)
            .collect::<Vec<_>>(),
        "both contexts carry the specification and every reached callee"
    );
    for (name, def) in &conversion.wire.defs {
        assert!(
            def.well_scoped().is_ok(),
            "wire definition {name:?} is independently one-shot well-scoped"
        );
    }
    for (name, def) in &conversion.production.defs {
        assert!(
            def.well_scoped_reopenable().is_ok(),
            "production definition {name:?} is independently reopenable-well-scoped"
        );
    }
}

#[test]
fn product_argument_destruction_flattens_signatures_before_the_wire_boundary() {
    let pair = s("pair", 303);
    let pair_bt = BaseType::Record(vec![(Id("a".into()), u32t()), (Id("b".into()), u32t())]);
    let result = IndexTerm {
        term: Term::RecordMember(
            Box::new(IndexTerm::sym(pair.clone(), pair_bt.clone())),
            Id("a".into()),
        ),
        bt: u32t(),
    };
    let actual = IndexTerm::record(vec![
        (
            Id("a".into()),
            IndexTerm::num_lit(1.into(), &u32t()).unwrap(),
        ),
        (
            Id("b".into()),
            IndexTerm::num_lit(2.into(), &u32t()).unwrap(),
        ),
    ])
    .unwrap();
    let module = option_module(vec![(pair, pair_bt)], vec![actual], result);

    let default = transform(&module, PassProfile::NONE).expect("default conversion");
    let flattened = transform_with_options(
        &module,
        PassProfile::NONE,
        PassOptions {
            experimental_product_arg_destruction: true,
            ..PassOptions::NONE
        },
    )
    .expect("conversion with product argument destruction");

    assert_eq!(option_predicate(&default).iargs.len(), 3);
    assert!(
        option_predicate(&default)
            .iargs
            .iter()
            .any(|(_, bt)| matches!(bt, BaseType::Record(_)))
    );
    assert_eq!(option_predicate(&flattened).iargs.len(), 4);
    assert!(
        option_predicate(&flattened)
            .iargs
            .iter()
            .all(|(_, bt)| !matches!(bt, BaseType::Record(_)))
    );
    assert_ne!(default.wire, flattened.wire);
}

#[test]
fn argument_pruning_removes_an_unused_formal_and_its_actual_before_sizing() {
    let unused = s("unused", 303);
    let module = option_module(
        vec![(unused, u32t())],
        vec![IndexTerm::num_lit(7.into(), &u32t()).unwrap()],
        option_pointer(),
    );

    let default = transform(&module, PassProfile::NONE).expect("default conversion");
    let pruned = transform_with_options(
        &module,
        PassProfile::NONE,
        PassOptions {
            experimental_arg_pruning: true,
            ..PassOptions::NONE
        },
    )
    .expect("conversion with argument pruning");

    assert_eq!(option_predicate(&default).iargs.len(), 3);
    assert_eq!(option_predicate(&pruned).iargs.len(), 2);
    assert_ne!(default.wire, pruned.wire);
}

#[test]
fn return_pruning_retargets_the_wire_call_to_a_unit_variant() {
    let module = option_module(vec![], vec![], option_pointer());

    let default = transform(&module, PassProfile::NONE).expect("default conversion");
    let pruned = transform_with_options(
        &module,
        PassProfile::NONE,
        PassOptions {
            experimental_return_pruning: true,
            ..PassOptions::NONE
        },
    )
    .expect("conversion with return pruning");

    assert_eq!(option_predicate(&pruned).oarg, BaseType::Unit);
    assert!(
        option_predicate(&pruned)
            .name
            .name
            .as_deref()
            .is_some_and(|name| name.starts_with("OptionPredicate_pruned"))
    );
    assert_ne!(default.wire, pruned.wire);
}

#[test]
fn unfolding_and_inlining_change_only_the_production_reading() {
    let module = list_module();
    let default = transform(&module, PassProfile::NONE).expect("default conversion");
    let explicit_identity = transform_with_options(
        &module,
        PassProfile::NONE,
        PassOptions {
            max_unfolds: Some(0),
            ..PassOptions::NONE
        },
    )
    .expect("zero unfolds");
    assert_eq!(explicit_identity, default);

    let unfold_options = PassOptions {
        max_unfolds: Some(1),
        ..PassOptions::NONE
    };
    let unfolded = transform_with_options(&module, PassProfile::NONE, unfold_options)
        .expect("conversion with unfolding");
    assert_eq!(unfolded.wire, default.wire);
    assert_ne!(unfolded.production, default.production);

    let inline_module = option_module(vec![], vec![], option_pointer());
    let inline_default = transform(&inline_module, PassProfile::NONE).expect("default conversion");
    let inline_options = PassOptions {
        inline: InlineMode::NonRecursive,
        ..PassOptions::NONE
    };
    let inlined = transform_with_options(&inline_module, PassProfile::NONE, inline_options)
        .expect("conversion with inlining");
    assert_eq!(inlined.wire, inline_default.wire);
    assert_ne!(inlined.production, inline_default.production);
}

#[test]
fn active_inlining_runs_its_own_simplification_before_fusion() {
    let module = option_module(vec![], vec![], option_pointer());
    let mut spec_stages = Vec::new();
    let mut inline_body = None;
    let mut simplified_body = None;
    transform_observed_with_options(
        &module,
        PassProfile::NONE,
        PassOptions {
            inline: InlineMode::NonRecursive,
            ..PassOptions::NONE
        },
        &mut |stage, _, def| {
            if def.spec {
                spec_stages.push(stage);
                match stage {
                    "inline_gen" => inline_body = Some(def.body.clone()),
                    "simplify_post_inline" => simplified_body = Some(def.body.clone()),
                    _ => {}
                }
            }
        },
    )
    .expect("conversion with inlining");

    assert_eq!(spec_stages, OBSERVED_STAGES);
    assert_ne!(
        inline_body.expect("inline stage was observed"),
        simplified_body.expect("post-inline simplify stage was observed")
    );
}

#[test]
fn the_generator_module_retains_the_specification_and_its_callees() {
    let conversion = transform(&list_module(), PassProfile::NONE).expect("convert");
    let function = conversion
        .functions
        .iter()
        .find(|function| function.name == "sum")
        .expect("find sum");
    assert_eq!(
        conversion
            .production
            .function_generator(&function.generator)
            .expect("sum has a function generator"),
        &expected_spec_def()
    );
    assert_eq!(
        conversion.production.generator(&list_sym()),
        Some(&expected_int_list_def())
    );
    assert_eq!(
        conversion.production.structs,
        vec![(list_tag(), expected_struct())]
    );
}

/// `fixtures/specs/list.json` is the same specification as [`list_module`],
/// written as JSON and naming the C function it was written for: a campaign
/// reads its generator from a specification, not from a transcribed `GenDef`.
#[test]
fn the_list_fixture_specification_converts_to_the_same_definitions() {
    let module = SpecModule::from_json(include_str!("../../../fixtures/specs/list.json"))
        .expect("parse fixture");

    let conversion = transform(&module, PassProfile::NONE).expect("convert");
    let function = conversion
        .functions
        .iter()
        .find(|function| function.name == "lboom")
        .expect("find lboom");
    let generator = conversion
        .production
        .function_generator(&function.generator)
        .expect("lboom has a function generator");
    // The specification is `sum`'s, modulo the function's name and the name
    // its parameter carries in the C source.
    let arg = s("p", 10);
    let record = IndexTerm::record(vec![(
        Id("p".into()),
        IndexTerm::sym(arg.clone(), BaseType::Loc(None)),
    )])
    .unwrap();
    assert_eq!(
        generator,
        &GenDef {
            name: s("lboom", 201),
            oarg: record.bt.clone(),
            body: assert_size(
                &spec_size(),
                GenTerm::let_star(
                    (
                        arg.clone(),
                        GenTerm::arbitrary(BaseType::loc_to(Sctype::Struct(list_tag()))),
                    ),
                    GenTerm::write_choice(
                        Label(0),
                        IndexTerm::sym(arg.clone(), BaseType::Loc(None)),
                        GenTerm::let_star(
                            (
                                s("l", 11),
                                GenTerm::scope(
                                    sid(1),
                                    GenTerm::call(
                                        list_sym(),
                                        vec![
                                            IndexTerm::sym(arg, BaseType::Loc(None)),
                                            size_term(&spec_size()),
                                            size_term(&spec_size()),
                                            size_term(&spec_heap_base()),
                                            size_term(&spec_heap_size()),
                                        ],
                                        BaseType::Loc(None),
                                    ),
                                ),
                            ),
                            GenTerm::return_(record),
                        ),
                    ),
                ),
            ),
            ..expected_spec_def()
        }
    );
    assert_eq!(
        conversion.production.generator(&list_sym()),
        Some(&expected_int_list_def())
    );
    assert_eq!(
        conversion.production.structs,
        vec![(list_tag(), expected_struct())]
    );
}

#[test]
fn source_control_structure_is_materialized_as_explicit_scopes() {
    // These are the frozen tree addresses: both branch arms exist even when
    // empty, and each call has its own minted child scope. Identity is the
    // minted number; the tag carries the human-readable name asserted here.
    let conversion = transform(&list_module(), PassProfile::NONE).expect("convert");
    let ctx = &conversion.wire;
    fn scope_names(term: &GenTerm, out: &mut Vec<String>) {
        match &term.term {
            GenTermKind::Scope { name, body } => {
                if let ScopeName::Sid(sid) = name {
                    out.push(format!("{sid}"));
                }
                scope_names(body, out);
            }
            GenTermKind::LetStar { value, rest, .. } => {
                scope_names(value, out);
                scope_names(rest, out);
            }
            GenTermKind::Asgn { rest, .. } | GenTermKind::Assert { rest, .. } => {
                scope_names(rest, out)
            }
            GenTermKind::WriteChoice { rest, .. } => scope_names(rest, out),
            GenTermKind::Ite { then_, else_, .. } => {
                scope_names(then_, out);
                scope_names(else_, out);
            }
            GenTermKind::Map { body, .. } => scope_names(body, out),
            GenTermKind::Arbitrary | GenTermKind::Return(_) | GenTermKind::Call { .. } => {}
        }
    }
    let mut spec = Vec::new();
    scope_names(&ctx.defs[0].1.body, &mut spec);
    assert_eq!(spec, ["IntList#1"]);
    let mut predicate = Vec::new();
    scope_names(&ctx.defs[1].1.body, &mut predicate);
    assert_eq!(predicate, ["then#0", "else#1", "IntList#3"]);
}

#[test]
fn recursion_is_detected_from_the_clause_bodies() {
    let conversion = transform(&list_module(), PassProfile::NONE).expect("convert");
    let ctx = &conversion.production;
    let (_, pred) = ctx
        .defs
        .iter()
        .find(|(sym, _)| *sym == list_sym())
        .expect("the predicate was converted");
    assert!(pred.recursive, "IntList takes IntList");
    assert!(!pred.spec, "a predicate is not a specification");
    let (_, spec) = &ctx.defs[0];
    assert!(spec.spec);
    assert!(!spec.recursive);
}

#[test]
fn a_missing_predicate_is_reported_rather_than_invented() {
    let mut module = list_module();
    module.predicates.clear();
    assert_eq!(
        transform(&module, PassProfile::NONE),
        Err(ConvertError::UnknownPredicate { name: list_sym() })
    );
}

#[test]
fn an_uninterpreted_predicate_is_reported() {
    let mut module = list_module();
    module.predicates[0].clauses = None;
    assert_eq!(
        transform(&module, PassProfile::NONE),
        Err(ConvertError::UninterpretedPredicate { name: list_sym() })
    );
}

#[test]
fn the_last_clause_must_be_unguarded() {
    let mut module = list_module();
    let clauses = module.predicates[0].clauses.as_mut().unwrap();
    clauses[1].guard = IndexTerm::eq(IndexTerm::sym(p(), BaseType::Loc(None)), IndexTerm::null());
    assert_eq!(
        transform(&module, PassProfile::NONE),
        Err(ConvertError::GuardedLastClause { name: list_sym() })
    );
}

/// CN's predicate as actually written: binary, and returning a `Cons`/`Nil`
/// datatype value. It converts, the declaration table travels with the
/// context, and the constructor it returns evaluates against that table —
/// and *only* against it, which is why the fixture above still simplifies:
/// a scalar return needs no declaration at all.
#[test]
fn the_datatype_valued_predicate_converts_and_evaluates_against_the_table() {
    let (from, to, list_dt) = (s("from", 1), s("to", 2), s("IntListT", 60));
    let nil = IndexTerm {
        term: Term::Constructor(s("Nil", 61), vec![]),
        bt: BaseType::Datatype(list_dt.clone()),
    };
    let cons = IndexTerm {
        term: Term::Constructor(
            s("Cons", 62),
            vec![(
                Id("tail".into()),
                IndexTerm::sym(s("tail", 5), BaseType::Datatype(list_dt.clone())),
            )],
        ),
        bt: BaseType::Datatype(list_dt.clone()),
    };
    let h = s("head", 4);
    let take_and_recurse: PackingFt = Lat::Resource(
        (
            h.clone(),
            (
                Request::P {
                    name: RequestName::Owned(Sctype::Struct(list_tag()), Init::Init),
                    pointer: IndexTerm::sym(from.clone(), BaseType::Loc(None)),
                    iargs: vec![],
                },
                node_bt(),
            ),
        ),
        Box::new(Lat::Resource(
            (
                s("tail", 5),
                (
                    Request::P {
                        name: RequestName::PName(list_sym()),
                        pointer: IndexTerm::struct_member(
                            IndexTerm::sym(h, node_bt()),
                            Id("next".into()),
                            BaseType::Loc(None),
                        ),
                        iargs: vec![IndexTerm::sym(to.clone(), BaseType::Loc(None))],
                    },
                    BaseType::Datatype(list_dt.clone()),
                ),
            ),
            Box::new(Lat::I(cons)),
        )),
    );
    let module = SpecModule {
        next_sym: Some(300),
        types: vec![list_type()],
        predicates: vec![PredicateDef {
            name: list_sym(),
            pointer: from.clone(),
            iargs: vec![(to.clone(), BaseType::Loc(None))],
            oarg: BaseType::Datatype(list_dt),
            clauses: Some(vec![
                Clause {
                    guard: IndexTerm::eq(
                        IndexTerm::sym(from.clone(), BaseType::Loc(None)),
                        IndexTerm::sym(to, BaseType::Loc(None)),
                    ),
                    packing_ft: Lat::I(nil.clone()),
                },
                Clause {
                    guard: IndexTerm::boolean(true),
                    packing_ft: take_and_recurse,
                },
            ]),
        }],
        datatypes: vec![DatatypeDef {
            name: s("IntListT", 60),
            constructors: vec![
                ConstructorDef {
                    name: s("Nil", 61),
                    params: vec![],
                },
                ConstructorDef {
                    name: s("Cons", 62),
                    params: vec![(Id("tail".into()), BaseType::Datatype(s("IntListT", 60)))],
                },
            ],
        }],
        functions: vec![],
        filename: String::new(),
        ..SpecModule::default()
    };

    // Nothing references it, so ask for the predicate's generator directly by
    // converting a module whose specification takes it.
    let mut module = module;
    module.functions = vec![FunctionSpec {
        generator: None,
        linkage: Default::default(),
        name: "walk".into(),
        params: vec![],
        ret: CType::Void,
        internal: Some(ArgType::L(Lat::Resource(
            (
                s("l", 11),
                (
                    Request::P {
                        name: RequestName::PName(list_sym()),
                        pointer: IndexTerm::null(),
                        iargs: vec![IndexTerm::null()],
                    },
                    BaseType::Datatype(s("IntListT", 60)),
                ),
            ),
            Box::new(Lat::I(())),
        ))),
        ensures: Ensures::assert_true(s("return", 12)),
    }];

    let conversion =
        transform(&module, PassProfile::NONE).expect("the datatype predicate converts");
    assert_eq!(conversion.wire.datatypes, conversion.production.datatypes);
    let ctx = &conversion.production;
    let (_, pred) = ctx
        .defs
        .iter()
        .find(|(sym, _)| *sym == list_sym())
        .expect("converted");
    // The pointer argument is the predicate's, the second is a declared
    // iarg, the sizing pass appends its global and (the predicate is
    // recursive) local size arguments after them, and the heap pass appends
    // the allocation buffer's bounds last.
    assert_eq!(pred.iargs.len(), 6);
    assert_eq!(
        pred.iargs[2..]
            .iter()
            .map(|(s, _)| s.name.as_deref())
            .collect::<Vec<_>>(),
        [
            Some("size"),
            Some("rec_size"),
            Some("heap_base"),
            Some("heap_size")
        ]
    );
    assert!(pred.recursive);

    // The declaration travels: what the specification declared, the
    // converted context carries, and the constructor the predicate returns
    // evaluates against it — declaration-resolved, so it declines under the
    // table-less entry point exactly as it did before the table existed.
    assert_eq!(ctx.datatypes.len(), 1);
    assert!(matches!(
        eval_in(&nil, &austen_lib::gen_dsl::SymMap::new(), ctx),
        Some(Value::Constructor { .. })
    ));
    assert_eq!(
        eval(&nil, &austen_lib::gen_dsl::SymMap::new()),
        None,
        "no table, no constructors — the table-less concrete entry point's context"
    );
}
