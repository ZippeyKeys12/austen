use std::collections::BTreeSet;

use austen_lib::spec::{
    ArgType, BaseType, BinOp, BranchCoverage, CType, Clause, DiagnosticCode, Ensures, Evidence,
    Field, FunctionBody, FunctionSpec, GlobalLinkage, GlobalSpec, Id, IndexTerm, Init, Lat,
    LimitationCode, LogicalConstraint, LogicalFunctionDef, Pattern, PatternKind, PredicateDef,
    RelationKind, Request, RequestName, SanityOptions, SanityReport, Sctype, Sign, SpecModule,
    SubjectKind, SubjectSummary, Sym, Term, UnOp, analyze_module,
};

fn sym(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn id(name: &str) -> Id {
    Id(name.into())
}

fn i32_bt() -> BaseType {
    BaseType::Bits(Sign::Signed, 32)
}

fn u32_bt() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 32)
}

fn loc_bt() -> BaseType {
    BaseType::Loc(None)
}

fn i32_ct() -> CType {
    CType::Int {
        bits: 32,
        signed: true,
    }
}

fn pointer_ct() -> CType {
    CType::Pointer {
        pointee: Box::new(i32_ct()),
    }
}

fn ctype_for(bt: &BaseType) -> CType {
    match bt {
        BaseType::Loc(_) => pointer_ct(),
        BaseType::Bool => CType::Bool,
        BaseType::Record(_) | BaseType::Struct(_) => CType::Named {
            name: "logical_record".into(),
        },
        _ => i32_ct(),
    }
}

fn var(sym: &Sym, bt: &BaseType) -> IndexTerm {
    IndexTerm::sym(sym.clone(), bt.clone())
}

fn zero(bt: &BaseType) -> IndexTerm {
    IndexTerm::num_lit(0.into(), bt).expect("test scalar type accepts zero")
}

fn one(bt: &BaseType) -> IndexTerm {
    IndexTerm::num_lit(1.into(), bt).expect("test scalar type accepts one")
}

fn positive(term: IndexTerm) -> IndexTerm {
    let bt = term.bt.clone();
    IndexTerm::lt(zero(&bt), term)
}

fn record_member(base: IndexTerm, name: &str, bt: BaseType) -> IndexTerm {
    IndexTerm {
        term: Term::RecordMember(Box::new(base), id(name)),
        bt,
    }
}

fn ite(guard: IndexTerm, then_: IndexTerm, else_: IndexTerm) -> IndexTerm {
    IndexTerm {
        term: Term::Ite(Box::new(guard), Box::new(then_), Box::new(else_)),
        bt: BaseType::Bool,
    }
}

fn constraint(term: IndexTerm) -> Lat<()> {
    Lat::Constraint(LogicalConstraint::T(term), Box::new(Lat::I(())))
}

fn specified_function(
    name: &str,
    args: Vec<(Sym, BaseType)>,
    pre: Lat<()>,
    ret: CType,
    return_var: Sym,
    return_bt: BaseType,
    post: Lat<()>,
) -> FunctionSpec {
    let params = args
        .iter()
        .map(|(arg, bt)| Field {
            name: arg
                .name
                .as_deref()
                .map_or_else(|| format!("arg_{}", arg.num), str::to_owned),
            ty: ctype_for(bt),
        })
        .collect();
    let internal = args.into_iter().rev().fold(ArgType::L(pre), |rest, arg| {
        ArgType::Computational(arg, Box::new(rest))
    });
    FunctionSpec {
        generator: None,
        name: name.into(),
        linkage: Default::default(),
        params,
        ret,
        internal: Some(internal),
        ensures: Ensures {
            var: (return_var, return_bt),
            body: post,
        },
    }
}

fn report(functions: Vec<FunctionSpec>) -> SanityReport {
    analyze_module(
        &SpecModule {
            functions,
            ..SpecModule::default()
        },
        &SanityOptions::default(),
    )
}

fn function<'a>(report: &'a SanityReport, name: &str) -> &'a austen_lib::spec::FunctionSummary {
    report
        .functions
        .iter()
        .find(|summary| summary.function == name)
        .unwrap_or_else(|| panic!("missing summary for {name}"))
}

fn subject<'a>(
    report: &'a SanityReport,
    function_name: &str,
    kind: SubjectKind,
    symbol: u64,
    projection: &[&str],
) -> &'a SubjectSummary {
    function(report, function_name)
        .subjects
        .iter()
        .find(|summary| {
            summary.subject.kind == kind
                && summary.subject.symbol == Some(symbol)
                && summary
                    .subject
                    .projection
                    .iter()
                    .map(String::as_str)
                    .eq(projection.iter().copied())
        })
        .unwrap_or_else(|| {
            panic!("missing {kind:?} symbol {symbol} projection {projection:?} in {function_name}")
        })
}

fn has_diagnostic(report: &SanityReport, function_name: &str, code: DiagnosticCode) -> bool {
    report
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.function == function_name && diagnostic.code == code)
}

fn owned(pointer: IndexTerm, init: Init) -> Request {
    Request::P {
        name: RequestName::Owned(
            Sctype::Integer(austen_lib::spec::IntegerType::Signed(
                austen_lib::spec::IntegerBaseType::Int,
            )),
            init,
        ),
        pointer,
        iargs: Vec::new(),
    }
}

#[test]
fn trivial_postconditions_take_precedence_and_void_has_no_return_subject() {
    let nonvoid_return = sym("result", 10);
    let void_return = sym("synthetic_unit", 11);
    let nonvoid = specified_function(
        "nonvoid_trivial",
        Vec::new(),
        Lat::I(()),
        i32_ct(),
        nonvoid_return.clone(),
        BaseType::Unit,
        constraint(IndexTerm::boolean(true)),
    );
    let void = specified_function(
        "void_trivial",
        Vec::new(),
        Lat::I(()),
        CType::Void,
        void_return,
        BaseType::Unit,
        Lat::I(()),
    );

    let report = report(vec![nonvoid, void]);

    assert!(has_diagnostic(
        &report,
        "nonvoid_trivial",
        DiagnosticCode::TrivialPostcondition
    ));
    assert!(!has_diagnostic(
        &report,
        "nonvoid_trivial",
        DiagnosticCode::ReturnUnmentioned
    ));
    assert_eq!(
        subject(
            &report,
            "nonvoid_trivial",
            SubjectKind::ReturnValue,
            nonvoid_return.num,
            &[],
        )
        .value_constraint,
        Evidence::NoEvidence
    );

    assert!(has_diagnostic(
        &report,
        "void_trivial",
        DiagnosticCode::TrivialPostcondition
    ));
    assert!(!has_diagnostic(
        &report,
        "void_trivial",
        DiagnosticCode::ReturnUnmentioned
    ));
    assert!(
        function(&report, "void_trivial")
            .subjects
            .iter()
            .all(|summary| summary.subject.kind != SubjectKind::ReturnValue)
    );
}

#[test]
fn conditions_are_analyzed_atom_by_atom_and_constants_still_constrain_outputs() {
    let bt = i32_bt();
    let x = sym("x", 20);
    let related_result = sym("result", 21);
    let separate_result = sym("result", 22);
    let constant_result = sym("result", 23);

    let related = specified_function(
        "related",
        vec![(x.clone(), bt.clone())],
        Lat::I(()),
        i32_ct(),
        related_result.clone(),
        bt.clone(),
        constraint(IndexTerm::eq(var(&related_result, &bt), var(&x, &bt))),
    );
    let separate = specified_function(
        "separate",
        vec![(x.clone(), bt.clone())],
        Lat::I(()),
        i32_ct(),
        separate_result.clone(),
        bt.clone(),
        constraint(IndexTerm::and2(
            positive(var(&separate_result, &bt)),
            positive(var(&x, &bt)),
        )),
    );
    let constant = specified_function(
        "constant",
        vec![(x.clone(), bt.clone())],
        Lat::I(()),
        i32_ct(),
        constant_result.clone(),
        bt.clone(),
        constraint(IndexTerm::eq(var(&constant_result, &bt), zero(&bt))),
    );

    let report = report(vec![related, separate, constant]);

    let related_summary = function(&report, "related");
    assert_eq!(
        subject(
            &report,
            "related",
            SubjectKind::ReturnValue,
            related_result.num,
            &[],
        )
        .value_constraint,
        Evidence::Observed
    );
    assert!(related_summary.relations.iter().any(|relation| {
        relation.output.symbol == Some(related_result.num)
            && relation.input.symbol == Some(x.num)
            && relation.kind == RelationKind::Value
            && relation.coverage == BranchCoverage::EveryPath
    }));

    assert_eq!(
        subject(
            &report,
            "separate",
            SubjectKind::ReturnValue,
            separate_result.num,
            &[],
        )
        .value_constraint,
        Evidence::Observed
    );
    assert!(function(&report, "separate").relations.is_empty());
    assert!(has_diagnostic(
        &report,
        "separate",
        DiagnosticCode::NoInputOutputRelation
    ));

    assert_eq!(
        subject(
            &report,
            "constant",
            SubjectKind::ReturnValue,
            constant_result.num,
            &[],
        )
        .value_constraint,
        Evidence::Observed
    );
    assert!(function(&report, "constant").relations.is_empty());
    assert!(!has_diagnostic(
        &report,
        "constant",
        DiagnosticCode::ReturnUnmentioned
    ));
}

#[test]
fn aliases_only_count_when_a_condition_consumes_them() {
    let bt = i32_bt();
    let x = sym("x", 30);
    let dead_result = sym("result", 31);
    let dead_alias = sym("alias", 32);
    let used_result = sym("result", 33);
    let used_alias = sym("alias", 34);

    let dead = specified_function(
        "dead_alias",
        vec![(x.clone(), bt.clone())],
        Lat::I(()),
        i32_ct(),
        dead_result.clone(),
        bt.clone(),
        Lat::Define((dead_alias, var(&dead_result, &bt)), Box::new(Lat::I(()))),
    );
    let used = specified_function(
        "used_alias",
        vec![(x.clone(), bt.clone())],
        Lat::I(()),
        i32_ct(),
        used_result.clone(),
        bt.clone(),
        Lat::Define(
            (used_alias.clone(), var(&used_result, &bt)),
            Box::new(constraint(IndexTerm::eq(
                var(&used_alias, &bt),
                var(&x, &bt),
            ))),
        ),
    );

    let report = report(vec![dead, used]);

    assert_eq!(
        subject(
            &report,
            "dead_alias",
            SubjectKind::ReturnValue,
            dead_result.num,
            &[],
        )
        .value_constraint,
        Evidence::NoEvidence
    );
    assert!(has_diagnostic(
        &report,
        "dead_alias",
        DiagnosticCode::ReturnUnmentioned
    ));

    assert_eq!(
        subject(
            &report,
            "used_alias",
            SubjectKind::ReturnValue,
            used_result.num,
            &[],
        )
        .value_constraint,
        Evidence::Observed
    );
    assert!(
        function(&report, "used_alias")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(used_result.num)
                    && relation.input.symbol == Some(x.num)
                    && relation.kind == RelationKind::Value
            })
    );
}

#[test]
fn aggregate_fields_remain_distinct_but_whole_equality_covers_each_field() {
    let scalar = i32_bt();
    let record = BaseType::Record(vec![(id("a"), scalar.clone()), (id("b"), scalar.clone())]);
    let x = sym("x", 40);
    let partial_result = sym("result", 41);
    let whole_result = sym("result", 42);

    let partial = specified_function(
        "partial_record",
        Vec::new(),
        Lat::I(()),
        CType::Named {
            name: "pair".into(),
        },
        partial_result.clone(),
        record.clone(),
        constraint(positive(record_member(
            var(&partial_result, &record),
            "a",
            scalar.clone(),
        ))),
    );
    let whole = specified_function(
        "whole_record",
        vec![(x.clone(), record.clone())],
        Lat::I(()),
        CType::Named {
            name: "pair".into(),
        },
        whole_result.clone(),
        record.clone(),
        constraint(IndexTerm::eq(var(&whole_result, &record), var(&x, &record))),
    );

    let report = report(vec![partial, whole]);

    assert_eq!(
        subject(
            &report,
            "partial_record",
            SubjectKind::ReturnValue,
            partial_result.num,
            &["a"],
        )
        .value_constraint,
        Evidence::Observed
    );
    assert_eq!(
        subject(
            &report,
            "partial_record",
            SubjectKind::ReturnValue,
            partial_result.num,
            &["b"],
        )
        .value_constraint,
        Evidence::NoEvidence
    );
    assert!(has_diagnostic(
        &report,
        "partial_record",
        DiagnosticCode::OutputPartiallyConstrained
    ));

    for field in ["a", "b"] {
        let output = subject(
            &report,
            "whole_record",
            SubjectKind::ReturnValue,
            whole_result.num,
            &[field],
        );
        assert_eq!(output.value_constraint, Evidence::Observed);
        assert_eq!(output.input_output_relation, Evidence::Observed);
    }
    assert!(!has_diagnostic(
        &report,
        "whole_record",
        DiagnosticCode::OutputPartiallyConstrained
    ));
}

#[test]
fn returned_pointer_ownership_mentions_the_return_but_not_resource_contents() {
    let result = sym("result", 50);
    let stored = sym("stored", 51);
    let post = Lat::Resource(
        (
            stored.clone(),
            (owned(var(&result, &loc_bt()), Init::Init), i32_bt()),
        ),
        Box::new(Lat::I(())),
    );
    let function_spec = specified_function(
        "returns_owned",
        Vec::new(),
        Lat::I(()),
        pointer_ct(),
        result.clone(),
        loc_bt(),
        post,
    );

    let report = report(vec![function_spec]);

    let return_fact = subject(
        &report,
        "returns_owned",
        SubjectKind::ReturnValue,
        result.num,
        &[],
    );
    assert_eq!(return_fact.ownership_or_shape_use, Evidence::Observed);
    assert_eq!(return_fact.value_constraint, Evidence::NoEvidence);
    assert!(!has_diagnostic(
        &report,
        "returns_owned",
        DiagnosticCode::ReturnUnmentioned
    ));

    let stored_fact = subject(
        &report,
        "returns_owned",
        SubjectKind::PostStateResource,
        stored.num,
        &[],
    );
    assert_eq!(stored_fact.ownership_or_shape_use, Evidence::Observed);
    assert_eq!(stored_fact.value_constraint, Evidence::NoEvidence);
    assert!(has_diagnostic(
        &report,
        "returns_owned",
        DiagnosticCode::ResourceContentsUnconstrained
    ));
}

fn pre_post_resource_function(
    name: &str,
    p: &Sym,
    before: &Sym,
    after: &Sym,
    relation: bool,
) -> FunctionSpec {
    let bt = i32_bt();
    let pre = Lat::Resource(
        (
            before.clone(),
            (owned(var(p, &loc_bt()), Init::Init), bt.clone()),
        ),
        Box::new(Lat::I(())),
    );
    let condition = if relation {
        IndexTerm::eq(var(after, &bt), var(before, &bt))
    } else {
        positive(var(after, &bt))
    };
    let post = Lat::Resource(
        (
            after.clone(),
            (owned(var(p, &loc_bt()), Init::Init), bt.clone()),
        ),
        Box::new(constraint(condition)),
    );
    specified_function(
        name,
        vec![(p.clone(), loc_bt())],
        pre,
        CType::Void,
        sym("unit", after.num + 1_000),
        BaseType::Unit,
        post,
    )
}

#[test]
fn same_address_does_not_merge_pre_and_post_contents_but_explicit_equality_does() {
    let p = sym("p", 60);
    let before = sym("before", 61);
    let unrelated_after = sym("after", 62);
    let related_after = sym("after", 63);
    let unrelated =
        pre_post_resource_function("same_address_only", &p, &before, &unrelated_after, false);
    let related = pre_post_resource_function(
        "explicit_content_relation",
        &p,
        &before,
        &related_after,
        true,
    );

    let report = report(vec![unrelated, related]);

    assert!(
        function(&report, "same_address_only")
            .relations
            .iter()
            .all(|relation| {
                !(relation.output.symbol == Some(unrelated_after.num)
                    && relation.input.symbol == Some(before.num))
            })
    );
    assert!(
        function(&report, "same_address_only")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(unrelated_after.num)
                    && relation.input.symbol == Some(p.num)
                    && relation.kind == RelationKind::AddressOnly
            })
    );
    assert!(has_diagnostic(
        &report,
        "same_address_only",
        DiagnosticCode::NoInputOutputRelation
    ));

    assert!(
        function(&report, "explicit_content_relation")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(related_after.num)
                    && relation.input.symbol == Some(before.num)
                    && relation.kind == RelationKind::Value
            })
    );
    assert!(!has_diagnostic(
        &report,
        "explicit_content_relation",
        DiagnosticCode::NoInputOutputRelation
    ));
}

#[test]
fn logical_helpers_preserve_field_precision_and_opaque_helpers_are_unknown() {
    let scalar = i32_bt();
    let record = BaseType::Record(vec![(id("a"), scalar.clone()), (id("b"), scalar.clone())]);
    let only_a = sym("only_a", 70);
    let opaque = sym("opaque", 71);
    let formal = sym("value", 72);
    let defined_result = sym("result", 73);
    let opaque_result = sym("result", 74);
    let defined_helper = LogicalFunctionDef {
        name: only_a.clone(),
        args: vec![(formal.clone(), record.clone())],
        return_bt: BaseType::Bool,
        body: Some(FunctionBody::Def(positive(record_member(
            var(&formal, &record),
            "a",
            scalar,
        )))),
    };
    let opaque_helper = LogicalFunctionDef {
        name: opaque.clone(),
        args: vec![(formal, record.clone())],
        return_bt: BaseType::Bool,
        body: None,
    };
    let call = |helper: &Sym, result: &Sym| IndexTerm {
        term: Term::Apply(helper.clone(), vec![var(result, &record)]),
        bt: BaseType::Bool,
    };
    let defined = specified_function(
        "defined_helper",
        Vec::new(),
        Lat::I(()),
        CType::Named {
            name: "pair".into(),
        },
        defined_result.clone(),
        record.clone(),
        constraint(call(&only_a, &defined_result)),
    );
    let unknown = specified_function(
        "opaque_helper",
        Vec::new(),
        Lat::I(()),
        CType::Named {
            name: "pair".into(),
        },
        opaque_result.clone(),
        record.clone(),
        constraint(call(&opaque, &opaque_result)),
    );
    let module = SpecModule {
        logical_functions: vec![defined_helper, opaque_helper],
        functions: vec![defined, unknown],
        ..SpecModule::default()
    };

    let report = analyze_module(&module, &SanityOptions::default());

    assert_eq!(
        subject(
            &report,
            "defined_helper",
            SubjectKind::ReturnValue,
            defined_result.num,
            &["a"],
        )
        .value_constraint,
        Evidence::Observed
    );
    assert_eq!(
        subject(
            &report,
            "defined_helper",
            SubjectKind::ReturnValue,
            defined_result.num,
            &["b"],
        )
        .value_constraint,
        Evidence::NoEvidence
    );
    assert!(has_diagnostic(
        &report,
        "defined_helper",
        DiagnosticCode::OutputPartiallyConstrained
    ));

    for field in ["a", "b"] {
        assert_eq!(
            subject(
                &report,
                "opaque_helper",
                SubjectKind::ReturnValue,
                opaque_result.num,
                &[field],
            )
            .value_constraint,
            Evidence::Unknown
        );
    }
    assert!(report.limitations.iter().any(|limitation| {
        limitation.function.as_deref() == Some("opaque_helper")
            && limitation.code == LimitationCode::UnknownExpression
    }));
    assert!(!has_diagnostic(
        &report,
        "opaque_helper",
        DiagnosticCode::OutputPartiallyConstrained
    ));
}

#[test]
fn boolean_helper_summaries_preserve_condition_boundaries_and_global_dependencies() {
    let scalar = i32_bt();
    let separate_name = sym("separate", 180);
    let left = sym("left", 181);
    let right = sym("right", 182);
    let separate = LogicalFunctionDef {
        name: separate_name.clone(),
        args: vec![
            (left.clone(), scalar.clone()),
            (right.clone(), scalar.clone()),
        ],
        return_bt: BaseType::Bool,
        body: Some(FunctionBody::Def(IndexTerm::and2(
            positive(var(&left, &scalar)),
            positive(var(&right, &scalar)),
        ))),
    };
    let x = sym("x", 183);
    let result = sym("result", 184);
    let separate_call = IndexTerm {
        term: Term::Apply(separate_name, vec![var(&result, &scalar), var(&x, &scalar)]),
        bt: BaseType::Bool,
    };
    let function_spec = specified_function(
        "helper_separate_conditions",
        vec![(x.clone(), scalar.clone())],
        Lat::I(()),
        i32_ct(),
        result.clone(),
        scalar,
        constraint(separate_call),
    );

    let global = sym("global_address", 185);
    let pointee = Sctype::Integer(austen_lib::spec::IntegerType::Signed(
        austen_lib::spec::IntegerBaseType::Int,
    ));
    let address_bt = BaseType::loc_to(pointee.clone());
    let equals_global_name = sym("equals_global", 186);
    let pointer_formal = sym("pointer", 187);
    let equals_global = LogicalFunctionDef {
        name: equals_global_name.clone(),
        args: vec![(pointer_formal.clone(), address_bt.clone())],
        return_bt: BaseType::Bool,
        body: Some(FunctionBody::Def(IndexTerm::eq(
            var(&pointer_formal, &address_bt),
            var(&global, &address_bt),
        ))),
    };
    let pointer_result = sym("result", 188);
    let returns_global = specified_function(
        "helper_reads_global",
        Vec::new(),
        Lat::I(()),
        pointer_ct(),
        pointer_result.clone(),
        address_bt.clone(),
        constraint(IndexTerm {
            term: Term::Apply(equals_global_name, vec![var(&pointer_result, &address_bt)]),
            bt: BaseType::Bool,
        }),
    );
    let module = SpecModule {
        globals: vec![GlobalSpec {
            address: global.clone(),
            c_name: "global_value".into(),
            ty: pointee,
            linkage: GlobalLinkage::External,
            qualifiers: Default::default(),
        }],
        logical_functions: vec![separate, equals_global],
        functions: vec![function_spec, returns_global],
        ..SpecModule::default()
    };

    let report = analyze_module(&module, &SanityOptions::default());
    assert!(
        function(&report, "helper_separate_conditions")
            .relations
            .is_empty(),
        "a conjunction inside a helper must not invent a relation between its independent atoms",
    );
    assert!(has_diagnostic(
        &report,
        "helper_separate_conditions",
        DiagnosticCode::NoInputOutputRelation,
    ));
    assert!(
        function(&report, "helper_reads_global")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(pointer_result.num)
                    && relation.input.kind == SubjectKind::Global
                    && relation.input.symbol == Some(global.num)
                    && relation.kind == RelationKind::AddressOnly
            })
    );
}

#[test]
fn predicate_constraints_count_but_packing_alone_does_not() {
    let value_bt = i32_bt();
    let constrained_name = sym("Constrained", 200);
    let shape_name = sym("ShapeOnly", 201);
    let constrained_pointer = sym("p", 202);
    let shape_pointer = sym("p", 203);
    let constrained_value = sym("value", 204);
    let shape_value = sym("value", 205);

    let predicate = |name: Sym, pointer: Sym, value: Sym, constrained: bool| PredicateDef {
        name,
        pointer: pointer.clone(),
        iargs: Vec::new(),
        oarg: value_bt.clone(),
        clauses: Some(vec![Clause {
            guard: IndexTerm::boolean(true),
            packing_ft: Lat::Resource(
                (
                    value.clone(),
                    (
                        owned(var(&pointer, &loc_bt()), Init::Init),
                        value_bt.clone(),
                    ),
                ),
                Box::new(if constrained {
                    Lat::Constraint(
                        LogicalConstraint::T(positive(var(&value, &value_bt))),
                        Box::new(Lat::I(var(&value, &value_bt))),
                    )
                } else {
                    Lat::I(var(&value, &value_bt))
                }),
            ),
        }]),
    };
    let constrained_predicate = predicate(
        constrained_name.clone(),
        constrained_pointer,
        constrained_value,
        true,
    );
    let shape_predicate = predicate(shape_name.clone(), shape_pointer, shape_value, false);

    let caller = |name: &str, predicate: Sym, base: u64| {
        let p = sym("p", base);
        let observed = sym("model", base + 1);
        specified_function(
            name,
            vec![(p.clone(), loc_bt())],
            Lat::I(()),
            CType::Void,
            sym("unit", base + 2),
            BaseType::Unit,
            Lat::Resource(
                (
                    observed,
                    (
                        Request::P {
                            name: RequestName::PName(predicate),
                            pointer: var(&p, &loc_bt()),
                            iargs: Vec::new(),
                        },
                        value_bt.clone(),
                    ),
                ),
                Box::new(Lat::I(())),
            ),
        )
    };
    let module = SpecModule {
        predicates: vec![constrained_predicate, shape_predicate],
        functions: vec![
            caller("constrained_predicate", constrained_name, 210),
            caller("shape_only_predicate", shape_name, 220),
        ],
        ..SpecModule::default()
    };

    let report = analyze_module(&module, &SanityOptions::default());
    let constrained = function(&report, "constrained_predicate")
        .subjects
        .iter()
        .find(|summary| summary.subject.kind == SubjectKind::PostStateResource)
        .expect("constrained predicate output");
    assert_eq!(constrained.value_constraint, Evidence::Observed);
    assert!(!has_diagnostic(
        &report,
        "constrained_predicate",
        DiagnosticCode::ResourceContentsUnconstrained,
    ));

    let shape_only = function(&report, "shape_only_predicate")
        .subjects
        .iter()
        .find(|summary| summary.subject.kind == SubjectKind::PostStateResource)
        .expect("shape-only predicate output");
    assert_eq!(shape_only.value_constraint, Evidence::NoEvidence);
    assert!(has_diagnostic(
        &report,
        "shape_only_predicate",
        DiagnosticCode::ResourceContentsUnconstrained,
    ));
}

#[test]
fn mutually_recursive_predicates_terminate_retain_known_relations_and_keep_opaque_unknown() {
    let bt = i32_bt();
    let a_name = sym("A", 230);
    let b_name = sym("B", 231);
    let opaque_name = sym("Opaque", 232);
    let a_pointer = sym("p", 233);
    let a_n = sym("n", 234);
    let a_model = sym("b_model", 235);
    let b_pointer = sym("p", 236);
    let b_n = sym("n", 237);
    let b_recursive = sym("a_model", 238);
    let b_value = sym("value", 239);

    let predicate_call = |name: Sym, pointer: &Sym, n: &Sym| Request::P {
        name: RequestName::PName(name),
        pointer: var(pointer, &loc_bt()),
        iargs: vec![var(n, &bt)],
    };
    let a = PredicateDef {
        name: a_name.clone(),
        pointer: a_pointer.clone(),
        iargs: vec![(a_n.clone(), bt.clone())],
        oarg: bt.clone(),
        clauses: Some(vec![Clause {
            guard: IndexTerm::boolean(true),
            packing_ft: Lat::Resource(
                (
                    a_model.clone(),
                    (predicate_call(b_name.clone(), &a_pointer, &a_n), bt.clone()),
                ),
                Box::new(Lat::I(var(&a_model, &bt))),
            ),
        }]),
    };
    let b = PredicateDef {
        name: b_name,
        pointer: b_pointer.clone(),
        iargs: vec![(b_n.clone(), bt.clone())],
        oarg: bt.clone(),
        clauses: Some(vec![Clause {
            guard: IndexTerm::boolean(true),
            packing_ft: Lat::Resource(
                (
                    b_recursive,
                    (predicate_call(a_name.clone(), &b_pointer, &b_n), bt.clone()),
                ),
                Box::new(Lat::Resource(
                    (
                        b_value.clone(),
                        (owned(var(&b_pointer, &loc_bt()), Init::Init), bt.clone()),
                    ),
                    Box::new(Lat::Constraint(
                        LogicalConstraint::T(IndexTerm::eq(var(&b_value, &bt), var(&b_n, &bt))),
                        Box::new(Lat::I(var(&b_value, &bt))),
                    )),
                )),
            ),
        }]),
    };
    let opaque = PredicateDef {
        name: opaque_name.clone(),
        pointer: sym("p", 240),
        iargs: Vec::new(),
        oarg: bt.clone(),
        clauses: None,
    };

    let caller = |name: &str, predicate: Sym, with_n: bool, base: u64| {
        let p = sym("p", base);
        let n = sym("n", base + 1);
        let observed = sym("model", base + 2);
        let args = if with_n {
            vec![(p.clone(), loc_bt()), (n.clone(), bt.clone())]
        } else {
            vec![(p.clone(), loc_bt())]
        };
        specified_function(
            name,
            args,
            Lat::I(()),
            CType::Void,
            sym("unit", base + 3),
            BaseType::Unit,
            Lat::Resource(
                (
                    observed,
                    (
                        Request::P {
                            name: RequestName::PName(predicate),
                            pointer: var(&p, &loc_bt()),
                            iargs: with_n.then(|| var(&n, &bt)).into_iter().collect(),
                        },
                        bt.clone(),
                    ),
                ),
                Box::new(Lat::I(())),
            ),
        )
    };
    let module = SpecModule {
        predicates: vec![a, b, opaque],
        functions: vec![
            caller("recursive", a_name, true, 250),
            caller("opaque", opaque_name, false, 260),
        ],
        ..SpecModule::default()
    };

    let report = analyze_module(&module, &SanityOptions::default());
    let recursive = function(&report, "recursive");
    let output = recursive
        .subjects
        .iter()
        .find(|summary| summary.subject.kind == SubjectKind::PostStateResource)
        .expect("recursive predicate output");
    assert_eq!(output.value_constraint, Evidence::Observed);
    assert!(recursive.relations.iter().any(|relation| {
        relation.output.kind == SubjectKind::PostStateResource
            && relation.input.name == "n"
            && relation.kind == RelationKind::Value
    }));

    let opaque_output = function(&report, "opaque")
        .subjects
        .iter()
        .find(|summary| summary.subject.kind == SubjectKind::PostStateResource)
        .expect("opaque predicate output");
    assert_eq!(opaque_output.value_constraint, Evidence::Unknown);
    assert!(report.limitations.iter().any(|limitation| {
        limitation.function.as_deref() == Some("opaque")
            && limitation.code == LimitationCode::OpaquePredicate
    }));
    assert!(!has_diagnostic(
        &report,
        "opaque",
        DiagnosticCode::ResourceContentsUnconstrained,
    ));
}

#[test]
fn branch_evidence_records_control_dependencies_and_coverage() {
    let bt = i32_bt();
    let x = sym("x", 80);
    let every_result = sym("result", 81);
    let some_result = sym("result", 82);
    let guard = positive(var(&x, &bt));
    let every = specified_function(
        "every_branch",
        vec![(x.clone(), bt.clone())],
        Lat::I(()),
        i32_ct(),
        every_result.clone(),
        bt.clone(),
        constraint(ite(
            guard.clone(),
            IndexTerm::eq(var(&every_result, &bt), one(&bt)),
            IndexTerm::eq(var(&every_result, &bt), zero(&bt)),
        )),
    );
    let some = specified_function(
        "some_branch",
        vec![(x.clone(), bt.clone())],
        Lat::I(()),
        i32_ct(),
        some_result.clone(),
        bt.clone(),
        constraint(ite(
            guard,
            IndexTerm::eq(var(&some_result, &bt), one(&bt)),
            IndexTerm::boolean(true),
        )),
    );

    let report = report(vec![every, some]);

    assert_eq!(
        subject(
            &report,
            "every_branch",
            SubjectKind::ReturnValue,
            every_result.num,
            &[],
        )
        .constraint_coverage,
        Some(BranchCoverage::EveryPath)
    );
    assert!(
        function(&report, "every_branch")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(every_result.num)
                    && relation.input.symbol == Some(x.num)
                    && relation.kind == RelationKind::Control
                    && relation.coverage == BranchCoverage::SomeBranch
            })
    );

    assert_eq!(
        subject(
            &report,
            "some_branch",
            SubjectKind::ReturnValue,
            some_result.num,
            &[],
        )
        .constraint_coverage,
        Some(BranchCoverage::SomeBranch)
    );
    assert!(
        function(&report, "some_branch")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(some_result.num)
                    && relation.input.symbol == Some(x.num)
                    && relation.kind == RelationKind::Control
                    && relation.coverage == BranchCoverage::SomeBranch
            })
    );
}

#[test]
fn quantified_permission_bounds_are_shape_use_not_element_content() {
    let p = sym("p", 90);
    let n = sym("n", 91);
    let q = sym("i", 92);
    let elements = sym("elements", 93);
    let index_bt = u32_bt();
    let permission = IndexTerm::and2(
        IndexTerm::le(zero(&index_bt), var(&q, &index_bt)),
        IndexTerm::lt(var(&q, &index_bt), var(&n, &index_bt)),
    );
    let element_map = BaseType::Map(Box::new(index_bt.clone()), Box::new(i32_bt()));
    let post = Lat::Resource(
        (
            elements.clone(),
            (
                Request::Q {
                    name: RequestName::Owned(
                        Sctype::Integer(austen_lib::spec::IntegerType::Signed(
                            austen_lib::spec::IntegerBaseType::Int,
                        )),
                        Init::Init,
                    ),
                    pointer: var(&p, &loc_bt()),
                    q: (q.clone(), index_bt.clone()),
                    step: Sctype::Integer(austen_lib::spec::IntegerType::Signed(
                        austen_lib::spec::IntegerBaseType::Int,
                    )),
                    permission,
                    iargs: Vec::new(),
                },
                element_map,
            ),
        ),
        Box::new(Lat::I(())),
    );
    let function_spec = specified_function(
        "quantified",
        vec![(p.clone(), loc_bt()), (n.clone(), index_bt)],
        Lat::I(()),
        CType::Void,
        sym("unit", 94),
        BaseType::Unit,
        post,
    );

    let report = report(vec![function_spec]);

    let bound = subject(&report, "quantified", SubjectKind::Argument, n.num, &[]);
    assert_eq!(bound.ownership_or_shape_use, Evidence::Observed);
    assert_eq!(bound.value_constraint, Evidence::NoEvidence);
    let element = subject(
        &report,
        "quantified",
        SubjectKind::PostStateResource,
        elements.num,
        &["[*]"],
    );
    assert_eq!(element.value_constraint, Evidence::NoEvidence);
    assert!(
        function(&report, "quantified")
            .relations
            .iter()
            .all(|relation| {
                relation.input.symbol != Some(n.num) || relation.kind == RelationKind::AddressOnly
            })
    );
    assert!(
        function(&report, "quantified")
            .subjects
            .iter()
            .all(|summary| summary.subject.symbol != Some(q.num))
    );
    assert!(has_diagnostic(
        &report,
        "quantified",
        DiagnosticCode::ResourceContentsUnconstrained
    ));
}

#[test]
fn referenced_globals_are_distinct_inputs_and_can_relate_to_outputs() {
    let address = sym("global_address", 95);
    let pointee = Sctype::Integer(austen_lib::spec::IntegerType::Signed(
        austen_lib::spec::IntegerBaseType::Int,
    ));
    let address_bt = BaseType::loc_to(pointee.clone());
    let result = sym("result", 96);
    let function_spec = specified_function(
        "returns_global",
        Vec::new(),
        Lat::I(()),
        pointer_ct(),
        result.clone(),
        address_bt.clone(),
        constraint(IndexTerm::eq(
            var(&result, &address_bt),
            var(&address, &address_bt),
        )),
    );
    let module = SpecModule {
        globals: vec![GlobalSpec {
            address: address.clone(),
            c_name: "global_value".into(),
            ty: pointee,
            linkage: GlobalLinkage::External,
            qualifiers: Default::default(),
        }],
        functions: vec![function_spec],
        ..SpecModule::default()
    };

    let report = analyze_module(&module, &SanityOptions::default());
    assert!(
        function(&report, "returns_global")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(result.num)
                    && relation.input.kind == SubjectKind::Global
                    && relation.input.symbol == Some(address.num)
                    && relation.kind == RelationKind::AddressOnly
            })
    );
    let global = subject(
        &report,
        "returns_global",
        SubjectKind::Global,
        address.num,
        &[],
    );
    assert_eq!(global.ownership_or_shape_use, Evidence::Observed);
    assert_eq!(global.value_constraint, Evidence::NoEvidence);
}

#[test]
fn repeated_display_names_use_symbol_identity_and_prestate_bindings_reach_ensures() {
    let bt = i32_bt();
    let p = sym("p", 100);
    let before = sym("model", 101);
    let result = sym("model", 102);
    let pre = Lat::Resource(
        (
            before.clone(),
            (owned(var(&p, &loc_bt()), Init::Init), bt.clone()),
        ),
        Box::new(Lat::I(())),
    );
    let function_spec = specified_function(
        "duplicate_names",
        vec![(p, loc_bt())],
        pre,
        i32_ct(),
        result.clone(),
        bt.clone(),
        constraint(IndexTerm::eq(var(&result, &bt), var(&before, &bt))),
    );

    let report = report(vec![function_spec]);
    let summary = function(&report, "duplicate_names");

    let relation = summary
        .relations
        .iter()
        .find(|relation| {
            relation.output.symbol == Some(result.num)
                && relation.input.symbol == Some(before.num)
                && relation.kind == RelationKind::Value
        })
        .expect("the postcondition sees its pre-state resource binding");
    assert_eq!(relation.output.name, "model");
    assert_eq!(relation.input.name, "model");
    assert_ne!(relation.output.symbol, relation.input.symbol);
    assert_eq!(relation.output.kind, SubjectKind::ReturnValue);
    assert_eq!(relation.input.kind, SubjectKind::PreStateResource);
}

#[test]
fn boolean_aliases_keep_structured_helper_evidence() {
    let bt = i32_bt();
    let helper_name = sym("separate", 500);
    let left = sym("left", 501);
    let right = sym("right", 502);
    let helper = LogicalFunctionDef {
        name: helper_name.clone(),
        args: vec![(left.clone(), bt.clone()), (right.clone(), bt.clone())],
        return_bt: BaseType::Bool,
        body: Some(FunctionBody::Def(IndexTerm::and2(
            positive(var(&left, &bt)),
            positive(var(&right, &bt)),
        ))),
    };
    let x = sym("x", 503);
    let result = sym("result", 504);
    let alias = sym("ok", 505);
    let call = IndexTerm {
        term: Term::Apply(helper_name, vec![var(&result, &bt), var(&x, &bt)]),
        bt: BaseType::Bool,
    };
    let function_spec = specified_function(
        "aliased_boolean_helper",
        vec![(x.clone(), bt.clone())],
        Lat::I(()),
        i32_ct(),
        result.clone(),
        bt,
        Lat::Define(
            (alias.clone(), call),
            Box::new(constraint(var(&alias, &BaseType::Bool))),
        ),
    );
    let report = analyze_module(
        &SpecModule {
            logical_functions: vec![helper],
            functions: vec![function_spec],
            ..SpecModule::default()
        },
        &SanityOptions::default(),
    );

    assert!(
        function(&report, "aliased_boolean_helper")
            .relations
            .is_empty()
    );
    assert!(has_diagnostic(
        &report,
        "aliased_boolean_helper",
        DiagnosticCode::NoInputOutputRelation,
    ));
}

#[test]
fn relation_closure_crosses_outputs_but_not_shared_inputs() {
    let bt = i32_bt();
    let p = sym("p", 510);
    let before = sym("before", 511);
    let after = sym("after", 512);
    let result = sym("result", 513);
    let pre = Lat::Resource(
        (
            before.clone(),
            (owned(var(&p, &loc_bt()), Init::Init), bt.clone()),
        ),
        Box::new(Lat::I(())),
    );
    let post = Lat::Resource(
        (
            after.clone(),
            (owned(var(&p, &loc_bt()), Init::Init), bt.clone()),
        ),
        Box::new(Lat::Constraint(
            LogicalConstraint::T(IndexTerm::eq(var(&result, &bt), var(&after, &bt))),
            Box::new(Lat::Constraint(
                LogicalConstraint::T(IndexTerm::eq(var(&after, &bt), var(&before, &bt))),
                Box::new(Lat::I(())),
            )),
        )),
    );
    let function_spec = specified_function(
        "transitive_relation",
        vec![(p, loc_bt())],
        pre,
        i32_ct(),
        result.clone(),
        bt,
        post,
    );
    let report = report(vec![function_spec]);

    assert!(
        function(&report, "transitive_relation")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(result.num)
                    && relation.input.symbol == Some(before.num)
                    && relation.kind == RelationKind::Value
            })
    );
}

#[test]
fn mutually_exclusive_expression_arms_do_not_create_cross_arm_relations() {
    let bt = i32_bt();
    let x = sym("x", 520);
    let selector = sym("selector", 521);
    let result = sym("result", 522);
    let choice = IndexTerm {
        term: Term::Ite(
            Box::new(positive(var(&selector, &bt))),
            Box::new(var(&result, &bt)),
            Box::new(var(&x, &bt)),
        ),
        bt: bt.clone(),
    };
    let function_spec = specified_function(
        "exclusive_arms",
        vec![(x.clone(), bt.clone()), (selector.clone(), bt.clone())],
        Lat::I(()),
        i32_ct(),
        result.clone(),
        bt,
        constraint(positive(choice)),
    );
    let report = report(vec![function_spec]);
    let relations = &function(&report, "exclusive_arms").relations;

    assert!(!relations.iter().any(|relation| {
        relation.output.symbol == Some(result.num) && relation.input.symbol == Some(x.num)
    }));
    assert!(relations.iter().any(|relation| {
        relation.output.symbol == Some(result.num)
            && relation.input.symbol == Some(selector.num)
            && relation.kind == RelationKind::Control
    }));
}

#[test]
fn alternative_record_projection_keeps_the_direct_arm() {
    let scalar = i32_bt();
    let record = BaseType::Record(vec![(id("a"), scalar.clone()), (id("b"), scalar.clone())]);
    let selector = sym("selector", 530);
    let result = sym("result", 531);
    let constant_record = IndexTerm {
        term: Term::Record(vec![(id("a"), zero(&scalar)), (id("b"), zero(&scalar))]),
        bt: record.clone(),
    };
    let choice = IndexTerm {
        term: Term::Ite(
            Box::new(positive(var(&selector, &scalar))),
            Box::new(var(&result, &record)),
            Box::new(constant_record),
        ),
        bt: record.clone(),
    };
    let function_spec = specified_function(
        "alternative_record",
        vec![(selector, scalar.clone())],
        Lat::I(()),
        CType::Named {
            name: "pair".into(),
        },
        result.clone(),
        record,
        constraint(positive(record_member(choice, "a", scalar))),
    );
    let report = report(vec![function_spec]);

    assert_eq!(
        subject(
            &report,
            "alternative_record",
            SubjectKind::ReturnValue,
            result.num,
            &["a"],
        )
        .constraint_coverage,
        Some(BranchCoverage::SomeBranch),
    );
    assert_eq!(
        subject(
            &report,
            "alternative_record",
            SubjectKind::ReturnValue,
            result.num,
            &["b"],
        )
        .value_constraint,
        Evidence::NoEvidence,
    );
}

#[test]
fn tautologies_and_contentless_resources_do_not_create_false_value_evidence() {
    let bt = i32_bt();
    let tautological_result = sym("result", 110);
    let tautology = specified_function(
        "tautology",
        Vec::new(),
        Lat::I(()),
        i32_ct(),
        tautological_result.clone(),
        bt.clone(),
        constraint(IndexTerm::eq(
            var(&tautological_result, &bt),
            var(&tautological_result, &bt),
        )),
    );
    let excluded_result = sym("result", 115);
    let predicate = positive(var(&excluded_result, &bt));
    let excluded_middle = specified_function(
        "excluded_middle",
        Vec::new(),
        Lat::I(()),
        i32_ct(),
        excluded_result.clone(),
        bt.clone(),
        constraint(IndexTerm {
            term: Term::Binop(
                BinOp::Or,
                Box::new(predicate.clone()),
                Box::new(IndexTerm {
                    term: Term::Unop(UnOp::Not, Box::new(predicate)),
                    bt: BaseType::Bool,
                }),
            ),
            bt: BaseType::Bool,
        }),
    );

    let p = sym("p", 111);
    let raw = sym("raw", 112);
    let token = sym("token", 113);
    let resources = specified_function(
        "contentless_resources",
        vec![(p.clone(), loc_bt())],
        Lat::I(()),
        CType::Void,
        sym("unit", 114),
        BaseType::Unit,
        Lat::Resource(
            (raw.clone(), (owned(var(&p, &loc_bt()), Init::Uninit), bt)),
            Box::new(Lat::Resource(
                (
                    token.clone(),
                    (owned(var(&p, &loc_bt()), Init::Init), BaseType::Unit),
                ),
                Box::new(Lat::I(())),
            )),
        ),
    );

    let report = report(vec![tautology, excluded_middle, resources]);

    assert_eq!(
        subject(
            &report,
            "tautology",
            SubjectKind::ReturnValue,
            tautological_result.num,
            &[],
        )
        .value_constraint,
        Evidence::NoEvidence
    );
    assert!(has_diagnostic(
        &report,
        "tautology",
        DiagnosticCode::ReturnUnmentioned
    ));
    assert_eq!(
        subject(
            &report,
            "excluded_middle",
            SubjectKind::ReturnValue,
            excluded_result.num,
            &[],
        )
        .value_constraint,
        Evidence::NoEvidence
    );
    assert!(!has_diagnostic(
        &report,
        "contentless_resources",
        DiagnosticCode::ResourceContentsUnconstrained
    ));
    for symbol in [raw.num, token.num] {
        assert_eq!(
            subject(
                &report,
                "contentless_resources",
                SubjectKind::PostStateResource,
                symbol,
                &[],
            )
            .value_constraint,
            Evidence::NoEvidence
        );
    }
}

#[test]
fn reports_are_deterministic_suppressible_and_leave_the_module_unchanged() {
    let bt = i32_bt();
    let x = sym("x", 120);
    let result = sym("result", 121);
    let module = SpecModule {
        filename: "deterministic.c".into(),
        functions: vec![specified_function(
            "deterministic",
            vec![(x.clone(), bt.clone())],
            Lat::I(()),
            i32_ct(),
            result.clone(),
            bt.clone(),
            constraint(IndexTerm::and2(
                positive(var(&result, &bt)),
                positive(var(&x, &bt)),
            )),
        )],
        ..SpecModule::default()
    };
    let before = module.to_json().expect("serialize input before analysis");
    let options = SanityOptions {
        suppress: BTreeSet::from([DiagnosticCode::NoInputOutputRelation]),
        ..SanityOptions::default()
    };

    let first = analyze_module(&module, &options);
    let second = analyze_module(&module, &options);

    assert_eq!(first, second);
    assert_eq!(
        serde_json::to_string(&first).expect("serialize first report"),
        serde_json::to_string(&second).expect("serialize second report")
    );
    assert_eq!(
        before,
        module.to_json().expect("serialize input after analysis")
    );
    let suppressed = first
        .diagnostics
        .iter()
        .find(|diagnostic| diagnostic.code == DiagnosticCode::NoInputOutputRelation)
        .expect("expected relation diagnostic remains in structured output");
    assert!(suppressed.suppressed);
    assert!(
        first
            .visible_diagnostics()
            .all(|diagnostic| !diagnostic.suppressed)
    );
    assert_eq!(
        first.suppressed_codes,
        vec![DiagnosticCode::NoInputOutputRelation]
    );
}

#[test]
fn alternative_coverage_and_dynamic_map_values_remain_branch_local() {
    let scalar = i32_bt();
    let selector = sym("selector", 600);
    let result = sym("result", 601);
    let repeated_choice = IndexTerm {
        term: Term::Ite(
            Box::new(positive(var(&selector, &scalar))),
            Box::new(var(&result, &scalar)),
            Box::new(var(&result, &scalar)),
        ),
        bt: scalar.clone(),
    };
    let repeated = specified_function(
        "same_value_in_every_arm",
        vec![(selector.clone(), scalar.clone())],
        Lat::I(()),
        i32_ct(),
        result.clone(),
        scalar.clone(),
        constraint(positive(repeated_choice)),
    );

    let map_bt = BaseType::Map(Box::new(scalar.clone()), Box::new(scalar.clone()));
    let map = sym("map", 602);
    let update_key = sym("update_key", 603);
    let query_key = sym("query_key", 604);
    let map_result = sym("result", 605);
    let updated = IndexTerm {
        term: Term::MapSet(
            Box::new(var(&map, &map_bt)),
            Box::new(var(&update_key, &scalar)),
            Box::new(var(&map_result, &scalar)),
        ),
        bt: map_bt.clone(),
    };
    let read = IndexTerm {
        term: Term::MapGet(Box::new(updated), Box::new(var(&query_key, &scalar))),
        bt: scalar.clone(),
    };
    let dynamic_map = specified_function(
        "dynamic_map_update",
        vec![
            (map.clone(), map_bt),
            (update_key, scalar.clone()),
            (query_key, scalar.clone()),
        ],
        Lat::I(()),
        i32_ct(),
        map_result.clone(),
        scalar,
        constraint(positive(read)),
    );

    let report = report(vec![repeated, dynamic_map]);
    assert_eq!(
        subject(
            &report,
            "same_value_in_every_arm",
            SubjectKind::ReturnValue,
            result.num,
            &[],
        )
        .constraint_coverage,
        Some(BranchCoverage::EveryPath),
    );
    assert!(
        !function(&report, "dynamic_map_update")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(map_result.num)
                    && relation.input.symbol == Some(map.num)
            })
    );
}

#[test]
fn matches_ignore_unreachable_arms_and_payloads_do_not_control_the_tag() {
    let scalar = i32_bt();
    let datatype = BaseType::Datatype(sym("Choice", 610));
    let a = sym("A", 611);
    let b = sym("B", 612);
    let result = sym("result", 613);
    let known = IndexTerm {
        term: Term::Match(
            Box::new(IndexTerm {
                term: Term::Constructor(a.clone(), Vec::new()),
                bt: datatype.clone(),
            }),
            vec![
                (
                    Pattern {
                        pattern: PatternKind::Constructor(a.clone(), Vec::new()),
                        bt: datatype.clone(),
                    },
                    IndexTerm::boolean(true),
                ),
                (
                    Pattern {
                        pattern: PatternKind::Constructor(b.clone(), Vec::new()),
                        bt: datatype.clone(),
                    },
                    positive(var(&result, &scalar)),
                ),
            ],
        ),
        bt: BaseType::Bool,
    };
    let known_function = specified_function(
        "known_match",
        Vec::new(),
        Lat::I(()),
        i32_ct(),
        result.clone(),
        scalar.clone(),
        constraint(known),
    );

    let selector = sym("selector", 614);
    let x = sym("x", 615);
    let y = sym("y", 616);
    let dynamic_result = sym("result", 617);
    let variant = |constructor: Sym, value: &Sym| IndexTerm {
        term: Term::Constructor(constructor, vec![(id("payload"), var(value, &scalar))]),
        bt: datatype.clone(),
    };
    let scrutinee = IndexTerm {
        term: Term::Ite(
            Box::new(positive(var(&selector, &scalar))),
            Box::new(variant(a.clone(), &x)),
            Box::new(variant(b.clone(), &y)),
        ),
        bt: datatype.clone(),
    };
    let constructor_pattern = |constructor: Sym| Pattern {
        pattern: PatternKind::Constructor(
            constructor,
            vec![(
                id("payload"),
                Pattern {
                    pattern: PatternKind::Wild,
                    bt: scalar.clone(),
                },
            )],
        ),
        bt: datatype.clone(),
    };
    let dynamic = IndexTerm {
        term: Term::Match(
            Box::new(scrutinee),
            vec![
                (
                    constructor_pattern(a),
                    IndexTerm::eq(var(&dynamic_result, &scalar), zero(&scalar)),
                ),
                (
                    constructor_pattern(b),
                    IndexTerm::eq(var(&dynamic_result, &scalar), one(&scalar)),
                ),
            ],
        ),
        bt: BaseType::Bool,
    };
    let dynamic_function = specified_function(
        "dynamic_match",
        vec![
            (selector.clone(), scalar.clone()),
            (x.clone(), scalar.clone()),
            (y.clone(), scalar.clone()),
        ],
        Lat::I(()),
        i32_ct(),
        dynamic_result.clone(),
        scalar,
        constraint(dynamic),
    );

    let report = report(vec![known_function, dynamic_function]);
    assert_eq!(
        subject(
            &report,
            "known_match",
            SubjectKind::ReturnValue,
            result.num,
            &[],
        )
        .value_constraint,
        Evidence::NoEvidence,
    );
    let relations = &function(&report, "dynamic_match").relations;
    assert!(relations.iter().any(|relation| {
        relation.output.symbol == Some(dynamic_result.num)
            && relation.input.symbol == Some(selector.num)
            && relation.kind == RelationKind::Control
    }));
    for payload in [x.num, y.num] {
        assert!(!relations.iter().any(|relation| {
            relation.output.symbol == Some(dynamic_result.num)
                && relation.input.symbol == Some(payload)
        }));
    }
}

#[test]
fn known_matches_respect_nested_constructor_subpatterns() {
    let scalar = i32_bt();
    let outer_type = BaseType::Datatype(sym("Outer", 618));
    let inner_type = BaseType::Datatype(sym("Inner", 619));
    let outer = sym("Outer", 625);
    let inner_a = sym("InnerA", 626);
    let inner_b = sym("InnerB", 627);

    let nested_value = |inner: Sym| IndexTerm {
        term: Term::Constructor(
            outer.clone(),
            vec![(
                id("payload"),
                IndexTerm {
                    term: Term::Constructor(inner, Vec::new()),
                    bt: inner_type.clone(),
                },
            )],
        ),
        bt: outer_type.clone(),
    };
    let nested_pattern = |inner: Sym| Pattern {
        pattern: PatternKind::Constructor(
            outer.clone(),
            vec![(
                id("payload"),
                Pattern {
                    pattern: PatternKind::Constructor(inner, Vec::new()),
                    bt: inner_type.clone(),
                },
            )],
        ),
        bt: outer_type.clone(),
    };

    // Exercise the condition-specific Match fast path.
    let condition_result = sym("condition_result", 628);
    let condition_match = IndexTerm {
        term: Term::Match(
            Box::new(nested_value(inner_a.clone())),
            vec![
                (
                    nested_pattern(inner_b.clone()),
                    positive(var(&condition_result, &scalar)),
                ),
                (nested_pattern(inner_a.clone()), IndexTerm::boolean(true)),
            ],
        ),
        bt: BaseType::Bool,
    };
    let condition_function = specified_function(
        "nested_condition_match",
        Vec::new(),
        Lat::I(()),
        i32_ct(),
        condition_result.clone(),
        scalar.clone(),
        constraint(condition_match),
    );

    // Exercise the general value-flow Match fast path.
    let value_result = sym("value_result", 629);
    let value_match = IndexTerm {
        term: Term::Match(
            Box::new(nested_value(inner_a.clone())),
            vec![
                (nested_pattern(inner_b), var(&value_result, &scalar)),
                (nested_pattern(inner_a), one(&scalar)),
            ],
        ),
        bt: scalar.clone(),
    };
    let value_function = specified_function(
        "nested_value_match",
        Vec::new(),
        Lat::I(()),
        i32_ct(),
        value_result.clone(),
        scalar,
        constraint(positive(value_match)),
    );

    let report = report(vec![condition_function, value_function]);
    for (function_name, result) in [
        ("nested_condition_match", condition_result),
        ("nested_value_match", value_result),
    ] {
        assert_eq!(
            subject(
                &report,
                function_name,
                SubjectKind::ReturnValue,
                result.num,
                &[],
            )
            .value_constraint,
            Evidence::NoEvidence,
        );
    }
}

#[test]
fn unknown_nested_subpattern_prevents_selecting_a_later_arm() {
    let scalar = i32_bt();
    let outer_type = BaseType::Datatype(sym("MaybeOuter", 634));
    let inner_type = BaseType::Datatype(sym("MaybeInner", 635));
    let outer = sym("MaybeOuter", 636);
    let inner_b = sym("MaybeInnerB", 637);
    let payload = sym("payload", 638);
    let result = sym("result", 639);

    let scrutinee = IndexTerm {
        term: Term::Constructor(
            outer.clone(),
            vec![(id("payload"), var(&payload, &inner_type))],
        ),
        bt: outer_type.clone(),
    };
    let first_pattern = Pattern {
        pattern: PatternKind::Constructor(
            outer,
            vec![(
                id("payload"),
                Pattern {
                    pattern: PatternKind::Constructor(inner_b, Vec::new()),
                    bt: inner_type.clone(),
                },
            )],
        ),
        bt: outer_type.clone(),
    };
    let term = IndexTerm {
        term: Term::Match(
            Box::new(scrutinee),
            vec![
                (first_pattern, positive(var(&result, &scalar))),
                (
                    Pattern {
                        pattern: PatternKind::Wild,
                        bt: outer_type,
                    },
                    IndexTerm::boolean(true),
                ),
            ],
        ),
        bt: BaseType::Bool,
    };
    let function_spec = specified_function(
        "unknown_nested_match",
        vec![(payload, inner_type)],
        Lat::I(()),
        i32_ct(),
        result.clone(),
        scalar,
        constraint(term),
    );
    let report = report(vec![function_spec]);
    assert_eq!(
        subject(
            &report,
            "unknown_nested_match",
            SubjectKind::ReturnValue,
            result.num,
            &[],
        )
        .constraint_coverage,
        Some(BranchCoverage::SomeBranch),
    );
}

#[test]
fn known_match_fallback_ignores_impossible_and_post_catch_arms() {
    let scalar = i32_bt();
    let outer_type = BaseType::Datatype(sym("FallbackOuter", 690));
    let inner_type = BaseType::Datatype(sym("FallbackInner", 691));
    let outer = sym("FallbackOuter", 692);
    let other_outer = sym("OtherOuter", 693);
    let inner_b = sym("FallbackInnerB", 694);
    let payload = sym("payload", 695);
    let result = sym("result", 696);

    let scrutinee = IndexTerm {
        term: Term::Constructor(
            outer.clone(),
            vec![(id("payload"), var(&payload, &inner_type))],
        ),
        bt: outer_type.clone(),
    };
    let nested_pattern = Pattern {
        pattern: PatternKind::Constructor(
            outer.clone(),
            vec![(
                id("payload"),
                Pattern {
                    pattern: PatternKind::Constructor(inner_b, Vec::new()),
                    bt: inner_type.clone(),
                },
            )],
        ),
        bt: outer_type.clone(),
    };
    let term = IndexTerm {
        term: Term::Match(
            Box::new(scrutinee),
            vec![
                (
                    Pattern {
                        pattern: PatternKind::Constructor(other_outer, Vec::new()),
                        bt: outer_type.clone(),
                    },
                    positive(var(&result, &scalar)),
                ),
                (nested_pattern, IndexTerm::boolean(true)),
                (
                    Pattern {
                        // This arm definitely catches the known outer
                        // constructor if the preceding nested arm does not.
                        pattern: PatternKind::Constructor(outer, Vec::new()),
                        bt: outer_type.clone(),
                    },
                    IndexTerm::boolean(true),
                ),
                (
                    Pattern {
                        pattern: PatternKind::Wild,
                        bt: outer_type,
                    },
                    positive(var(&result, &scalar)),
                ),
            ],
        ),
        bt: BaseType::Bool,
    };
    let function_spec = specified_function(
        "known_match_fallback",
        vec![(payload, inner_type)],
        Lat::I(()),
        i32_ct(),
        result.clone(),
        scalar,
        constraint(term),
    );
    let report = report(vec![function_spec]);
    assert_eq!(
        subject(
            &report,
            "known_match_fallback",
            SubjectKind::ReturnValue,
            result.num,
            &[],
        )
        .value_constraint,
        Evidence::NoEvidence,
    );
}

#[test]
fn an_irrefutable_match_does_not_observe_its_discriminator() {
    let scalar = i32_bt();
    let datatype = BaseType::Datatype(sym("OpaqueChoice", 620));
    let discriminator = sym("discriminator", 621);
    let unreachable = sym("unreachable", 622);
    let result = sym("result", 623);
    let term = IndexTerm {
        term: Term::Match(
            Box::new(var(&discriminator, &datatype)),
            vec![
                (
                    Pattern {
                        pattern: PatternKind::Wild,
                        bt: datatype.clone(),
                    },
                    positive(var(&result, &scalar)),
                ),
                (
                    Pattern {
                        pattern: PatternKind::Constructor(sym("Never", 624), Vec::new()),
                        bt: datatype.clone(),
                    },
                    positive(var(&unreachable, &scalar)),
                ),
            ],
        ),
        bt: BaseType::Bool,
    };
    let function_spec = specified_function(
        "irrefutable_match",
        vec![
            (discriminator.clone(), datatype),
            (unreachable.clone(), scalar.clone()),
        ],
        Lat::I(()),
        i32_ct(),
        result.clone(),
        scalar,
        constraint(term),
    );
    let report = report(vec![function_spec]);
    let relations = &function(&report, "irrefutable_match").relations;
    assert!(relations.is_empty(), "unexpected relations: {relations:?}");
    assert_eq!(
        subject(
            &report,
            "irrefutable_match",
            SubjectKind::ReturnValue,
            result.num,
            &[],
        )
        .constraint_coverage,
        Some(BranchCoverage::EveryPath),
    );
}

#[test]
fn pointer_valued_resource_models_are_contents_not_resource_addresses() {
    let p = sym("p", 630);
    let before = sym("before", 631);
    let after = sym("after", 632);
    let pointer_value = Sctype::Pointer(Box::new(Sctype::Void));
    let take_pointer = |pointer: IndexTerm| Request::P {
        name: RequestName::Owned(pointer_value.clone(), Init::Init),
        pointer,
        iargs: Vec::new(),
    };
    let pre = Lat::Resource(
        (before.clone(), (take_pointer(var(&p, &loc_bt())), loc_bt())),
        Box::new(Lat::I(())),
    );
    let post = Lat::Resource(
        (after.clone(), (take_pointer(var(&p, &loc_bt())), loc_bt())),
        Box::new(constraint(IndexTerm::eq(
            var(&after, &loc_bt()),
            var(&before, &loc_bt()),
        ))),
    );
    let function_spec = specified_function(
        "pointer_model_relation",
        vec![(p, loc_bt())],
        pre,
        CType::Void,
        sym("unit", 633),
        BaseType::Unit,
        post,
    );
    let report = report(vec![function_spec]);
    assert!(
        function(&report, "pointer_model_relation")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(after.num)
                    && relation.input.symbol == Some(before.num)
                    && relation.kind == RelationKind::Value
            })
    );
    assert!(!has_diagnostic(
        &report,
        "pointer_model_relation",
        DiagnosticCode::ResourceContentsUnconstrained,
    ));
}

#[test]
fn predicate_clause_guards_control_closed_models_but_nested_addresses_stay_shape_only() {
    let scalar = i32_bt();
    let guarded_name = sym("Guarded", 640);
    let guarded_pointer = sym("p", 641);
    let guarded_n = sym("n", 642);
    let guarded = PredicateDef {
        name: guarded_name.clone(),
        pointer: guarded_pointer,
        iargs: vec![(guarded_n.clone(), loc_bt())],
        oarg: scalar.clone(),
        clauses: Some(vec![
            Clause {
                guard: IndexTerm::eq(var(&guarded_n, &loc_bt()), IndexTerm::null()),
                packing_ft: Lat::I(one(&scalar)),
            },
            Clause {
                guard: IndexTerm::boolean(true),
                packing_ft: Lat::I(zero(&scalar)),
            },
        ]),
    };

    let nested_name = sym("NestedShape", 643);
    let nested_pointer = sym("p", 644);
    let next = sym("next", 645);
    let child = sym("child", 646);
    let nested = PredicateDef {
        name: nested_name.clone(),
        pointer: nested_pointer.clone(),
        iargs: Vec::new(),
        oarg: loc_bt(),
        clauses: Some(vec![Clause {
            guard: IndexTerm::boolean(true),
            packing_ft: Lat::Resource(
                (
                    next.clone(),
                    (
                        Request::P {
                            name: RequestName::Owned(
                                Sctype::Pointer(Box::new(Sctype::Void)),
                                Init::Init,
                            ),
                            pointer: var(&nested_pointer, &loc_bt()),
                            iargs: Vec::new(),
                        },
                        loc_bt(),
                    ),
                ),
                Box::new(Lat::Resource(
                    (
                        child,
                        (owned(var(&next, &loc_bt()), Init::Init), scalar.clone()),
                    ),
                    Box::new(Lat::I(var(&next, &loc_bt()))),
                )),
            ),
        }]),
    };

    let guarded_p = sym("p", 647);
    let n = sym("n", 648);
    let guarded_model = sym("model", 649);
    let guarded_caller = specified_function(
        "guarded_predicate",
        vec![(guarded_p.clone(), loc_bt()), (n.clone(), loc_bt())],
        Lat::I(()),
        CType::Void,
        sym("unit", 650),
        BaseType::Unit,
        Lat::Resource(
            (
                guarded_model.clone(),
                (
                    Request::P {
                        name: RequestName::PName(guarded_name),
                        pointer: var(&guarded_p, &loc_bt()),
                        iargs: vec![var(&n, &loc_bt())],
                    },
                    scalar.clone(),
                ),
            ),
            Box::new(Lat::I(())),
        ),
    );

    let nested_p = sym("p", 651);
    let nested_model = sym("model", 652);
    let nested_caller = specified_function(
        "nested_shape_predicate",
        vec![(nested_p.clone(), loc_bt())],
        Lat::I(()),
        CType::Void,
        sym("unit", 653),
        BaseType::Unit,
        Lat::Resource(
            (
                nested_model.clone(),
                (
                    Request::P {
                        name: RequestName::PName(nested_name),
                        pointer: var(&nested_p, &loc_bt()),
                        iargs: Vec::new(),
                    },
                    loc_bt(),
                ),
            ),
            Box::new(Lat::I(())),
        ),
    );

    let module = SpecModule {
        predicates: vec![guarded, nested],
        functions: vec![guarded_caller, nested_caller],
        ..SpecModule::default()
    };
    let report = analyze_module(&module, &SanityOptions::default());
    assert!(
        function(&report, "guarded_predicate")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(guarded_model.num)
                    && relation.input.symbol == Some(n.num)
                    && relation.kind == RelationKind::Control
            })
    );
    assert_eq!(
        subject(
            &report,
            "nested_shape_predicate",
            SubjectKind::PostStateResource,
            nested_model.num,
            &[],
        )
        .value_constraint,
        Evidence::NoEvidence,
    );
    assert!(has_diagnostic(
        &report,
        "nested_shape_predicate",
        DiagnosticCode::ResourceContentsUnconstrained,
    ));
}

#[test]
fn predicate_pointer_content_equality_is_a_value_relation() {
    let predicate_name = sym("PointerValue", 660);
    let predicate_pointer = sym("p", 661);
    let expected = sym("expected", 662);
    let stored = sym("stored", 663);
    let predicate = PredicateDef {
        name: predicate_name.clone(),
        pointer: predicate_pointer.clone(),
        iargs: vec![(expected.clone(), loc_bt())],
        oarg: loc_bt(),
        clauses: Some(vec![Clause {
            guard: IndexTerm::boolean(true),
            packing_ft: Lat::Resource(
                (
                    stored.clone(),
                    (
                        Request::P {
                            name: RequestName::Owned(
                                Sctype::Pointer(Box::new(Sctype::Void)),
                                Init::Init,
                            ),
                            pointer: var(&predicate_pointer, &loc_bt()),
                            iargs: Vec::new(),
                        },
                        loc_bt(),
                    ),
                ),
                Box::new(Lat::Constraint(
                    LogicalConstraint::T(IndexTerm::eq(
                        var(&stored, &loc_bt()),
                        var(&expected, &loc_bt()),
                    )),
                    Box::new(Lat::I(var(&stored, &loc_bt()))),
                )),
            ),
        }]),
    };

    let p = sym("p", 664);
    let wanted = sym("wanted", 665);
    let model = sym("model", 666);
    let caller = specified_function(
        "pointer_value_predicate",
        vec![(p.clone(), loc_bt()), (wanted.clone(), loc_bt())],
        Lat::I(()),
        CType::Void,
        sym("unit", 667),
        BaseType::Unit,
        Lat::Resource(
            (
                model.clone(),
                (
                    Request::P {
                        name: RequestName::PName(predicate_name),
                        pointer: var(&p, &loc_bt()),
                        iargs: vec![var(&wanted, &loc_bt())],
                    },
                    loc_bt(),
                ),
            ),
            Box::new(Lat::I(())),
        ),
    );
    let report = analyze_module(
        &SpecModule {
            predicates: vec![predicate],
            functions: vec![caller],
            ..SpecModule::default()
        },
        &SanityOptions::default(),
    );

    assert!(
        function(&report, "pointer_value_predicate")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(model.num)
                    && relation.input.symbol == Some(wanted.num)
                    && relation.kind == RelationKind::Value
            })
    );
    assert!(!has_diagnostic(
        &report,
        "pointer_value_predicate",
        DiagnosticCode::NoInputOutputRelation,
    ));
}

#[test]
fn branch_local_whole_value_equality_retains_a_direct_relation() {
    let scalar = i32_bt();
    let record = BaseType::Record(vec![(id("a"), scalar.clone()), (id("b"), scalar.clone())]);
    let input = sym("input", 670);
    let unrelated = sym("unrelated", 671);
    let result = sym("result", 672);
    let condition = IndexTerm {
        term: Term::Binop(
            BinOp::Or,
            Box::new(IndexTerm::eq(var(&result, &record), var(&input, &record))),
            Box::new(positive(var(&unrelated, &scalar))),
        ),
        bt: BaseType::Bool,
    };
    let function_spec = specified_function(
        "branch_local_record_relation",
        vec![(input.clone(), record.clone()), (unrelated, scalar.clone())],
        Lat::I(()),
        CType::Named {
            name: "pair".into(),
        },
        result.clone(),
        record,
        constraint(condition),
    );
    let report = report(vec![function_spec]);
    assert!(
        function(&report, "branch_local_record_relation")
            .relations
            .iter()
            .any(|relation| {
                relation.output.symbol == Some(result.num)
                    && relation.input.symbol == Some(input.num)
                    && relation.kind == RelationKind::Value
                    && relation.coverage == BranchCoverage::SomeBranch
            })
    );
    assert!(!has_diagnostic(
        &report,
        "branch_local_record_relation",
        DiagnosticCode::NoInputOutputRelation,
    ));
}

#[test]
fn predicate_projection_relations_keep_the_packed_field_offset() {
    let scalar = i32_bt();
    let record = BaseType::Record(vec![(id("a"), scalar.clone()), (id("b"), scalar.clone())]);
    let predicate_name = sym("PackedField", 680);
    let predicate_pointer = sym("p", 681);
    let expected = sym("expected", 682);
    let stored = sym("stored", 683);
    let predicate = PredicateDef {
        name: predicate_name.clone(),
        pointer: predicate_pointer.clone(),
        iargs: vec![(expected.clone(), record.clone())],
        oarg: scalar.clone(),
        clauses: Some(vec![Clause {
            guard: IndexTerm::boolean(true),
            packing_ft: Lat::Resource(
                (
                    stored.clone(),
                    (
                        owned(var(&predicate_pointer, &loc_bt()), Init::Init),
                        record.clone(),
                    ),
                ),
                Box::new(Lat::Constraint(
                    LogicalConstraint::T(IndexTerm::eq(
                        var(&stored, &record),
                        var(&expected, &record),
                    )),
                    Box::new(Lat::I(record_member(
                        var(&stored, &record),
                        "a",
                        scalar.clone(),
                    ))),
                )),
            ),
        }]),
    };
    let p = sym("p", 684);
    let input = sym("input", 685);
    let model = sym("model", 686);
    let caller = specified_function(
        "packed_field_relation",
        vec![(p.clone(), loc_bt()), (input.clone(), record.clone())],
        Lat::I(()),
        CType::Void,
        sym("unit", 687),
        BaseType::Unit,
        Lat::Resource(
            (
                model.clone(),
                (
                    Request::P {
                        name: RequestName::PName(predicate_name),
                        pointer: var(&p, &loc_bt()),
                        iargs: vec![var(&input, &record)],
                    },
                    scalar,
                ),
            ),
            Box::new(Lat::I(())),
        ),
    );
    let report = analyze_module(
        &SpecModule {
            predicates: vec![predicate],
            functions: vec![caller],
            ..SpecModule::default()
        },
        &SanityOptions::default(),
    );
    let relations = &function(&report, "packed_field_relation").relations;
    assert!(relations.iter().any(|relation| {
        relation.output.symbol == Some(model.num)
            && relation.output.projection.is_empty()
            && relation.input.symbol == Some(input.num)
            && relation.input.projection == ["a"]
            && relation.kind == RelationKind::Value
    }));
    assert!(!relations.iter().any(|relation| {
        relation.output.symbol == Some(model.num)
            && relation.input.symbol == Some(input.num)
            && relation.input.projection.is_empty()
            && relation.kind == RelationKind::Value
    }));
}
