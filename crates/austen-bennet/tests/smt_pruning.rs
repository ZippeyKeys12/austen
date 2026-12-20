//! Successful source choices survive SMT pruning and still cross the original
//! wire boundary, using the real Bennet producer and checked parser.

mod common;

use std::sync::Arc;

use austen_lib::gen_dsl::passes::{PassOptions, PassProfile, prune_smt};
use austen_lib::gen_dsl::{
    BaseType, BinOp, ChoiceTree, GenDef, GenModule, GenTerm, IndexTerm, Sign, SiteGen, Sym, SymGen,
    Term, TestCaseSize, reify_tree,
};

use common::{accepted_trees, assertion, boolean_spec, payload};

fn sym(num: u64) -> Sym {
    Sym { name: None, num }
}

fn u3() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 3)
}

fn lit(value: u8) -> IndexTerm {
    IndexTerm::num_lit(value.into(), &u3()).unwrap()
}

fn var(num: u64) -> IndexTerm {
    IndexTerm::sym(sym(num), u3())
}

fn binary(op: BinOp, left: IndexTerm, right: IndexTerm, bt: BaseType) -> IndexTerm {
    IndexTerm {
        term: Term::Binop(op, Box::new(left), Box::new(right)),
        bt,
    }
}

/// The retained wire module for `source`, and its SMT-pruned production.
fn modules(source: GenTerm, args: Vec<(Sym, BaseType)>) -> (Arc<GenModule>, Arc<GenModule>) {
    let body = reify_tree(source, &mut SymGen::starting_at(100), &mut SiteGen::new());
    let def = GenDef {
        filename: String::new(),
        name: sym(50),
        recursive: false,
        spec: true,
        iargs: args,
        oarg: body.bt.clone(),
        c_types: None,
        size_arg: None,
        rec_size_arg: None,
        heap_base_arg: None,
        heap_size_arg: None,
        body,
    };
    let wire = GenModule::of_defs(vec![(def.name.clone(), def)]);
    let mut production = wire.clone();
    let def = &mut production.defs[0].1;
    def.body = prune_smt(&def.iargs, def.body.clone());
    (Arc::new(wire), Arc::new(production))
}

fn same_trees(expected: &[ChoiceTree], actual: &[ChoiceTree]) {
    assert_eq!(actual.len(), expected.len());
    assert!(expected.iter().all(|tree| actual.contains(tree)));
}

#[test]
fn exhaustive_small_bitvectors_keep_all_successful_source_choices() {
    let x = var(0);
    let y = var(1);
    let z = var(2);
    let sources = [
        assertion(
            IndexTerm::lt(x.clone(), y.clone()),
            assertion(
                IndexTerm::lt(y.clone(), z.clone()),
                GenTerm::ite(IndexTerm::le(z, x.clone()), payload(), payload()),
            ),
        ),
        assertion(
            IndexTerm::eq(binary(BinOp::Add, x.clone(), lit(1), u3()), y.clone()),
            GenTerm::ite(IndexTerm::eq(x.clone(), y), payload(), payload()),
        ),
        assertion(
            IndexTerm::eq(binary(BinOp::BwAnd, x.clone(), lit(1), u3()), lit(0)),
            GenTerm::ite(IndexTerm::eq(x, lit(3)), payload(), payload()),
        ),
    ];
    for source in sources {
        let (wire, production) = modules(source, (0..3).map(|i| (sym(i), u3())).collect());
        assert_ne!(
            *production, *wire,
            "each example has an SMT-provable dead arm"
        );
        let mut successful = 0;
        for x in 0..8 {
            for y in 0..8 {
                for z in 0..8 {
                    let root = GenTerm::call(sym(50), vec![lit(x), lit(y), lit(z)], BaseType::Bool);
                    let expected = accepted_trees(&wire, &root, &wire, &root, 1, true);
                    let actual = accepted_trees(&production, &root, &wire, &root, 1, true);
                    same_trees(&expected, &actual);
                    successful += actual.len();
                }
            }
        }
        assert!(
            successful > 0,
            "equivalence must compare successful executions too"
        );
    }
}

#[test]
fn retained_short_circuit_guards_preserve_partial_execution() {
    let p = IndexTerm::sym(sym(0), BaseType::Bool);
    let unsupported = IndexTerm {
        term: Term::Apply(sym(90), vec![]),
        bt: BaseType::Bool,
    };
    for guard in [
        binary(BinOp::Or, p.clone(), unsupported.clone(), BaseType::Bool),
        binary(BinOp::Or, unsupported, p.clone(), BaseType::Bool),
    ] {
        let source = assertion(
            p.clone(),
            GenTerm::ite(
                guard,
                payload(),
                assertion(IndexTerm::boolean(false), payload()),
            ),
        );
        let (wire, production) = modules(source, vec![(sym(0), BaseType::Bool)]);
        for value in [false, true] {
            let root = GenTerm::call(sym(50), vec![IndexTerm::boolean(value)], BaseType::Bool);
            same_trees(
                &accepted_trees(&wire, &root, &wire, &root, 1, true),
                &accepted_trees(&production, &root, &wire, &root, 1, true),
            );
        }
    }
}

#[test]
fn symbol_annotations_cannot_replace_actual_parameter_types() {
    // Evaluation reads the u3 tags carried by the actual arguments, so adding
    // z can wrap and reverse order. Reading these annotations as mathematical
    // integers would prove the guard and silently delete the successful else.
    let symbol = |n| IndexTerm::sym(sym(n), BaseType::Integer);
    let sum = |left, right| binary(BinOp::Add, left, right, BaseType::Integer);
    let source = assertion(
        IndexTerm::lt(symbol(0), symbol(1)),
        assertion(
            IndexTerm::lt(symbol(1), symbol(2)),
            GenTerm::ite(
                IndexTerm::lt(sum(symbol(0), symbol(2)), sum(symbol(1), symbol(2))),
                payload(),
                payload(),
            ),
        ),
    );
    let (wire, production) = modules(source, (0..3).map(|i| (sym(i), u3())).collect());
    let root = GenTerm::call(sym(50), vec![lit(0), lit(1), lit(7)], BaseType::Bool);
    let expected = accepted_trees(&wire, &root, &wire, &root, 1, true);
    assert_eq!(
        expected.len(),
        2,
        "both Boolean payloads reach the else arm"
    );
    same_trees(
        &expected,
        &accepted_trees(&production, &root, &wire, &root, 1, true),
    );
}

#[test]
fn conversion_flags_and_pass_profiles_preserve_the_wire_and_successes() {
    let spec = boolean_spec();
    let baseline = austen_lib::spec::transform(&spec, PassProfile::NONE).unwrap();
    // Two roots: production carries the heap arguments its own pass
    // appended, and the wire root is what linearization and parsing walk.
    let size = TestCaseSize::new(1).unwrap();
    let root = baseline.production.defs[0]
        .1
        .root_call_with_size(size, common::heap());
    let wire_root = baseline.wire.defs[0]
        .1
        .root_call_with_size(size, common::heap());
    let expected = accepted_trees(
        &Arc::new(baseline.production),
        &root,
        &baseline.wire,
        &wire_root,
        6,
        false,
    );
    assert!(!expected.is_empty());
    for profile_bits in 0..16 {
        let profile = PassProfile {
            lift_constraints: profile_bits & 1 != 0,
            each_fusion: profile_bits & 2 != 0,
            apply_array_max_length: profile_bits & 4 != 0,
            specialize_guarded_choices: profile_bits & 8 != 0,
        };
        for flags in 0..8 {
            let converted = austen_lib::spec::transform_with_options(
                &spec,
                profile,
                PassOptions {
                    path_pruning: flags & 1 != 0,
                    smt_pruning: flags & 2 != 0,
                    specialize_guarded_choices: flags & 4 != 0,
                    ..PassOptions::NONE
                },
            )
            .unwrap();
            assert_eq!(converted.wire, baseline.wire);
            let production = Arc::new(converted.production);
            same_trees(
                &expected,
                &accepted_trees(&production, &root, &converted.wire, &wire_root, 6, false),
            );
        }
    }
}
