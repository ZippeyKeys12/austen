//! Path pruning and lifting preserve the successful source choices, measured
//! with Bennet itself and the retained-wire validator and parser.

mod common;

use std::sync::Arc;

use austen_lib::gen_dsl::passes::{
    PassOptions, PassProfile, lift_constraints_with_options, prune_branches_with_paths,
};
use austen_lib::gen_dsl::{
    BaseType, BinOp, GenDef, GenModule, GenTerm, IndexTerm, LogicalConstraint, Sign, SiteGen, Sym,
    SymGen, Term, TestCaseSize, UnOp, reify_tree,
};

use common::{accepted_trees, assertion, boolean_spec, heap, payload};

fn sym(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn variable(name: &str, num: u64) -> IndexTerm {
    IndexTerm::sym(sym(name, num), BaseType::Bool)
}

fn not(value: IndexTerm) -> IndexTerm {
    IndexTerm {
        bt: value.bt.clone(),
        term: Term::Unop(UnOp::Not, Box::new(value)),
    }
}

fn binary(op: BinOp, left: IndexTerm, right: IndexTerm) -> IndexTerm {
    IndexTerm {
        term: Term::Binop(op, Box::new(left), Box::new(right)),
        bt: BaseType::Bool,
    }
}

fn definition(body: GenTerm) -> GenDef {
    GenDef {
        filename: String::new(),
        name: sym("booleans", 50),
        recursive: false,
        spec: true,
        iargs: vec![
            (sym("p", 0), BaseType::Bool),
            (sym("q", 1), BaseType::Bool),
            (sym("r", 2), BaseType::Bool),
        ],
        oarg: body.bt.clone(),
        c_types: None,
        size_arg: None,
        rec_size_arg: None,
        heap_base_arg: None,
        heap_size_arg: None,
        body,
    }
}

/// Enough Boolean draws for every fixture here, checked by the stream.
const BITS: usize = 6;

/// Fix each possible parameter valuation and compare the entire accepted
/// choice-tree set, including source branch scopes and recorded payloads.
fn equivalent(source: GenTerm, lift: bool) {
    let mut syms = SymGen::starting_at(100);
    let wire_body = reify_tree(source, &mut syms, &mut SiteGen::new());
    let mut body = wire_body.clone();
    if lift {
        body = lift_constraints_with_options(
            body,
            &mut syms,
            PassOptions {
                path_pruning: true,
                ..PassOptions::NONE
            },
        );
    }
    body = prune_branches_with_paths(body);
    assert_eq!(body.well_scoped(), Ok(()));
    let wire_def = definition(wire_body);
    let production_def = definition(body);
    let wire = Arc::new(GenModule::of_defs(vec![(
        wire_def.name.clone(),
        wire_def.clone(),
    )]));
    let production = Arc::new(GenModule::of_defs(vec![(
        production_def.name.clone(),
        production_def,
    )]));
    for inputs in 0_u8..8 {
        let root = GenTerm::call(
            wire_def.name.clone(),
            (0..3)
                .map(|bit| IndexTerm::boolean(inputs & (1 << bit) != 0))
                .collect(),
            wire_def.oarg.clone(),
        );
        let expected = accepted_trees(&wire, &root, &wire, &root, BITS, true);
        let actual = accepted_trees(&production, &root, &wire, &root, BITS, true);
        assert_eq!(actual.len(), expected.len(), "inputs {inputs:03b}");
        assert!(
            expected.iter().all(|tree| actual.contains(tree)),
            "pruning lost source choices for inputs {inputs:03b}"
        );
    }
}

#[test]
fn sequential_alternatives_preserve_every_successful_source_tree() {
    let (p, q, r) = (variable("p", 0), variable("q", 1), variable("r", 2));
    let source = assertion(
        binary(BinOp::Or, p.clone(), q.clone()),
        assertion(
            binary(BinOp::Or, not(p.clone()), r.clone()),
            GenTerm::ite(p, assertion(r, payload()), assertion(q, payload())),
        ),
    );
    equivalent(source.clone(), false);
    equivalent(source, true);
}

#[test]
fn conjunctions_and_normalized_equality_complements_preserve_outcomes() {
    let (p, q, r) = (variable("p", 0), variable("q", 1), variable("r", 2));
    equivalent(
        assertion(
            IndexTerm::and2(p.clone(), IndexTerm::eq(q.clone(), r.clone())),
            GenTerm::ite(
                not(IndexTerm::eq(r, q)),
                payload(),
                GenTerm::ite(not(not(p)), payload(), payload()),
            ),
        ),
        true,
    );
}

#[test]
fn implication_and_sibling_assumptions_preserve_outcomes() {
    let (p, q, r) = (variable("p", 0), variable("q", 1), variable("r", 2));
    equivalent(
        assertion(
            binary(BinOp::Implies, p.clone(), binary(BinOp::Or, q.clone(), r)),
            GenTerm::ite(
                p.clone(),
                assertion(not(q), payload()),
                assertion(not(p), payload()),
            ),
        ),
        true,
    );
}

#[test]
fn nested_implications_preserve_the_paths_of_the_pruned_continuation() {
    let (p, q, r) = (variable("p", 0), variable("q", 1), variable("r", 2));
    equivalent(
        assertion(
            binary(
                BinOp::Implies,
                p.clone(),
                binary(BinOp::Implies, q.clone(), r.clone()),
            ),
            GenTerm::ite(
                p,
                GenTerm::ite(
                    q,
                    assertion(r.clone(), payload()),
                    assertion(not(r), payload()),
                ),
                payload(),
            ),
        ),
        true,
    );
}

#[test]
fn lifted_term_conditionals_preserve_their_successful_source_choices() {
    let (p, q, r) = (variable("p", 0), variable("q", 1), variable("r", 2));
    let condition = IndexTerm {
        term: Term::Ite(
            Box::new(p.clone()),
            Box::new(binary(BinOp::Or, q.clone(), r)),
            Box::new(not(q.clone())),
        ),
        bt: BaseType::Bool,
    };
    equivalent(
        assertion(p, assertion(condition, assertion(not(q), payload()))),
        true,
    );
}

#[test]
fn a_rebound_symbol_does_not_reuse_an_ancestor_assumption() {
    let p = variable("p", 0);
    equivalent(
        assertion(
            p.clone(),
            GenTerm::let_star(
                (sym("p", 0), GenTerm::return_(IndexTerm::boolean(false))),
                assertion(not(p), payload()),
            ),
        ),
        true,
    );
}

#[test]
fn a_contradictory_map_body_still_allows_the_empty_domain() {
    let (p, q) = (variable("p", 0), variable("q", 1));
    let uint = BaseType::Bits(Sign::Unsigned, 32);
    let literal = |n: i128| IndexTerm::num_lit(n.into(), &uint).unwrap();
    let index = IndexTerm::sym(sym("i", 10), uint.clone());
    let upper = IndexTerm {
        term: Term::Ite(
            Box::new(p.clone()),
            Box::new(literal(0)),
            Box::new(literal(1)),
        ),
        bt: uint.clone(),
    };
    let map = GenTerm::map(
        (
            sym("i", 10),
            uint.clone(),
            IndexTerm::and2(
                IndexTerm::le(literal(0), index.clone()),
                IndexTerm::lt(index, upper),
            ),
        ),
        assertion(p.clone(), assertion(not(p), payload())),
    );
    equivalent(
        GenTerm::ite(
            q,
            GenTerm::let_star((sym("empty", 11), map), payload()),
            payload(),
        ),
        true,
    );
}

#[test]
fn a_vacuous_quantifier_does_not_supply_its_body_as_a_fact() {
    let p = variable("p", 0);
    let uint = BaseType::Bits(Sign::Unsigned, 32);
    let zero = IndexTerm::num_lit(0.into(), &uint).unwrap();
    let index = IndexTerm::sym(sym("i", 10), uint.clone());
    equivalent(
        GenTerm::assert(
            LogicalConstraint::Forall {
                var: (sym("i", 10), uint),
                permission: IndexTerm::and2(
                    IndexTerm::le(zero.clone(), index.clone()),
                    IndexTerm::lt(index, zero),
                ),
                body: p.clone(),
            },
            assertion(not(p), payload()),
        ),
        true,
    );
}

#[test]
fn pruning_keeps_short_circuit_guards_that_may_not_evaluate() {
    let p = variable("p", 0);
    let opaque = IndexTerm {
        term: Term::Apply(sym("opaque", 20), vec![]),
        bt: BaseType::Bool,
    };
    for guard in [
        binary(BinOp::Or, opaque.clone(), p.clone()),
        binary(BinOp::Or, p.clone(), opaque.clone()),
    ] {
        equivalent(
            assertion(
                p.clone(),
                GenTerm::ite(
                    guard.clone(),
                    assertion(guard, payload()),
                    assertion(not(p.clone()), payload()),
                ),
            ),
            false,
        );
    }
}

#[test]
fn full_spec_conversion_reaches_exactly_the_wire_accepted_boolean_inputs() {
    let spec = boolean_spec();
    let converted = austen_lib::spec::transform_with_options(
        &spec,
        austen_bennet::PASSES,
        PassOptions {
            path_pruning: true,
            ..PassOptions::NONE
        },
    )
    .unwrap();
    let unpruned = austen_lib::spec::transform(&spec, austen_bennet::PASSES).unwrap();
    let shared = austen_lib::spec::transform(&spec, PassProfile::NONE).unwrap();
    assert_eq!(
        converted.wire, unpruned.wire,
        "path pruning is production-only"
    );
    assert_eq!(
        converted.wire, shared.wire,
        "the wire is profile independent"
    );
    let entry = &converted.functions[0].generator;
    let wire_def = converted.wire.generator(entry).unwrap();
    // Two roots, because the two readings no longer share a signature: the
    // production one carries the heap arguments its own pass appended, and
    // the wire one is what linearization and parsing walk.
    let size = TestCaseSize::new(1).unwrap();
    let root = converted
        .production
        .generator(entry)
        .unwrap()
        .root_call_with_size(size, heap());
    let wire_root = wire_def.root_call_with_size(size, heap());
    let actual = accepted_trees(
        &Arc::new(converted.production),
        &root,
        &converted.wire,
        &wire_root,
        BITS,
        false,
    );
    let unpruned_trees = accepted_trees(
        &Arc::new(unpruned.production),
        &root,
        &unpruned.wire,
        &wire_root,
        BITS,
        false,
    );
    let mut expected = Vec::new();
    for inputs in 0_u8..8 {
        let tape: Vec<_> = (0..3).map(|bit| (inputs >> bit) & 1).collect();
        if wire_def
            .parse_in(&converted.wire, Some(heap()), &tape)
            .is_ok()
        {
            expected.push(wire_def.reconstruct_in(&converted.wire, &tape).unwrap());
        }
    }
    assert!(
        !expected.is_empty(),
        "the finite specification has a solution"
    );
    assert_eq!(actual.len(), expected.len());
    assert!(expected.iter().all(|tree| actual.contains(tree)));
    assert_eq!(unpruned_trees.len(), expected.len());
    assert!(expected.iter().all(|tree| unpruned_trees.contains(tree)));
}
