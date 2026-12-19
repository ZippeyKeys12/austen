//! `--sink-args` on `fixtures/specs/list.json`: the production module gains a
//! specialization the wire lacks, and every tree this engine produces from it
//! still validates, linearizes and reconstructs against the untouched wire —
//! the property that lets the pass run after the fork at all.

use std::sync::Arc;

use austen_bennet::{DEFAULT_MAX_ATTEMPTS, DEFAULT_MAX_SIZE, PASSES, SeededBennet};
use austen_lib::gen_dsl::passes::PassOptions;
use austen_lib::gen_dsl::{
    ChoiceTree, GenFailure, GenModule, GenTerm, Region, Scope, Sym, TreeProducer,
};

fn heap() -> Region {
    Region {
        base: 0x10000,
        size: austen_lib::gen_dsl::DEFAULT_HEAP_BYTES,
    }
}

struct Converted {
    generator: Sym,
    root: GenTerm,
    production: Arc<GenModule>,
    wire: Arc<GenModule>,
}

fn converted() -> Converted {
    let module =
        austen_lib::spec::SpecModule::from_json(include_str!("../../../fixtures/specs/list.json"))
            .expect("parse the list fixture");
    let converted = austen_lib::spec::transform_observed_with_options(
        &module,
        PASSES,
        PassOptions {
            sink_args: true,
            ..PassOptions::NONE
        },
        &mut |_, _, _| {},
    )
    .expect("convert");
    let generator = converted.functions[0].generator.clone();
    let root = converted
        .production
        .generator(&generator)
        .expect("production function generator")
        .root_call_with_size(
            austen_lib::gen_dsl::TestCaseSize::new(DEFAULT_MAX_SIZE)
                .expect("the default size is valid"),
            heap(),
        );
    Converted {
        generator,
        root,
        production: Arc::new(converted.production),
        wire: Arc::new(converted.wire),
    }
}

/// The produced list's length: nodes are the `IntList` → `else` nestings
/// from the root, under the wire's own scope keys.
fn list_len(tree: &ChoiceTree) -> usize {
    fn nodes(call_scope: &Scope) -> usize {
        match call_scope.child_tagged("else") {
            Some(e) => 1 + e.child_tagged("IntList").map_or(0, nodes),
            None => 0,
        }
    }
    tree.root.child_tagged("IntList").map_or(0, nodes)
}

#[test]
fn sunk_pointer_trees_conform_to_the_untouched_wire() {
    let c = converted();
    assert!(
        c.production.defs.len() > c.wire.defs.len(),
        "the pass appended a specialization to the production table"
    );
    // The recursive edge keeps the original callee reachable, so nothing
    // is dropped here and every wire definition survives, in the wire's
    // order, with the specialization appended after them.
    let mut production = c.production.defs.iter().map(|(name, _)| name);
    assert!(
        c.wire.defs.iter().all(|(w, _)| production.any(|p| p == w)),
        "every wire definition survives in production, in the wire's order"
    );
    let wire_def = c
        .wire
        .generator(&c.generator)
        .expect("wire function generator");
    let mut accepted = 0;
    let mut max_len = 0;
    for seed in 0..100 {
        let mut engine = SeededBennet::seeded(
            Arc::clone(&c.production),
            heap(),
            DEFAULT_MAX_ATTEMPTS,
            seed,
        )
        .expect("production module");
        match engine.produce(&c.root) {
            Ok(tree) => {
                accepted += 1;
                max_len = max_len.max(list_len(&tree));
                wire_def
                    .validate_in(&c.wire, Some(heap()), &tree)
                    .unwrap_or_else(|e| panic!("seed {seed}: validate: {e:?}"));
                let tape = wire_def
                    .translate_in(&c.wire, &tree)
                    .unwrap_or_else(|e| panic!("seed {seed}: linearize: {e:?}"));
                assert_eq!(
                    wire_def.reconstruct_in(&c.wire, &tape).unwrap(),
                    tree,
                    "seed {seed}: the tape reconstructs the produced tree"
                );
            }
            Err(GenFailure::RetriesExhausted { .. }) => {}
            Err(failure) => panic!("seed {seed}: structural failure {failure:?}"),
        }
    }
    assert!(accepted > 0, "no seed accepted");
    assert!(max_len >= 2, "longest list was {max_len}");
}
