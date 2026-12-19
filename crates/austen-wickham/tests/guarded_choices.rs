//! `specialize_guarded_choices` under a rejection sampler: a recorded
//! selector whose arms begin with guards on the inputs is decided from them,
//! so the sampler spends no attempt on an alternative the inputs rule out —
//! with one attempt per request, the decided production accepts every seed
//! where the wire's own reading loses the coin's share — while every tree it
//! yields still validates, linearizes, reconstructs and parses against the
//! untouched wire, and the arms reached are exactly the arms the guards
//! admit.

use std::collections::BTreeSet;
use std::sync::Arc;

use austen_lib::gen_dsl::passes::specialize_guarded_choices;
use austen_lib::gen_dsl::{
    BaseType, Env, GenDef, GenFailure, GenModule, GenTerm, Incoming, IndexTerm, LogicalConstraint,
    SiteGen, Sym, SymGen, SymSet, TapeParser, TreeLinearizer, TreeProducer, reify_tree,
};
use austen_wickham::SeededWickham;

mod common;

use common::heap;

fn sym(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn definition(body: GenTerm) -> GenDef {
    GenDef {
        filename: String::new(),
        name: sym("booleans", 50),
        recursive: false,
        spec: true,
        iargs: vec![(sym("p", 0), BaseType::Bool), (sym("q", 1), BaseType::Bool)],
        oarg: body.bt.clone(),
        c_types: None,
        size_arg: None,
        rec_size_arg: None,
        heap_base_arg: None,
        heap_size_arg: None,
        body,
    }
}

/// The retained wire module for a recorded selector whose arms are guarded
/// by `p` and `q`, and its decided production.
fn modules() -> (Arc<GenModule>, Arc<GenModule>) {
    let guard = |sym: Sym, rest| {
        GenTerm::assert(
            LogicalConstraint::T(IndexTerm::sym(sym, BaseType::Bool)),
            rest,
        )
    };
    let payload = || GenTerm::arbitrary(BaseType::Bool);
    let source = GenTerm::choose_bool(
        vec![guard(sym("p", 0), payload()), guard(sym("q", 1), payload())],
        &mut SymGen::starting_at(10),
    );
    let wire_body = reify_tree(source, &mut SymGen::starting_at(100), &mut SiteGen::new());
    let iargs: SymSet = [sym("p", 0), sym("q", 1)].into_iter().collect();
    let body = specialize_guarded_choices(&iargs, wire_body.clone());
    assert_ne!(body, wire_body, "the pass decides the recorded selector");
    let wire_def = definition(wire_body);
    let production_def = definition(body);
    let wire = GenModule::of_defs(vec![(wire_def.name.clone(), wire_def)]);
    let production = GenModule::of_defs(vec![(production_def.name.clone(), production_def)]);
    (Arc::new(wire), Arc::new(production))
}

fn root(p: bool, q: bool) -> GenTerm {
    GenTerm::call(
        sym("booleans", 50),
        vec![IndexTerm::boolean(p), IndexTerm::boolean(q)],
        BaseType::Bool,
    )
}

/// The arms reached over `seeds` with one attempt per request, each tree
/// checked across the wire, and how many requests were accepted.
fn arms(
    module: &Arc<GenModule>,
    wire: &GenModule,
    p: bool,
    q: bool,
) -> (BTreeSet<&'static str>, usize) {
    let root = root(p, q);
    let incoming = Incoming::from(heap());
    let mut reached = BTreeSet::new();
    let mut accepted = 0;
    for seed in 0..100 {
        let mut engine =
            SeededWickham::seeded(Arc::clone(module), heap(), 1, seed).expect("Boolean module");
        match engine.produce(&root) {
            Ok(tree) => {
                accepted += 1;
                root.validate_in(wire, Some(heap()), &tree)
                    .unwrap_or_else(|e| panic!("seed {seed}: validate: {e:?}"));
                let tape = TreeLinearizer::new(wire, &incoming)
                    .linearize(&root, Env::new(), &tree)
                    .unwrap_or_else(|e| panic!("seed {seed}: linearize: {e:?}"));
                assert_eq!(
                    root.reconstruct_in(wire, tape.as_bytes()).unwrap(),
                    tree,
                    "seed {seed}: the tape reconstructs the produced tree"
                );
                TapeParser::new(wire, &incoming)
                    .parse(&root, Env::new(), tape.as_bytes())
                    .unwrap_or_else(|e| panic!("seed {seed}: parse: {e:?}"));
                let arm = if tree.root.child_tagged("then").is_some() {
                    "then"
                } else {
                    assert!(
                        tree.root.child_tagged("else").is_some(),
                        "seed {seed}: no arm"
                    );
                    "else"
                };
                reached.insert(arm);
            }
            Err(GenFailure::RetriesExhausted { .. }) => {}
            Err(failure) => panic!("seed {seed}: structural failure {failure:?}"),
        }
    }
    (reached, accepted)
}

#[test]
fn a_decided_selector_reaches_exactly_the_arms_its_guards_admit_without_losing_attempts() {
    let (wire, production) = modules();
    let both: BTreeSet<_> = ["then", "else"].into_iter().collect();
    let only = |arm: &'static str| BTreeSet::from([arm]);

    // Both guards hold: the coin is kept, and both arms are reached.
    let (reached, accepted) = arms(&production, &wire, true, true);
    assert_eq!(reached, both);
    assert_eq!(accepted, 100);

    // One guard holds: the decided production forces that arm and accepts
    // every request, where the wire's own reading loses the coin's share.
    for (p, q, arm) in [(true, false, "then"), (false, true, "else")] {
        let (reached, accepted) = arms(&production, &wire, p, q);
        assert_eq!(reached, only(arm), "inputs ({p}, {q})");
        assert_eq!(
            accepted, 100,
            "inputs ({p}, {q}): no attempt is spent on a dead arm"
        );
        let (wire_reached, wire_accepted) = arms(&wire, &wire, p, q);
        assert_eq!(
            wire_reached,
            only(arm),
            "inputs ({p}, {q}): the wire reaches the same arm"
        );
        assert!(
            wire_accepted < accepted,
            "inputs ({p}, {q}): the undecided coin lost {} of 100 attempts",
            100 - wire_accepted
        );
    }

    // Neither holds: nothing is accepted, by either reading.
    let (reached, accepted) = arms(&production, &wire, false, false);
    assert!(reached.is_empty());
    assert_eq!(accepted, 0);
    assert_eq!(arms(&wire, &wire, false, false).1, 0);
}
