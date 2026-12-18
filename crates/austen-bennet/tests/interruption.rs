//! Terminal cancellation abandons work without changing search semantics.

use std::cell::Cell;
use std::sync::Arc;

use austen_bennet::SeededBennet;
use austen_lib::gen_dsl::{
    BaseType, Entropy, EntropyBacked, GenFailure, GenModule, GenTerm, IndexTerm, Label,
    LogicalConstraint, Region, Rng, Sym, TreeProducer,
};

fn heap() -> Region {
    Region {
        base: 0x10000,
        size: 1 << 20,
    }
}

fn term() -> GenTerm {
    let x = Sym {
        name: Some("x".into()),
        num: 1,
    };
    let mut rest = GenTerm::assert(
        LogicalConstraint::T(IndexTerm::sym(x.clone(), BaseType::Bool)),
        GenTerm::return_(IndexTerm::unit()),
    );
    for _ in 0..100 {
        rest = GenTerm::assert(LogicalConstraint::T(IndexTerm::boolean(true)), rest);
    }
    GenTerm::recorded_arbitrary(Label(1), x, BaseType::Bool, rest)
}

#[test]
fn interruption_during_an_attempt_is_not_rejection_or_exhaustion() {
    let module = Arc::new(GenModule::of_defs(vec![]));
    let mut producer = SeededBennet::seeded(module, heap(), 64, 99).unwrap();
    let mut own_stream = Entropy::seeded(99);
    let (mut lent_stream, log) = Entropy::seeded(7).recording();
    lent_stream.start_input();
    let polls = Cell::new(0);
    let stop = || {
        polls.set(polls.get() + 1);
        polls.get() >= 20
    };
    assert_eq!(
        producer.produce_with_entropy_until(&term(), &mut lent_stream, &stop),
        Ok(None)
    );
    assert_eq!(polls.get(), 20);
    assert_eq!(producer.rejections().total(), 0);
    assert!(
        !log.line().is_empty(),
        "the stop followed real random draws"
    );
    assert_eq!(
        producer.entropy_mut().next_u64(),
        own_stream.next_u64(),
        "an interruption must return the lent entropy to its caller"
    );
}

#[test]
fn an_unrequested_stop_preserves_trees_draws_and_rejection_totals() {
    let module = Arc::new(GenModule::of_defs(vec![]));
    let (entropy, direct_log) = Entropy::seeded(42).recording();
    let mut direct = SeededBennet::new(module.clone(), heap(), 64, entropy).unwrap();
    let (entropy, bounded_log) = Entropy::seeded(42).recording();
    let mut bounded = SeededBennet::new(module, heap(), 64, entropy).unwrap();
    for _ in 0..20 {
        direct.entropy_mut().start_input();
        bounded.entropy_mut().start_input();
        assert_eq!(
            bounded.produce_until(&term(), &|| false),
            direct.produce(&term()).map(Some)
        );
        assert_eq!(bounded_log.line(), direct_log.line());
        assert_eq!(bounded.rejections(), direct.rejections());
    }
    assert!(
        direct.rejections().total() > 0,
        "the comparison includes backtracking"
    );
}

#[test]
fn real_retry_exhaustion_keeps_its_original_failure() {
    let module = Arc::new(GenModule::of_defs(vec![]));
    let mut producer = SeededBennet::seeded(module, heap(), 3, 7).unwrap();
    let impossible = GenTerm::assert(
        LogicalConstraint::T(IndexTerm::boolean(false)),
        GenTerm::return_(IndexTerm::unit()),
    );
    assert_eq!(
        producer.produce_until(&impossible, &|| false),
        Err(GenFailure::RetriesExhausted { attempts: 3 })
    );
    assert_eq!(producer.rejections().total(), 3);
}
