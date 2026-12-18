//! Producer statistics survive retries and function switches.
use austen_bennet::SeededBennet;
use austen_lib::gen_dsl::{
    BaseType, GenDef, GenModule, GenTerm, IndexTerm, LogicalConstraint, Region, RejectingProducer,
    SiteCount, SiteId, Sym, TreeProducer,
};
use std::sync::Arc;

fn sym(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}
fn definition(name: Sym, body: GenTerm) -> GenDef {
    GenDef {
        filename: "stats.c".into(),
        recursive: false,
        spec: true,
        name,
        iargs: vec![],
        oarg: body.bt.clone(),
        c_types: None,
        body,
        size_arg: None,
        rec_size_arg: None,
        heap_base_arg: None,
        heap_size_arg: None,
    }
}
fn root(name: Sym) -> GenTerm {
    GenTerm::call(name, vec![], BaseType::Unit)
}
fn asserted(passed: bool) -> GenTerm {
    GenTerm::assert(
        LogicalConstraint::T(IndexTerm::boolean(passed)),
        GenTerm::return_(IndexTerm::unit()),
    )
}
fn heap() -> Region {
    Region {
        base: 0x10000,
        size: 1 << 20,
    }
}

#[test]
fn each_request_reports_its_own_attempts_and_callee_sites() {
    let caller = sym("caller", 100);
    let callee = sym("callee", 200);
    let okay = sym("okay", 300);
    let module = Arc::new(GenModule::of_defs(vec![
        (
            caller.clone(),
            definition(
                caller.clone(),
                GenTerm::assert(
                    LogicalConstraint::T(IndexTerm::boolean(true)),
                    root(callee.clone()),
                ),
            ),
        ),
        (callee.clone(), definition(callee.clone(), asserted(false))),
        (okay.clone(), definition(okay.clone(), asserted(true))),
    ]));
    let mut producer = SeededBennet::seeded(module, heap(), 3, 0).unwrap();
    assert!(producer.produce(&root(caller.clone())).is_err());
    let sites = producer.sites();
    assert_eq!(
        sites[&SiteId::new(caller.clone(), 0)],
        SiteCount {
            passed: 3,
            failed: 0
        }
    );
    assert_eq!(
        sites[&SiteId::new(callee.clone(), 0)],
        SiteCount {
            passed: 0,
            failed: 3
        }
    );
    // The next request starts its own tally: a caller attributes each
    // request's verdicts without differencing a cumulative table.
    producer.produce(&root(okay.clone())).unwrap();
    let sites = producer.sites();
    assert_eq!(
        sites[&SiteId::new(okay, 0)],
        SiteCount {
            passed: 1,
            failed: 0
        }
    );
    assert!(!sites.contains_key(&SiteId::new(caller, 0)));
    assert!(!sites.contains_key(&SiteId::new(callee, 0)));
    assert_eq!(producer.last_owned_bytes(), 0);
}

#[test]
fn successful_input_retains_its_owned_bytes_and_failure_clears_them() {
    use austen_lib::gen_dsl::{IntegerBaseType, IntegerType, Sctype, Sign};
    let ct = Sctype::Integer(IntegerType::Signed(IntegerBaseType::Int));
    let pointer = sym("pointer", 1);
    let good = sym("good", 100);
    let bad = sym("bad", 200);
    let body = GenTerm::let_star(
        (
            pointer.clone(),
            GenTerm::arbitrary(BaseType::loc_to(ct.clone())),
        ),
        GenTerm::asgn(
            IndexTerm::sym(pointer, BaseType::loc_to(ct.clone())),
            ct,
            IndexTerm::num_lit(7.into(), &BaseType::Bits(Sign::Signed, 32)).unwrap(),
            GenTerm::return_(IndexTerm::unit()),
        ),
    );
    let module = Arc::new(GenModule::of_defs(vec![
        (good.clone(), definition(good.clone(), body)),
        (bad.clone(), definition(bad.clone(), asserted(false))),
    ]));
    let mut producer = SeededBennet::seeded(module, heap(), 32, 0).unwrap();
    producer.produce(&root(good.clone())).unwrap();
    assert_eq!(producer.last_owned_bytes(), 4);
    assert_eq!(producer.sites()[&SiteId::new(good, 2)].passed, 1);
    assert!(producer.produce(&root(bad)).is_err());
    assert_eq!(producer.last_owned_bytes(), 0);
}

#[test]
fn an_accepted_attempt_keeps_its_recovered_backtracks() {
    let name = sym("recover", 100);
    let value = sym("value", 1);
    let body = GenTerm::let_star(
        (value.clone(), GenTerm::arbitrary(BaseType::Bool)),
        GenTerm::assert(
            LogicalConstraint::T(IndexTerm::sym(value, BaseType::Bool)),
            GenTerm::return_(IndexTerm::unit()),
        ),
    );
    let module = Arc::new(GenModule::of_defs(vec![(
        name.clone(),
        definition(name.clone(), body),
    )]));
    for seed in 0..32 {
        let mut producer = SeededBennet::seeded(module.clone(), heap(), 1, seed).unwrap();
        producer.produce(&root(name.clone())).unwrap();
        let count = producer.sites()[&SiteId::new(name.clone(), 2)];
        assert_eq!(count.passed, 1);
        if count.failed > 0 {
            assert_eq!(count.failed, producer.rejections().total());
            return;
        }
    }
    panic!("the seed sample should include a recovered false draw");
}
