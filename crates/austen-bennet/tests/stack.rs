//! Dynamic generator depth must cost continuation storage, not Rust stack.

use std::sync::Arc;

use austen_bennet::{RejectReason, SeededBennet};
use austen_lib::gen_dsl::{
    BaseType, BinOp, GenDef, GenFailure, GenModule, GenTerm, IndexTerm, Label, LogicalConstraint,
    Region, Sign, Sym, Term, TreeProducer,
};

fn sym(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn bits(n: u64) -> IndexTerm {
    IndexTerm::num_lit(n.into(), &BaseType::Bits(Sign::Unsigned, 64)).unwrap()
}

fn binary(op: BinOp, left: IndexTerm, right: IndexTerm, bt: BaseType) -> IndexTerm {
    IndexTerm {
        term: Term::Binop(op, Box::new(left), Box::new(right)),
        bt,
    }
}

/// The syntax has only nine bindings per definition, but the recursion keeps
/// more than four hundred bindings live. Construction, validation, and Drop
/// therefore do not depend on a deeply nested source term.
fn recursive_module(calls: u64) -> (Arc<GenModule>, GenTerm) {
    let entry = sym("entry", 0);
    let descend = sym("descend", 1);
    let count = sym("count", 2);
    let accepted = sym("accepted", 3);
    let result = sym("result", 4);
    let selected = sym("selected", 5);
    let output = sym("output", 6);
    let u64t = BaseType::Bits(Sign::Unsigned, 64);
    let count_value = IndexTerm::sym(count.clone(), u64t.clone());
    let accepted_value = IndexTerm::sym(accepted.clone(), BaseType::Bool);
    let mut body = GenTerm::ite(
        binary(BinOp::Eq, count_value.clone(), bits(0), BaseType::Bool),
        GenTerm::assert(
            LogicalConstraint::T(accepted_value.clone()),
            GenTerm::return_(accepted_value.clone()),
        ),
        GenTerm::let_star(
            (
                result.clone(),
                GenTerm::call(
                    descend.clone(),
                    vec![
                        binary(BinOp::Sub, count_value, bits(1), u64t.clone()),
                        accepted_value,
                    ],
                    BaseType::Bool,
                ),
            ),
            GenTerm::return_(IndexTerm::sym(result, BaseType::Bool)),
        ),
    );
    for i in 0..8 {
        body = GenTerm::let_star((sym("padding", 10 + i), GenTerm::return_(bits(i))), body);
    }
    let recursive = GenDef {
        filename: String::new(),
        recursive: true,
        spec: false,
        name: descend.clone(),
        iargs: vec![(count, u64t), (accepted, BaseType::Bool)],
        oarg: BaseType::Bool,
        c_types: None,
        size_arg: None,
        rec_size_arg: None,
        heap_base_arg: None,
        heap_size_arg: None,
        body,
    };
    let selected_value = IndexTerm::sym(selected.clone(), BaseType::Bool);
    let output_value = IndexTerm::sym(output.clone(), BaseType::Bool);
    let entry_def = GenDef {
        filename: String::new(),
        recursive: false,
        spec: true,
        name: entry.clone(),
        iargs: vec![],
        oarg: BaseType::Bool,
        c_types: None,
        size_arg: None,
        rec_size_arg: None,
        heap_base_arg: None,
        heap_size_arg: None,
        body: GenTerm::recorded_arbitrary(
            Label(0),
            selected,
            BaseType::Bool,
            GenTerm::let_star(
                (
                    output,
                    GenTerm::call(
                        descend.clone(),
                        vec![bits(calls), selected_value],
                        BaseType::Bool,
                    ),
                ),
                GenTerm::write_choice(
                    Label(1),
                    output_value.clone(),
                    GenTerm::return_(output_value),
                ),
            ),
        ),
    };
    let module = Arc::new(GenModule::of_defs(vec![
        (entry.clone(), entry_def),
        (descend, recursive),
    ]));
    (module, GenTerm::call(entry, vec![], BaseType::Bool))
}

#[test]
fn deep_continuations_return_values_and_retry_the_outer_draw_on_a_small_stack() {
    let (module, root) = recursive_module(50);
    let heap = Region {
        base: 0x10000,
        size: austen_lib::gen_dsl::DEFAULT_HEAP_BYTES,
    };
    // Build the engine outside the bounded-stack worker: the assertion is
    // about executing the generator, including both success and blame unwind.
    let producers: Vec<_> = (0..16)
        .map(|seed| SeededBennet::seeded(Arc::clone(&module), heap, 1, seed).unwrap())
        .collect();
    let failures = std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(move || {
            let mut failures = 0;
            for mut producer in producers {
                let tree = producer
                    .produce(&root)
                    .expect("the deepest assertion must reach the outer draw's retry");
                assert_eq!(tree.root.choices.len(), 2);
                assert!(tree.root.scopes.is_empty());
                assert_eq!(tree.root.choices[&Label(0)].value(), 1);
                assert_eq!(tree.root.choices[&Label(1)].value(), 1);
                failures += producer.rejections().get(RejectReason::AssertFailed);
                assert_eq!(producer.rejections().get(RejectReason::LetExhausted), 0);
                assert_eq!(producer.rejections().get(RejectReason::CallDepth), 0);
            }
            failures
        })
        .unwrap()
        .join()
        .unwrap();
    assert!(
        failures > 0,
        "the seeds must exercise retry after deep failure"
    );
}

#[test]
fn the_call_depth_guard_rejects_before_the_small_stack_is_exhausted() {
    let (module, root) = recursive_module(100);
    let heap = Region {
        base: 0x10000,
        size: austen_lib::gen_dsl::DEFAULT_HEAP_BYTES,
    };
    let mut producer = SeededBennet::seeded(module, heap, 1, 0)
        .unwrap()
        .with_max_backtracks(0);
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(move || {
            assert_eq!(
                producer.produce(&root),
                Err(GenFailure::RetriesExhausted { attempts: 1 })
            );
            assert_eq!(producer.rejections().get(RejectReason::CallDepth), 1);
            assert_eq!(producer.rejections().get(RejectReason::LetExhausted), 0);
            assert_eq!(producer.rejections().get(RejectReason::AssertFailed), 0);
        })
        .unwrap()
        .join()
        .unwrap();
}
