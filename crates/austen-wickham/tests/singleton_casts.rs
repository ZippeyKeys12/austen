//! Cast singleton specialization must preserve the frozen wire's constraints:
//! widening may have no preimage, while narrowing may have several.

use std::sync::Arc;

use austen_lib::gen_dsl::passes::PassOptions;
use austen_lib::gen_dsl::{
    BaseType, Env, GenDef, GenFailure, GenModule, GenTerm, Incoming, IndexTerm, LogicalConstraint,
    Scalar, Sign, Sym, SymGen, TapeParser, TestCaseSize, TreeLinearizer, TreeProducer, Value,
    stage_module,
};
use austen_wickham::{PASSES, SeededWickham};

mod common;

use common::heap;

fn sym(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn bits(width: u16) -> BaseType {
    BaseType::Bits(Sign::Unsigned, width)
}

fn literal(value: i128, bt: &BaseType) -> IndexTerm {
    IndexTerm::num_lit(value.into(), bt).expect("representable literal")
}

fn assertion(lhs: IndexTerm, rhs: IndexTerm, rest: GenTerm) -> GenTerm {
    GenTerm::assert(LogicalConstraint::T(IndexTerm::eq(lhs, rhs)), rest)
}

fn check_cast(
    source_width: u16,
    target_width: u16,
    rhs: i128,
    pinned: Option<i128>,
    expected: Option<i128>,
) {
    // Exercise both compile-time folding and a parameter checked only at runtime.
    for dynamic_rhs in [false, true] {
        let source = bits(source_width);
        let target = bits(target_width);
        let name = sym("cast_singleton", 0);
        let x = sym("x", 1);
        let rhs_parameter = sym("rhs", 2);
        let rhs_term = if dynamic_rhs {
            IndexTerm::sym(rhs_parameter.clone(), target.clone())
        } else {
            literal(rhs, &target)
        };
        let variable = IndexTerm::sym(x.clone(), source.clone());
        let mut rest = GenTerm::return_(variable.clone());
        if let Some(value) = pinned {
            rest = assertion(variable.clone(), literal(value, &source), rest);
        }
        let body = GenTerm::let_star(
            (x, GenTerm::arbitrary(source.clone())),
            assertion(IndexTerm::cast(target.clone(), variable), rhs_term, rest),
        );
        let definition = GenDef {
            filename: String::new(),
            name: name.clone(),
            recursive: false,
            spec: true,
            iargs: if dynamic_rhs {
                vec![(rhs_parameter.clone(), target.clone())]
            } else {
                vec![]
            },
            oarg: source.clone(),
            c_types: None,
            size_arg: None,
            rec_size_arg: None,
            heap_base_arg: None,
            heap_size_arg: None,
            body,
        };
        let staged = stage_module(
            GenModule::of_defs(vec![(name, definition)]),
            SymGen::starting_at(100),
            PASSES,
            PassOptions::NONE,
            &mut |_, _, _| {},
        )
        .expect("cast source stages");
        let size = TestCaseSize::new(1).expect("one is a valid size");
        let bind_rhs = |root| {
            if dynamic_rhs {
                GenTerm::let_star(
                    (
                        rhs_parameter.clone(),
                        GenTerm::return_(literal(rhs, &target)),
                    ),
                    root,
                )
            } else {
                root
            }
        };
        let production_root = bind_rhs(
            staged.production.defs[0]
                .1
                .root_call_with_size(size, heap()),
        );
        let wire_root = bind_rhs(staged.wire.defs[0].1.root_call_with_size(size, heap()));
        let production = Arc::new(staged.production);
        let incoming = Incoming::from(heap());
        let linearizer = TreeLinearizer::new(&staged.wire, &incoming);
        let parser = TapeParser::new(&staged.wire, &incoming);
        for seed in 0..4 {
            let mut engine = SeededWickham::seeded(Arc::clone(&production), heap(), 1, seed)
                .expect("valid production module");
            let (tree, expected) = match (engine.produce(&production_root), expected) {
                (Err(GenFailure::RetriesExhausted { .. }), None) => continue,
                (Ok(tree), Some(expected)) => (tree, expected),
                (result, expected) => panic!("seed {seed}: expected {expected:?}, got {result:?}"),
            };
            wire_root
                .validate_in(&staged.wire, Some(heap()), &tree)
                .expect("the specialized tree satisfies the original constraints");
            let tape = linearizer
                .linearize(&wire_root, Env::new(), &tree)
                .expect("the specialized tree linearizes against the frozen wire");
            let parsed = parser
                .parse(&wire_root, Env::new(), tape.as_bytes())
                .expect("the frozen wire parses the specialized tree's tape");
            assert_eq!(
                parsed.ret,
                Some(Value::Scalar(
                    Scalar::bits(Sign::Unsigned, source_width, expected).expect("nonzero width")
                ))
            );
        }
    }
}

#[test]
fn an_impossible_widening_equality_produces_no_tree() {
    check_cast(8, 16, 256, None, None);
}

#[test]
fn a_narrowing_equality_keeps_the_preimage_selected_by_another_constraint() {
    check_cast(16, 8, 1, Some(257), Some(257));
}

#[test]
fn a_valid_widening_singleton_still_produces_a_wire_valid_tree() {
    check_cast(8, 16, 123, None, Some(123));
}
