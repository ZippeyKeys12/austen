//! Aggregate updates simplified only in the production module retain the
//! same concrete return value when the frozen wire module parses the tree.

mod common;

use std::sync::Arc;

use austen_lib::gen_dsl::passes::{PassOptions, PassProfile};
use austen_lib::gen_dsl::{
    BaseType, Env, GenDef, GenModule, GenTerm, Id, Incoming, IndexTerm, Sign, Sym, SymGen,
    TapeParser, Term, TestCaseSize, TreeLinearizer, stage_module,
};

use common::{accepted_trees, heap};

fn sym(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn u8t(value: i128) -> IndexTerm {
    let bt = BaseType::Bits(Sign::Unsigned, 8);
    IndexTerm::num_lit(value.into(), &bt).expect("u8 literal")
}

fn source() -> GenModule {
    let name = sym("aggregate_updates", 1);
    let tag = sym("Cell", 2);
    let value = Id("value".into());
    let struct_bt = BaseType::Struct(tag.clone());
    let u8_bt = BaseType::Bits(Sign::Unsigned, 8);

    let struct_update = IndexTerm {
        term: Term::StructUpdate {
            target: Box::new(IndexTerm {
                term: Term::Struct(tag, vec![(value.clone(), u8t(1))]),
                bt: struct_bt.clone(),
            }),
            member: value.clone(),
            value: Box::new(u8t(2)),
        },
        bt: struct_bt,
    };
    let struct_value = IndexTerm {
        term: Term::StructMember(Box::new(struct_update), value.clone()),
        bt: u8_bt.clone(),
    };

    let inner_record_bt = BaseType::Record(vec![(value.clone(), u8_bt.clone())]);
    let record_update = IndexTerm {
        term: Term::RecordUpdate {
            target: Box::new(IndexTerm {
                term: Term::Record(vec![(value.clone(), u8t(3))]),
                bt: inner_record_bt.clone(),
            }),
            member: value.clone(),
            value: Box::new(u8t(4)),
        },
        bt: inner_record_bt,
    };
    let record_value = IndexTerm {
        term: Term::RecordMember(Box::new(record_update), value),
        bt: u8_bt.clone(),
    };

    let struct_arg = Id("struct_arg".into());
    let record_arg = Id("record_arg".into());
    let result_bt = BaseType::Record(vec![
        (struct_arg.clone(), u8_bt.clone()),
        (record_arg.clone(), u8_bt),
    ]);
    let result = IndexTerm {
        term: Term::Record(vec![(struct_arg, struct_value), (record_arg, record_value)]),
        bt: result_bt.clone(),
    };
    let definition = GenDef {
        filename: String::new(),
        recursive: false,
        spec: true,
        name: name.clone(),
        iargs: vec![],
        oarg: result_bt,
        c_types: None,
        body: GenTerm::return_(result),
        size_arg: None,
        rec_size_arg: None,
        heap_base_arg: None,
        heap_size_arg: None,
    };
    GenModule::of_defs(vec![(name, definition)])
}

#[test]
fn production_aggregate_update_folds_still_parse_through_the_wire() {
    let staged = stage_module(
        source(),
        SymGen::starting_at(100),
        PassProfile::NONE,
        PassOptions::NONE,
        &mut |_, _, _| {},
    )
    .expect("aggregate-update source stages");
    assert_ne!(
        staged.production.defs[0].1.body, staged.wire.defs[0].1.body,
        "the production simplifier should fold the updates after the wire fork"
    );

    let size = TestCaseSize::new(1).expect("one is a valid test-case size");
    let production_root = staged.production.defs[0]
        .1
        .root_call_with_size(size, heap());
    let wire_root = staged.wire.defs[0].1.root_call_with_size(size, heap());
    let production = Arc::new(staged.production);
    let trees = accepted_trees(
        &production,
        &production_root,
        &staged.wire,
        &wire_root,
        0,
        false,
    );
    assert_eq!(trees.len(), 1, "the zero-draw producer has one outcome");

    let incoming = Incoming::from(heap());
    let tape = TreeLinearizer::new(&staged.wire, &incoming)
        .linearize(&wire_root, Env::new(), &trees[0])
        .expect("the production tree linearizes against the frozen wire");
    let parsed = TapeParser::new(&staged.wire, &incoming)
        .parse(&wire_root, Env::new(), tape.as_bytes())
        .expect("the frozen wire parses its tape");
    assert_eq!(parsed.args(), Some(vec![2, 4]));
}
