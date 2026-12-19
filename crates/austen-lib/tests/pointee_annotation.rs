//! `annotate_pointees` against a *converted* specification, rather than a
//! hand-built term.
//!
//! The pass itself is `austen_lib::gen_dsl::passes::pointees`. These two
//! cases start from `fixtures/specs/list.json`: they ask whether the pass
//! lands on the shape *this crate's conversion actually produces*, which is
//! the question a hand-built term cannot answer. This integration test
//! combines the specification front end with the shared generator pass.

use austen_lib::gen_dsl::passes::annotate_pointees;
use austen_lib::gen_dsl::{GenDef, GenModule, GenTerm, GenTermKind, Sctype, Sym};

/// The `list` fixture's specification, converted — the pass's real input.
fn converted_list() -> GenModule {
    let module =
        austen_lib::spec::SpecModule::from_json(include_str!("../../../fixtures/specs/list.json"))
            .expect("parse the list fixture");
    austen_lib::spec::transform(&module, austen_lib::gen_dsl::passes::PassProfile::NONE)
        .expect("convert")
        .production
}

/// `struct List`, as the fixture's own conversion tags it.
fn node_ct(ctx: &GenModule) -> Sctype {
    let (tag, _) = ctx
        .structs
        .iter()
        .find(|(tag, _): &&(Sym, _)| tag.name.as_deref() == Some("List"))
        .expect("the fixture declares struct List");
    Sctype::Struct(tag.clone())
}

/// Every choice site's pointee, in term order.
fn pointees(def: &GenDef) -> Vec<Option<Sctype>> {
    fn walk(term: &GenTerm, out: &mut Vec<Option<Sctype>>) {
        match &term.term {
            GenTermKind::Arbitrary => out.push(term.bt.pointee().cloned()),
            GenTermKind::WriteChoice { rest, .. } => walk(rest, out),
            GenTermKind::LetStar { value, rest, .. } => {
                walk(value, out);
                walk(rest, out);
            }
            GenTermKind::Asgn { rest, .. }
            | GenTermKind::Assert { rest, .. }
            | GenTermKind::Scope { body: rest, .. }
            | GenTermKind::Map { body: rest, .. } => walk(rest, out),
            GenTermKind::Ite { then_, else_, .. } => {
                walk(then_, out);
                walk(else_, out);
            }
            GenTermKind::Return(_) | GenTermKind::Call { .. } => {}
        }
    }
    let mut out = Vec::new();
    walk(&def.body, &mut out);
    out
}

#[test]
fn a_claim_reached_through_a_struct_member_still_lands() {
    // The linked-list shape, whole: the drawn `next` reaches the recursive
    // call only through `StructMember(H, next)`, and the callee is the
    // definition being annotated.
    let ctx = converted_list();
    let node = node_ct(&ctx);
    let (_, pred) = ctx
        .defs
        .iter()
        .find(|(sym, _)| sym.name.as_deref() == Some("IntList"))
        .expect("the predicate converted");
    assert_eq!(
        pointees(pred),
        // The node's members are drawn last-first: `next`, then `value`.
        vec![Some(node.clone()), None],
        "the node's next draw is sized as a whole node"
    );
    let (_, spec) = &ctx.defs[0];
    assert_eq!(
        pointees(spec),
        vec![Some(node)],
        "the head pointer is sized by the predicate's own claim"
    );
}

#[test]
fn annotating_twice_changes_nothing() {
    let ctx = converted_list();
    let mut defs = ctx.defs.clone();
    annotate_pointees(&mut defs, &ctx.structs);
    assert_eq!(defs, ctx.defs, "the pass is idempotent");
}
