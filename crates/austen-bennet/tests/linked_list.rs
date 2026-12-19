//! The linked-list example — CN's canonical test-generation fixture
//! (`cn/tests/cn-test-gen/src/list_seg.pass.c`) — and how allocation repair
//! materializes it.
//!
//! ```c
//! struct List { unsigned int value; struct List *next; };
//! predicate [rec] IntList ListSegment(pointer from, pointer to) {
//!   if (ptr_eq(from, to)) { return Nil {}; }
//!   else {
//!     take head = Owned<struct List>(from);
//!     take tail = ListSegment(head.next, to);
//!     return Cons { head: head.value, tail: tail };
//!   }
//! }
//! ```
//!
//! The definitions are **converted from the specification language** rather
//! than hand-built: what this engine has to generate for is what a
//! specification really converts to, and `austen-lib/tests/list_segment.rs`
//! separately pins that conversion term for term.
//!
//! A node is claimed by one whole-struct `asgn` at the pointer that was drawn
//! for it. With no ownership demand yet, Bennet first takes its NULL coin and
//! otherwise draws one sized `u64`; the failed assignment teaches its binder
//! the required allocation, and the binder replays without spending the
//! ordinary backtrack budget.

use std::sync::Arc;

use austen_bennet::{DEFAULT_MAX_ATTEMPTS, RejectReason, SeededBennet};
use austen_lib::gen_dsl::{
    BaseType, BinOp, ChoiceTree, Const, GenFailure, GenModule, GenTerm, Id, IndexTerm, Region,
    Scope, Sctype, Sym, Term, TreeProducer,
};

/// `sizeof(struct List)` under LP64: value@0 (4 bytes), next@8.
const NODE_BYTES: u64 = 16;
/// Enough recursion budget to reach five-node lists without making this
/// recursive interpreter test depend on the test thread's stack size.
const LIST_SIZE: u64 = 10;

fn heap() -> Region {
    Region {
        base: 0x10000,
        size: austen_lib::gen_dsl::DEFAULT_HEAP_BYTES,
    }
}

fn s(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn it(term: Term, bt: BaseType) -> IndexTerm {
    IndexTerm { term, bt }
}

fn var(sym: &Sym, bt: BaseType) -> IndexTerm {
    it(Term::Sym(sym.clone()), bt)
}

fn list_tag() -> Sym {
    s("List", 40)
}

fn list_sym() -> Sym {
    s("IntList", 100)
}

/// The specification, converted: `sll_spec(struct List *xs)` with
/// `take l = IntList(xs)`.
struct Modules {
    entry: Sym,
    production: GenModule,
    wire: GenModule,
}

fn spec_modules() -> Modules {
    use austen_lib::spec::{
        ArgType, CType, Clause, Field, FunctionSpec, Init, Lat, PackingFt, PredicateDef, Request,
        RequestName, SpecModule, TypeDef,
    };

    let ptr_to_list = || CType::Pointer {
        pointee: Box::new(CType::Named {
            name: "List".into(),
        }),
    };
    let node_bt = BaseType::Struct(list_tag());
    let p = s("p", 1);
    let returns_p: PackingFt = Lat::I(var(&p, BaseType::Loc(None)));
    let h = s("H", 4);
    let h_next = it(
        Term::StructMember(Box::new(var(&h, node_bt.clone())), Id("next".into())),
        BaseType::Loc(None),
    );
    let take_node: PackingFt = Lat::Resource(
        (
            h,
            (
                Request::P {
                    name: RequestName::Owned(Sctype::Struct(list_tag()), Init::Init),
                    pointer: var(&p, BaseType::Loc(None)),
                    iargs: vec![],
                },
                node_bt,
            ),
        ),
        Box::new(Lat::Resource(
            (
                s("tail", 5),
                (
                    Request::P {
                        name: RequestName::PName(list_sym()),
                        pointer: h_next,
                        iargs: vec![],
                    },
                    BaseType::Loc(None),
                ),
            ),
            Box::new(returns_p.clone()),
        )),
    );
    let xs = s("xs", 10);
    let module = SpecModule {
        filename: String::new(),
        next_sym: Some(200),
        types: vec![TypeDef {
            name: "List".into(),
            tag: Some(list_tag()),
            fields: vec![
                Field {
                    name: "value".into(),
                    ty: CType::Int {
                        bits: 32,
                        signed: false,
                    },
                },
                Field {
                    name: "next".into(),
                    ty: ptr_to_list(),
                },
            ],
        }],
        predicates: vec![PredicateDef {
            name: list_sym(),
            pointer: p.clone(),
            iargs: vec![],
            oarg: BaseType::Loc(None),
            clauses: Some(vec![
                Clause {
                    guard: it(
                        Term::Binop(
                            BinOp::Eq,
                            Box::new(var(&p, BaseType::Loc(None))),
                            Box::new(it(Term::Const(Const::Null), BaseType::Loc(None))),
                        ),
                        BaseType::Bool,
                    ),
                    packing_ft: returns_p,
                },
                Clause {
                    guard: it(Term::Const(Const::Bool(true)), BaseType::Bool),
                    packing_ft: take_node,
                },
            ]),
        }],
        functions: vec![FunctionSpec {
            generator: None,
            linkage: Default::default(),
            name: "sll_spec".into(),
            params: vec![Field {
                name: "xs".into(),
                ty: ptr_to_list(),
            }],
            ret: CType::Void,
            internal: Some(ArgType::Computational(
                (xs.clone(), BaseType::Loc(None)),
                Box::new(ArgType::L(Lat::Resource(
                    (
                        s("l", 11),
                        (
                            Request::P {
                                name: RequestName::PName(list_sym()),
                                pointer: var(&xs, BaseType::Loc(None)),
                                iargs: vec![],
                            },
                            BaseType::Loc(None),
                        ),
                    ),
                    Box::new(Lat::I(())),
                ))),
            )),
            ensures: austen_lib::spec::Ensures::assert_true(s("return", 12)),
        }],
        ..SpecModule::default()
    };
    let conversion = austen_lib::spec::transform(&module, austen_bennet::PASSES).expect("convert");
    let entry = conversion.functions[0].generator.clone();
    Modules {
        entry,
        production: conversion.production,
        wire: conversion.wire,
    }
}

struct TestBennet {
    engine: SeededBennet,
    root: GenTerm,
}

impl TestBennet {
    fn produce(&mut self) -> Result<ChoiceTree, GenFailure> {
        TreeProducer::produce(&mut self.engine, &self.root)
    }

    fn with_max_backtracks(mut self, max: u32) -> Self {
        self.engine = self.engine.with_max_backtracks(max);
        self
    }
}

impl std::ops::Deref for TestBennet {
    type Target = SeededBennet;

    fn deref(&self) -> &Self::Target {
        &self.engine
    }
}

fn engine_at_size(modules: &Modules, attempts: u32, seed: u64, size: u64) -> TestBennet {
    let def = modules
        .production
        .generator(&modules.entry)
        .expect("production generator");
    let root = def.root_call_with_size(
        austen_lib::gen_dsl::TestCaseSize::new(size).expect("the requested size is valid"),
        heap(),
    );
    let engine = SeededBennet::seeded(Arc::new(modules.production.clone()), heap(), attempts, seed)
        .expect("valid production module");
    TestBennet { engine, root }
}

/// The produced list's length: the live `IntList` → `else` nestings from the
/// root; the terminal empty call is omitted.
/// Navigation is [`Scope::child_tagged`] — by the minted keys' tags.
fn list_len(tree: &ChoiceTree) -> usize {
    fn nodes(call_scope: &Scope) -> usize {
        match call_scope.child_tagged("else") {
            Some(e) => 1 + e.child_tagged("IntList").map_or(0, nodes),
            None => 0,
        }
    }
    tree.root.child_tagged("IntList").map_or(0, nodes)
}

/// Parse a wire-linearized production tree and tie the concrete call and heap
/// image back to its post-`reify_tree` aggregate choices.
fn assert_wire_parse(modules: &Modules, tree: &ChoiceTree, tape: &[u8], seed: u64) {
    let parsed = modules
        .wire
        .function_generator(&modules.entry)
        .expect("wire function generator")
        .parse_in(&modules.wire, Some(heap()), tape)
        .unwrap_or_else(|e| panic!("seed {seed}: parse: {e:?}"));
    let head = tree
        .root
        .choices
        .values()
        .next()
        .expect("the root pointer choice")
        .value();
    assert_eq!(parsed.args(), Some(vec![head]), "seed {seed}: C arguments");
    assert_eq!(
        parsed.writes.len(),
        list_len(tree),
        "seed {seed}: one rendered write per node"
    );
    if parsed.writes.is_empty() {
        assert_eq!(head, 0, "seed {seed}: an empty list starts at NULL");
        assert!(
            tree.root.child_tagged("IntList").is_none(),
            "seed {seed}: the empty root call is omitted"
        );
        return;
    }

    let mut addr = head as u64;
    let mut call = tree
        .root
        .child_tagged("IntList")
        .expect("the root IntList scope");
    for (index, write) in parsed.writes.iter().enumerate() {
        let node_scope = call
            .child_tagged("else")
            .expect("a scope for each parsed node");
        let node = node_scope
            .choices
            .values()
            .next()
            .expect("the aggregate node choice");
        let [value, next] = node.members() else {
            panic!("seed {seed}: node {index} was not the recorded List aggregate");
        };
        let next = next.value() as u64;

        assert_eq!(write.addr, addr, "seed {seed}: node {index} address");
        assert_eq!(write.bytes.len(), NODE_BYTES as usize);
        assert_eq!(
            write.bytes[0..4],
            (value.value() as u32).to_le_bytes(),
            "seed {seed}: node {index} value"
        );
        assert_eq!(write.bytes[4..8], [0; 4], "seed {seed}: node padding");
        assert_eq!(
            write.bytes[8..16],
            next.to_le_bytes(),
            "seed {seed}: node {index} next"
        );

        addr = next;
        if index + 1 < parsed.writes.len() {
            call = node_scope
                .child_tagged("IntList")
                .expect("the recursive IntList scope");
        } else {
            assert!(
                node_scope.child_tagged("IntList").is_none(),
                "seed {seed}: terminal empty call is omitted"
            );
        }
    }
    assert_eq!(addr, 0, "seed {seed}: the rendered list is NULL-terminated");
}

/// Every accepted production tree validates under the wire context and heap,
/// translates with that same wire definition, and reconstructs to itself.
///
/// The middle one is the property a backtracking producer can break and a
/// rejection-sampling one cannot: an abandoned path can leave choices or
/// explicit scopes the term never reads, which `translate_in` refuses — and
/// which the driver meets as an `.expect`, mid-campaign.
fn conforms(modules: &Modules, tree: &ChoiceTree, seed: u64) {
    let wire = modules
        .wire
        .function_generator(&modules.entry)
        .expect("wire function generator");
    wire.validate_in(&modules.wire, Some(heap()), tree)
        .unwrap_or_else(|e| panic!("seed {seed}: validate: {e:?}"));
    let tape = wire
        .translate_in(&modules.wire, tree)
        .unwrap_or_else(|e| panic!("seed {seed}: translate: {e:?}"));
    assert_eq!(
        wire.reconstruct_in(&modules.wire, &tape).unwrap(),
        *tree,
        "seed {seed}: reconstruct round-trip"
    );
    assert_wire_parse(modules, tree, tape.as_bytes(), seed);
}

#[test]
fn the_converted_generator_materializes_chains() {
    let modules = spec_modules();
    let mut accepted = 0;
    let mut lengths = Vec::new();
    for seed in 0..100 {
        let mut g = engine_at_size(&modules, DEFAULT_MAX_ATTEMPTS, seed, LIST_SIZE);
        match g.produce() {
            Ok(tree) => {
                accepted += 1;
                lengths.push(list_len(&tree));
                conforms(&modules, &tree, seed);
            }
            Err(GenFailure::RetriesExhausted { .. }) => {}
            Err(failure) => panic!("seed {seed}: structural failure {failure:?}"),
        }
    }
    assert_eq!(accepted, 100, "every seed should produce a chain");
    let longest = lengths.iter().copied().max().unwrap();
    assert!(longest >= 3, "longest chain was {longest}");
}

/// A bug that fires at **five** nodes is out of reach for a generator that
/// cannot build five. How often this one does is measured here rather than
/// assumed.
#[test]
fn chains_reach_five_nodes() {
    let modules = spec_modules();
    let mut five_or_more = 0;
    for seed in 0..200 {
        let mut g = engine_at_size(&modules, DEFAULT_MAX_ATTEMPTS, seed, LIST_SIZE);
        if let Ok(tree) = g.produce()
            && list_len(&tree) >= 5
        {
            five_or_more += 1;
            conforms(&modules, &tree, seed);
        }
    }
    assert!(
        five_or_more >= 20,
        "only {five_or_more}/200 seeds reached five nodes"
    );
}

/// Assignment repair is independent of the ordinary per-binder retry budget.
/// Every nonempty list below starts with the non-NULL arm of a demand-free
/// sized `u64` pointer, so producing any node with that budget at zero proves
/// that its failed `asgn` learned an ownership demand and replayed for free. A
/// smaller explicit size keeps this focused check away from the recursion
/// limit.
#[test]
fn allocation_repair_materializes_chains_without_ordinary_backtracks() {
    let modules = spec_modules();
    let mut accepted = 0;
    let mut nodes = 0u64;
    let mut repaired = 0;
    for seed in 0..100 {
        let mut g =
            engine_at_size(&modules, DEFAULT_MAX_ATTEMPTS, seed, LIST_SIZE).with_max_backtracks(0);
        if let Ok(tree) = g.produce() {
            accepted += 1;
            nodes += list_len(&tree) as u64;
            conforms(&modules, &tree, seed);
        }
        repaired += g.rejections().get(RejectReason::AsgnOutOfBounds);
    }
    assert_eq!(accepted, 100, "every seed should produce a chain");
    assert!(nodes > 0, "all chains were empty");
    assert!(
        repaired >= nodes,
        "{nodes} materialized nodes followed only {repaired} allocation repairs"
    );
}
