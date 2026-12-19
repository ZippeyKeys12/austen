//! The linked-list example: CN's canonical test-generation fixture
//! (`cn/tests/cn-test-gen/src/list_seg.pass.c`, its `ListSegment(xs, NULL)`
//! instantiation) as a hand-written `GenDef` pair that pins the producer shape
//! independently of the full conversion exercised below.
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
//! The port mirrors CN's generator shape decision for decision: the NULL
//! test is a deterministic `ite` on the incoming pointer (never a random
//! selector), the node's members are drawn inside the `let*` that binds the node,
//! *last member first* — CN folds them left, so `next` is drawn before
//! `value` — the whole node is built as one struct value and claimed by ONE
//! `asgn` at `p` — CN's `Owned<struct List>`, 16 padded LP64 bytes via the
//! `GenModule` layout table — *before* the recursive call, and the recursion is
//! on the node's own `next` member (`IntList(H.next)`). One documented
//! deviation: the predicate returns the head pointer rather than a `Cons/Nil`
//! datatype value — datatype values don't exist in the evaluator yet.
//!
//! That claim is machine-checked: `austen-lib/tests/list_segment.rs`
//! converts this predicate from the specification language and asserts the
//! result equals these definitions.

use std::sync::Arc;

use austen_lib::gen_dsl::{
    BaseType, BinOp, ChoiceTree, Const, GenDef, GenFailure, GenModule, GenTerm, GenTermKind, Id,
    IndexTerm, IntegerBaseType, IntegerType, Label, Region, Scalar, Scope, Sctype, Sign, StructDef,
    Sym, Term, TreeProducer, Value,
};
use austen_wickham::{DEFAULT_MAX_ATTEMPTS, DEFAULT_MAX_SIZE, SeededWickham};

/// `sizeof(struct List)` under LP64: value@0 (4 bytes), next@8 — the size
/// each node's pointee annotation resolves to through the layout table, and
/// what a second node needs to fit beside the first node's whole-node write.
const NODE_BYTES: u64 = 16;

mod common;

use common::heap;

fn s(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

fn it(term: Term, bt: BaseType) -> IndexTerm {
    IndexTerm { term, bt }
}

fn u32t() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 32)
}

fn var(sym: &Sym, bt: BaseType) -> IndexTerm {
    it(Term::Sym(sym.clone()), bt)
}

fn arb(label: u32, bt: BaseType) -> GenTerm {
    let drawn = s("recorded", 1_000_000 + u64::from(label));
    GenTerm::recorded_arbitrary_value(Label(label), drawn, bt)
}

/// A draw at `struct List *`: the pointee in its base type sizes the fresh
/// allocation as `sizeof(struct List)` — what the conversion derives from the
/// `Owned<struct List>` claim behind it, and what a second node needs in order
/// to fit beside the first node's write.
fn node_ptr(label: u32) -> GenTerm {
    arb(label, BaseType::loc_to(Sctype::Struct(list_tag())))
}

fn def_of(name: Sym, body: GenTerm) -> GenDef {
    GenDef {
        filename: String::new(),
        recursive: false,
        spec: true,
        oarg: body.bt.clone(),
        name,
        iargs: vec![],
        c_types: None,
        size_arg: None,
        rec_size_arg: None,
        heap_base_arg: None,
        heap_size_arg: None,
        body,
    }
}

fn list_tag() -> Sym {
    s("List", 40)
}

/// `struct List *` — the pointer type a node's `next` member has, and what
/// the node draw's own base type is (`Surface.of_sct` on the declared member).
fn node_ptr_bt() -> BaseType {
    BaseType::loc_to(Sctype::Struct(list_tag()))
}

fn list_sym() -> Sym {
    s("IntList", 100)
}

/// `struct List { unsigned int value; struct List *next; }`.
fn list_struct() -> StructDef {
    StructDef {
        members: vec![
            (
                Id("value".into()),
                Sctype::Integer(IntegerType::Unsigned(IntegerBaseType::Int)),
            ),
            (
                Id("next".into()),
                Sctype::Pointer(Box::new(Sctype::Struct(list_tag()))),
            ),
        ],
    }
}

/// The predicate generator, in CN's shape:
///
/// ```text
/// IntList(p) = if (p == NULL) { return p }
///              else { let* H = (let* t = arbitrary<pointer>();  // Label 0
///                               let* v = arbitrary<u32>();      // Label 1
///                               return struct List { value: v, next: t });
///                     struct List p := H;                 // whole-node claim
///                     let* tail = IntList(H.next);        // AFTER the write
///                     return p }
/// ```
///
/// The member draws sit inside the node's own `let*` and run last-declared
/// first, both because CN's destructuring folds the member list left.
fn int_list_def() -> GenDef {
    let (p, v, t, h) = (s("p", 1), s("v", 2), s("t", 3), s("H", 4));
    let node_bt = BaseType::Struct(list_tag());
    let is_null = it(
        Term::Binop(
            BinOp::Eq,
            Box::new(var(&p, BaseType::Loc(None))),
            Box::new(it(Term::Const(Const::Null), BaseType::Loc(None))),
        ),
        BaseType::Bool,
    );
    let node = it(
        Term::Struct(
            list_tag(),
            vec![
                (Id("value".into()), var(&v, u32t())),
                (Id("next".into()), var(&t, node_ptr_bt())),
            ],
        ),
        node_bt.clone(),
    );
    let h_next = it(
        Term::StructMember(Box::new(var(&h, node_bt)), Id("next".into())),
        BaseType::Loc(None),
    );
    // The members are drawn last-first, inside the binding of the node they
    // assemble — CN's `fold_left` over the member list.
    let node_value = GenTerm::let_star(
        (t.clone(), node_ptr(0)),
        GenTerm::let_star((v.clone(), arb(1, u32t())), GenTerm::return_(node)),
    );
    let else_ = GenTerm::let_star(
        (h.clone(), node_value),
        GenTerm::asgn(
            var(&p, BaseType::Loc(None)),
            Sctype::Struct(list_tag()),
            var(&h, BaseType::Struct(list_tag())),
            GenTerm::let_star(
                (
                    s("tail", 5),
                    GenTerm::scope(
                        "IntList",
                        GenTerm::call(list_sym(), vec![h_next], BaseType::Loc(None)),
                    ),
                ),
                GenTerm::return_(var(&p, BaseType::Loc(None))),
            ),
        ),
    );
    let body = GenTerm::ite(
        is_null,
        GenTerm::scope("then", GenTerm::return_(var(&p, BaseType::Loc(None)))),
        GenTerm::scope("else", else_),
    );
    let mut def = def_of(list_sym(), body);
    def.iargs = vec![(p, BaseType::Loc(None))];
    def.recursive = true;
    def.spec = false;
    def
}

/// The spec generator (CN convention): draw the C function's pointer
/// argument, take the predicate on it, return the record of parameters —
/// a `Record` return doesn't evaluate, which is harmless at the root.
fn spec_def_and_ctx() -> (GenDef, GenModule) {
    let xs = s("xs", 10);
    let record = it(
        Term::Record(vec![(Id("xs".into()), var(&xs, BaseType::Loc(None)))]),
        BaseType::Record(vec![(Id("xs".into()), BaseType::Loc(None))]),
    );
    let body = GenTerm::let_star(
        (xs.clone(), node_ptr(0)),
        GenTerm::let_star(
            (
                s("l", 11),
                GenTerm::scope(
                    "IntList",
                    GenTerm::call(
                        list_sym(),
                        vec![var(&xs, BaseType::Loc(None))],
                        BaseType::Loc(None),
                    ),
                ),
            ),
            GenTerm::return_(record),
        ),
    );
    let ctx = GenModule {
        defs: vec![(list_sym(), int_list_def())],
        structs: vec![(list_tag(), list_struct())],
        functions: vec![],
        datatypes: vec![],
        globals: vec![],
    };
    let def = def_of(s("sll_spec", 200), body);
    // Hand-written, so nothing upstream vouches for the precondition every walk
    // below assumes — conversion is what checks it for a real specification.
    // Assert it here, which also pins that the pair is shaped like converted
    // output.
    assert_eq!(def.well_scoped(), Ok(()));
    for (_, callee) in &ctx.defs {
        assert_eq!(callee.well_scoped(), Ok(()));
    }
    (def, ctx)
}

fn engine(seed: u64) -> TestWickham {
    let (def, ctx) = spec_def_and_ctx();
    seeded(def, ctx, heap(), DEFAULT_MAX_ATTEMPTS, seed)
}

fn seeded(
    def: GenDef,
    mut module: GenModule,
    incoming: Region,
    max_attempts: u32,
    seed: u64,
) -> TestWickham {
    let generator = def.name.clone();
    let root = GenTerm::call(generator.clone(), vec![], def.oarg.clone());
    module.defs.insert(0, (generator.clone(), def));
    let engine = SeededWickham::seeded(Arc::new(module), incoming, max_attempts, seed)
        .expect("the hand-written module is valid");
    TestWickham { engine, root }
}

struct TestWickham {
    engine: SeededWickham,
    root: GenTerm,
}

impl TestWickham {
    fn produce(&mut self) -> Result<ChoiceTree, GenFailure> {
        TreeProducer::produce(&mut self.engine, &self.root)
    }
}

/// The same predicate written in the specification language, so the
/// conversion can be run against the engine rather than only compared term
/// for term (which `austen-lib/tests/list_segment.rs` does).
fn sll_module() -> austen_lib::spec::SpecModule {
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
    SpecModule {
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
    }
}

fn converted_modules() -> (Sym, Arc<GenModule>, Arc<GenModule>) {
    let conversion =
        austen_lib::spec::transform(&sll_module(), austen_wickham::PASSES).expect("convert");
    let generator = conversion.functions[0].generator.clone();
    conversion
        .production
        .function_generator(&generator)
        .expect("production function generator");
    conversion
        .wire
        .function_generator(&generator)
        .expect("wire function generator");
    (
        generator,
        Arc::new(conversion.production),
        Arc::new(conversion.wire),
    )
}

fn function_generator<'a>(module: &'a GenModule, generator: &Sym) -> &'a GenDef {
    module
        .function_generator(generator)
        .expect("the converted function generator was validated")
}

fn converted_root(generator: &Sym, module: &GenModule) -> GenTerm {
    function_generator(module, generator).root_call_with_size(
        austen_lib::gen_dsl::TestCaseSize::new(DEFAULT_MAX_SIZE)
            .expect("the default size is valid"),
        heap(),
    )
}

/// Sizing is wire-neutral where the wire can see it: a tree the *sized*
/// module produces linearizes against the *unsized* boundary output (the
/// observed pre-sizing `reify_tree` stage) to the identical tape, and that
/// tape reconstructs the identical tree — no draw, branch, scope, or label
/// moved, so tree-to-tape is the same function either side of the pass.
///
/// Same-seed produce-stream equality is deliberately *not* claimed: it held
/// while the engines kept a budget of their own (strictly tighter than the
/// term's), and ended with them — a sized module rejects a spent `rec_size`
/// where its unsized twin has no budget at all.
#[test]
fn a_sized_modules_trees_are_the_unsized_modules_trees() {
    let module = sll_module();
    let mut unsized_defs = Vec::new();
    let conversion = austen_lib::spec::transform_observed(
        &module,
        austen_wickham::PASSES,
        &mut |stage, name, def| {
            if stage == "reify_tree" {
                unsized_defs.push((name.clone(), def.clone()));
            }
        },
    )
    .expect("convert");
    let generator = conversion.functions[0].generator.clone();
    let sized_wire = Arc::new(conversion.wire);
    let production = Arc::new(conversion.production);
    let bare = {
        Arc::new(austen_lib::gen_dsl::GenModule {
            defs: unsized_defs,
            structs: sized_wire.structs.clone(),
            functions: sized_wire.functions.clone(),
            datatypes: sized_wire.datatypes.clone(),
            globals: sized_wire.globals.clone(),
        })
    };
    assert!(
        function_generator(&sized_wire, &generator)
            .size_arg
            .is_some()
    );
    assert!(function_generator(&bare, &generator).size_arg.is_none());
    let root = converted_root(&generator, &production);

    let mut checked = 0;
    for seed in 0..50 {
        let mut engine =
            SeededWickham::seeded(Arc::clone(&production), heap(), DEFAULT_MAX_ATTEMPTS, seed)
                .expect("production module");
        let Ok(tree) = engine.produce(&root) else {
            continue;
        };
        checked += 1;
        let sized_tape = function_generator(&sized_wire, &generator)
            .translate_in(&sized_wire, &tree)
            .expect("the sized wire linearizes its engine's tree");
        let bare_tape = function_generator(&bare, &generator)
            .translate_in(&bare, &tree)
            .expect("the unsized wire linearizes the same tree");
        assert_eq!(sized_tape, bare_tape, "seed {seed}: the tapes differ");
        assert_eq!(
            function_generator(&bare, &generator)
                .reconstruct_in(&bare, &bare_tape)
                .unwrap(),
            tree,
            "seed {seed}: the unsized reading reconstructs a different tree"
        );
    }
    assert!(checked > 0, "no seed produced");
}

#[test]
fn the_converted_generator_runs_the_same_battery() {
    // The hand-written definitions above are a claim about what conversion
    // produces; this runs the conversion's production output through the
    // engine and its wire output through the tree/tape round trip, so the
    // claim cannot be satisfied by a shape that merely looks right.
    let (generator, production, wire) = converted_modules();
    let root = converted_root(&generator, &production);
    let mut accepted = 0;
    let mut max_len = 0;
    for seed in 0..100 {
        let mut engine =
            SeededWickham::seeded(Arc::clone(&production), heap(), DEFAULT_MAX_ATTEMPTS, seed)
                .expect("production module");
        match engine.produce(&root) {
            Ok(tree) => {
                accepted += 1;
                max_len = max_len.max(list_len(&tree));
                function_generator(&wire, &generator)
                    .validate_in(&wire, Some(heap()), &tree)
                    .unwrap_or_else(|e| panic!("seed {seed}: validate: {e:?}"));
                let seq = function_generator(&wire, &generator)
                    .translate_in(&wire, &tree)
                    .unwrap();
                assert_eq!(
                    function_generator(&wire, &generator)
                        .reconstruct_in(&wire, &seq)
                        .unwrap(),
                    tree
                );
                assert_wire_parse(&generator, &wire, &tree, seq.as_bytes(), seed);
            }
            Err(GenFailure::RetriesExhausted { .. }) => {}
            Err(failure) => panic!("seed {seed}: structural failure {failure:?}"),
        }
    }
    assert!(accepted > 0, "no seed accepted");
    assert!(max_len >= 2, "longest converted list was {max_len}");
}

/// The produced list's length: nodes are the live `IntList` → `else`
/// nestings from the root; the terminal empty call is omitted.
fn list_len(tree: &ChoiceTree) -> usize {
    fn nodes(call_scope: &Scope) -> usize {
        match call_scope.child_tagged("else") {
            Some(e) => 1 + e.child_tagged("IntList").map_or(0, nodes),
            None => 0,
        }
    }
    tree.root.child_tagged("IntList").map_or(0, nodes)
}

/// The head argument and node images the wire parser must recover from this
/// tree. Converted generators record each node as the one aggregate choice
/// minted before `destruct_arbitrary`, in declaration order (`value`, `next`).
fn assert_wire_parse(generator: &Sym, wire: &GenModule, tree: &ChoiceTree, tape: &[u8], seed: u64) {
    let parsed = function_generator(wire, generator)
        .parse_in(wire, Some(heap()), tape)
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

#[test]
fn linked_list_battery_agrees() {
    // The engine's headline contract on the recursive-asgn shape: every
    // accepted tree validates under the same ctx (layout table included)
    // and bounds, translates, and reconstructs to itself.
    let (def, ctx) = spec_def_and_ctx();
    let mut accepted = 0;
    for seed in 0..50 {
        match engine(seed).produce() {
            Ok(tree) => {
                accepted += 1;
                def.validate_in(&ctx, Some(heap()), &tree)
                    .unwrap_or_else(|e| panic!("seed {seed}: validate: {e:?}"));
                let seq = def.translate_in(&ctx, &tree).unwrap();
                assert_eq!(
                    def.reconstruct_in(&ctx, &seq).unwrap(),
                    tree,
                    "seed {seed}: reconstruct round-trip"
                );
            }
            Err(GenFailure::RetriesExhausted { .. }) => {}
            Err(failure) => panic!("seed {seed}: structural failure {failure:?}"),
        }
    }
    assert!(accepted > 0, "no seed accepted");
}

#[test]
fn lists_of_length_two_or_more_occur() {
    // The load-bearing assertion: a missing Struct eval arm rejects every
    // non-empty list (max 0), a missing layout table is a hard
    // UnsizedCtype, and pointee annotations the engine ignores cap lists at
    // one node (max 1, below). Only the full chain reaches 2.
    let mut max_len = 0;
    for seed in 0..100 {
        if let Ok(tree) = engine(seed).produce() {
            max_len = max_len.max(list_len(&tree));
        }
    }
    assert!(max_len >= 2, "longest list was {max_len}");
}

#[test]
fn node_writes_form_a_well_shaped_chain() {
    // Tree ↔ heap coherence: the head draw and every node's next draw
    // chain address-for-address, land on the node grid inside the heap,
    // and never alias (an aliased or cyclic node's whole-node write would
    // overlap an earlier one and reject the attempt).
    let Region { base, size } = heap();
    let mut nonempty = 0;
    for seed in 0..100 {
        let Ok(tree) = engine(seed).produce() else {
            continue;
        };
        let head = tree.root.choices[&Label(0)].clone();
        assert_eq!(head.bits(), 64, "head draw is a 64-bit address");
        let mut expected_len = 0usize;
        let mut addrs: Vec<u64> = Vec::new();
        let mut addr = u64::try_from(head.value()).unwrap();
        if addr == 0 {
            assert!(tree.root.child_tagged("IntList").is_none());
            assert_eq!(list_len(&tree), 0);
            continue;
        }
        let mut scope = tree.root.child_tagged("IntList").unwrap();
        while let Some(node) = scope.child_tagged("else") {
            expected_len += 1;
            // A non-NULL pointer reached this node; its draws are the 64-bit
            // next and the u32 value, in that order — see `int_list_def`.
            assert_ne!(addr, 0, "a node sits behind a non-NULL pointer");
            addrs.push(addr);
            let next = node.choices[&Label(0)].clone();
            assert_eq!(next.bits(), 64, "next draw is a 64-bit address");
            assert_eq!(node.choices[&Label(1)].bits(), 32, "value draw is a u32");
            addr = u64::try_from(next.value()).unwrap();
            scope = match node.child_tagged("IntList") {
                Some(s) => s,
                None => break,
            };
        }
        // The chain ends exactly when the pointer went NULL.
        assert_eq!(addr, 0, "the tail's next is NULL");
        assert_eq!(list_len(&tree), expected_len);
        for &a in &addrs {
            assert!(a >= base && a < base + size, "node inside the heap region");
            assert_eq!((a - base) % NODE_BYTES, 0, "node on the node grid");
        }
        for i in 0..addrs.len() {
            for j in (i + 1)..addrs.len() {
                assert_ne!(addrs[i], addrs[j], "nodes never alias");
            }
        }
        nonempty += usize::from(!addrs.is_empty());
    }
    assert!(nonempty > 0, "no non-empty list produced");
}

#[test]
fn unannotated_pointer_draws_cap_lists_at_one_node() {
    // What the per-site pointee types buy, stated as its own test: strip them
    // and every fresh pointee falls back to the engine default of 8 bytes, so
    // node 2's allocation lands at base+8 — inside node 1's 16-byte whole-node
    // write — and its own write always overlaps and rejects. Single-node lists
    // are the ceiling.
    let (mut def, ctx) = spec_def_and_ctx();
    strip_pointees(&mut def.body);
    let mut ctx = ctx;
    for (_, callee) in ctx.defs.iter_mut() {
        strip_pointees(&mut callee.body);
    }
    assert_eq!(austen_wickham::POINTEE_SIZE, 8, "the fallback size");

    let mut lens = [0usize; 2];
    for seed in 0..100 {
        let mut w = seeded(def.clone(), ctx.clone(), heap(), DEFAULT_MAX_ATTEMPTS, seed);
        if let Ok(tree) = w.produce() {
            let len = list_len(&tree);
            assert!(len <= 1, "seed {seed}: impossible length {len}");
            lens[len] += 1;
        }
    }
    assert!(lens[0] > 0, "empty lists still accept");
    assert!(lens[1] > 0, "single-node lists still accept");
}

/// Retype every pointer draw as a bare `Loc`, leaving the engine's own
/// default to size fresh allocations.
fn strip_pointees(term: &mut GenTerm) {
    match &mut term.term {
        GenTermKind::Arbitrary => {
            if term.bt.is_loc() {
                term.bt = BaseType::loc();
            }
        }
        GenTermKind::LetStar { value, rest, .. } => {
            strip_pointees(value);
            strip_pointees(rest);
        }
        GenTermKind::WriteChoice { rest, .. }
        | GenTermKind::Asgn { rest, .. }
        | GenTermKind::Assert { rest, .. }
        | GenTermKind::Scope { body: rest, .. }
        | GenTermKind::Map { body: rest, .. } => strip_pointees(rest),
        GenTermKind::Ite { then_, else_, .. } => {
            strip_pointees(then_);
            strip_pointees(else_);
        }
        GenTermKind::Return(_) | GenTermKind::Call { .. } => {}
    }
}

#[test]
fn capacity_bounds_list_length() {
    // One node of capacity: lengths 0 and 1 both occur, 2 cannot (the
    // second fresh pointee fails `try_alloc` and the attempt rejects —
    // Wickham never widens).
    let (def, ctx) = spec_def_and_ctx();
    let one_node = Region {
        base: 0x10000,
        size: NODE_BYTES,
    };
    let mut lens = [0usize; 2];
    for seed in 0..100 {
        let mut w = seeded(
            def.clone(),
            ctx.clone(),
            one_node,
            DEFAULT_MAX_ATTEMPTS,
            seed,
        );
        if let Ok(tree) = w.produce() {
            let len = list_len(&tree);
            assert!(len <= 1, "seed {seed}: length {len} exceeds the heap");
            lens[len] += 1;
        }
    }
    assert!(lens[0] > 0 && lens[1] > 0, "both lengths occur: {lens:?}");

    // No capacity at all: only the empty list is producible.
    let empty = Region {
        base: 0x10000,
        size: 0,
    };
    for seed in 0..50 {
        let mut w = seeded(def.clone(), ctx.clone(), empty, DEFAULT_MAX_ATTEMPTS, seed);
        if let Ok(tree) = w.produce() {
            assert_eq!(list_len(&tree), 0);
        }
    }
}

#[test]
fn deterministic_for_seed() {
    let mut a = engine(42);
    let mut b = engine(42);
    for _ in 0..5 {
        assert_eq!(a.produce(), b.produce());
    }
}

#[test]
fn parse_in_agrees_with_production() {
    // The seq-side complement of `node_writes_form_a_well_shaped_chain`:
    // from the linearized seq alone, `parse_in` reconstructs the heap image
    // the producer intended — the head pointer as the one C argument (the
    // spec's returned record) and one rendered write per node whose next
    // bytes chain address-for-address to the following write.
    let (def, ctx) = spec_def_and_ctx();
    let region: Region = heap();
    let mut parsed = 0u32;
    let mut chained = 0u32;
    for seed in 0..100 {
        let Ok(tree) = engine(seed).produce() else {
            continue;
        };
        // Translated against the same region the engine allocated from, so the
        // tape's pointers are offsets into it — which is what `parse_in` then
        // resolves back to the addresses the tree holds.
        let seq = def
            .translate_in(&ctx, &tree)
            .expect("accepted tree translates");
        let out = def
            .parse_in(&ctx, Some(region), &seq)
            .expect("accepted seq parses");
        let head = tree.root.choices[&Label(0)].value();
        assert_eq!(out.args(), Some(vec![head]));
        assert_eq!(
            out.ret,
            Some(Value::Record(vec![(
                Id("xs".into()),
                Value::Scalar(Scalar::heap_pointer(head as u64)),
            )]))
        );
        // Writes come out in walk order — parent node before its tail.
        assert_eq!(out.writes.len(), list_len(&tree));
        for (i, w) in out.writes.iter().enumerate() {
            if i == 0 {
                assert_eq!(w.addr, head as u64, "seed {seed}: head write at xs");
            }
            assert_eq!(w.bytes.len(), NODE_BYTES as usize);
            let next = u64::from_le_bytes(w.bytes[8..16].try_into().unwrap());
            match out.writes.get(i + 1) {
                Some(succ) => assert_eq!(next, succ.addr, "seed {seed}: chain at node {i}"),
                None => assert_eq!(next, 0, "seed {seed}: tail next is NULL"),
            }
            chained += 1;
        }
        parsed += 1;
    }
    assert!(parsed > 0, "no seed produced a tree");
    assert!(chained > 0, "no seed produced a nonempty list");
}
