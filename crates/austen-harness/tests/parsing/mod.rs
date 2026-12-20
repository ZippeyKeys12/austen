//! What the generator-parsing echo tests share: the definitions they parse
//! against, the spawn-and-echo wrapper, and the driver-side mirror of the JSON
//! the harness prints.
//!
//! Separate from [`crate::echo`], which is about spawning a harness at all.
//! All three echo tests use this, but each uses a different subset, and a
//! test module is compiled into every test binary separately — hence the
//! blanket allow below rather than a helper per file.
//!
//! The `IntList` pair mirrors `austen-wickham/tests/linked_list.rs`, which is
//! CN's `list_seg.pass.c` shape: NULL ends the list, otherwise claim a whole
//! node with one `asgn` and recurse on its `next`. Integration-test scaffolding
//! stays local to each crate.
// Shared by three test binaries, each of which uses a different subset — an
// unused helper here is a fixture another file needs, not dead code.
#![allow(dead_code)]

use std::path::Path;
use std::process::{Command, Output};

use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, Env, GenDef, GenModule, GenTerm, Id, Incoming, IndexTerm,
    IntegerBaseType, IntegerType, Label, ParseOutput, Region, Sctype, Sign, StructDef, Sym,
    TapeParser, Term, TestCaseSize, bind_size_args, scope_choices, sym_watermark,
};
use austen_lib::spec::{CType, Ensures, FunctionSpec, Post, SpecModule};
use austen_lib::wire::{GENERATOR_ENV, HarnessFunction, HarnessModule, with_source};

use crate::echo;

/// The pointer-target heap the echo tests ask for. Small: these tests name
/// their own offsets, so what matters is only that the region is big enough to
/// hold the nodes they claim.
pub const HEAP_BYTES: u64 = 65536;

pub fn s(name: &str, num: u64) -> Sym {
    Sym {
        name: Some(name.into()),
        num,
    }
}

pub fn it(term: Term, bt: BaseType) -> IndexTerm {
    IndexTerm { term, bt }
}

pub fn u32t() -> BaseType {
    BaseType::Bits(Sign::Unsigned, 32)
}

pub fn var(sym: &Sym, bt: BaseType) -> IndexTerm {
    it(Term::Sym(sym.clone()), bt)
}

pub fn arb(label: u32, bt: BaseType) -> GenTerm {
    // The inner symbol is local to this generator expression.
    let drawn = Sym {
        name: Some("fixture_choice".into()),
        num: 10_000 + u64::from(label),
    };
    GenTerm::recorded_arbitrary_value(Label(label), drawn, bt)
}

pub fn def_of(name: Sym, body: GenTerm) -> GenDef {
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
        // These are source-shaped hand-written fixtures. Put them through the
        // same choice-tree boundary as specification conversion so only the
        // resulting explicit `Scope` terms create children in either process.
        body: scope_choices(body),
    }
}

pub fn list_tag() -> Sym {
    s("List", 40)
}

/// `struct List *` — the pointer type a node's `next` member has (`Surface.of_sct`
/// on the declared member), and one of the two spellings `ptr_bt` below is
/// called with.
pub fn node_ptr_bt() -> BaseType {
    BaseType::loc_to(Sctype::Struct(list_tag()))
}

pub fn list_sym() -> Sym {
    s("IntList", 100)
}

pub fn list_struct() -> StructDef {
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

/// CN's `IntList` predicate, with the pointer draws at `ptr_bt`.
///
/// The base type is a parameter because the parse path is deliberately blind to
/// it: a draw is 64 bits and a pointer site either way, so a bare `Loc` and a
/// `Loc(Some(struct List))` denote the same input. Only a *producer* reads the
/// pointee, to size what it allocates. The two callers pass the two spellings,
/// which is what makes that blindness a tested claim rather than an assumption.
pub fn int_list_def(ptr_bt: BaseType) -> GenDef {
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
    let else_ = GenTerm::let_star(
        (v.clone(), arb(0, u32t())),
        GenTerm::let_star(
            (t.clone(), arb(1, ptr_bt)),
            GenTerm::let_star(
                (h.clone(), GenTerm::return_(node)),
                GenTerm::asgn(
                    var(&p, BaseType::Loc(None)),
                    Sctype::Struct(list_tag()),
                    var(&h, BaseType::Struct(list_tag())),
                    GenTerm::let_star(
                        (
                            s("tail", 5),
                            GenTerm::call(list_sym(), vec![h_next], BaseType::Loc(None)),
                        ),
                        GenTerm::return_(var(&p, BaseType::Loc(None))),
                    ),
                ),
            ),
        ),
    );
    let body = GenTerm::ite(
        is_null,
        GenTerm::return_(var(&p, BaseType::Loc(None))),
        else_,
    );
    let mut def = def_of(list_sym(), body);
    def.iargs = vec![(p, BaseType::Loc(None))];
    def.recursive = true;
    def.spec = false;
    def
}

/// The specification that draws a head pointer and calls `IntList` on it, with
/// both pointer draws at `ptr_bt` (see [`int_list_def`]).
pub fn spec_def_and_ctx(ptr_bt: BaseType) -> (GenDef, GenModule) {
    let xs = s("xs", 10);
    let record = it(
        Term::Record(vec![(Id("xs".into()), var(&xs, BaseType::Loc(None)))]),
        BaseType::Record(vec![(Id("xs".into()), BaseType::Loc(None))]),
    );
    let body = GenTerm::let_star(
        (xs.clone(), arb(0, ptr_bt.clone())),
        GenTerm::let_star(
            (
                s("l", 11),
                GenTerm::call(
                    list_sym(),
                    vec![var(&xs, BaseType::Loc(None))],
                    BaseType::Loc(None),
                ),
            ),
            GenTerm::return_(record),
        ),
    );
    let ctx = GenModule {
        defs: vec![(list_sym(), int_list_def(ptr_bt))],
        structs: vec![(list_tag(), list_struct())],
        functions: vec![],
        datatypes: vec![],
        globals: vec![],
    };
    (def_of(s("sll_spec", 200), body), ctx)
}

/// A scalar spec: one `u32` parameter, so a tape's first four bytes are the
/// argument and nothing else is in the way.
///
/// The smallest thing the harness will parse: `tape_echo` wants it as the case
/// with no pointer site in the way, and it suits any test where the spec
/// should contribute nothing, such as one that measures startup.
pub fn scalar_def_and_ctx() -> (GenDef, GenModule) {
    let x = s("x", 10);
    let record = it(
        Term::Record(vec![(Id("x".into()), var(&x, u32t()))]),
        BaseType::Record(vec![(Id("x".into()), u32t())]),
    );
    let body = GenTerm::let_star((x, arb(0, u32t())), GenTerm::return_(record));
    (def_of(s("scalar_spec", 201), body), GenModule::default())
}

/// A hand-built function generator and the auxiliary declarations it reads.
/// Production staging keeps the generator in the module; this split fixture is
/// convenient while constructing terms and is joined by
/// [`harness_module_with_post`].
pub struct GeneratorFixture {
    pub spec: GenDef,
    pub ctx: GenModule,
}

/// Write `module` where a spawned harness can read it, and hand back the
/// [`Scratch`](echo::Scratch) that owns the path for the caller's lifetime.
///
/// Pair it with [`GENERATOR_ENV`] and the path: how a module reaches a
/// harness is one decision, and it had two implementations the moment a test
/// wanted to stage once and spawn repeatedly rather than go through
/// [`echo_payload`].
///
/// The staged value is always the current [`HarnessModule`] schema. Keeping the
/// parameter concrete makes any attempt to stage a generator without its
/// retained specification a compile error in these process tests.
pub fn stage_module(label: &str, module: &HarnessModule) -> echo::Scratch {
    let staged = echo::Scratch::new(label);
    std::fs::write(
        staged.path(),
        serde_json::to_string(module).expect("module serializes"),
    )
    .expect("write harness module");
    staged
}

/// Stage `module`, spawn the harness in echo mode, and send selector 0 followed
/// by the choice tape `payload` builds against the base it published.
///
/// The publish happens before the harness reads input and stdin stays open
/// across it, which is what lets `payload` name addresses in the mapping it is
/// about to send draws for. `payload` returns the choice bytes plus whatever
/// the caller wants back out of that closure — the tape itself or `()`.
///
/// `label` names the staged generator module in `/tmp`.
pub fn echo_payload<T>(
    label: &str,
    module: &HarnessModule,
    payload: impl FnOnce(u64) -> (Vec<u8>, T),
) -> (Region, T, serde_json::Value) {
    echo_payload_with(label, module, |_| {}, payload)
}

/// [`echo_payload`] with `configure` applied to the spawn — the arm for a claim
/// that needs a declaration of its own (`AUSTEN_TRUST`, `AUSTEN_HEAP_BASE`).
pub fn echo_payload_with<T>(
    label: &str,
    module: &HarnessModule,
    configure: impl FnOnce(&mut Command),
    payload: impl FnOnce(u64) -> (Vec<u8>, T),
) -> (Region, T, serde_json::Value) {
    let staged = stage_module(label, module);
    let (region, extra, out) = echo_staged_with(staged.path(), configure, payload);
    let echoed: serde_json::Value =
        serde_json::from_str(echo::succeeded(out).trim()).expect("harness echoes one JSON object");
    (region, extra, echoed)
}

/// The spawn-and-send core of [`echo_payload_with`] for a generator already
/// staged at `generator`, returning the raw [`Output`] so a caller can see a
/// refusing harness's exit status as well as its echo.
pub fn echo_staged_with<T>(
    generator: &Path,
    configure: impl FnOnce(&mut Command),
    payload: impl FnOnce(u64) -> (Vec<u8>, T),
) -> (Region, T, Output) {
    let (run, info) = echo::EchoRun::spawn_publishing_heap(HEAP_BYTES, |command| {
        configure(command);
        command.env(GENERATOR_ENV, generator);
    });
    assert_eq!(info.heap.size, HEAP_BYTES);

    let (tape, extra) = payload(info.heap.base);
    let out = run.output(&selected_input(&tape));
    (
        Region {
            base: info.heap.base,
            size: info.heap.size,
        },
        extra,
        out,
    )
}

/// The driver side's parse of the same choice tape, as JSON — what the
/// harness's echo must equal after consuming function 0 and the encoded size.
///
/// All three echo tests share this composition so it matches
/// `austen_harness::parse_input`, including pointer-site handling; scalar-only
/// cases cannot expose a mismatch in that handling.
pub fn predicted(
    spec: &GenDef,
    ctx: &GenModule,
    region: Region,
    bytes: &[u8],
) -> serde_json::Value {
    predicted_with_post(spec, ctx, &Post::Check, region, bytes)
}

/// The exporter's required trivial postcondition, over a return binder fresh
/// for `spec` and `ctx`. There is no omission/default path: the retained
/// [`SpecModule`] always carries an `ensures`.
pub fn trivial_ensures(spec: &GenDef, ctx: &GenModule) -> Ensures {
    Ensures::assert_true(Sym {
        name: Some("return".into()),
        num: sym_watermark(spec, ctx),
    })
}

/// Build the current one-function harness suite used by the process tests.
pub fn harness_module(module: &GeneratorFixture) -> HarnessModule {
    let ensures = trivial_ensures(&module.spec, &module.ctx);
    harness_module_with_post(module, Post::Check, ensures)
}

/// Build a current one-function suite with an explicit staged support plan
/// and retained `ensures`. The two are separate arguments because the plan no
/// longer carries a chain: the runtime oracle reads only the retained
/// specification's `ensures`.
pub fn harness_module_with_post(
    module: &GeneratorFixture,
    post: Post,
    ensures: Ensures,
) -> HarnessModule {
    let name: String = module.spec.name.name.as_deref().unwrap_or_default().into();
    let generator = module.spec.name.clone();
    let mut generator_module = module.ctx.clone();
    generator_module
        .defs
        .insert(0, (generator.clone(), module.spec.clone()));
    HarnessModule {
        functions: vec![HarnessFunction {
            post_defaults: Default::default(),
            target_id: 0,
            name: name.clone(),
            generator,
            post,
        }],
        generator_module,
        spec: SpecModule {
            functions: vec![FunctionSpec {
                generator: None,
                linkage: Default::default(),
                name,
                params: vec![],
                ret: CType::Void,
                internal: None,
                ensures,
            }],
            ..SpecModule::default()
        },
    }
}

/// Prefix function zero and the permissive maximum size to a choice tape,
/// through the wire crate's own constructor — the one author of both
/// selectors.
pub fn selected_input(tape: &[u8]) -> Vec<u8> {
    austen_lib::wire::AustenInput::from_parts(0, austen_lib::wire::TestCaseSize::MAX, tape)
        .into_bytes()
}

/// Stage the current one-function scalar suite used by the process tests. Its
/// retained specification carries an explicit trivial postcondition.
pub fn stage_scalar_suite(label: &str) -> echo::Scratch {
    let (spec, ctx) = scalar_def_and_ctx();
    let module = GeneratorFixture { spec, ctx };
    let bundle = harness_module(&module);
    stage_module(label, &bundle)
}

/// [`predicted`] for a suite that stages a postcondition beside its generator.
///
/// Keeps postcondition metadata optional at call sites while sharing one
/// parser composition with [`predicted`].
pub fn predicted_with_post(
    spec: &GenDef,
    ctx: &GenModule,
    post: &Post,
    region: Region,
    bytes: &[u8],
) -> serde_json::Value {
    // Through the same `with_source` the harness uses, so this cannot predict a
    // composition the binary does not run — which is the whole content of the
    // claim, the spawned process aside.
    let incoming = Incoming::heap_only(region).expect("the published heap is a valid region");
    let parser = TapeParser::new(ctx, &incoming);
    let mut initial_env = Env::new();
    bind_size_args(&mut initial_env, spec, TestCaseSize::MAX);
    let parsed = with_source(bytes, |draws| {
        parser.parse_from(&spec.body, initial_env, draws)
    })
    .expect("driver-side parse succeeds");
    echoed_json(spec, post, bytes, &parsed)
}

/// The driver side's prediction of what the harness echoes.
///
/// Mirrors `austen_harness`'s own `echo`, which is the point of these
/// current-suite tests: one shape written down on each side of the wire,
/// compared. The harness consumes the function and size selectors before
/// passing only the remaining choice tape to this generator parse.
///
/// `post` is a parameter rather than read off `spec` because a postcondition is
/// not part of a generator: it is the suite's, staged beside the definition.
/// The retained specification carries the exporter's required `ensures`.
/// `env` is the load-bearing half of the two keys, being what an `ensures` chain's free
/// variables resolve against; `args` reads one record out of it and drops
/// everything else, so two parses can agree on the arguments and still
/// disagree on every variable a postcondition mentions.
pub fn echoed_json(
    spec: &GenDef,
    post: &Post,
    tape: &[u8],
    parsed: &ParseOutput,
) -> serde_json::Value {
    let writes: Vec<_> = parsed
        .writes
        .iter()
        .map(|w| serde_json::json!({ "addr": w.addr, "bytes": w.bytes }))
        .collect();
    let env: Vec<_> = parsed
        .env
        .iter()
        .map(|(sym, value)| serde_json::json!({ "sym": sym, "value": value }))
        .collect();
    let (plan, reason) = match post {
        Post::Check => ("check", None),
        Post::Unsupported { reason } => ("unsupported", Some(reason.as_str())),
    };
    serde_json::json!({
        "function_id": 0,
        "function": spec.name.name.as_deref().unwrap_or_default(),
        "test_case_size": TestCaseSize::MAX,
        "tape": tape,
        "args": parsed.args(),
        "writes": writes,
        "env": env,
        "defaults": parsed.defaults,
        "post": {
            "plan": plan,
            "reason": reason,
        },
    })
}
