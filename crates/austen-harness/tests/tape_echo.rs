//! Cross-process proof for the current suite layout: function byte 0, an exact
//! encoded test-case size, and choice-tape bytes go into a spawned harness (`AUSTEN_ECHO` +
//! `AUSTEN_GENERATOR`), and what it parses must equal the driver-side parse of
//! the choice tape under the heap Region the harness itself published.
//!
//! Testing it in process would prove nothing, so the harness is a real process
//! reading a real pipe and validating the suite against one linked target.
//!
//! The definitions and the spawn wrapper are shared with `parse_echo.rs`
//! (`tests/parsing`); the pointer draws here are annotated with their pointee,
//! where that file's are bare `Loc`, which is the pair that shows the parse path
//! does not care.

use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, GenDef, GenModule, GenTerm, Id, LogicalConstraint, Region, Sign, Term,
};
use austen_lib::wire::{GENERATOR_ENV, TRUST_ENV, Trust, with_source};

mod echo;
mod parsing;

use parsing::{
    GeneratorFixture, arb, def_of, echoed_json, it, node_ptr_bt, predicted, s, scalar_def_and_ctx,
    u32t, var,
};

/// The scalar spec constrained: `assert(x == 42)` between the draw and the
/// return, so an input of 0 violates the specification — the pair that
/// splits the codecs' trust.
fn assert42_def_and_ctx() -> (GenDef, GenModule) {
    let x = s("x", 10);
    let record = it(
        Term::Record(vec![(Id("x".into()), var(&x, u32t()))]),
        BaseType::Record(vec![(Id("x".into()), u32t())]),
    );
    let cond = it(
        Term::Binop(
            BinOp::Eq,
            Box::new(var(&x, u32t())),
            Box::new(it(
                Term::Const(Const::Bits((Sign::Unsigned, 32), 42.into())),
                u32t(),
            )),
        ),
        BaseType::Bool,
    );
    let body = GenTerm::let_star(
        (x.clone(), arb(0, u32t())),
        GenTerm::assert(LogicalConstraint::T(cond), GenTerm::return_(record)),
    );
    (def_of(s("assert42_spec", 202), body), GenModule::default())
}

/// Send `bytes` as function zero's choice tape.
fn echo_tape(label: &str, module: &GeneratorFixture, bytes: &[u8]) -> (Region, serde_json::Value) {
    let bundle = parsing::harness_module(module);
    let (region, (), echoed) = parsing::echo_payload(label, &bundle, |_| (bytes.to_vec(), ()));
    (region, echoed)
}

/// The headline claim: a selected tape means the same thing in both processes.
#[test]
fn a_selected_tape_parses_the_same_on_both_sides() {
    let (spec, ctx) = scalar_def_and_ctx();
    let module = GeneratorFixture {
        spec: spec.clone(),
        ctx: ctx.clone(),
    };
    let bytes = [0x2a, 0x00, 0x00, 0x00];
    let (region, echoed) = echo_tape("tape_scalar", &module, &bytes);

    assert_eq!(echoed, predicted(&spec, &ctx, region, &bytes));
    // And concretely: the first four choice-tape bytes are the u32 argument.
    assert_eq!(echoed["args"], serde_json::json!([42]));
}

/// Raw bytes materialize a real two-node chain in the harness's own buffer —
/// writes granted, addresses inside the mapping.
///
/// Written against the base the harness published, because that is what a
/// tape *is*: a pointer site holds the address it names. The same bytes against
/// another mapping would be wild addresses, refused rather than relocated;
/// what makes a saved tape replay across processes is the fixed default heap
/// base, not any reading of the bytes.
#[test]
fn a_tape_materializes_a_heap_chain() {
    let (spec, ctx) = parsing::spec_def_and_ctx(node_ptr_bt());
    let module = GeneratorFixture {
        spec: spec.clone(),
        ctx: ctx.clone(),
    };
    let bundle = parsing::harness_module(&module);

    // Head at the base; node 0's value, then its `next` at base + 16; node 1's
    // value, then NULL to end the list. `struct List` is 16 padded LP64 bytes.
    let chain = |base: u64| {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&base.to_le_bytes()); // head -> base + 0
        bytes.extend_from_slice(&0x0101_0101u32.to_le_bytes()); // node 0 value
        bytes.extend_from_slice(&(base + 16).to_le_bytes()); // node 0 next -> base + 16
        bytes.extend_from_slice(&0x0202_0202u32.to_le_bytes()); // node 1 value
        bytes.extend_from_slice(&0u64.to_le_bytes()); // node 1 next -> NULL
        bytes
    };
    let (region, bytes, echoed) =
        parsing::echo_payload("tape_list", &bundle, |base| (chain(base), chain(base)));
    assert_eq!(echoed, predicted(&spec, &ctx, region, &bytes));

    // Two whole-node writes, at the two addresses the tape named.
    let writes = echoed["writes"].as_array().expect("writes is an array");
    assert_eq!(writes.len(), 2, "expected a two-node chain: {echoed}");
    assert_eq!(writes[0]["addr"], serde_json::json!(region.base));
    assert_eq!(writes[1]["addr"], serde_json::json!(region.base + 16));
    // The head argument points at the first node.
    assert_eq!(echoed["args"], serde_json::json!([region.base]));
}

/// AFL's trim stage can leave only the selector. Zero choice bytes is a valid
/// tape: every draw is sampled, and the selected input still parses.
#[test]
fn an_empty_tape_is_still_an_input() {
    let (spec, ctx) = scalar_def_and_ctx();
    let module = GeneratorFixture {
        spec: spec.clone(),
        ctx: ctx.clone(),
    };
    let (region, echoed) = echo_tape("tape_empty", &module, &[]);
    assert_eq!(echoed, predicted(&spec, &ctx, region, &[]));
    assert!(echoed["args"].is_array(), "an empty tape produced no args");
}

/// Every byte sequence after the five-byte input header is choice-tape data,
/// including bytes resembling framing magic. Mutators may emit any sequence.
#[test]
fn a_buffer_that_looks_like_a_frame_is_just_bytes() {
    let (spec, ctx) = scalar_def_and_ctx();
    let module = GeneratorFixture {
        spec: spec.clone(),
        ctx: ctx.clone(),
    };
    let looks_framed = b"AUST\x01\x00";

    let (region, echoed) = echo_tape("tape_frame", &module, looks_framed);
    assert_eq!(echoed, predicted(&spec, &ctx, region, looks_framed));
    // The first four choice bytes are `AUST`, read little-endian as the u32
    // argument; selector 0 was consumed before the generator walk.
    assert_eq!(
        echoed["args"],
        serde_json::json!([u32::from_le_bytes(*b"AUST")])
    );
}

/// The trust axis, end to end, on **one** buffer.
///
/// The same selected input draws x = 0 against a spec asserting x == 42.
/// Declared
/// `checked` the harness refuses them; declared `producer` it parses them
/// through. Nothing about the input differs between the two runs: with one
/// representation the bytes carry no evidence of provenance, so the trust
/// declaration is the whole of the *generator-parser* decision. Normal
/// execution still applies the retained-spec oracle after either reading.
///
/// This is the cross-process proof, against the same parse
/// `run_one_with_incoming` shares with echo.
#[test]
fn one_buffer_is_refused_or_trusted_by_declaration_alone() {
    let (spec, ctx) = assert42_def_and_ctx();
    let module = GeneratorFixture {
        spec: spec.clone(),
        ctx: ctx.clone(),
    };
    let violating = [0u8, 0, 0, 0];

    // Checked: the echo reports the parser refusal loudly where normal
    // execution would classify it as not dispatched.
    let staged = echo::Scratch::new("trust_checked");
    let bundle = parsing::harness_module(&module);
    std::fs::write(staged.path(), serde_json::to_string(&bundle).unwrap()).expect("write module");
    let run = echo::EchoRun::spawn(|command| {
        command
            .env(GENERATOR_ENV, staged.path())
            .env(TRUST_ENV, Trust::Checked.token());
    });
    let out = run.output(&parsing::selected_input(&violating));
    assert_eq!(out.status.code(), Some(1), "expected a refused parse");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("echo parse failed"),
        "stderr should name the parse: {stderr}"
    );
    let rejected: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("a rejected echo still reports its header");
    assert_eq!(
        rejected["test_case_size"],
        austen_lib::wire::TestCaseSize::MAX.get()
    );
    assert_eq!(rejected["tape"], serde_json::json!(violating));
    assert_eq!(rejected["error"]["stage"], "parse");

    // Producer: the identical bytes, taken on the producer's word — and to
    // exactly what the driver-side trusted parse says they denote.
    let (_region, (), echoed) = parsing::echo_payload_with(
        "trust_producer",
        &bundle,
        |command| {
            command.env(TRUST_ENV, Trust::Producer.token());
        },
        |_| (violating.to_vec(), ()),
    );
    // Through `with_source`, the one composition. Spelling one by hand agreed
    // with the harness only because this specification has no pointer site;
    // going through the shared function means it cannot be wrong for that
    // reason again.
    let trusted = with_source(&violating, |draws| spec.parse_trusted_from(&ctx, draws))
        .expect("the trusted parse accepts the violating input");
    assert_eq!(
        echoed,
        echoed_json(&spec, &austen_lib::spec::Post::Check, &violating, &trusted)
    );
    assert_eq!(echoed["args"], serde_json::json!([0]));
}

/// A trust name nothing recognises must stop the harness, not fall back —
/// trusted configuration, like the generator module itself.
#[test]
fn an_unknown_trust_is_a_loud_exit() {
    let staged = echo::Scratch::new("trust_bad");
    let (spec, ctx) = scalar_def_and_ctx();
    let module = GeneratorFixture { spec, ctx };
    let bundle = parsing::harness_module(&module);
    std::fs::write(staged.path(), serde_json::to_string(&bundle).unwrap()).expect("write module");

    let out = echo::one_function_command()
        .env(GENERATOR_ENV, staged.path())
        .env(TRUST_ENV, "yes")
        .stdin(std::process::Stdio::null())
        .output()
        .expect("spawn harness");

    assert_eq!(out.status.code(), Some(2), "expected a loud exit");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("yes"),
        "stderr should name the bad value: {stderr}"
    );
    assert!(
        stderr.contains("checked"),
        "stderr should name what is accepted: {stderr}"
    );
}
