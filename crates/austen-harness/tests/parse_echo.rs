//! Cross-process proof of the concrete `TapeParser`: a hand-built two-node
//! linked-list seq goes over the real wire into a spawned harness
//! (`AUSTEN_ECHO` + `AUSTEN_GENERATOR`), and the args/writes JSON it prints
//! must equal the driver-side `parse_in` of the same seq under the heap
//! Region the harness itself published — spawn, wait for the published base
//! (`tests/echo`), then build addresses against it. (The harness's seq
//! parse is the *trusted* entry point, which agrees with `parse_in` on
//! everything `parse_in` accepts, so these fixtures, all in-bounds and
//! assert-free, compare equal either way; `tape_echo.rs` holds the case where
//! the two split.)
//!
//! The definitions and the spawn wrapper are shared with `tape_echo.rs`
//! (`tests/parsing`); the pointer draws here are bare `Loc`, where that file's
//! are annotated, which is the pair that shows the parse path does not care.

use std::process::Stdio;

use austen_lib::gen_dsl::{
    BaseType, ChoiceTape, ChoiceTree, GenDef, GenModule, GenTerm, Id, Label, Region, Scope,
    ScopeKey, Term,
};
use austen_lib::wire::{ECHO_ENV, GENERATOR_ENV};

mod echo;
mod parsing;

use parsing::{GeneratorFixture, arb, def_of, echoed_json, it, s, u32t, var};

/// The two-node tree at `base + 0` and `base + 16` (node 1 is node 0's
/// `next`; node 1's own `next` is NULL, ending the list in the innermost
/// `then` scope).
fn two_node_tree(base: u64) -> ChoiceTree {
    // The boundary's minted identities, per `scope_choices` run: the spec
    // def's call site is its #0; the predicate's ite arms are its #0 (then)
    // and #1 (else), and its recursive call site #2.
    let sidk = |num: u32| ScopeKey::Sid(austen_lib::gen_dsl::ScopeId { tag: None, num });
    let node1 = Scope::new()
        .with_choice(Label(0), 0x0202_0202, 32)
        .with_choice(Label(1), 0, 64)
        .with_scope(sidk(2), Scope::new().with_scope(sidk(0), Scope::new()));
    let node0 = Scope::new()
        .with_choice(Label(0), 0x0101_0101, 32)
        .with_choice(Label(1), (base + 16) as i128, 64)
        .with_scope(sidk(2), Scope::new().with_scope(sidk(1), node1));
    let root = Scope::new()
        .with_choice(Label(0), base as i128, 64)
        .with_scope(sidk(0), Scope::new().with_scope(sidk(1), node0));
    ChoiceTree::new(root)
}

/// Build a tape against the base the harness published and send it. Returns the
/// published Region, the tape sent, and the JSON echoed back.
fn echo_through_harness(
    label: &str,
    module: &GeneratorFixture,
    build: impl FnOnce(u64) -> ChoiceTape,
) -> (Region, ChoiceTape, serde_json::Value) {
    let bundle = parsing::harness_module(module);
    parsing::echo_payload(label, &bundle, |base| {
        let tape = build(base);
        (tape.as_bytes().to_vec(), tape)
    })
}

#[test]
fn parsed_args_and_writes_echo_through_harness() {
    let (spec, ctx) = parsing::spec_def_and_ctx(BaseType::Loc(None));
    let module = GeneratorFixture {
        spec: spec.clone(),
        ctx: ctx.clone(),
    };
    let (region, seq, echoed) = echo_through_harness("list", &module, |base| {
        spec.translate_in(&ctx, &two_node_tree(base))
            .expect("tree translates")
    });

    // The harness's echo must equal the driver-side parse of the same tape
    // under the Region the harness itself published — same defs, same
    // bounds, same verdicts on both sides of the wire.
    let expected = spec
        .parse_in(&ctx, Some(region), &seq)
        .expect("driver-side parse succeeds");
    assert_eq!(
        echoed,
        echoed_json(&spec, &austen_lib::spec::Post::Check, &seq, &expected)
    );

    // And the parse itself is the two-node heap image: head arg, chained
    // next bytes, NULL tail.
    assert_eq!(expected.args(), Some(vec![region.base as i128]));
    assert_eq!(expected.writes.len(), 2);
    assert_eq!(expected.writes[0].addr, region.base);
    assert_eq!(expected.writes[0].bytes[0..4], [0x01; 4]);
    assert_eq!(
        expected.writes[0].bytes[8..16],
        (region.base + 16).to_le_bytes()
    );
    assert_eq!(expected.writes[1].addr, region.base + 16);
    assert_eq!(expected.writes[1].bytes[8..16], [0u8; 8]);
}

/// Running without a generator module is a configuration error, not a
/// fallback: there is no second way to recover the C arguments, so a
/// harness that ran every input and called nothing would look exactly like
/// a campaign that found no bugs. Echo requires one just the same — bytes
/// denote nothing without the term that says how wide each site is — so
/// every `wire_echo.rs` spawn stages one.
#[test]
fn dispatching_without_a_generator_module_is_a_loud_failure() {
    let out = echo::standalone_command()
        .env_remove(GENERATOR_ENV)
        .env_remove(ECHO_ENV)
        .stdin(Stdio::null())
        .output()
        .expect("spawn harness");
    assert_eq!(out.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("AUSTEN_GENERATOR"), "stderr: {stderr}");
}

/// Echo also requires a generator at startup: without one, input bytes have
/// no meaning. Check this mode separately, including refusal before reading
/// stdin rather than waiting for EOF.
#[test]
fn echoing_without_a_generator_module_is_a_loud_failure() {
    // Nothing is ever written to the piped stdin `standalone_command` sets up,
    // so the harness sees EOF rather than an input — which is the point: what
    // it refuses is having no generator, and it does so without needing to be
    // told what to parse.
    let out = echo::standalone_command()
        .env_remove(GENERATOR_ENV)
        .env(ECHO_ENV, "1")
        .output()
        .expect("spawn harness");
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("AUSTEN_GENERATOR"), "stderr: {stderr}");
    assert!(out.stdout.is_empty(), "echoed without a generator: {out:?}");
}

/// `let* x = arb<u32>; let* y = arb<u32>; return {x, y}` — two draws behind
/// a record, so a parse's arguments are visible without a heap.
fn two_draw_spec() -> GenDef {
    let (x, y) = (s("x", 1), s("y", 2));
    let record_bt = BaseType::Record(vec![(Id("x".into()), u32t()), (Id("y".into()), u32t())]);
    let record = it(
        Term::Record(vec![
            (Id("x".into()), var(&x, u32t())),
            (Id("y".into()), var(&y, u32t())),
        ]),
        record_bt,
    );
    def_of(
        s("two", 200),
        GenTerm::let_star(
            (x, arb(0, u32t())),
            GenTerm::let_star((y, arb(1, u32t())), GenTerm::return_(record)),
        ),
    )
}

/// The JQF property, cross-process: a seq that stops short of the
/// generator's choice sites is still an input. The harness samples what the
/// wire did not supply, from the seed the driver side can reproduce — so
/// the two agree on a short input exactly as they do on a full one.
#[test]
fn a_short_seq_is_sampled_out_the_same_on_both_sides() {
    let spec = two_draw_spec();
    let ctx = GenModule::default();
    let module = GeneratorFixture {
        spec: spec.clone(),
        ctx: ctx.clone(),
    };
    // One draw for a term that asks for two.
    let mut short = ChoiceTape::new();
    short.push(0x0303_0303, 32);
    let (region, seq, echoed) = echo_through_harness("short", &module, |_| short.clone());

    // A strict read would have stopped here; the parse does not.
    assert!(spec.validate_tape_in(&ctx, Some(region), &seq).is_err());
    // `parse_in` composes the source the harness composes — tape, sampler,
    // pointer transform — so this is the harness's own read, not a restatement
    // of it.
    let expected = spec
        .parse_in(&ctx, Some(region), &seq)
        .expect("driver-side padded parse succeeds");
    assert_eq!(
        echoed,
        echoed_json(&spec, &austen_lib::spec::Post::Check, &seq, &expected)
    );

    // The supplied draw is kept and the missing one is sampled in range.
    let args = expected.args().expect("record return");
    assert_eq!(args[0], 0x0303_0303);
    assert!((0..1i128 << 32).contains(&args[1]));
}
