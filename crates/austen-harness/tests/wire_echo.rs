//! Property tests for the driver→harness channel: a tree is translated to a
//! tape, prefixed with selector 0, and piped into a real spawned harness
//! process (standalone stdin mode, `AUSTEN_ECHO` + `AUSTEN_GENERATOR`). What it
//! echoes back is compared against what the driver predicts for the tape.
//!
//! Apart from the selector there is no metadata frame to decode on its own —
//! and no no-generator echo mode either, since choice bytes denote nothing
//! without the term that says how wide each site is. So the property is stated
//! about the *parse*: arbitrary well-scoped terms, translated and sent in a
//! current one-function suite, mean the same thing in both processes.

use austen_lib::gen_dsl::{
    BaseType, Bv, ChoiceTape, ChoiceTree, Const, GenDef, GenModule, GenTerm, IndexTerm, Label,
    Region, Scope, ScopeKey, Sign, Sym, Term,
};
use proptest::prelude::*;
use proptest::test_runner::FileFailurePersistence;

mod echo;
mod parsing;

use parsing::{GeneratorFixture, arb, def_of, predicted};

/// The tape a list of drawn values encodes.
fn tape_of(draws: &[Bv]) -> ChoiceTape {
    let mut out = ChoiceTape::new();
    for d in draws {
        out.push(d.value, d.bits);
    }
    out
}

/// `term` as the one-definition generator both sides parse against.
fn def_for(label: &str, term: &GenTerm) -> GenDef {
    def_of(
        Sym {
            name: Some(label.into()),
            num: 900,
        },
        term.clone(),
    )
}

/// Stage `term` as a generator, send `tape` to a real harness, and return the
/// region it published alongside the JSON it printed.
fn echo_against(label: &str, term: &GenTerm, tape: &ChoiceTape) -> (Region, serde_json::Value) {
    let module = GeneratorFixture {
        spec: def_for(label, term),
        ctx: GenModule::default(),
    };
    let bundle = parsing::harness_module(&module);
    let (region, (), echoed) =
        parsing::echo_payload(label, &bundle, |_| (tape.as_bytes().to_vec(), ()));
    (region, echoed)
}

/// The unsigned masked view a producer stores for a `bits`-wide draw
/// (duplicated from `austen-lib/tests/seq_props.rs`: the view
/// `austen_lib::gen_dsl::rand_like::sized_bits` hands a producer, and the one
/// `Draw::at` masks a tape's bits to).
fn masked(raw: u64, bits: u8) -> i128 {
    if bits >= 64 {
        return raw as i128;
    }
    (raw & ((1u64 << bits) - 1)) as i128
}

fn ret_unit() -> GenTerm {
    GenTerm::return_(IndexTerm {
        term: Term::Const(Const::Unit),
        bt: BaseType::Unit,
    })
}

/// Up to a dozen `(raw, bits)` draws.
fn some_draws() -> impl Strategy<Value = Vec<(u64, u8)>> {
    prop::collection::vec((any::<u64>(), 1u8..=64), 0..12)
}

/// Deal the draws round-robin into `k` sibling scopes — even slots get
/// string keys, odd slots integer keys, and every scope restarts its labels
/// at 0 (guaranteed cross-scope label reuse). Returns the term entering the
/// scopes in order, the matching tree, and the expected seq. Scopes left
/// empty by short deals exercise the materialized-empty-scope rule.
/// Duplicated from `austen-lib/tests/seq_props.rs`.
fn scoped_setup(draws: &[(u64, u8)], k: usize) -> (GenTerm, ChoiceTree, Vec<Bv>) {
    let mut per: Vec<Vec<(u64, u8)>> = vec![Vec::new(); k];
    for (i, &d) in draws.iter().enumerate() {
        per[i % k].push(d);
    }

    let key_of = |j: usize| -> ScopeKey {
        if j.is_multiple_of(2) {
            format!("s{j}").into()
        } else {
            (j as i128).into()
        }
    };

    let term =
        per.iter()
            .enumerate()
            .rev()
            .fold(ret_unit(), |rest, (j, scope_draws)| {
                let body = scope_draws.iter().enumerate().rev().fold(
                    ret_unit(),
                    |rest, (l, &(_, bits))| {
                        GenTerm::let_star(
                            (
                                Sym {
                                    name: None,
                                    num: l as u64,
                                },
                                arb(l as u32, BaseType::Bits(Sign::Unsigned, u16::from(bits))),
                            ),
                            rest,
                        )
                    },
                );
                let scope_term = match key_of(j) {
                    // The property's own keys are strings and indices; a
                    // minted identity only ever comes out of `reify_tree`.
                    ScopeKey::Sid(_) => unreachable!("key_of yields Str or Index"),
                    ScopeKey::Str(s) => GenTerm::scope(s, body),
                    ScopeKey::Index(i) => GenTerm::scope(
                        IndexTerm {
                            term: Term::Const(Const::Z(i.into())),
                            bt: BaseType::Integer,
                        },
                        body,
                    ),
                };
                GenTerm::let_star(
                    (
                        Sym {
                            name: None,
                            num: 100 + j as u64,
                        },
                        scope_term,
                    ),
                    rest,
                )
            });

    let mut root = Scope::new();
    let mut expected = Vec::new();
    for (j, scope_draws) in per.iter().enumerate() {
        let child = scope_draws
            .iter()
            .enumerate()
            .fold(Scope::new(), |scope, (l, &(raw, bits))| {
                scope.with_choice(Label(l as u32), masked(raw, bits), bits)
            });
        root = root.with_scope(key_of(j), child);
        for &(raw, bits) in scope_draws {
            expected.push(Bv {
                value: masked(raw, bits),
                bits: u16::from(bits),
            });
        }
    }
    (term, ChoiceTree::new(root), expected)
}

proptest! {
    // Every case spawns a harness process (~0.2s), so run fewer cases than the
    // in-process suites' 256-case default.
    // The checks workspace builds this test from outside its crate. Look beside
    // the source for seeds instead of searching ancestors for a crate root.
    #![proptest_config(ProptestConfig {
        cases: 32,
        ..ProptestConfig::with_failure_persistence(FileFailurePersistence::WithSource("proptest-regressions"))
    })]

    /// The full driver-side pipeline across the process boundary: tree → tape →
    /// harness → the same parse the driver predicted, and the tape read back
    /// reconstructs the tree it came from — up to [`ChoiceTree::sparse`], since
    /// a scope a short deal left empty records nothing for the tape to carry.
    #[test]
    fn a_translated_tree_means_the_same_in_both_processes(
        draws in some_draws(),
        k in 1usize..=4,
    ) {
        let (term, tree, expected) = scoped_setup(&draws, k);

        let tape = term.translate(&tree).expect("constructed tree translates");
        prop_assert_eq!(&tape, &tape_of(&expected));

        let (region, echoed) = echo_against("wire_prop", &term, &tape);
        prop_assert_eq!(&echoed, &predicted(
            &def_for("wire_prop", &term),
            &GenModule::default(),
            region,
            &tape,
        ));
        // The function/size header is consumed by its parser stages and the
        // choice tape comes back unchanged; the assertion crosses a real pipe
        // rather than merely exercising the in-process parser.
        prop_assert_eq!(
            echoed["tape"].as_array().expect("echoed tape").len(),
            tape.len()
        );

        let rebuilt = term.reconstruct(&tape).expect("the tape reconstructs");
        prop_assert_eq!(&rebuilt, &tree.sparse());
        // The other half of the bijection: the sparse tree translates back to
        // the very bytes that produced it, so the normalization above dropped
        // nothing the tape was carrying.
        prop_assert_eq!(term.translate(&rebuilt).expect("the sparse tree translates"), tape);
    }
}

/// A pointer (`Loc`) draw spends eight tape bytes and survives the round trip
/// through a real harness. Pins that the translator, the tape, and the harness
/// agree on `Loc`.
///
/// NULL, because a tape stores the address itself and the only address writable
/// before the handshake is zero. `tape_echo.rs`'s `a_tape_materializes_a_heap_chain`
/// builds the non-NULL case against the base the harness publishes.
#[test]
fn a_pointer_draw_crosses_verbatim() {
    let term = arb(0, BaseType::Loc(None));
    let tree = ChoiceTree::scalar(Label(0), 0, 64);
    let module = GeneratorFixture {
        spec: def_for("wire_ptr", &term),
        ctx: GenModule::default(),
    };

    let tape = term
        .translate_in(&GenModule::default(), &tree)
        .expect("pointer tree translates");
    assert_eq!(tape.len(), 8, "a pointer site spends eight bytes");
    assert_eq!(tape.as_bytes(), &[0; 8], "NULL is the address zero");

    let bundle = parsing::harness_module(&module);
    let (region, (), echoed) =
        parsing::echo_payload("wire_ptr", &bundle, |_| (tape.as_bytes().to_vec(), ()));
    assert_eq!(echoed, predicted(&module.spec, &module.ctx, region, &tape));

    let rebuilt = term
        .reconstruct_in(&GenModule::default(), &tape)
        .expect("the pointer tape reconstructs");
    assert_eq!(rebuilt, tree);
}

/// The harness publishes its mmapped heap base and size before reading input
/// — pins the env plumbing, the published format, and a nonzero base. The
/// ordering is what `spawn_publishing_heap` returning at all proves: stdin is
/// still held open and nothing has been sent, so the publish cannot have
/// followed a read.
#[test]
fn publishes_versioned_incoming_info() {
    // Startup validates the linked layout against the staged generator before
    // publishing it. Give this handshake-only test the same empty-global
    // module every real launch supplies rather than relying on publication
    // happening ahead of generator loading.
    let generator = echo::Scratch::new("incoming_generator");
    let module = GeneratorFixture {
        spec: def_for("incoming", &ret_unit()),
        ctx: GenModule::default(),
    };
    let bundle = parsing::harness_module(&module);
    std::fs::write(
        generator.path(),
        serde_json::to_vec(&bundle).expect("serialize incoming test generator"),
    )
    .expect("stage incoming test generator");

    let (run, info) = echo::EchoRun::spawn_publishing_heap(4096, |command| {
        command.env(austen_lib::wire::GENERATOR_ENV, generator.path());
    });
    assert_eq!(info.heap.size, 4096);
    assert!(info.heap.base > 0, "base address is nonzero");
    assert!(info.globals.is_empty());
    drop(run);
}
