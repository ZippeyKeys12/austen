//! Cross-process proof that an input's *postcondition* half crosses the wire
//! the same way its dispatch half does: a real spawned harness
//! (`AUSTEN_ECHO` + `AUSTEN_GENERATOR`) must echo the parse environment an
//! `ensures` would be decided over, and the plan the staged suite declares.
//!
//! `parse_echo.rs` and `tape_echo.rs` pin `args` and `writes` — what the C-call
//! materializer uses. Everything the postcondition oracle adapter uses was
//! invisible: the harness printed nothing about it, so the one part of an
//! input's meaning that lives after the call could differ between the two
//! processes with no test able to say so.
//!
//! Every case stages the current [`austen_lib::wire::HarnessModule`] shape and runs
//! it against the test-only binary's one linked target slot. The retained
//! [`austen_lib::spec::SpecModule`] carries an explicit `ensures`, including the
//! trivial case; the input carries function byte 0 and its encoded size before
//! the choice tape.

use austen_lib::gen_dsl::{
    BaseType, BinOp, Const, GenModule, GenTerm, Id, LogicalConstraint, Region, Sign, Term,
};
use austen_lib::spec::{Ensures, Lat, Post};

mod echo;
mod parsing;

use parsing::{GeneratorFixture, arb, def_of, it, predicted_with_post, s, u32t, var};

/// The symbol an `ensures` refers to the returned value by. Never resolved
/// here — echo does not dispatch — but a `Post::Check` has to have one.
fn return_sym() -> austen_lib::gen_dsl::Sym {
    s("return", 999)
}

/// `let* x = arb<u32>; let* y = x + 1; return { x }`.
///
/// The shape the whole file turns on: `y` is a top-level binder that the
/// returned record does **not** mention, so it is in the parse environment and
/// not in `args`. A postcondition over `y` is therefore one that agreeing on
/// the C arguments says nothing about.
///
/// Returns the assembled [`GeneratorFixture`] rather than its two halves because that
/// is what every caller stages; the one test that also needs them apart reads
/// them back off the struct.
fn shadowed_binder_module() -> GeneratorFixture {
    let (x, y) = (s("x", 10), s("y", 11));
    let plus_one = it(
        Term::Binop(
            BinOp::Add,
            Box::new(var(&x, u32t())),
            Box::new(it(
                Term::Const(Const::Bits((Sign::Unsigned, 32), 1.into())),
                u32t(),
            )),
        ),
        u32t(),
    );
    let record = it(
        Term::Record(vec![(Id("x".into()), var(&x, u32t()))]),
        BaseType::Record(vec![(Id("x".into()), u32t())]),
    );
    let body = GenTerm::let_star(
        (x, arb(0, u32t())),
        GenTerm::let_star((y, GenTerm::return_(plus_one)), GenTerm::return_(record)),
    );
    GeneratorFixture {
        spec: def_of(s("shadowed", 203), body),
        ctx: GenModule::default(),
    }
}

/// `ensures return == y` — over the binder `args` drops.
fn return_equals_y() -> Ensures {
    let cond = it(
        Term::Binop(
            BinOp::Eq,
            Box::new(var(&return_sym(), u32t())),
            Box::new(var(&s("y", 11), u32t())),
        ),
        BaseType::Bool,
    );
    Ensures {
        var: (return_sym(), u32t()),
        body: Lat::Constraint(LogicalConstraint::T(cond), Box::new(Lat::I(()))),
    }
}

/// Stage the current suite carrying `post` beside the retained `ensures` and
/// echo `bytes` through a real harness process.
fn echo_bundle(
    label: &str,
    generator: &GeneratorFixture,
    post: &Post,
    ensures: Ensures,
    bytes: &[u8],
) -> (Region, serde_json::Value) {
    let bundle = parsing::harness_module_with_post(generator, post.clone(), ensures);
    let (region, (), echoed) = parsing::echo_payload(label, &bundle, |_| (bytes.to_vec(), ()));
    (region, echoed)
}

/// The headline: the whole echoed object — environment and plan included —
/// equals the driver-side parse of the same bytes under the same bundle.
///
/// Echo itself does not dispatch, so it reports the staged plan without
/// claiming a runtime oracle verdict.
#[test]
fn a_staged_postcondition_and_its_environment_echo_through_harness() {
    let generator = shadowed_binder_module();
    let post = Post::Check;
    let bytes = [7u8, 0, 0, 0];

    let (region, echoed) = echo_bundle("post_check", &generator, &post, return_equals_y(), &bytes);
    assert_eq!(
        echoed,
        predicted_with_post(&generator.spec, &generator.ctx, &post, region, &bytes)
    );

    // Concretely, and this is the claim `args` alone cannot make: the binder
    // the postcondition names is bound, to the value the tape implies, and is
    // nowhere in the arguments. `fixture_choice` is `arb`'s own draw binder,
    // ascending by symbol number like every entry — the environment is every
    // top-level binder the walk bound, not a filtered view of the interesting
    // ones, and a filter is precisely what would make the two sides able to
    // disagree.
    assert_eq!(echoed["args"], serde_json::json!([7]));
    assert_eq!(
        echoed["env"],
        serde_json::json!([
            {"sym": {"name": "x", "num": 10}, "value": {"Scalar": {"Bits": ["Unsigned", 32, 7]}}},
            {"sym": {"name": "y", "num": 11}, "value": {"Scalar": {"Bits": ["Unsigned", 32, 8]}}},
            {"sym": {"name": "fixture_choice", "num": 10000},
             "value": {"Scalar": {"Bits": ["Unsigned", 32, 7]}}},
        ])
    );

    assert_eq!(
        echoed["post"],
        serde_json::json!({
            "plan": "check",
            "reason": serde_json::Value::Null,
        })
    );
}

/// A `Post::Unsupported`'s reason crosses the wire and is printed.
///
/// Conversion stages this diagnostic in `generator.json`, and echo reports
/// that support plan. Runtime oracle judgments use the retained original
/// `SpecModule`, so echo must independently check that staging preserves the
/// reason.
#[test]
fn an_unsupported_postcondition_echoes_the_reason_conversion_gave() {
    const REASON: &str = "ensures names a resource this harness cannot read";
    let generator = shadowed_binder_module();
    let post = Post::Unsupported {
        reason: REASON.into(),
    };
    let ensures = parsing::trivial_ensures(&generator.spec, &generator.ctx);

    let (_, echoed) = echo_bundle(
        "post_unsupported",
        &generator,
        &post,
        ensures,
        &[7, 0, 0, 0],
    );
    assert_eq!(
        echoed["post"],
        serde_json::json!({
            "plan": "unsupported",
            "reason": REASON,
        })
    );
}

/// The current suite carries a trivial postcondition explicitly in both its
/// support plan and retained specification.
#[test]
fn an_explicit_trivial_postcondition_is_checked() {
    let generator = shadowed_binder_module();
    let bundle = parsing::harness_module(&generator);
    let (_, (), echoed) =
        parsing::echo_payload("post_trivial", &bundle, |_| (vec![7, 0, 0, 0], ()));

    assert_eq!(
        echoed["post"],
        serde_json::json!({
            "plan": "check",
            "reason": serde_json::Value::Null,
        })
    );
}
