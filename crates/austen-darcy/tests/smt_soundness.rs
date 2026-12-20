//! Soundness of the two things that reduce a term: `austen_lib::gen_dsl::eval`, and
//! partial evaluation.
//!
//! One law, asked twice (`common/soundness.rs` states it at the prover):
//!
//! ```text
//!     ctx  ⊨  before == after
//! ```
//!
//! * **`eval` is sound.** If `eval(e, ctx) = v` then no assignment agreeing
//!   with `ctx` makes `e` anything but `v`.
//! * **Partial evaluation is sound.** If `partialEval(e, ctx) = e'` then
//!   `e` and `e'` agree on every assignment agreeing with `ctx`.
//!
//! The first is the second with the residual required to be closed, which is
//! why there is one prover and one generator under both.
//!
//! # What this asks that `smt_differential.rs` does not
//!
//! That file computes both sides of a **closed** term — Z3's model value
//! against `eval`'s — which is the right question for a ground term and the
//! only one available there, since a term with free variables has no single
//! value to decode. This file asks the solver to *refute* the equality
//! instead, which lifts that restriction and reaches three things a closed
//! comparison cannot:
//!
//! * `Translator::declare` and `Env::Root`, the declared-variable path,
//!   under generated terms rather than the one hand-written case;
//! * **shadowing** — a `let` or `each` binder reusing a context symbol, where
//!   an environment resolving to the wrong binding is invisible to any closed
//!   term. `common::terms::BINDERS` overlaps the pool for exactly this;
//! * **every** model rather than one, so an underconstrained translation
//!   cannot pass by Z3 happening to name the right value.
//!
//! The two files are kept apart rather than merged because they fail
//! differently: a `smt_differential` failure names two values, and a failure
//! here names a *counterexample assignment*, which is the more useful artifact
//! precisely when the disagreement is about a variable.
//!
//! # Reading a failure
//!
//! Only `Refuted` is a soundness bug. The solver declining (`Unknown`) and
//! the translation refusing (`Untranslatable`) both panic. A check that cannot
//! fail is worth nothing, which is what
//! [`a_wrong_residual_is_refuted`] and [`the_law_is_not_vacuous`] exist to
//! stop this file becoming.
//!
//! # What it catches, measured
//!
//! Every property here passed the first time it was run, which is the
//! situation a suite is least able to tell from one that checks nothing. So
//! both subjects were **mutated** and the file re-run:
//!
//! | injected bug | file caught it | which properties |
//! |---|---|---|
//! | `eval`'s `bits_binop` computes `Sub` as `wrapping_add` | 8/8 runs | the three `Bits` value properties and the closed-residual test 8/8 each; `eval_is_sound_on_propositions` 6/8 |
//! | `reduce` projects the *first* member instead of the named one | 5/5 runs | `partial_evaluation_is_sound` and both projection pins, 5/5 each |
//!
//! Two things those numbers say. `Integer` correctly ignores a `Bits`-only
//! bug, so the universes are not all measuring one thing. And the
//! *proposition* property is the weak one at 6/8 — a `Sub` there has to land
//! inside a comparison **and** flip it — which is why the value-typed
//! properties are not redundant with it.
//!
//! The `Sub` mutation is also where the case count comes from. At 64 cases
//! the unsigned property missed it once in 18 runs; at **128** it is 8/8.
//! Raise it, never lower it, and re-measure with a mutation rather than by
//! reasoning about the generator.
//!
//! The file runs in 2.5-3.0 s, beside `smt_differential`'s 2.2-2.3 s. Almost all
//! of that is the solver, so the thing to watch when adding a property is the
//! number of `sound_at` calls and not the number of generated terms: the
//! anti-vacuity check draws 600 terms and costs ~0.1 s because it asks
//! [`eval_residual`] rather than the prover, and cost ~3.2 s on its own when
//! it went through `eval_is_sound` and threw the verdict away.

mod common;

use austen_lib::gen_dsl::{BaseType, BinOp, Id, IndexTerm, Sign, Sym, SymMap, Term, Value, reduce};
use common::soundness::{
    Ctx, Outcome, assert_sound, assert_sound_in, eval_residual, literal, sound_at,
};
use common::terms::{Pool, Universe, context, context_and_prop, context_and_term, value_term};
use common::*;
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::FileFailurePersistence;

/// Ask the law wherever `eval` answers.
///
/// The decline is the only thing this adds to [`assert_sound`]: `eval` is
/// deliberately partial — C's shift rules, division by
/// zero — and where it declines there is no residual to be sound about, which
/// is a skipped case rather than a verdict. How the four *outcomes* are
/// graded is `assert_sound`'s alone, so this cannot grade one of them
/// differently. [`the_law_is_not_vacuous`] bounds how often the skip fires.
fn check_eval(ctx: &Ctx, e: &IndexTerm) {
    if let Some(residual) = eval_residual(ctx, e) {
        assert_sound(ctx, e, &residual);
    }
}

// ---- property 1: `eval` is sound -----------------------------------------

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 128,
        ..ProptestConfig::with_failure_persistence(FileFailurePersistence::WithSource("proptest-regressions"))
    })]

    #[test]
    fn eval_is_sound_on_unsigned_bitvectors(
        (ctx, e) in context_and_term(Universe::Bits(Sign::Unsigned, 8), 3)
    ) {
        check_eval(&ctx, &e);
    }

    #[test]
    fn eval_is_sound_on_signed_bitvectors(
        (ctx, e) in context_and_term(Universe::Bits(Sign::Signed, 8), 3)
    ) {
        check_eval(&ctx, &e);
    }

    #[test]
    fn eval_is_sound_on_wide_bitvectors(
        (ctx, e) in context_and_term(Universe::Bits(Sign::Signed, 64), 3)
    ) {
        check_eval(&ctx, &e);
    }

    #[test]
    fn eval_is_sound_on_math_integers(
        (ctx, e) in context_and_term(Universe::Integer, 3)
    ) {
        check_eval(&ctx, &e);
    }

    #[test]
    fn eval_is_sound_on_propositions(
        (ctx, e) in context_and_prop(Universe::Bits(Sign::Signed, 32), 3)
    ) {
        check_eval(&ctx, &e);
    }
}

/// The binder case the closed-term differential test cannot express: a `let`
/// that rebinds a symbol the context already binds.
///
/// Both interpreters have to prefer the inner binding, and they reach that
/// answer through different code — `eval`'s `Bindings::push` frame against
/// the translator's `Env::Frame` — so agreement is a real check rather than a
/// restatement. Written out as well as generated because a generated failure
/// here would be reported as an arbitrary term, and this is the shape worth
/// recognising in one.
#[test]
fn a_binder_shadows_the_context_rather_than_leaking_it() {
    let bt = BaseType::Bits(Sign::Unsigned, 8);
    let x = sym(common::terms::SCALAR_SYMS[0]);

    // `let x = 7 in x * 2` — 14 whatever the context says x is.
    let inner = binop(BinOp::Mul, var(x.num, bt.clone()), u8t(2));
    let shadowed = let_(x.num, u8t(7), inner);

    for outside in [0i128, 1, 3, 255] {
        let ctx = Ctx::new(vec![(x.clone(), u8t(outside))]);
        let v =
            austen_lib::gen_dsl::eval(&shadowed, &ctx.values().unwrap()).expect("in the fragment");
        assert_eq!(
            v,
            Value::Scalar(austen_lib::gen_dsl::Scalar::bits(Sign::Unsigned, 8, 14).unwrap()),
            "the outer binding leaked into the body"
        );
        assert_sound(&ctx, &shadowed, &literal(&v).unwrap());
    }
}

/// The same for an `each` index, which binds by a different route in both
/// interpreters (expansion, not an environment frame).
#[test]
fn an_each_index_shadows_the_context_rather_than_leaking_it() {
    let bt = BaseType::Bits(Sign::Signed, 32);
    let i = sym(common::terms::SCALAR_SYMS[0]);

    // `each (i32 i; 0 <= i && i <= 2) { i <= 2 }` — true, and it stays true
    // however the context binds `i`, because the quantifier owns the name.
    let body = binop(BinOp::Le, var(i.num, bt.clone()), i32t(2));
    let quantified = each_i(0, i.num, bt.clone(), 2, body);

    for outside in [-5i128, 0, 7] {
        let ctx = Ctx::new(vec![(i.clone(), i32t(outside))]);
        let v = austen_lib::gen_dsl::eval(&quantified, &ctx.values().unwrap())
            .expect("in the fragment");
        assert_eq!(v, Value::Scalar(austen_lib::gen_dsl::Scalar::Bool(true)));
        assert_sound(&ctx, &quantified, &literal(&v).unwrap());
    }
}

// ---- the law has teeth ---------------------------------------------------

/// A residual that is *wrong* must be refuted.
///
/// Without this every property above would pass a prover that returned
/// `Proved` unconditionally, and the file would measure nothing. Each case
/// pairs a rewrite that holds with one that does not, so the difference being
/// detected is the rewrite and not the shape.
#[test]
fn a_wrong_residual_is_refuted() {
    let bt = BaseType::Bits(Sign::Unsigned, 8);
    let x = || IndexTerm::sym(sym(101), bt.clone());
    let open = Ctx::empty();

    // Sound: `x + x == x * 2`, wrapping alike.
    assert_eq!(
        sound_at(
            &open,
            &binop(BinOp::Add, x(), x()),
            &binop(BinOp::Mul, x(), u8t(2))
        ),
        Outcome::Proved
    );
    // Unsound: integer division does not cancel.
    assert_eq!(
        sound_at(
            &open,
            &binop(BinOp::Mul, binop(BinOp::Div, x(), u8t(2)), u8t(2)),
            &x()
        ),
        Outcome::Refuted,
        "the prover accepted a rewrite that loses the low bit"
    );
    // Unsound, and only under some assignments — the case a single-model
    // comparison is most likely to miss.
    assert_eq!(
        sound_at(&open, &binop(BinOp::Add, x(), u8t(1)), &x()),
        Outcome::Refuted
    );

    // A context is an assumption, not a decoration: the same wrong rewrite
    // becomes sound once the context rules the counterexamples out.
    let pinned = Ctx::new(vec![(sym(101), u8t(4))]);
    assert_eq!(
        sound_at(
            &pinned,
            &binop(BinOp::Mul, binop(BinOp::Div, x(), u8t(2)), u8t(2)),
            &x()
        ),
        Outcome::Proved
    );
}

/// `eval`'s answer must be a *literal* the solver reads back as the same
/// value — otherwise property 1 would be checking the round trip through
/// [`literal`] rather than the semantics.
#[test]
fn a_values_literal_denotes_that_value() {
    let cases = [
        Value::Scalar(austen_lib::gen_dsl::Scalar::Int((-7).into())),
        Value::Scalar(austen_lib::gen_dsl::Scalar::bits(Sign::Unsigned, 8, 200).unwrap()),
        Value::Scalar(austen_lib::gen_dsl::Scalar::bits(Sign::Signed, 32, -1).unwrap()),
        Value::Scalar(austen_lib::gen_dsl::Scalar::Bool(true)),
        Value::Scalar(austen_lib::gen_dsl::Scalar::pointer(0x2000)),
    ];
    for v in cases {
        let t = literal(&v).expect("has a literal");
        assert_eq!(
            austen_lib::gen_dsl::eval(&t, &SymMap::new()),
            Some(v.clone()),
            "the literal for {v:?} does not evaluate back to it"
        );
        // ...and the solver agrees it is that value, which is what makes the
        // equality in property 1 mean anything.
        assert_sound(&Ctx::empty(), &t, &t);
    }
}

/// A property `eval` almost always declines is a property that measures
/// almost nothing, and nothing in a proptest run says which happened.
///
/// So both rates are asserted directly. The runner is `deterministic`, so
/// these are fixed numbers rather than samples, and the floor is a regression
/// guard on the *generator* rather than a statistical bound. Measured over
/// the 200 draws:
///
/// | universe | `eval` answered | had a free variable |
/// |---|---|---|
/// | `Bits(Unsigned, 8)` | 153/200 | 149/200 |
/// | `Bits(Signed, 64)` | 168/200 | 149/200 |
/// | `Integer` | 200/200 | 135/200 |
///
/// `Integer` answers every time because its literals are drawn small enough
/// that the `i128` carrier never overflows; the `Bits` universes decline on
/// division by zero and on shift amounts past the width, which is `eval`'s
/// documented partiality and not a gap in the generator.
#[test]
fn the_law_is_not_vacuous() {
    use proptest::test_runner::TestRunner;

    const DRAWS: usize = 200;
    const FLOOR: usize = DRAWS / 2;

    for universe in [
        Universe::Bits(Sign::Unsigned, 8),
        Universe::Bits(Sign::Signed, 64),
        Universe::Integer,
    ] {
        let mut runner = TestRunner::deterministic();
        let strategy = context_and_term(universe, 3);
        let mut answered = 0;
        let mut with_vars = 0;
        for _ in 0..DRAWS {
            let (ctx, e) = strategy.new_tree(&mut runner).unwrap().current();
            if !e.free_vars_bts().is_empty() {
                with_vars += 1;
            }
            // `eval_residual`, not `eval_is_sound`: this asks only whether
            // `eval` answered, and running the prover 600 times to discard
            // its verdict would make the cheap question the expensive test.
            if eval_residual(&ctx, &e).is_some() {
                answered += 1;
            }
        }
        assert!(
            answered >= FLOOR,
            "{universe:?}: eval answered for only {answered}/{DRAWS} generated terms"
        );
        // And the terms are open, which is the whole reason this file exists
        // beside `smt_differential.rs`.
        assert!(
            with_vars >= FLOOR,
            "{universe:?}: only {with_vars}/{DRAWS} generated terms had a free variable"
        );
    }
}

// ---- property 2: partial evaluation is sound -----------------------------
//
// The subject is `austen_lib::gen_dsl::passes::pointees::reduce`, the workspace's only
// term-to-term partial evaluator: it substitutes pure bindings and projects
// struct and record members, which is what recovers the drawn `next` from an
// `IntList(H.next)` argument and so decides how much memory a producer
// reserves for each pointee. It is narrow on purpose — it does not descend
// under a binder, so it can neither capture nor need to α-rename — and the
// property is stated of the general shape rather than of that narrowness, so
// a future evaluator that *does* fold arithmetic (CN's
// `partialEvaluation.ml` has one; this port has only its term-to-value half,
// `eval`) is checked by the same test with no change to it.

/// Terms built from exactly what `reduce` rewrites, at `i32`.
///
/// Generating deep arithmetic would waste every draw: `reduce` leaves
/// anything that is not a `Sym`, a `StructMember` or a `RecordMember` exactly
/// as it stands, so a generator that mostly produces arithmetic mostly checks
/// the identity function.
/// A literal, or one of `pool`'s variables — `reducible`'s leaf.
fn reducible_leaf(pool: &[Sym]) -> BoxedStrategy<IndexTerm> {
    let lit = (-100i128..100).prop_map(i32t).boxed();
    if pool.is_empty() {
        return lit;
    }
    let vars: Vec<IndexTerm> = pool.iter().map(|s| var(s.num, i32_())).collect();
    prop_oneof![1 => lit, 1 => proptest::sample::select(vars)].boxed()
}

fn reducible(pool: Vec<Sym>, depth: u32) -> BoxedStrategy<IndexTerm> {
    if depth == 0 {
        return reducible_leaf(&pool);
    }
    let inner = {
        let pool = pool.clone();
        move || reducible(pool.clone(), depth - 1)
    };
    let (tag, _) = list_table();
    prop_oneof![
        3 => reducible_leaf(&pool),
        // `{ lo: a, hi: b }.lo` / `.hi` — a record projection, whose sort is
        // structural and needs no table.
        3 => (inner(), inner(), any::<bool>()).prop_map(|(a, b, take_lo)| {
            let rec = record(vec![(id("lo"), a), (id("hi"), b)]);
            let member = if take_lo { "lo" } else { "hi" };
            at(Term::RecordMember(Box::new(rec), id(member)), i32_())
        }),
        // `(struct List){ value: a, next: p }.value` — the struct-shaped case,
        // and the one the pass itself walks.
        2 => (inner(), 0u64..4).prop_map(move |(a, p)| {
            let node = IndexTerm::struct_(
                tag.clone(),
                vec![(id("value"), a), (id("next"), ptr(0x2000 + p * 16))],
            );
            IndexTerm::struct_member(node, id("value"), i32_())
        }),
    ]
    .boxed()
}

/// A context binding each pool symbol to a term over the *earlier* ones.
///
/// Acyclic by construction, so substitution chains without reaching
/// `reduce`'s depth cap — the cyclic case is
/// [`a_cyclic_environment_reduces_to_something_the_equalities_still_prove`],
/// where the cap is the point rather than an obstacle.
fn chained_context(pool: &[Sym]) -> BoxedStrategy<Ctx> {
    let pool = pool.to_vec();
    let strategies: Vec<BoxedStrategy<IndexTerm>> = (0..pool.len())
        .map(|i| reducible(pool[..i].to_vec(), 2))
        .collect();
    strategies
        .prop_map(move |terms| Ctx::new(pool.iter().cloned().zip(terms).collect()))
        .boxed()
}

fn reduce_pool() -> Vec<Sym> {
    common::terms::SCALAR_SYMS.iter().map(|n| sym(*n)).collect()
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 128,
        ..ProptestConfig::with_failure_persistence(FileFailurePersistence::WithSource("proptest-regressions"))
    })]

    /// `reduce(e, env) = e'` implies `env ⊨ e == e'`.
    #[test]
    fn partial_evaluation_is_sound(
        (ctx, e) in (chained_context(&reduce_pool()), reducible(reduce_pool(), 3))
    ) {
        let (_, structs) = list_table();
        let reduced = reduce(&e, &ctx.terms());
        assert_sound_in(&ctx, &e, &reduced, &structs);
    }
}

/// The property above is only worth running if `reduce` actually rewrites
/// what it is given — an evaluator that returned its input unchanged would
/// satisfy soundness perfectly and be useless.
///
/// Measured at 146 of 200 draws rewritten, against a floor of 50. Same
/// deterministic runner as [`the_law_is_not_vacuous`], so that is a fixed
/// number and the floor guards `reducible` and `chained_context`, not luck.
#[test]
fn partial_evaluation_actually_reduces() {
    use proptest::test_runner::TestRunner;

    let pool = reduce_pool();
    let mut runner = TestRunner::deterministic();
    let strategy = (chained_context(&pool), reducible(pool.clone(), 3));

    let mut changed = 0;
    const DRAWS: usize = 200;
    for _ in 0..DRAWS {
        let (ctx, e) = strategy.new_tree(&mut runner).unwrap().current();
        if reduce(&e, &ctx.terms()) != e {
            changed += 1;
        }
    }
    assert!(
        changed >= DRAWS / 4,
        "reduce left {}/{DRAWS} generated terms untouched — the soundness \
         property is measuring the identity function",
        DRAWS - changed
    );
}

/// A cyclic environment is where `reduce`'s depth cap fires, and the cap must
/// not be able to produce a term that means something else.
///
/// It cannot, and the reason is worth pinning rather than reasoning about:
/// whatever the cap returns is a term the environment's own equalities relate
/// to the input, so the law holds by the same argument at any depth.
#[test]
fn a_cyclic_environment_reduces_to_something_the_equalities_still_prove() {
    let (x, y) = (sym(101), sym(102));
    let ctx = Ctx::new(vec![
        (x.clone(), IndexTerm::sym(y.clone(), i32_())),
        (y.clone(), IndexTerm::sym(x.clone(), i32_())),
    ]);
    let e = IndexTerm::sym(x.clone(), i32_());
    let reduced = reduce(&e, &ctx.terms());
    assert_sound(&ctx, &e, &reduced);
}

/// Projection has to resolve by *name*. A pass that took the first member, or
/// the positionally-corresponding one, would still be "a partial evaluator"
/// and would silently retype the wrong draw.
#[test]
fn projection_resolves_by_name_not_position() {
    let rec = record(vec![(id("lo"), i32t(1)), (id("hi"), i32t(2))]);

    for (member, expected) in [("lo", 1i128), ("hi", 2)] {
        let e = at(
            Term::RecordMember(Box::new(rec.clone()), id(member)),
            i32_(),
        );
        let reduced = reduce(&e, &SymMap::new());
        assert_eq!(reduced, i32t(expected), "projected the wrong member");
        assert_sound(&Ctx::empty(), &e, &reduced);
    }
}

/// A member the record does not have is left alone, not silently projected to
/// something. `Id` is the identifier type, so this is the case a typo in a
/// specification reaches.
#[test]
fn an_unknown_member_is_left_as_it_stands() {
    let rec = record(vec![(id("lo"), i32t(1))]);
    let e = at(Term::RecordMember(Box::new(rec), Id("nope".into())), i32_());
    assert_eq!(
        reduce(&e, &SymMap::new()),
        e,
        "an unknown member was rewritten"
    );
}

/// Property 1 restated as property 2's instance, to pin that the two really
/// are one law and not two that happen to be written beside each other.
///
/// The claim has two halves, and only the first needs stating in code: what
/// `eval` contributes to the law is a *residual*, and that residual is the
/// literal of the value it computed. Given that, `eval`'s soundness **is**
/// the partial-evaluation law at that residual — `eval_is_sound` is defined
/// as `sound_at(ctx, e, eval_residual(ctx, e))`, so asserting the two agree
/// would be asserting `f(x) == f(x)`, at the price of a second identical
/// solve per draw.
///
/// So: check the residual purely, then take one verdict through the same
/// prover property 2 uses.
#[test]
fn eval_soundness_is_partial_evaluation_soundness_with_a_closed_residual() {
    let pool = Pool::new(Universe::Bits(Sign::Unsigned, 8));
    let mut runner = proptest::test_runner::TestRunner::deterministic();
    let strategy = (context(&pool), value_term(pool, 3));

    let mut compared = 0;
    for _ in 0..64 {
        let (ctx, e) = strategy.new_tree(&mut runner).unwrap().current();
        let Some(values) = ctx.values() else { continue };
        let Some(v) = austen_lib::gen_dsl::eval(&e, &values) else {
            continue;
        };
        let residual = literal(&v).expect("a scalar has a literal");
        assert_eq!(
            eval_residual(&ctx, &e).as_ref(),
            Some(&residual),
            "what eval contributes to the law is not the literal of its value"
        );
        assert_eq!(
            sound_at(&ctx, &e, &residual),
            Outcome::Proved,
            "the partial-evaluation law fails at eval's own residual for {e:?}"
        );
        compared += 1;
    }
    assert!(compared > 0, "nothing was compared");
}
