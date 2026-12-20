//! `Term::Apply` against the logical function table — CN Darcy's
//! `define-fun` / `define-fun-rec`.
//!
//! **Every function is declared to the solver with its defining equation**,
//! `Def` and `RecDef` alike; Z3's C API has no `define-fun`, and
//! `define-fun-rec` on a non-recursive body defines the same function.
//! Nothing is expanded here. Unfolding a non-recursive function is a term
//! rewrite that has nothing to do with SMT, and it is `austen_lib::gen_dsl::passes`'
//! to do — beside `lift` and `reorder`, where every engine gets it rather
//! than the solver alone. Body-less `Uninterp` functions are
//! refused rather than declared: see the refusals section below.
//!
//! Two questions grade that, and the second is the one that bites. A `Def`
//! applied to literals is still *determined* — the equation forces it — so it
//! can be read back as a value, which is what makes the differential against
//! `austen_lib::gen_dsl::eval` possible. A `RecDef` application is not a ground term,
//! so it is graded by **entailment** instead: assert the constraint and ask
//! whether the solver can still contradict the equation. A test that read a
//! model there would pass against an encoding that asserted nothing at all,
//! which is exactly the failure the declaration exists to avoid.

mod common;

use austen_darcy::smt::SmtError;
use austen_lib::gen_dsl::{
    BaseType, BinOp, IndexTerm, LogicalFunctionDef, Sign, Sym, Term, eval_in,
};
use common::*;

fn apply(f: &Sym, args: Vec<IndexTerm>, bt: BaseType) -> IndexTerm {
    at(Term::Apply(f.clone(), args), bt)
}

/// `double(x) = x + x`.
fn double() -> (Sym, LogicalFunctionDef) {
    let x = sym(1);
    def(
        &named("double", 50),
        vec![(x.clone(), u8_())],
        u8_(),
        binop(
            BinOp::Add,
            IndexTerm::sym(x.clone(), u8_()),
            IndexTerm::sym(x, u8_()),
        ),
    )
}

// ---- the Def arm: its equation determines its value ----------------------

#[test]
fn a_non_recursive_functions_definition_determines_its_value() {
    let (f, d) = double();
    let table = vec![(f.clone(), d)];
    let t = apply(&f, vec![u8t(21)], u8_());

    assert!(translates_with_functions(&t, &table));
    assert_eq!(
        value_with_functions(&t, &table).expect("has a value"),
        bits_value(42)
    );
}

/// The whole point of the table reaching this walk: the *same* term refuses
/// without it. This is the before/after of the change in one assertion.
#[test]
fn the_same_application_refuses_without_the_table() {
    let (f, _) = double();
    let t = apply(&f, vec![u8t(21)], u8_());

    assert!(!translates(&t));
    assert!(matches!(
        function_translation_error(&t, &[]),
        SmtError::UnknownLogicalFunction { .. }
    ));
}

/// Arguments are translated in the caller's environment and the body in a
/// closed one — `eval_apply`'s rule. A body free in something the caller
/// happens to bind must **not** pick it up.
#[test]
fn a_body_cannot_read_the_callers_binding_of_its_own_name() {
    // `leak() = x`, where `x` is sym 1 and free in the body.
    let (f, d) = def(
        &named("leak", 51),
        vec![],
        u8_(),
        IndexTerm::sym(sym(1), u8_()),
    );
    let table = vec![(f.clone(), d)];
    // The caller binds sym 1 with a `let`. The body must still refuse.
    let t = let_(1, u8t(7), apply(&f, vec![], u8_()));

    assert!(!translates_with_functions(&t, &table));
    assert!(matches!(
        function_translation_error(&t, &table),
        SmtError::UnboundSymbol { .. }
    ));
}

/// A parameter shadows a caller binding of the same symbol for the *body*,
/// and not for its own arguments.
#[test]
fn a_parameter_shadows_the_caller_for_the_body_but_not_for_the_arguments() {
    let (f, d) = double();
    let table = vec![(f.clone(), d)];
    // sym 1 is both the caller's `let` binder and `double`'s parameter.
    // The argument reads the caller's 3; the body reads the parameter.
    let t = let_(
        1,
        u8t(3),
        apply(&f, vec![IndexTerm::sym(sym(1), u8_())], u8_()),
    );
    assert_eq!(
        value_with_functions(&t, &table).expect("has a value"),
        bits_value(6)
    );
}

/// Nested non-recursive functions unfold through each other.
#[test]
fn a_def_may_apply_another_def() {
    let (double_sym, double_def) = double();
    let x = sym(2);
    let (quad, quad_def) = def(
        &named("quadruple", 52),
        vec![(x.clone(), u8_())],
        u8_(),
        apply(
            &double_sym,
            vec![apply(&double_sym, vec![IndexTerm::sym(x, u8_())], u8_())],
            u8_(),
        ),
    );
    let table = vec![(double_sym, double_def), (quad.clone(), quad_def)];
    let t = apply(&quad, vec![u8t(10)], u8_());
    assert_eq!(
        value_with_functions(&t, &table).expect("has a value"),
        bits_value(40)
    );
}

// ---- the RecDef arm: declared, so it is graded by entailment --------------

/// `f(n) = if n == 0 { 0 } else { f(n - 1) }` — declared recursive.
///
/// Darcy gives Z3 its complete recursive equation, unlike CN's verifier.
fn countdown() -> (Sym, LogicalFunctionDef) {
    let n = sym(1);
    let nt = || IndexTerm::sym(n.clone(), u8_());
    let f = named("countdown", 60);
    let body = ite(
        binop(BinOp::Eq, nt(), u8t(0)),
        u8t(0),
        apply(&f, vec![binop(BinOp::Sub, nt(), u8t(1))], u8_()),
    );
    rec_def(&f, vec![(n, u8_())], u8_(), body)
}

/// The cached declaration prevents re-entering a recursive body during translation.
#[test]
fn a_recursive_function_declares_itself_before_translating_its_body() {
    let (f, d) = countdown();
    let table = vec![(f.clone(), d)];
    let t = apply(&f, vec![u8t(3)], u8_());
    assert!(translates_with_functions(&t, &table));
}

/// Both the base case and recursive case constrain the solver. A bare
/// uninterpreted declaration could satisfy the negation of either result.
#[test]
fn a_recursive_functions_full_definition_reaches_the_solver() {
    let (f, d) = countdown();
    let table = vec![(f.clone(), d)];

    for n in [0, 3] {
        let holds = binop(BinOp::Eq, apply(&f, vec![u8t(n)], u8_()), u8t(0));
        assert!(satisfiable_with_functions(&holds, &table));
        assert!(
            valid_with_functions(&holds, &table),
            "countdown({n}) != 0 must contradict its full definition"
        );
    }
}

/// Mutual recursion reuses cached declarations while translating both bodies.
#[test]
fn mutually_recursive_functions_terminate() {
    let n = sym(1);
    let nt = || IndexTerm::sym(n.clone(), u8_());
    let even = named("even", 61);
    let odd = named("odd", 62);

    let even_body = ite(
        binop(BinOp::Eq, nt(), u8t(0)),
        u8t(1),
        apply(&odd, vec![binop(BinOp::Sub, nt(), u8t(1))], u8_()),
    );
    let odd_body = ite(
        binop(BinOp::Eq, nt(), u8t(0)),
        u8t(0),
        apply(&even, vec![binop(BinOp::Sub, nt(), u8t(1))], u8_()),
    );
    let table = vec![
        rec_def(&even, vec![(n.clone(), u8_())], u8_(), even_body),
        rec_def(&odd, vec![(n.clone(), u8_())], u8_(), odd_body),
    ];
    for (function, n, expected) in [(&even, 4, 1), (&odd, 4, 0), (&even, 3, 0)] {
        let result = binop(
            BinOp::Eq,
            apply(function, vec![u8t(n)], u8_()),
            u8t(expected),
        );
        assert!(satisfiable_with_functions(&result, &table));
        assert!(valid_with_functions(&result, &table));
    }
}

/// One declaration per function, however many times it is applied — the
/// property the cache exists for. Two declarations would make
/// `f(x) == f(x)` satisfiably false.
#[test]
fn one_declaration_serves_every_application() {
    let (f, d) = countdown();
    let table = vec![(f.clone(), d)];
    let same = binop(
        BinOp::Eq,
        apply(&f, vec![u8t(3)], u8_()),
        apply(&f, vec![u8t(3)], u8_()),
    );
    assert!(
        valid_with_functions(&same, &table),
        "two applications of one function must be equal"
    );
}

// ---- refusals -------------------------------------------------------------

/// CN Darcy's own refusal (`functions.c:53-61`, which exits 2).
#[test]
fn an_uninterpreted_function_is_refused_by_name() {
    let f = named("opaque", 70);
    let table = vec![logical(&f, vec![], u8_(), None)];
    let t = apply(&f, vec![], u8_());
    assert!(matches!(
        function_translation_error(&t, &table),
        SmtError::UninterpretedFunction { .. }
    ));
}

#[test]
fn an_unsupported_recursive_body_is_refused_instead_of_left_uninterpreted() {
    let f = named("recursive", 74);
    let table = vec![rec_def(&f, vec![], u8_(), IndexTerm::sym(sym(999), u8_()))];
    assert!(matches!(
        function_translation_error(&apply(&f, vec![], u8_()), &table),
        SmtError::UnboundSymbol { .. }
    ));
}

/// The C API accepts cycles mislabeled as `Def`, though well-typed CN
/// marks them `RecDef`. The declaration cache still terminates on such a
/// hand-built input; both body variants use the same recursive definition API.
#[test]
fn a_def_that_applies_itself_is_a_recursive_definition_rather_than_a_refusal() {
    let f = named("liar", 71);
    let table = vec![def(&f, vec![], u8_(), apply(&f, vec![], u8_()))];
    assert!(translates_with_functions(&apply(&f, vec![], u8_()), &table));

    // The same one step out, through two definitions.
    let g = named("pong", 73);
    let ping = named("ping", 72);
    let table = vec![
        def(&ping, vec![], u8_(), apply(&g, vec![], u8_())),
        def(&g, vec![], u8_(), apply(&ping, vec![], u8_())),
    ];
    assert!(translates_with_functions(
        &apply(&ping, vec![], u8_()),
        &table
    ));
}

#[test]
fn an_arity_mismatch_is_refused_rather_than_asserted_inside_z3() {
    let (f, d) = double();
    let table = vec![(f.clone(), d)];
    // `double` takes one argument.
    let t = apply(&f, vec![u8t(1), u8t(2)], u8_());
    assert!(matches!(
        function_translation_error(&t, &table),
        SmtError::FunctionArity {
            expected: 1,
            actual: 2,
            ..
        }
    ));
}

#[test]
fn an_argument_at_the_wrong_type_is_refused() {
    let (f, d) = double();
    let table = vec![(f.clone(), d)];
    // Sharing a bitvector sort does not erase source signedness at a call.
    let signed = IndexTerm::num_lit((-1).into(), &BaseType::Bits(Sign::Signed, 8)).unwrap();
    for argument in [u32t(1), signed] {
        let t = apply(&f, vec![argument], u8_());
        assert!(matches!(
            function_translation_error(&t, &table),
            SmtError::TypeMismatch { .. }
        ));
    }
}

// ---- agreement with `eval` ------------------------------------------------

/// The `Def` arm against the independent interpreter, which is the strongest
/// check available: both unfold a non-recursive body, so both answer.
#[test]
fn the_def_arm_agrees_with_eval() {
    let (double_sym, double_def) = double();
    let table = vec![(double_sym.clone(), double_def)];
    let ctx: austen_lib::gen_dsl::GenModule = austen_lib::gen_dsl::GenModule {
        defs: vec![],
        structs: vec![],
        functions: table.clone(),
        datatypes: vec![],
        globals: vec![],
    };

    for n in [0u8, 1, 7, 21, 100, 128, 200, 255] {
        let t = apply(&double_sym, vec![u8t(i128::from(n))], u8_());
        let expected =
            eval_in(&t, &austen_lib::gen_dsl::SymMap::new(), &ctx).expect("eval answers");
        let actual = value_with_functions(&t, &table).expect("Z3 answers");
        assert!(
            agreed(&expected, &actual),
            "double({n}): eval says {expected:?}, Z3 says {actual:?}"
        );
    }
}
