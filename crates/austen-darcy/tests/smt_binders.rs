//! `Let`, `EachI` and `Forall`: scoping, shadowing, and the one property a
//! quantifier translation has to get right — that a binder cannot capture a
//! free variable that happens to share its symbol.

mod common;

use austen_darcy::smt::{Env, SmtError};
use austen_lib::gen_dsl::{BaseType, BinOp, LogicalConstraint, Sign, Term};
use common::*;
use num_bigint::BigInt;

#[test]
fn a_let_binds_for_its_body_and_nowhere_else() {
    // let x = 2 in x + 1
    let body = binop(BinOp::Add, var(1, u8_()), u8t(1));
    assert_eq!(number_of(&let_(1, u8t(2), body)), BigInt::from(3));

    // The binding does not escape: the same symbol outside is still free.
    let after = binop(BinOp::Add, let_(1, u8t(2), var(1, u8_())), var(1, u8_()));
    // 2 + x, so it is not a constant — satisfiable both ways.
    assert!(is_satisfiable(&binop(BinOp::Eq, after.clone(), u8t(2))));
    assert!(is_satisfiable(&binop(BinOp::Eq, after, u8t(9))));
}

#[test]
fn nested_lets_shadow_innermost_first() {
    // let x = 1 in (let x = 2 in x)  ==  2
    let inner = let_(1, u8t(2), var(1, u8_()));
    assert_eq!(number_of(&let_(1, u8t(1), inner)), BigInt::from(2));

    // ...and the outer binding is restored afterwards:
    // let x = 1 in ((let x = 2 in x) + x)  ==  3
    let sum = binop(BinOp::Add, let_(1, u8t(2), var(1, u8_())), var(1, u8_()));
    assert_eq!(number_of(&let_(1, u8t(1), sum)), BigInt::from(3));
}

#[test]
fn a_let_is_strict_where_eval_is_too() {
    // The bound term is translated even when the body ignores it, so an
    // untranslatable binding fails the whole term.
    let unsupported = at(
        Term::MapDef((sym(2), u8_()), Box::new(u8t(1))),
        BaseType::make_map(u8_(), u8_()),
    );
    let e = translation_error(&let_(1, unsupported, u8t(3)));
    assert!(
        matches!(e, SmtError::UnsupportedTerm { term: "MapDef", .. }),
        "{e:?}"
    );
}

#[test]
fn each_i_expands_over_its_inclusive_range() {
    // each i in 0..=3. i <= 3
    let body = binop(BinOp::Le, var(1, u8_()), u8t(3));
    assert!(bool_of(&each_i(0, 1, u8_(), 3, body)));

    // The last index is included, so `i <= 2` fails.
    let body = binop(BinOp::Le, var(1, u8_()), u8t(2));
    assert!(!bool_of(&each_i(0, 1, u8_(), 3, body)));

    // An empty range is vacuously true, however false the body.
    assert!(bool_of(&each_i(1, 1, u8_(), 0, boolean(false))));
}

#[test]
fn an_each_index_binds_at_its_own_declared_type() {
    // Index 255 at signed 8 bits is -1, exactly as a drawn value would be.
    let i8_ = BaseType::Bits(Sign::Signed, 8);
    let body = binop(BinOp::Eq, var(1, i8_.clone()), i8t(-1));
    assert!(bool_of(&each_i(255, 1, i8_, 255, body)));
}

#[test]
fn an_each_index_shadows_an_outer_binding_and_restores_it() {
    // let x = 100 in (each x in 0..=2. x <= 2) — the index shadows for the
    // body only.
    let each = each_i(0, 1, u8_(), 2, binop(BinOp::Le, var(1, u8_()), u8t(2)));
    assert!(bool_of(&let_(1, u8t(100), each)));

    // ...and the outer binding is back afterwards.
    let after = binop(
        BinOp::And,
        each_i(0, 1, u8_(), 2, boolean(true)),
        binop(BinOp::Eq, var(1, u8_()), u8t(100)),
    );
    assert!(bool_of(&let_(1, u8t(100), after)));
}

#[test]
fn each_i_is_bounded_where_cn_is_unbounded() {
    let limit = austen_darcy::smt::MAX_EACHI_EXPANSION;
    let end = i64::try_from(limit).unwrap();
    // Exactly at the budget: `0..=limit-1` is `limit` instances.
    assert!(bool_of(&each_i(
        0,
        1,
        BaseType::Integer,
        end - 1,
        boolean(true)
    )));
    // One past it.
    let e = translation_error(&each_i(0, 1, BaseType::Integer, end, boolean(true)));
    assert!(
        matches!(e, SmtError::ExpansionLimit { what: "EachI", .. }),
        "{e:?}"
    );
}

#[test]
fn a_forall_quantifies_rather_than_expanding() {
    // forall (x : u8). x + 0 == x — true, and not something an expansion
    // could establish at 64 bits.
    let x = var(1, u8_());
    let body = binop(BinOp::Eq, binop(BinOp::Add, x.clone(), u8t(0)), x);
    let lc = LogicalConstraint::Forall {
        var: (sym(1), u8_()),
        permission: boolean(true),
        body,
    };
    assert!(constraint_is_valid(&lc));

    // A false one is not valid.
    let x = var(1, u8_());
    let lc = LogicalConstraint::Forall {
        var: (sym(1), u8_()),
        permission: boolean(true),
        body: binop(BinOp::Eq, x, u8t(0)),
    };
    assert!(!constraint_is_valid(&lc));

    // The permission guards: "every u8 below 1 equals 0" is valid even
    // though the body alone is not.
    let lc = LogicalConstraint::Forall {
        var: (sym(1), u8_()),
        permission: binop(BinOp::Lt, var(1, u8_()), u8t(1)),
        body: binop(BinOp::Eq, var(1, u8_()), u8t(0)),
    };
    assert!(constraint_is_valid(&lc));
}

#[test]
fn a_forall_binder_shadows_the_symbol_it_names() {
    // A binder over symbol 1 shadows symbol 1 for both its halves, so a
    // permission or body mentioning it says something about the *bound*
    // variable. `x == x` is therefore valid even with symbol 1 also
    // declared free outside.
    let lc = LogicalConstraint::Forall {
        var: (sym(1), u8_()),
        permission: binop(BinOp::Le, var(1, u8_()), u8t(255)),
        body: binop(BinOp::Eq, var(1, u8_()), var(1, u8_())),
    };
    assert!(constraint_is_valid(&lc));

    // A body over a *different* free symbol is genuinely quantified: "every
    // u8 equals y" is false, and stays false rather than collapsing into
    // `y == y`.
    let lc = LogicalConstraint::Forall {
        var: (sym(1), u8_()),
        permission: boolean(true),
        body: binop(BinOp::Eq, var(1, u8_()), var(2, u8_())),
    };
    assert!(!constraint_is_valid(&lc));
    // ...and unsatisfiable, since no single value is every value.
    in_context(&[], |tr, prover| {
        let vars = tr.declare_all(&lc.free_vars_bts()).unwrap();
        let env = Env::Root(&vars);
        let f = tr.constraint(&env, &lc).unwrap();
        prover.assert(&f);
        assert!(prover.check().is_unsat());
    })
}

#[test]
fn a_binder_is_named_out_of_reach_of_every_free_variable() {
    // Shadowing is the *semantic* guard and it is exercised above. The
    // `__q<n>` suffix is the second one, at the Z3 name level: a bound
    // constant must not collide with a declared one whatever a specification
    // numbered or named its symbols. That is a property of the naming
    // scheme rather than of a query — a colliding name would produce a
    // formula this API cannot construct — so it is stated where it can
    // actually be decided.
    //
    // `sym_name` never ends in a `__q` suffix, even for a symbol whose
    // *source name* looks like a binder's:
    let devious = named("y__sym_1__q0", 5);
    assert_eq!(
        austen_darcy::smt::names::sym_name(&devious),
        "y__sym_1__q0__sym_5"
    );
    assert_ne!(
        austen_darcy::smt::names::binder_name(&named("y", 1), 0),
        austen_darcy::smt::names::sym_name(&devious)
    );
}

#[test]
fn two_foralls_get_distinct_binder_constants() {
    // Translated through *one* translator, so the binder counter is shared:
    // `(forall x. p(x)) && (forall x. q(x))` must not alias the two `x`s.
    in_context(&[], |tr, prover| {
        let vars = tr.declare_all(&Default::default()).unwrap();
        let env = Env::Root(&vars);

        let first = LogicalConstraint::Forall {
            var: (sym(1), u8_()),
            permission: boolean(true),
            body: binop(BinOp::Le, var(1, u8_()), u8t(255)),
        };
        let second = LogicalConstraint::Forall {
            var: (sym(1), u8_()),
            permission: boolean(true),
            body: binop(BinOp::Le, u8t(0), var(1, u8_())),
        };
        let a = tr.constraint(&env, &first).unwrap();
        let b = tr.constraint(&env, &second).unwrap();
        // Both are true of every `u8`, so their conjunction is valid — which it
        // could not be if the second binder had captured the first's constant.
        let both = z3::ast::Bool::and(&[a, b]);
        assert_eq!(prover.prove(&both), austen_darcy::smt::Proof::Proved);
    })
}

#[test]
fn a_plain_constraint_is_just_its_term() {
    let lc = LogicalConstraint::T(binop(BinOp::Le, u8t(1), u8t(2)));
    assert!(constraint_is_valid(&lc));
    let lc = LogicalConstraint::T(binop(BinOp::Le, u8t(2), u8t(1)));
    assert!(!constraint_is_valid(&lc));
}
