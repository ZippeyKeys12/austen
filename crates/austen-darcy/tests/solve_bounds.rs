//! A solve that cannot finish inside its bounds answers `Unknown` — it never
//! takes the campaign's budget with it.
//!
//! The fixture is the worst shape this engine can hand Z3: a
//! `define-fun-rec` whose unfolding never terminates. This is a synthetic
//! stress formula for Darcy's full recursive-definition policy; CN's ordinary
//! verifier instead leaves `RecDef` applications uninterpreted. The
//! wall-clock budget is the bound that reaches it (a 500 ms budget returns
//! `Unknown` in under a second here, measured repeatedly), and the test's
//! claim is the answer's *kind* — no wall clock is asserted, per the repo's
//! benching rule; a broken budget shows up as this test not finishing.
//!
//! The allocation ceiling and its half-ceiling soft watermark are pinned as
//! applied global parameters here. The optimizer's separate process regression
//! exercises cancellation and native teardown on the `ini_queue` failure.
//! Neither setting belongs on a context config, which would reject it; an
//! unspecified limit must preserve both inherited settings.

use std::time::Duration;

use austen_darcy::SolverConfig;
use austen_darcy::smt::{Optimizer, SolveStatus};
use z3::ast::Int;
use z3::{RecFuncDecl, Sort};

/// `f(n) = 1 + f(n + 1)`, applied at 0: nothing for the recfun unfolding to
/// bottom out on.
fn assert_diverging_application(opt: &Optimizer) {
    let int = Sort::int();
    let f = RecFuncDecl::new("f", &[&int], &int);
    let n = Int::new_const("n");
    let one = Int::from_i64(1);
    let next = Int::add(&[&n, &one]);
    let body = Int::add(&[&one, &f.apply(&[&next]).as_int().unwrap()]);
    f.add_def(&[&n], &body);
    let zero = Int::from_i64(0);
    opt.assert(&f.apply(&[&zero]).as_int().unwrap().eq(Int::from_i64(5)));
}

#[test]
fn a_diverging_definition_is_unknown_under_the_wall_clock_budget() {
    let config = SolverConfig {
        timeout: Some(Duration::from_millis(500)),
        memory_max_mb: None,
        work_limit: None,
    };
    config.scope(|| {
        let opt = Optimizer::new(&config);
        assert_diverging_application(&opt);
        let (status, model) = opt.check_with_model();
        assert!(matches!(status, SolveStatus::Unknown { .. }), "{status:?}");
        assert!(model.is_none(), "a timed-out query must not expose a model");
    });
}

#[test]
fn the_memory_ceiling_and_soft_watermark_reach_z3s_global_parameters() {
    let _ = SolverConfig {
        timeout: None,
        memory_max_mb: Some(1536),
        work_limit: None,
    }
    .context_config();
    assert_eq!(
        z3::get_global_param("memory_max_size").as_deref(),
        Some("1536"),
        "the declared ceiling must be the one Z3 actually holds"
    );
    assert_eq!(
        z3::get_global_param("memory_high_watermark_mb").as_deref(),
        Some("768"),
        "cancellation must leave half the ceiling for native teardown"
    );
    let _ = SolverConfig::default().context_config();
    assert_eq!(
        z3::get_global_param("memory_max_size").as_deref(),
        Some("1536"),
        "an unspecified ceiling must preserve the inherited hard limit"
    );
    assert_eq!(
        z3::get_global_param("memory_high_watermark_mb").as_deref(),
        Some("768"),
        "an unspecified ceiling must preserve the inherited soft limit"
    );
}
