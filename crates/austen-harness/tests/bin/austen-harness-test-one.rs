//! A one-function harness used by this crate's process-level integration tests.
//!
//! The checked-in `austen-harness` binary deliberately links no target. Current
//! staged suites are validated against their linked shim before any input is
//! read, so tests that exercise a real suite need one honest target slot rather
//! than a compatibility exception in the runtime.

use austen_harness::{AustenTarget, LINK_FACTS_VERSION, LinkFacts};

const ARITIES: &[usize] = &[1];

/// Return the sole scalar argument. Echo-mode tests never dispatch, but the
/// function is complete enough for a selected one-argument smoke input.
///
/// # Safety
/// The runtime validates the argument count against [`ARITIES`] before calling.
unsafe extern "C" fn call(fn_id: usize, args: *const i128, n_args: usize) -> i128 {
    debug_assert_eq!(fn_id, 0);
    debug_assert_eq!(n_args, 1);
    unsafe { *args }
}

fn main() {
    let target = AustenTarget {
        n_functions: 1,
        arities: ARITIES.as_ptr(),
        call,
    };
    // Computed by the one author of the layout encoding rather than
    // transcribed, so a fingerprint change cannot strand this binary on a
    // stale literal.
    let layout = austen_lib::gen_dsl::global_layout(&austen_lib::gen_dsl::GenModule::default())
        .expect("empty layout is canonical");
    let facts = LinkFacts {
        size: core::mem::size_of::<LinkFacts>(),
        version: LINK_FACTS_VERSION,
        flags: 0,
        layout: layout.as_ptr(),
        layout_len: layout.len(),
        globals: core::ptr::null(),
        global_count: 0,
        target: &raw const target,
        driver: None,
        hooks: core::ptr::null(),
    };
    unsafe { austen_harness::austen_harness_main_with_link_facts(&raw const facts) }
}
