//! A one-function harness whose target always dies, used by campaign lifecycle
//! tests that need a real finding rather than a mocked execution result.

use austen_harness::{AustenTarget, LINK_FACTS_VERSION, LinkFacts};

const ARITIES: &[usize] = &[1];

/// Kill the forked target process for every dispatched input.
///
/// # Safety
/// The runtime validates the argument count against [`ARITIES`] before calling.
unsafe extern "C" fn call(fn_id: usize, _args: *const i128, n_args: usize) -> i128 {
    debug_assert_eq!(fn_id, 0);
    debug_assert_eq!(n_args, 1);
    std::process::abort()
}

fn main() {
    let target = AustenTarget {
        n_functions: 1,
        arities: ARITIES.as_ptr(),
        call,
    };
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
