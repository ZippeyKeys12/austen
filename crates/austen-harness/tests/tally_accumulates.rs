//! `AUSTEN_TALLY` counts across *separate processes*, not just across the
//! inputs of one.
//!
//! The harness `mmap`s the tally page `MAP_SHARED` and `fetch_add`s its relaxed
//! milestone counters per input, so a campaign made of many short-lived harness
//! processes still reports one total. That is the property `--report`'s
//! `seen`/`selected`/`dispatched` rest on. Per-process counters could report
//! a handful of inputs for a campaign that ran millions.
//!
//! Persistent campaigns reuse a child for `MAX_LOOP` inputs, so campaign tests
//! alone do not reliably check sharing across processes. This direct test
//! exercises accumulation without depending on an optional stdin transport,
//! child retirement, per-artifact replays, or an installed fuzzer.
//!
//! Each process reads the current one-function layout — function byte 0, an
//! encoded test-case size, and an empty choice tape — against the test-only
//! one-function shim. All three
//! milestones therefore rise together, proving positive `selected` and
//! `dispatched` accumulation as well as `seen`.

use austen_lib::wire::{GENERATOR_ENV, TALLY_ENV, Tally};

mod echo;
mod parsing;

/// How many separate harness processes to run against one page. Three is
/// enough: one process cannot distinguish "shared" from "private", and two
/// cannot distinguish an accumulating counter from one that was written rather
/// than added to.
const RUNS: u64 = 3;

fn run_selected(staged: &echo::Scratch, page: &echo::Scratch) -> std::process::Output {
    echo::run_selected_one_function(|command| {
        command
            .env(GENERATOR_ENV, staged.path())
            .env(TALLY_ENV, page.path());
    })
}

#[test]
fn the_tally_accumulates_across_separate_harness_processes() {
    let staged = parsing::stage_scalar_suite("tally-gen");

    // The driver's own staging — `Tally::stage`, the very call every launcher
    // makes: a zeroed page of exactly `TALLY_BYTES`, which the harness claims
    // with its magic word on the way up. A file the harness has to create
    // instead would be a different contract.
    let page = echo::Scratch::new("tally");
    Tally::stage(page.path()).expect("stage the tally page");

    for run in 1..=RUNS {
        // Selector 0 followed by an empty tape. Length is not a validity
        // condition — the parse reads through `draws::endless`, so the missing
        // scalar draw is sampled — and the synthetic target returns normally.
        let out = run_selected(&staged, &page);
        assert!(
            out.status.success(),
            "standalone run {run} did not exit cleanly: {out:?}"
        );

        // Read after every run, not just the last: a page each process
        // overwrote would still show `seen == 1` here and only the final total
        // would give it away, so checking the running count is what localizes
        // the failure to the process that broke it.
        let tally =
            Tally::read(page.path()).unwrap_or_else(|| panic!("run {run} left the page unclaimed"));
        assert_eq!(
            tally.seen, run,
            "run {run} did not add to the page the previous runs wrote"
        );
        assert_eq!(tally.selected, run, "run {run} did not record selection");
        assert_eq!(tally.dispatched, run, "run {run} did not record dispatch");
    }
}

#[test]
fn an_undersized_tally_file_is_declined_before_mmap() {
    let staged = parsing::stage_scalar_suite("short-tally-gen");
    let page = echo::Scratch::new("short-tally");
    std::fs::write(page.path(), []).expect("stage an empty tally file");

    let out = run_selected(&staged, &page);
    assert!(
        out.status.success(),
        "an undersized diagnostic page must not kill the harness: {out:?}"
    );
    assert_eq!(
        std::fs::metadata(page.path())
            .expect("short tally still exists")
            .len(),
        0,
        "the harness must decline rather than extend a stale page"
    );
    assert_eq!(Tally::read(page.path()), None);
}
