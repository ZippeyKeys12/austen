//! The direct forkserver protocol's one race, forced.
//!
//! `austen_harness::persistent` lets the persistent child report each input
//! to the driver itself; the forkserver parent only replaces a child that
//! dies. The state that has to be read exactly is a worker dying **between**
//! inputs — after it has reported one and before the driver asks for the next,
//! which is where the driver's own timeout kill lands on a child that finished
//! just too late. Read it wrong in one direction and the driver waits for a
//! status nobody writes; read it wrong in the other and it gets a second
//! status it decodes as the next run's pid, after which every word is one
//! slot off and a real pid reads as a signal death. This test kills the
//! reported worker itself, which no campaign API does on purpose, and grades
//! the session on the driver's side: every later input completes, dispatches
//! (the shared `AUSTEN_TALLY` page), and is answered under one live
//! replacement's pid.
//!
//! Its own file rather than a second test beside the protocol pin: the
//! coverage map's id travels to the child through the *process* environment
//! (`__AFL_SHM_ID`, LibAFL's own contract), so two harnesses spawned from one
//! test process race on it and one child attaches to the other's map. One
//! integration-test file is one process, which is the isolation this needs.

mod echo;
mod parsing;

use std::path::Path;

use austen_lib::gen_dsl::GenModule;
use austen_lib::internal::target::{Harness, Spawn, WorkerVerdict};
use austen_lib::observe::Reporter;
use austen_lib::wire::AustenInput;

/// Inputs run after each kill. Several, so the replacement is a child that
/// keeps serving rather than one that answered once — the retirement test's
/// rule.
const AFTER_KILL: u64 = 4;

/// Kills to survive in one session, each landing on a fresh replacement.
const KILLS: u64 = 3;

#[test]
fn a_worker_killed_between_inputs_is_replaced_without_desynchronising_the_driver() {
    let staged = parsing::stage_scalar_suite("forkserver-direct-race-gen");
    let work = tempfile::Builder::new()
        .prefix("austen_forkserver_race_")
        .tempdir()
        .expect("work directory");
    let reporter = Reporter::silent();
    let ctx = GenModule::default();
    let mut harness = Harness::spawn(&Spawn {
        harness: Path::new(env!("CARGO_BIN_EXE_austen-harness-test-one")),
        generator_path: staged.path(),
        trust: austen_lib::wire::Trust::Producer,
        work: work.path(),
        heap_bytes: parsing::HEAP_BYTES,
        allow_unstable_addresses: false,
        debug_child: false,
        coverage: true,
        // No target object was counted, so the whole segment is exposed —
        // which is what every reader saw before a count existed, and what the
        // slot-0 sentinel assertions below are written against.
        coverage_guards: None,
        reporter: &reporter,
        generator_module: &ctx,
    })
    .expect("the campaign's executor completes the forkserver handshake");
    let input = AustenInput::from_parts(0, austen_lib::wire::TestCaseSize::MAX, []);

    let stopped_worker = |harness: &Harness, when: &str| -> i32 {
        match harness.worker_after_last_run() {
            Some(WorkerVerdict::Stopped(pid)) => pid,
            other => {
                panic!("{when}: the worker should await the next input stopped, not {other:?}")
            }
        }
    };

    let mut ran: u64 = 0;
    let mut run_one = |harness: &mut Harness, when: &str| {
        let crashed = harness
            .run(&input)
            .unwrap_or_else(|e| panic!("{when}: the input did not complete: {e}"));
        assert!(!crashed, "{when}: a clean target read as a crash");
        ran += 1;
        let tally = harness.tally().expect("the harness claims the tally page");
        assert_eq!(tally.dispatched, ran, "{when}: the input did not dispatch");
    };

    run_one(&mut harness, "before any kill");
    let mut worker = stopped_worker(&harness, "after the first input");
    for kill in 1..=KILLS {
        // The executor has read this input's status, so the worker is idle:
        // it is blocked reading the next control word (or about to be), and
        // nothing has been written to that pipe. A SIGKILL here is the
        // between-inputs death the parent has to absorb — the same state the
        // driver's own timeout kill leaves a child that finished just too late.
        // SAFETY: `kill` takes two scalars; the pid is the one the protocol
        // announced for the worker that served the last input.
        assert_eq!(
            unsafe { libc::kill(worker, libc::SIGKILL) },
            0,
            "kill {kill}"
        );
        let mut replacement = None;
        for after in 1..=AFTER_KILL {
            run_one(
                &mut harness,
                &format!("kill {kill}, input {after} after it"),
            );
            let served_by = stopped_worker(&harness, "after a post-kill input");
            assert_ne!(
                served_by, worker,
                "kill {kill}: the driver was answered under the killed worker's pid"
            );
            // One replacement serves every input after the kill: a fork per
            // input here would be the parent re-reading a state it should
            // have settled once.
            assert_eq!(
                *replacement.get_or_insert(served_by),
                served_by,
                "kill {kill}: the replacement was itself replaced between clean inputs"
            );
        }
        worker = replacement.expect("at least one input ran after the kill");
    }
    // Only a dead worker's pid could satisfy the check above by accident;
    // prove the last replacement is alive and still ours to signal.
    // SAFETY: signal 0 delivers nothing and only checks the pid.
    assert_eq!(
        unsafe { libc::kill(worker, 0) },
        0,
        "the final worker is alive"
    );
    let tally = harness.tally().expect("the harness claims the tally page");
    assert_eq!(tally.seen, ran, "an input never reached the harness");
    assert_eq!(tally.dispatched, ran, "an input stopped dispatching");
}
