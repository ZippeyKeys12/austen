//! The forkserver protocol facts only a live forkserver can show.
//!
//! `run_forkserver`'s child loop makes two promises no standalone spawn can
//! exercise: it writes AFL's slot-zero execution sentinel (`__afl_area_ptr[0]
//! = 1`) for **every** input, so a target that touches no edges is still
//! distinguishable from a target that never ran; and it retires after
//! [`MAX_LOOP`] inputs — `exit(0)` instead of reporting the input — so the
//! forkserver parent forks a fresh child, transparently to whatever is driving
//! it. A campaign that completes shows neither directly.
//!
//! The driver here is deliberately the campaign's own executor setup —
//! `austen_lib::internal::target::{Spawn, Harness}`, the same forkserver
//! handshake, shared-memory input delivery, and tally staging every internal
//! campaign runs — spawning this crate's one-function test harness. Re-deriving
//! the handshake in the test would pin a copy of the protocol rather than the
//! protocol the campaign speaks.
//!
//! Three details carry the claims:
//!
//! - **The sentinel is read through the campaign's map and scrubbed between
//!   inputs.** Nothing in this loop resets the map — the campaign drives
//!   `run_target` directly, which invokes no observer hooks, and that is what
//!   makes `Harness::coverage_map` a running union — so
//!   without the scrub a stale byte from the previous input would satisfy the
//!   assertion vacuously. The harness binary links no instrumented target, so
//!   it *is* the touches-no-edges case the sentinel exists for: after a
//!   scrub, any non-zero slot zero is the child's own write.
//! - **Retirement is graded on the forkserver's own worker report, then on
//!   the tally.** The protocol announces the worker's pid before every run
//!   and its raw `waitpid` status after, and `Harness::worker_after_last_run`
//!   reads that back: one `Stopped` pid through the whole tenure (no early
//!   retirement, no fork-per-input), `Exited(0)` at exactly input `MAX_LOOP`
//!   — so a child that silently stopped retiring fails here rather than
//!   passing transparently — and `Stopped` again under the fresh child. The
//!   inputs after the boundary must not merely come back `Ok` (a wedged or
//!   vanished child surfaces as an executor error or timeout, both bounded by
//!   the executor's own `INPUT_TIMEOUT`) but *dispatch*, which the shared
//!   `AUSTEN_TALLY` page proves per input.
//! - **Everything blocks through LibAFL's bounded machinery.** The handshake
//!   is bounded by the executor build, the incoming poll by `PUBLISH_TIMEOUT`,
//!   and each run by the executor timeout, so a protocol regression fails the
//!   test rather than wedging it.

mod echo;
mod parsing;

use std::path::Path;

use austen_harness::MAX_LOOP;
use austen_lib::gen_dsl::GenModule;
use austen_lib::internal::target::{Harness, Spawn, WorkerVerdict};
use austen_lib::observe::Reporter;
use austen_lib::wire::AustenInput;

/// Inputs run in the fresh child after retirement, before the final scrubbed
/// sentinel check. More than one, so the post-retirement claim is about a
/// child that *keeps* serving inputs rather than one that answered once.
const BEYOND: u64 = 3;

#[test]
fn the_child_sets_the_sentinel_per_input_and_retires_at_max_loop() {
    let staged = parsing::stage_scalar_suite("forkserver-protocol-gen");
    let work = tempfile::Builder::new()
        .prefix("austen_forkserver_protocol_")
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
        // What makes `coverage_map` answer at all — the read half of the
        // sentinel claim.
        coverage: true,
        // No target object was counted, so the whole segment is exposed —
        // which is what every reader saw before a count existed, and what the
        // slot-0 sentinel assertions below are written against.
        coverage_guards: None,
        reporter: &reporter,
        generator_module: &ctx,
    })
    .expect("the campaign's executor completes the forkserver handshake");

    assert_eq!(
        harness.worker_after_last_run(),
        None,
        "the forkserver handshake is not an input run"
    );
    // Function zero, maximum size, empty tape: the missing scalar draw is
    // sampled, the input dispatches, and the synthetic target returns normally
    // — so every run below is a clean execution and any crash is the protocol's.
    let input = AustenInput::from_parts(0, austen_lib::wire::TestCaseSize::MAX, []);
    fn run_one(harness: &mut Harness, input: &AustenInput, run: u64) {
        let crashed = harness
            .run(input)
            .unwrap_or_else(|e| panic!("input {run} did not complete: {e}"));
        assert!(!crashed, "input {run} read as a crash on a clean target");
        assert_ne!(
            harness.worker_after_last_run(),
            Some(WorkerVerdict::TimedOut),
            "input {run} timed out instead of completing the forkserver protocol"
        );
    }

    // Fact 1: the per-input sentinel. Scrubbed to zero before each run and
    // observed non-zero after it, twice — once is "set at some point", twice
    // is "set again for an input whose slot started clean".
    for run in 1..=2 {
        harness.scrub_execution_sentinel();
        assert_eq!(
            harness.coverage_map().expect("coverage was asked for")[0],
            0,
            "the scrub must be visible through the campaign's own read"
        );
        run_one(&mut harness, &input, run);
        assert_ne!(
            harness.coverage_map().expect("coverage was asked for")[0],
            0,
            "input {run} ran without the child writing the execution sentinel"
        );
    }

    // Fact 2: retirement at MAX_LOOP, read off the forkserver protocol's own
    // per-run worker report. First the tenure: one persistent child serves
    // every input up to the boundary — the same stopped pid after input 2 and
    // after input MAX_LOOP - 1, so retirement neither fires early nor is the
    // loop secretly fork-per-input.
    let tenured = match harness.worker_after_last_run() {
        Some(WorkerVerdict::Stopped(pid)) => pid,
        other => {
            panic!("after input 2 the worker should await the next input stopped, not {other:?}")
        }
    };
    let total = u64::from(MAX_LOOP) + BEYOND;
    for run in 3..u64::from(MAX_LOOP) {
        run_one(&mut harness, &input, run);
    }
    assert_eq!(
        harness.worker_after_last_run(),
        Some(WorkerVerdict::Stopped(tenured)),
        "the persistent child was replaced before MAX_LOOP"
    );

    // Input `MAX_LOOP` is the retirement: the child ends its tenure with
    // `exit(0)` — never a reported stop, never a nonzero code — while the run
    // still completes cleanly. This is the assertion that fails if the `cycles >=
    // MAX_LOOP` exit is removed (the report reads `Stopped`) or miscounted.
    run_one(&mut harness, &input, u64::from(MAX_LOOP));
    assert_eq!(
        harness.worker_after_last_run(),
        Some(WorkerVerdict::Exited(0)),
        "input MAX_LOOP did not retire the child with exit(0)"
    );

    // The runs after the boundary are served by the fresh child the parent
    // forked — stopped and waiting again, and (below) still dispatching.
    for run in u64::from(MAX_LOOP) + 1..=total {
        run_one(&mut harness, &input, run);
        assert!(
            matches!(
                harness.worker_after_last_run(),
                Some(WorkerVerdict::Stopped(_))
            ),
            "input {run} was not served by a stopped persistent child"
        );
    }

    // The fresh child keeps the sentinel promise too — its first-pass map
    // clear and per-input write, checked the same scrubbed way.
    harness.scrub_execution_sentinel();
    run_one(&mut harness, &input, total + 1);
    assert_ne!(
        harness.coverage_map().expect("coverage was asked for")[0],
        0,
        "the re-forked child did not write the execution sentinel"
    );

    // Every input dispatched, the retirement boundary included: `Ok` from the
    // executor says the run ended cleanly, and only the tally says the inputs
    // after `exit(0)` still reached the target rather than a child that
    // stopped serving.
    let tally = harness.tally().expect("the harness claims the tally page");
    assert_eq!(tally.seen, total + 1, "an input never reached the harness");
    assert_eq!(tally.selected, total + 1, "an input stopped selecting");
    assert_eq!(
        tally.dispatched,
        total + 1,
        "an input stopped dispatching across the retirement boundary"
    );

    // A raw generator may also produce the empty byte string. It must
    // consume a real executor round and reach the harness as a no-function
    // outcome; LibAFL's default minimum would instead pad it to one zero byte
    // and silently select function zero.
    assert!(
        !harness
            .run(&AustenInput::from_bytes([]))
            .expect("an empty input reaches checked parsing unchanged")
    );
    assert!(
        matches!(
            harness.worker_after_last_run(),
            Some(WorkerVerdict::Stopped(_))
        ),
        "an empty input did not complete one persistent executor round"
    );
    let tally = harness.tally().expect("tally after empty input");
    assert_eq!(
        tally.seen,
        total + 2,
        "the harness did not see the empty input"
    );
    assert_eq!(
        tally.selected,
        total + 1,
        "the empty input was padded into a function selection"
    );
    assert_eq!(
        tally.dispatched,
        total + 1,
        "the empty input was padded into a target dispatch"
    );
}
