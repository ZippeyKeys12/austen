//! The runtime mode is decided once, up front (`austen_lib::wire::Mode::from_env`,
//! read at the top of `austen-harness`'s `run`), and an environment that
//! names a forkserver this process cannot serve is refused loudly instead of
//! being resolved by whichever probe happened to run first.
//!
//! `austen_lib::wire` decides what each refusal *says*; these pin that it
//! reaches a caller at all — the exit code and the stream, which no pure
//! function can check.
//!
//! Built on `austen_lib::wire::standalone_command` — whose job is to *remove* every
//! mode variable — with the variable under test set on top of it, so each case
//! declares exactly the environment it means and inherits none.

use std::process::{Output, Stdio};

use austen_lib::wire::{
    AFL_NO_FORKSRV_ENV, ECHO_ENV, GENERATOR_ENV, HF_AUTO_ENV, HF_PERSISTENT_ENV,
    HF_STDIN_FALLBACK_ENV, LIBFUZZER_ENV, PERSISTENT_ENV, PERSISTENT_YES, SHM_ENV_VAR, TALLY_ENV,
    Tally,
};

mod echo;
mod parsing;

/// Spawn the test-only one-function harness with `envs` on top of an
/// environment scrubbed of every mode variable this file does not name, and
/// assert it exits 2 with each of `needles` on stderr.
///
/// The scrubbing is `standalone_command`'s, not this file's — it removes every
/// mode variable, which is exactly what these tests need cleared before they
/// set the one under test (a stray `AUSTEN_ECHO` in the developer's shell would
/// otherwise decide the mode first, and a test would assert against a refusal it
/// did not ask for). `envs` is applied afterwards, so a variable this file names
/// wins over the removal. `PERSISTENT_ENV` is removed beside it because it is
/// not a mode variable: it qualifies the forkserver rather than selecting
/// anything.
///
/// The `Output` comes back for the one caller with something further to check.
fn refused(envs: &[(&str, &str)], needles: &[&str]) -> Output {
    let mut command = echo::one_function_command();
    command.env_remove(PERSISTENT_ENV);
    let out = command
        .envs(envs.iter().copied())
        .stdin(Stdio::null())
        .output()
        .expect("spawn harness");
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    for needle in needles {
        assert!(stderr.contains(needle), "{needle} missing from: {stderr}");
    }
    out
}

/// Echo and forkserver modes conflict: echo prints a parse without dispatching.
/// Exit 2 must name both variables before attempting to attach shared memory,
/// so the bogus shmem id cannot mask the mode refusal.
#[test]
fn echo_under_a_forkserver_is_a_loud_exit() {
    refused(
        &[(ECHO_ENV, "1"), (SHM_ENV_VAR, "bogus")],
        &[ECHO_ENV, SHM_ENV_VAR],
    );
}

/// Conflicting campaign transports follow the same rule as echo/forkserver.
/// Choosing either AFL's shared memory or honggfuzz's descriptors silently
/// would leave the other tool feeding a harness that never reads its input.
#[test]
fn two_campaign_transports_at_once_is_a_loud_exit() {
    refused(
        &[(HF_PERSISTENT_ENV, "1"), (SHM_ENV_VAR, "bogus")],
        &[HF_PERSISTENT_ENV, SHM_ENV_VAR],
    );
}

/// A launch that declared honggfuzz's persistent transport without honggfuzz
/// behind it exits 2 naming the variable — **never a hang**, which is the whole
/// point of checking the descriptors rather than trusting the declaration.
///
/// This is the case a honggfuzz whose fd numbers moved would produce, and the
/// case `-P` dropped from the argv would produce. Both would otherwise block
/// forever on a socket nobody is on the other end of, which reads exactly like
/// a campaign quietly finding nothing.
///
/// `cargo test` gives its children an environment with fds 1021 and 1023
/// closed, so simply not opening them is a faithful reproduction.
#[test]
fn declaring_the_persistent_transport_without_honggfuzz_is_a_loud_exit() {
    let staged = parsing::stage_scalar_suite("hf-mode-gen");
    let generator = staged.path().display().to_string();
    let out = refused(
        &[(HF_PERSISTENT_ENV, "1"), (GENERATOR_ENV, &generator)],
        &[HF_PERSISTENT_ENV, "1023"],
    );
    // And it dispatches nothing on the way out — the same property
    // `run_forkserver`'s refusal carries, for the same reason: a mode that
    // cannot be served must not quietly become a standalone input, which under
    // a shared tally would be counted and under `producer` trust would have its
    // sampled pointers written through unguarded.
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("ran standalone input") && !stderr.contains("ran persistent input"),
        "a declared persistent transport dispatched an input: {stderr}"
    );
}

/// Auto mode is the one deliberate exception to the strict persistent
/// declaration above. With no persistent socket, `honggfuzz -s` has already
/// placed the testcase on stdin, so the harness records that arm and dispatches
/// it once instead of refusing or waiting.
#[test]
fn honggfuzz_auto_without_a_persistent_socket_uses_stdin_and_marks_it() {
    let staged = parsing::stage_scalar_suite("hf-auto-gen");
    let marker = echo::Scratch::new("hf-stdin-fallback");
    let out = echo::run_selected_one_function(|command| {
        command
            .env(HF_AUTO_ENV, "1")
            .env(HF_STDIN_FALLBACK_ENV, marker.path())
            .env(GENERATOR_ENV, staged.path());
    });
    assert!(out.status.success(), "{out:?}");
    assert!(marker.path().is_file(), "the fallback was not published");
}

/// Only a closed persistent fd means honggfuzz did not enable the protocol.
/// An open fd of the wrong kind is a broken launch, not permission to consume
/// stdin while the tool may be waiting on a different endpoint.
#[cfg(unix)]
#[test]
fn honggfuzz_auto_refuses_a_malformed_persistent_descriptor() {
    use std::os::fd::AsRawFd as _;
    use std::os::unix::process::CommandExt as _;

    unsafe extern "C" {
        fn dup2(old_fd: std::ffi::c_int, new_fd: std::ffi::c_int) -> std::ffi::c_int;
    }

    let staged = parsing::stage_scalar_suite("hf-auto-malformed-gen");
    let marker = echo::Scratch::new("hf-malformed-fallback");
    let wrong_kind = tempfile::tempfile().expect("a regular file");
    let wrong_fd = wrong_kind.as_raw_fd();
    let mut command = echo::one_function_command();
    command
        .env(HF_AUTO_ENV, "1")
        .env(HF_STDIN_FALLBACK_ENV, marker.path())
        .env(GENERATOR_ENV, staged.path())
        .stdin(Stdio::null());
    // SAFETY: the closure makes only the async-signal-safe `dup2` call between
    // fork and exec. `wrong_kind` remains alive until after `spawn` completes.
    unsafe {
        command.pre_exec(move || {
            if dup2(wrong_fd, 1023) == -1 {
                Err(std::io::Error::last_os_error())
            } else {
                Ok(())
            }
        });
    }
    let out = command.output().expect("spawn the malformed launch");
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    for needle in [HF_AUTO_ENV, "1023", "not a socket", "refusing to guess"] {
        assert!(stderr.contains(needle), "{needle} missing from: {stderr}");
    }
    assert!(
        !marker.path().exists(),
        "a malformed descriptor was misreported as a stdin fallback"
    );
}

/// A forkserver launch without `__AFL_PERSISTENT=1` exits 2 naming the variable.
/// Upstream's parent otherwise waits for a stop it cannot see
/// (see `austen_lib::wire::PERSISTENT_ENV`).
#[test]
fn a_forkserver_without_the_persistent_announcement_is_a_loud_exit() {
    refused(&[(SHM_ENV_VAR, "bogus")], &[PERSISTENT_ENV, SHM_ENV_VAR]);
}

/// Announcing persistence gets *past* the mode decision, which is what makes
/// the refusals above about the environment rather than about the harness
/// refusing every forkserver: with the variable set, the bogus shmem id is
/// what stops the run instead.
///
/// A failed attach must dispatch nothing (see `run_forkserver`). This case
/// stages a generator to exercise attachment and rule out a standalone
/// dispatch; the earlier mode refusals happen before generator lookup.
#[test]
fn an_announced_forkserver_dispatches_nothing_when_the_attach_fails() {
    let staged = parsing::stage_scalar_suite("mode-gen");
    let generator = staged.path().display().to_string();
    // A *numeric* id, unlike the other two cases: this one gets as far as the
    // attach, and LibAFL's provider parses the value before it tries one (a
    // non-numeric id panics inside the provider instead, which is upstream's
    // to decide). Large enough that attaching to it fails.
    let out = refused(
        &[
            (SHM_ENV_VAR, "2147483646"),
            (PERSISTENT_ENV, PERSISTENT_YES),
            (GENERATOR_ENV, &generator),
        ],
        &["not running a forkserver"],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("ran standalone input"),
        "a declared forkserver dispatched a standalone input: {stderr}"
    );
}

/// `AFL_NO_FORKSRV` changes what AFL's coverage-map variable means: showmap
/// will exec one process, feed stdin, and never open forkserver descriptors.
/// The pair must therefore reach the one-shot coverage attach without either
/// being rejected as contradictory or demanding the persistent announcement.
#[test]
fn no_forkserver_remaps_afls_coverage_page_to_one_shot_mode() {
    let staged = parsing::stage_scalar_suite("one-shot-mode-gen");
    let generator = staged.path().display().to_string();
    let out = refused(
        &[
            (AFL_NO_FORKSRV_ENV, "1"),
            (SHM_ENV_VAR, "2147483646"),
            (GENERATOR_ENV, &generator),
        ],
        &["not running an AFL one-shot input", "coverage map"],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!stderr.contains(PERSISTENT_ENV), "{stderr}");
    assert!(
        !stderr.contains("ran standalone input"),
        "a declared AFL one-shot run dispatched against a private map: {stderr}"
    );
}

/// The one accepted pair above does not give `AFL_NO_FORKSRV` precedence over
/// unrelated runtime modes. An echo request still contradicts a coverage run,
/// and the refusal happens before either channel is touched.
#[test]
fn no_forkserver_beside_echo_is_a_loud_exit() {
    refused(
        &[
            (AFL_NO_FORKSRV_ENV, "1"),
            (SHM_ENV_VAR, "bogus"),
            (ECHO_ENV, "1"),
        ],
        &[AFL_NO_FORKSRV_ENV, SHM_ENV_VAR, ECHO_ENV],
    );
}

/// A libFuzzer declaration on a harness with no in-process runtime is exit 2
/// naming the variable and the archive, **and it dispatches nothing** —
/// `run_forkserver`'s rule applied to the other engine that owns the loop, and
/// pinned for the same reason: the fall-back it replaces would have run one
/// fully sampled input outside any budget, and under the driver's declared
/// trust written its wild pointers through unguarded.
///
/// This binary is that case **by construction**: its synthetic target is built
/// by cargo with no archive on its link line, and only
/// `austen test --engine=libfuzzer` puts `libclang_rt.fuzzer_no_main` on one.
/// So the refusal is reachable here with no clang anywhere in sight.
///
/// It stages a generator where the contradictions below need none, and for
/// `an_announced_forkserver_dispatches_nothing_when_the_attach_fails`'s reason:
/// this refusal is the *mode's*, not `Mode::from_env`'s, so it happens after
/// `run` has gone looking for something to parse inputs with.
#[test]
fn a_libfuzzer_declaration_without_the_runtime_is_a_loud_exit() {
    let staged = parsing::stage_scalar_suite("libfuzzer-gen");
    let out = refused(
        &[
            (LIBFUZZER_ENV, "1"),
            (GENERATOR_ENV, &staged.path().display().to_string()),
        ],
        &[LIBFUZZER_ENV, "libclang_rt.fuzzer_no_main"],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("ran standalone input"),
        "a declared libFuzzer run dispatched a standalone input: {stderr}"
    );
}

/// Every pair a libFuzzer declaration can be half of is exit 2 naming both, for
/// `echo_under_a_forkserver_is_a_loud_exit`'s reason: each mode is a whole loop
/// a harness is for its life, so there is no order that serves both.
#[test]
fn libfuzzer_beside_another_mode_is_a_loud_exit() {
    for (var, value) in [
        (SHM_ENV_VAR, "bogus"),
        (ECHO_ENV, "1"),
        (HF_PERSISTENT_ENV, "1"),
        (HF_AUTO_ENV, "1"),
    ] {
        refused(&[(LIBFUZZER_ENV, "1"), (var, value)], &[LIBFUZZER_ENV, var]);
    }
}

/// `AUSTEN_COVER_OUT` outside the standalone path is a loud exit 2.
///
/// The refusal exists because every other mode would answer with a number that
/// is *wrong* rather than missing, which a caller cannot tell apart: under a
/// forkserver the map is AFL's and is reset by AFL, so a page would describe
/// whatever the child had accumulated since its last fork; under honggfuzz's
/// persistent transport and libFuzzer's in-process loop nothing writes the
/// runtime's map at all, so a page would report zero from a campaign that
/// covered plenty. It is also per *input* in all three, and a file rewritten
/// twelve thousand times a second is not a measurement.
///
/// Not a `MODE_VARS` entry — it selects nothing — which is why it needs a check
/// of its own rather than falling out of `Mode::from_env`'s contradiction rule.
/// Each mode is declared *validly* here rather than by its variable alone, so
/// what fires is unambiguously this refusal: a bare `__AFL_SHM_ID` is refused
/// one step earlier, for want of `__AFL_PERSISTENT`, and a test that passed on
/// that would be asserting about a different message.
#[test]
fn cover_out_beside_a_mode_variable_is_a_loud_exit() {
    for declaring in [
        &[(SHM_ENV_VAR, "bogus"), (PERSISTENT_ENV, PERSISTENT_YES)][..],
        &[(AFL_NO_FORKSRV_ENV, "1"), (SHM_ENV_VAR, "bogus")],
        &[(ECHO_ENV, "1")],
        &[(HF_PERSISTENT_ENV, "1")],
        &[(HF_AUTO_ENV, "1")],
        &[(LIBFUZZER_ENV, "1")],
    ] {
        let mut envs = vec![(austen_lib::wire::COVER_ENV, "/dev/null")];
        envs.extend_from_slice(declaring);
        refused(&envs, &[austen_lib::wire::COVER_ENV]);
    }
}

/// A harness with no instrumented target still **claims** its page, and says
/// zero sites.
///
/// The load-bearing distinction, one process out: "this harness cannot answer"
/// (no page at all — an older runtime, or a binary austen did not build) and
/// "this target carries nothing to measure" are opposite answers, and only the
/// second is a measurement. The synthetic test binary is the second by
/// construction — cargo links no instrumented object into it — so this pins
/// the arm no instrumented target can reach.
#[test]
fn a_harness_with_no_instrumented_target_claims_a_page_of_zero_sites() {
    let staged = parsing::stage_scalar_suite("cover-gen");
    let dir = tempfile::tempdir().expect("a scratch directory");
    let page = dir.path().join("cover");

    let out = echo::run_selected_one_function(|command| {
        command
            .env_remove(PERSISTENT_ENV)
            .env(GENERATOR_ENV, staged.path())
            .env(austen_lib::wire::COVER_ENV, &page);
    });
    assert_eq!(out.status.code(), Some(0), "{out:?}");

    let read = austen_lib::wire::CoverPage::read(&page).expect("the run claimed its page");
    // Claimed, and empty, and saying so: `sites` is `None` because the target
    // registered no PC table, which is *unknown* rather than zero — and
    // `collision_free` declines to answer for the same reason.
    assert_eq!(read.sites, None);
    assert_eq!(read.collision_free(), None);
    assert!(read.edges.is_empty());
    assert!(read.map_bytes > 0, "the runtime reports its map size");
}

/// A false postcondition is an attributed crash, but the target returned and
/// therefore completed the coverage execution. The harness must checkpoint
/// that map before its deliberate abort rather than making the only retained
/// input look unmeasurable.
#[test]
fn a_postcondition_abort_publishes_the_completed_coverage_page() {
    use austen_lib::gen_dsl::{BaseType, Const, IndexTerm, LogicalConstraint, Term};
    use austen_lib::spec::{Ensures, Lat, Post};

    let (spec, ctx) = parsing::scalar_def_and_ctx();
    let generator = parsing::GeneratorFixture { spec, ctx };
    let ensures = Ensures {
        var: (parsing::s("return", 20_000), BaseType::Unit),
        body: Lat::Constraint(
            LogicalConstraint::T(IndexTerm {
                term: Term::Const(Const::Bool(false)),
                bt: BaseType::Bool,
            }),
            Box::new(Lat::I(())),
        ),
    };
    let module = parsing::harness_module_with_post(&generator, Post::Check, ensures);
    let staged = parsing::stage_module("cover-post-failure", &module);
    let dir = tempfile::tempdir().expect("a scratch directory");
    let page = dir.path().join("cover");
    let tally_path = dir.path().join("tally");
    Tally::stage(&tally_path).expect("stage tally");

    let out = echo::run_selected_one_function(|command| {
        command
            .env(GENERATOR_ENV, staged.path())
            .env(austen_lib::wire::COVER_ENV, &page)
            .env(TALLY_ENV, &tally_path);
    });
    assert!(
        !out.status.success(),
        "false postcondition survived: {out:?}"
    );
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt as _;
        assert_eq!(out.status.signal(), Some(libc::SIGABRT));
    }

    let tally = Tally::read(&tally_path).expect("the aborting harness claimed its tally");
    assert_eq!(tally.post_failed, 1);
    assert_eq!(tally.dispatched, 1);
    let cover = austen_lib::wire::CoverPage::read(&page)
        .expect("the postcondition abort published its completed coverage page");
    assert!(cover.map_bytes > 0, "the runtime reports its map size");
}

/// A target abort never reaches the postcondition and still publishes no page:
/// the pre-abort checkpoint belongs only to deliberate, attributed failures,
/// not to a signal handler that could mistake partial coverage for a complete
/// execution.
#[test]
fn an_ordinary_target_crash_leaves_coverage_unpublished() {
    let staged = parsing::stage_scalar_suite("cover-target-crash");
    let dir = tempfile::tempdir().expect("a scratch directory");
    let page = dir.path().join("cover");
    let tally_path = dir.path().join("tally");
    Tally::stage(&tally_path).expect("stage tally");

    let out = echo::run_selected_killing_function(|command| {
        command
            .env(GENERATOR_ENV, staged.path())
            .env(austen_lib::wire::COVER_ENV, &page)
            .env(TALLY_ENV, &tally_path);
    });
    assert!(!out.status.success(), "aborting target survived: {out:?}");
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt as _;
        assert_eq!(out.status.signal(), Some(libc::SIGABRT));
    }

    let tally = Tally::read(&tally_path).expect("the crashing harness claimed its tally");
    assert_eq!(tally.dispatched, 1);
    assert_eq!(tally.post_failed, 0);
    assert!(
        austen_lib::wire::CoverPage::read(&page).is_none(),
        "a target crash must not publish partial coverage"
    );
}
