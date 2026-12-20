//! Spawning the real harness out of a test, shared by the integration tests
//! in this directory.
//!
//! Command builders expose the checked-in empty harness and the test-only
//! harnesses with one linked function. [`EchoRun`] uses the returning one: current
//! suites validate their target ids at startup, so a parser test must supply a
//! real slot rather than asking the runtime for a compatibility exception.
//!
//! Spawning and sending are two steps because `parse_echo` has to build its
//! addresses against the base the harness publishes *before* it reads input:
//! the caller holds stdin open across the handshake. The seam owns that
//! handshake's incoming-info file — minted, polled, and deleted here — and offers
//! [`Scratch`] for the files a caller stages itself.
//!
//! Whatever spawns internally takes a `FnOnce(&mut Command)` rather than a list
//! of variables, so a caller reaches [`Command`]'s own generic `env` and a
//! `&str` value may sit beside a `&Path` one with no coercion to make them
//! unify. [`standalone_command`] takes none: it hands the command back, so
//! chaining says the same thing.
//!
//! One rule holds across every layer that does take one, here and in
//! `tests/parsing` and `tape_echo.rs` above them: the layer sets its *own*
//! variables after the configurator, so a caller cannot displace echo, the
//! published heap or the staged generator module by accident. The
//! mode-variable *removal* is not one of those — it happens in
//! [`austen_lib::wire::standalone_command`], before any configurator runs, which is
//! what leaves a caller free to declare a mode of its own (`parse_echo` spawns
//! with `AUSTEN_ECHO` set back on).

// Compiled separately into every integration-test binary; each binary uses a
// different subset of the command builders and echo methods.
#![allow(dead_code)]

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Output, Stdio};

use austen_lib::wire::{ECHO_ENV, HEAP_BYTES_ENV, INCOMING_ENV, IncomingInfo, PUBLISH_TIMEOUT};
use tempfile::TempDir;

/// A temp path owned for the life of the value, deleted on drop.
///
/// The path names a file inside a private [`TempDir`], so uniqueness and
/// cleanup are `tempfile`'s problem rather than a hand-rolled pid-and-counter:
/// tests in one binary run concurrently, and a crashed one must not leave a
/// path a later run inherits. `label` survives as the directory's prefix, for
/// the human reading `/tmp` while a test hangs.
///
/// The file itself is *not* created — a caller writes it, or (heap info) the
/// harness does.
pub struct Scratch {
    _dir: TempDir,
    path: PathBuf,
}

impl Scratch {
    pub fn new(label: &str) -> Self {
        let dir = tempfile::Builder::new()
            .prefix(&format!("austen_echo_{label}_"))
            .tempdir()
            .expect("scratch directory");
        let path = dir.path().join(label);
        Self { _dir: dir, path }
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

/// A [`Command`] for this crate's harness binary, stdio captured and the
/// forkserver ruled out.
///
/// The "rule out everything but standalone stdin" half is
/// [`austen_lib::wire::standalone_command`]'s, not this seam's: the mode probe is
/// part of the driver/harness contract, and the crash classifier in
/// `austen-lib` invokes the harness by the same rule. Only the pipes and the
/// binary are this crate's. Mode-agnostic past that — a caller picks echo with
/// `AUSTEN_ECHO` on top, which is why the shared builder's removal of it is
/// harmless here.
///
/// This is the one entry point that takes no configurator, because it is the
/// one that hands the [`Command`] back: a caller says what it wants by chaining
/// onto the return value. The seam's own variables still come last — there are
/// none at this layer.
pub fn standalone_command() -> Command {
    let mut command =
        austen_lib::wire::standalone_command(Path::new(env!("CARGO_BIN_EXE_austen-harness")));
    command.stdout(Stdio::piped()).stderr(Stdio::piped());
    command
}

/// A [`Command`] for the test-only harness with one linked target slot.
///
/// Current staged suites validate every target id against the linked shim at
/// startup. Tape-parser/echo tests use this binary so they exercise that contract
/// directly; tests specifically about an empty shim keep using
/// [`standalone_command`].
pub fn one_function_command() -> Command {
    let mut command = austen_lib::wire::standalone_command(Path::new(env!(
        "CARGO_BIN_EXE_austen-harness-test-one"
    )));
    command.stdout(Stdio::piped()).stderr(Stdio::piped());
    command
}

/// A [`Command`] for the test-only harness whose linked target aborts inside
/// the call, before the postcondition oracle can run.
pub fn killing_function_command() -> Command {
    let mut command = austen_lib::wire::standalone_command(Path::new(env!(
        "CARGO_BIN_EXE_austen-harness-test-kill"
    )));
    command.stdout(Stdio::piped()).stderr(Stdio::piped());
    command
}

/// Spawn the one-function harness with `configure` applied, write the
/// function-zero/maximum-size header with an empty tape, and wait — the ritual
/// the process tests share, differing only in environment.
pub fn run_selected_one_function(configure: impl FnOnce(&mut Command)) -> Output {
    run_selected_function(one_function_command(), configure)
}

/// Spawn the one-function harness whose target aborts, using the same selected
/// input as [`run_selected_one_function`].
pub fn run_selected_killing_function(configure: impl FnOnce(&mut Command)) -> Output {
    run_selected_function(killing_function_command(), configure)
}

fn run_selected_function(mut command: Command, configure: impl FnOnce(&mut Command)) -> Output {
    configure(&mut command);
    let mut child = command.spawn().expect("spawn harness");
    let input =
        austen_lib::wire::AustenInput::from_parts(0, austen_lib::wire::TestCaseSize::MAX, []);
    child
        .stdin
        .take()
        .expect("piped stdin")
        .write_all(input.as_bytes())
        .expect("write function/size selectors");
    child.wait_with_output().expect("harness exits")
}

/// A spawned echo-mode harness, stdin still open.
pub struct EchoRun {
    child: Child,
    stdin: ChildStdin,
}

impl EchoRun {
    /// Spawn the harness in echo mode with `configure` applied on top of it.
    pub fn spawn(configure: impl FnOnce(&mut Command)) -> Self {
        let mut command = one_function_command();
        configure(&mut command);
        let mut child = command.env(ECHO_ENV, "1").spawn().expect("spawn harness");
        let stdin = child.stdin.take().expect("piped stdin");
        Self { child, stdin }
    }

    /// Spawn asking for a published pointer-target heap of `heap_bytes`, and
    /// return once the harness has published it. (Every harness maps a heap;
    /// what this adds is being *told* where it is.)
    ///
    /// Returning the [`IncomingInfo`] *before* anything is sent is the whole
    /// point: the publish is ordered before the harness's read, and stdin is
    /// still open here, so a caller can build addresses against the real base
    /// it is about to send draws for.
    pub fn spawn_publishing_heap(
        heap_bytes: u64,
        configure: impl FnOnce(&mut Command),
    ) -> (Self, IncomingInfo) {
        let info = Scratch::new("heap");

        let run = Self::spawn(|command| {
            configure(command);
            command
                .env(HEAP_BYTES_ENV, heap_bytes.to_string())
                .env(INCOMING_ENV, info.path());
        });
        let published = IncomingInfo::poll(info.path(), PUBLISH_TIMEOUT)
            .expect("harness publishes its incoming info");
        // `info` drops here: the harness writes the file once at startup and
        // never reads it back, and we have its contents.
        (run, published)
    }

    /// Send one wire buffer, close stdin (the EOF the harness's `read_to_end`
    /// is waiting on), and return the raw [`Output`] — exit status included,
    /// for the tests whose whole point is a refusing harness.
    pub fn output(self, bytes: &[u8]) -> Output {
        let Self { child, mut stdin } = self;
        stdin.write_all(bytes).expect("write wire buffer");
        drop(stdin); // EOF: the harness decodes, parses, and echoes.
        child.wait_with_output().expect("harness runs")
    }

    /// [`output`](Self::output), asserting the echo succeeded and returning
    /// its stdout — what every test that expects an accepted input wants.
    pub fn send(self, bytes: &[u8]) -> String {
        succeeded(self.output(bytes))
    }
}

/// Assert an echo run exited successfully and return its stdout.
pub fn succeeded(out: Output) -> String {
    assert!(
        out.status.success(),
        "harness failed: {:?}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).expect("JSON output is UTF-8")
}
