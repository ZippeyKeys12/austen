//! Run the shipped C examples with the CLI and runtime built from this checkout.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use assert_cmd::Command;
use serde_json::Value;
use tempfile::TempDir;

fn guide() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../guide")
}

fn cli(work: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_guide-cli"));
    // An installed runtime or an inherited harness mode can change the verdict.
    for key in env::vars_os().map(|(key, _)| key) {
        if key.as_encoded_bytes().starts_with(b"AUSTEN_") || key == "__AFL_SHM_ID" {
            command.env_remove(key);
        }
    }
    // Cargo puts test libraries ahead of the staged runtime on the loader path.
    for key in [
        "LD_LIBRARY_PATH",
        "DYLD_LIBRARY_PATH",
        "DYLD_FALLBACK_LIBRARY_PATH",
    ] {
        if let Some(paths) = env::var_os(key) {
            let keep =
                env::split_paths(&paths).filter(|p| !p.join(austen::runtime::LIBRARY).is_file());
            let filtered = env::join_paths(keep).unwrap();
            if filtered.is_empty() {
                command.env_remove(key);
            } else {
                command.env(key, filtered);
            }
        }
    }
    command
        .current_dir(work)
        .env("AUSTEN_CACHE_DIR", work.join("cache"));
    command
}

// A finding is a successful CLI invocation. Check that the target was actually
// called, that both judgments were supported, and that any failure was a
// postcondition violation. Every run has its own report and findings directory.
fn run(
    spec: &str,
    target: &str,
    input: &[u8],
    heap_base: Option<u64>,
    post_failures: u64,
) -> TempDir {
    let work = tempfile::tempdir().unwrap();
    let mut command = cli(work.path());
    command
        .arg("test")
        .arg(guide().join(spec))
        .arg(guide().join(target))
        .args([
            "--input=-",
            "--no-coverage",
            "--progress=never",
            "--work=run",
            "--report=report.json",
        ]);
    if let Some(base) = heap_base {
        command
            .arg("--check-heap-ownership")
            .env("AUSTEN_HEAP_BASE", base.to_string());
    }
    command.write_stdin(input).assert().success();

    let report: Value =
        serde_json::from_slice(&fs::read(work.path().join("report.json")).unwrap()).unwrap();
    assert_eq!(report["status"], "ok", "{report}");
    assert_eq!(report["dispatched"], 1, "{report}");
    assert_eq!(
        report["effective_check_heap_ownership"],
        heap_base.is_some()
    );
    assert_eq!(report["oracle"]["pre_passed"], 1);
    assert_eq!(report["oracle"]["pre_unsupported"], 0);
    assert_eq!(report["oracle"]["post_unsupported"], 0);
    assert_eq!(report["crashes"], post_failures);
    assert_eq!(report["findings"]["post_failed"], post_failures);
    work
}

#[test]
fn quickstart_detects_and_replays_the_saved_failure() {
    let spec = "quickstart/spec.json";
    let input = [0, 0xff, 0xff, 0xff, 0xff, 7, 0, 0, 0];
    let scratch = tempfile::tempdir().unwrap();
    cli(scratch.path())
        .arg("sanity")
        .arg(guide().join(spec))
        .assert()
        .success();
    run(spec, "quickstart/correct.c", &input, None, 0);

    let bad = run(spec, "quickstart/buggy.c", &input, None, 1);
    let mut findings = fs::read_dir(bad.path().join("run/crashes/postcondition-failing")).unwrap();
    let saved = fs::read(findings.next().expect("missing finding").unwrap().path()).unwrap();
    assert!(findings.next().is_none(), "expected one finding");
    assert_eq!(saved, input);
    run(spec, "quickstart/buggy.c", &saved, None, 1);
}

#[test]
fn ownership_distinguishes_release_from_a_leak() {
    // The guide places one initialized int at the requested heap base.
    let base = 0x4000_0000_u64;
    let input = [
        &[0, 0xff, 0xff, 0xff, 0xff][..],
        &base.to_le_bytes(),
        &42_i32.to_le_bytes(),
    ]
    .concat();
    let spec = "ownership/spec.json";
    run(spec, "ownership/correct.c", &input, Some(base), 0);
    run(spec, "ownership/buggy.c", &input, Some(base), 1);
}

#[test]
fn extension_generates_a_zero_that_fails_on_replay() {
    let work = tempfile::tempdir().unwrap();
    let outputs = work.path().join("inputs");
    Command::new(env!("CARGO_BIN_EXE_guide-generator"))
        .arg(&outputs)
        .assert()
        .success();
    let zero = fs::read(outputs.join("zero.input")).unwrap();
    // Function 0, size 25, one zero i32.
    assert_eq!(zero, [0, 24, 0, 0, 0, 0, 0, 0, 0]);
    run("extension/bias.json", "extension/bias.c", &zero, None, 1);
}
