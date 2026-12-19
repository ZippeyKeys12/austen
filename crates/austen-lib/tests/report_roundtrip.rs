//! The schema's own pins.
//!
//! These pin the report's key set from the *format* side, against hand-built
//! values covering arms a run that fails early cannot reach (an external
//! success, an interrupted campaign).

use std::collections::BTreeMap;

use austen_lib::observe::report::{
    Blame, Budget, CorpusReport, CoverageCorpus, CoverageDenominator, CoveragePoint,
    CoverageProvenance, CoverageReport, CoverageTiming, CrashesReport, ErrorKind, ErrorReport,
    ExternalMode, ExternalReport, Findings, FindingsUnit, FunctionSelector, Instrumentation,
    OracleReport, ReplayReport, RunReport, SCHEMA_VERSION, ShrinkReport, Stage, Status,
    SuiteMinimizationPassReport, SuiteMinimizationReport, SuiteOutcomeMinimizationReport,
};

/// Every key the report promises, on every arm.
const KEYS: &[&str] = &[
    "schema_version",
    "provenance",
    "spec",
    "target",
    "harness",
    "input",
    "function",
    "work",
    "budget",
    "duration",
    "seed",
    "replay",
    "engine",
    "function_selector",
    "check_heap_ownership",
    "effective_check_heap_ownership",
    "inputs",
    "rejected",
    "heap_base",
    "heap_size",
    "heap_base_is_default",
    "rejections",
    "functions",
    "timing",
    "seen",
    "selected",
    "dispatched",
    "oracle",
    "unsupported_paths",
    "crashes",
    "findings",
    "corpus",
    "external",
    "suite_minimization",
    "shrink",
    "coverage",
    "stages",
    "status",
    "stage",
    "error",
    "exit",
];

/// The shape every arm starts from: a run that reached nothing.
fn bare() -> RunReport {
    RunReport {
        schema_version: SCHEMA_VERSION,
        provenance: None,
        spec: "spec.json".into(),
        target: None,
        harness: None,
        input: None,
        function: None,
        work: None,
        budget: None,
        duration: None,
        seed: None,
        replay: None,
        engine: None,
        function_selector: None,
        check_heap_ownership: false,
        effective_check_heap_ownership: None,
        inputs: None,
        rejected: None,
        heap_base: None,
        heap_size: None,
        heap_base_is_default: None,
        rejections: None,
        functions: None,
        timing: None,
        seen: None,
        selected: None,
        dispatched: None,
        oracle: None,
        unsupported_paths: Vec::new(),
        crashes: None,
        findings: None,
        corpus: None,
        external: None,
        suite_minimization: None,
        shrink: None,
        coverage: None,
        stages: None,
        status: Status::Error,
        stage: Stage::Runtime,
        error: Some(ErrorReport {
            kind: ErrorKind::Io,
            blame: Blame::Environment,
            message: "spec.json: No such file or directory".to_string(),
        }),
        exit: 2,
    }
}

#[test]
fn historical_reports_do_not_invent_provenance() {
    let mut value = serde_json::to_value(bare()).unwrap();
    value.as_object_mut().unwrap().remove("provenance");
    let report: RunReport = serde_json::from_value(value).unwrap();
    assert_eq!(report.provenance, None);
    assert!(serde_json::to_value(report).unwrap()["provenance"].is_null());
}

#[test]
fn unsupported_paths_round_trip_and_default_to_empty_for_older_reports() {
    let mut value = serde_json::to_value(bare()).unwrap();
    value["unsupported_paths"] = serde_json::json!([
        {
            "kind": "unsupported-branch-pruned",
            "generator": "IntList",
            "condition": "p == NULL",
            "when": false,
            "blocked_in": "IntList",
            "site": "assert",
            "unsupported": "uninterpreted-function",
            "detail": "the uninterpreted function `valid_node`",
            "error": false
        },
        {
            "kind": "unsupported-generator",
            "function": "lboom",
            "blocked_in": "lboom",
            "site": "asgn-type",
            "unsupported": "unsized-ctype",
            "detail": "void has no layout",
            "error": true
        }
    ]);
    let report: RunReport = serde_json::from_value(value.clone()).unwrap();
    assert_eq!(report.unsupported_paths.len(), 2);
    let serialized = serde_json::to_value(&report).unwrap();
    assert_eq!(serialized, value);
    assert_eq!(
        serde_json::from_value::<RunReport>(serialized).unwrap(),
        report
    );

    value.as_object_mut().unwrap().remove("unsupported_paths");
    let historical: RunReport = serde_json::from_value(value).unwrap();
    assert!(historical.unsupported_paths.is_empty());
}

fn internal_success() -> RunReport {
    let mut coverage = CoverageReport::skipped("the schema fixture has no evaluation binary");
    coverage.snapshot_interval_ms = Some(1_000);
    RunReport {
        target: Some("list.c".into()),
        harness: Some("/run/harness".into()),
        function: Some("walk".to_string()),
        work: Some("/run".into()),
        budget: Some(Budget::Seconds),
        duration: Some(2),
        seed: Some(0),
        engine: Some("wickham".to_string()),
        function_selector: Some(FunctionSelector::Random),
        inputs: Some(12_238),
        rejected: Some(3_104),
        heap_base: Some(0x7f00_0000),
        heap_size: Some(1 << 20),
        heap_base_is_default: Some(false),
        rejections: Some(BTreeMap::from([("assert-failed".to_string(), 3_104)])),
        seen: Some(12_238),
        selected: Some(12_238),
        dispatched: Some(12_238),
        oracle: Some(OracleReport {
            parse_rejected: 0,
            pre_passed: 12_238,
            pre_failed: 0,
            pre_unsupported: 0,
            pre_internal_error: 0,
            post_unsupported: 0,
        }),
        crashes: Some(44),
        coverage: Some(coverage),
        findings: Some(Findings {
            unit: FindingsUnit::CrashingExecutions,
            confirmed: 44,
            capped: Some(false),
            post_failed: 7,
        }),
        corpus: Some(CorpusReport {
            artifacts: 173,
            unique: 168,
            out: "/run/corpus".into(),
        }),
        status: Status::Ok,
        stage: Stage::Complete,
        error: None,
        exit: 0,
        ..bare()
    }
}

fn external_success() -> RunReport {
    let mut coverage = CoverageReport::skipped("the schema fixture has no evaluation binary");
    coverage.snapshot_interval_ms = Some(30_000);
    RunReport {
        target: Some("list.c".into()),
        harness: Some("/run/harness".into()),
        work: Some("/run".into()),
        budget: Some(Budget::Seconds),
        duration: Some(60),
        engine: Some("libfuzzer".to_string()),
        function_selector: None,
        seen: Some(750_000),
        selected: Some(749_995),
        dispatched: Some(749_988),
        // A campaign that completed *with* judgments the oracle could not
        // evaluate: the unsupported counters are capability evidence, and the
        // five pre-side slots sum to `selected` — one result per selected
        // input.
        oracle: Some(OracleReport {
            parse_rejected: 3,
            pre_passed: 749_988,
            pre_failed: 2,
            pre_unsupported: 2,
            pre_internal_error: 0,
            post_unsupported: 5,
        }),
        crashes: Some(1),
        coverage: Some(coverage),
        findings: Some(Findings {
            unit: FindingsUnit::DistinctConfirmedInputs,
            confirmed: 1,
            capped: Some(false),
            // Every current campaign reports the postcondition subset. This
            // fixture has unsupported observations, but no attributed death.
            post_failed: 0,
        }),
        corpus: Some(CorpusReport {
            artifacts: 209,
            unique: 209,
            out: "/run/corpus".into(),
        }),
        external: Some(ExternalReport {
            mode: Some(ExternalMode::LibFuzzerFork),
            duration: Some(60),
            snapshot_interval_ms: Some(30_000),
            snapshot_complete: Some(true),
            instrumented: true,
            instrumentation: Instrumentation::Compiled,
            execs: Some(750_000),
            execs_per_sec: Some(12_500.0),
            out: "/run/afl".into(),
            crashes: CrashesReport {
                // The compatibility-named block covers both the tool's crash
                // and corpus sources after the unified evidence pass.
                artifacts: 215,
                unique: 210,
                replayed: 210,
                confirmed: 1,
                verdicts: BTreeMap::from([("crash".to_string(), 1), ("survived".to_string(), 209)]),
            },
        }),
        status: Status::Ok,
        stage: Stage::Complete,
        error: None,
        exit: 0,
        ..bare()
    }
}

/// An unbounded campaign stopped by Ctrl-C: the case where `duration` is null
/// on the *success* arm, which no other fixture reaches.
fn unbounded_interrupted() -> RunReport {
    RunReport {
        budget: Some(Budget::Unbounded),
        duration: None,
        seed: Some(0),
        engine: Some("wickham".to_string()),
        inputs: Some(4_000_000),
        rejected: Some(0),
        crashes: Some(0),
        findings: Some(Findings {
            unit: FindingsUnit::CrashingExecutions,
            confirmed: 0,
            capped: Some(false),
            post_failed: 0,
        }),
        status: Status::Ok,
        stage: Stage::Complete,
        error: None,
        exit: 130,
        ..internal_success()
    }
}

fn single_input() -> RunReport {
    RunReport {
        input: Some("0x00ffffffff07000000".to_string()),
        budget: Some(Budget::None),
        duration: None,
        seed: None,
        engine: None,
        function_selector: None,
        inputs: Some(1),
        rejected: None,
        rejections: None,
        seen: Some(1),
        selected: Some(1),
        dispatched: Some(1),
        crashes: Some(1),
        findings: Some(Findings {
            unit: FindingsUnit::CrashingExecutions,
            confirmed: 1,
            capped: Some(false),
            post_failed: 0,
        }),
        corpus: Some(CorpusReport {
            artifacts: 0,
            unique: 0,
            out: "/run/corpus".into(),
        }),
        status: Status::Ok,
        stage: Stage::Complete,
        error: None,
        exit: 0,
        ..internal_success()
    }
}

fn replayed() -> RunReport {
    RunReport {
        budget: Some(Budget::Tape),
        duration: None,
        seed: None,
        replay: Some(ReplayReport {
            path: "run.entropy".into(),
            bytes: Some(308),
        }),
        function_selector: None,
        ..internal_success()
    }
}

/// `--build-only`: bounded by running nothing, so `duration` is null — no
/// clock bounded it. Not `Budget::Seconds` with a zero, which is what this
/// reported until zero seconds came to mean *unbounded*; and not
/// `Budget::None`, which is `--input` running one exact supplied input.
fn build_only() -> RunReport {
    RunReport {
        budget: Some(Budget::Build),
        duration: None,
        function_selector: Some(FunctionSelector::RoundRobin),
        inputs: Some(0),
        rejected: Some(0),
        crashes: Some(0),
        seen: Some(0),
        selected: Some(0),
        dispatched: Some(0),
        // No input ran, so no harness claimed the page: null, which is not
        // the same claim as six zero counters.
        oracle: None,
        findings: Some(Findings {
            unit: FindingsUnit::CrashingExecutions,
            confirmed: 0,
            capped: Some(false),
            post_failed: 0,
        }),
        corpus: None,
        ..internal_success()
    }
}

fn every_arm() -> Vec<(&'static str, RunReport)> {
    vec![
        ("failure", bare()),
        ("internal", internal_success()),
        ("external", external_success()),
        ("unbounded", unbounded_interrupted()),
        ("single-input", single_input()),
        ("replay", replayed()),
        ("build-only", build_only()),
        ("suite-minimized", suite_minimized_success()),
    ]
}

/// Both halves asserted: a field that serializes but silently deserializes to a
/// default would pass the `Value` comparison alone.
#[test]
fn every_arm_round_trips() {
    for (name, report) in every_arm() {
        let value = serde_json::to_value(&report).expect("serializes");
        let back: RunReport = serde_json::from_value(value.clone()).expect("deserializes");
        assert_eq!(report, back, "{name} did not survive the round trip");
        let again = serde_json::to_value(&back).expect("serializes");
        assert_eq!(value, again, "{name} re-serialized differently");
    }
}

#[test]
fn campaign_statistics_preserve_all_measurements_and_accept_older_reports() {
    use austen_lib::observe::report::{FunctionReport, SiteReport, SizeReport, TimingReport};
    let timing = TimingReport {
        count: 2,
        min: 0.000_030,
        max: 0.000_090,
        total: 0.000_120,
        avg: 0.000_060,
        last: 0.000_090,
    };
    let function = FunctionReport {
        id: 3,
        name: "walk".into(),
        inputs: 2,
        rejected: 100,
        rejections: BTreeMap::from([("assert-failed".into(), 120)]),
        dispatched: 1,
        crashes: 1,
        post_failed: 1,
        pre_failed: 1,
        parse_rejected: 0,
        gave_up: false,
        timing: BTreeMap::from([("execute".into(), timing)]),
        sites: vec![SiteReport {
            def: "walk{9}".into(),
            ordinal: 11,
            failed: 120,
            passed: 2,
        }],
        sizes: SizeReport {
            owned_bytes: BTreeMap::from([(0, 1), (16, 1)]),
            test_case_size: BTreeMap::from([(1, 1), (100, 1)]),
        },
        members: None,
    };
    let report = RunReport {
        functions: Some(vec![
            function.clone(),
            FunctionReport {
                id: 4,
                name: "impossible".into(),
                inputs: 0,
                gave_up: true,
                ..function
            },
        ]),
        timing: Some(BTreeMap::from([("execute".into(), timing)])),
        ..bare()
    };
    let value = serde_json::to_value(&report).expect("serializes");
    assert_eq!(value["functions"][0].as_object().unwrap().len(), 15);
    assert_eq!(
        value["functions"][0]["sites"][0].as_object().unwrap().len(),
        4
    );
    assert_eq!(value["functions"][0]["sizes"].as_object().unwrap().len(), 2);
    assert_eq!(value["timing"]["execute"].as_object().unwrap().len(), 6);
    assert_eq!(value["functions"][0]["sizes"]["owned_bytes"]["16"], 1);
    assert_eq!(value["functions"][1]["gave_up"], true);
    assert_eq!(value["timing"]["execute"]["avg"], 0.000_060);
    let decoded: RunReport = serde_json::from_value(value.clone()).expect("deserializes");
    assert_eq!(decoded, report);
    assert_eq!(serde_json::to_value(decoded).unwrap(), value);
    let mut older = value;
    older.as_object_mut().unwrap().remove("functions");
    older.as_object_mut().unwrap().remove("timing");
    let decoded: RunReport =
        serde_json::from_value(older).expect("additive statistics may be absent");
    assert_eq!(decoded.functions, None);
    assert_eq!(decoded.timing, None);
}

/// The extra milestone is additive, and it keeps the two kinds of refusal
/// arithmetically distinct: selector misses are outside the specification,
/// while only a selected input can be refused by parsing or validation.
#[test]
fn selection_and_dispatch_are_distinct_report_milestones() {
    let value = serde_json::to_value(external_success()).expect("serializes");
    let seen = value["seen"].as_u64().expect("seen count");
    let selected = value["selected"].as_u64().expect("selected count");
    let dispatched = value["dispatched"].as_u64().expect("dispatched count");

    assert_eq!(seen - selected, 5, "selector misses");
    assert_eq!(selected - dispatched, 7, "selected inputs with no call");
}

#[test]
fn a_current_report_without_selected_still_deserializes() {
    let mut value = serde_json::to_value(external_success()).expect("serializes");
    value["schema_version"] = SCHEMA_VERSION.into();
    value
        .as_object_mut()
        .expect("report object")
        .remove("selected");

    let report: RunReport = serde_json::from_value(value).expect("additive field may be absent");
    assert_eq!(report.schema_version, SCHEMA_VERSION);
    assert_eq!(report.selected, None);
}

#[test]
fn heap_ownership_mode_round_trips_and_requires_its_mode_key() {
    for check_heap_ownership in [false, true] {
        let report = RunReport {
            check_heap_ownership,
            ..bare()
        };
        let value = serde_json::to_value(&report).expect("serializes");
        assert_eq!(value["check_heap_ownership"], check_heap_ownership);
        let decoded: RunReport = serde_json::from_value(value.clone()).expect("deserializes");
        assert_eq!(decoded, report);
        assert_eq!(serde_json::to_value(decoded).expect("serializes"), value);
    }

    let mut value = serde_json::to_value(bare()).expect("serializes");
    value
        .as_object_mut()
        .expect("report object")
        .remove("check_heap_ownership");
    assert!(serde_json::from_value::<RunReport>(value).is_err());

    let value = serde_json::to_value(bare()).expect("serializes");
    assert!(value.get("track_malloc").is_none());
}

#[test]
fn effective_heap_ownership_mode_is_nullable_and_additive() {
    for effective_check_heap_ownership in [None, Some(false), Some(true)] {
        let report = RunReport {
            effective_check_heap_ownership,
            ..bare()
        };
        let value = serde_json::to_value(&report).expect("serializes");
        assert_eq!(
            value["effective_check_heap_ownership"],
            serde_json::to_value(effective_check_heap_ownership).expect("serializes")
        );
        assert_eq!(
            serde_json::from_value::<RunReport>(value).expect("deserializes"),
            report
        );
    }

    let mut value = serde_json::to_value(bare()).expect("serializes");
    value
        .as_object_mut()
        .expect("report object")
        .remove("effective_check_heap_ownership");
    let older: RunReport = serde_json::from_value(value).expect("additive field may be absent");
    assert_eq!(older.effective_check_heap_ownership, None);
}

#[test]
fn per_function_seconds_report_the_nominal_total_without_changing_the_schema_version() {
    let report = RunReport {
        budget: Some(Budget::FunctionSeconds),
        duration: Some(60),
        ..internal_success()
    };
    let value = serde_json::to_value(&report).expect("serializes");
    assert_eq!(value["budget"], "function-seconds");
    assert_eq!(value["duration"], 60);
    assert_eq!(value["schema_version"], 1);
    assert_eq!(serde_json::from_value::<RunReport>(value).unwrap(), report);
}

#[test]
fn function_selector_tokens_are_stable_and_the_additive_field_may_be_absent() {
    use strum::IntoEnumIterator;

    let tokens: Vec<_> = FunctionSelector::iter()
        .map(FunctionSelector::token)
        .collect();
    assert_eq!(tokens, ["random", "round-robin"]);

    let mut value = serde_json::to_value(internal_success()).expect("serializes");
    value["schema_version"] = SCHEMA_VERSION.into();
    value
        .as_object_mut()
        .expect("report object")
        .remove("function_selector");

    let report: RunReport = serde_json::from_value(value).expect("additive field may be absent");
    assert_eq!(report.schema_version, SCHEMA_VERSION);
    assert_eq!(report.function_selector, None);
}

#[test]
fn a_current_external_report_without_mode_still_deserializes() {
    let mut value = serde_json::to_value(external_success()).expect("serializes");
    value["schema_version"] = SCHEMA_VERSION.into();
    value["external"]
        .as_object_mut()
        .expect("external block")
        .remove("mode");

    let report: RunReport = serde_json::from_value(value).expect("additive field may be absent");
    assert_eq!(report.schema_version, SCHEMA_VERSION);
    assert_eq!(report.external.expect("external campaign").mode, None);
}

#[test]
fn external_reports_keep_engine_and_mode_separate() {
    for (engine, mode, token) in [
        (
            "libfuzzer",
            Some(ExternalMode::LibFuzzerDirect),
            Some("direct"),
        ),
        ("libfuzzer", Some(ExternalMode::LibFuzzerFork), Some("fork")),
        ("honggfuzz", Some(ExternalMode::HonggfuzzAuto), Some("auto")),
        (
            "honggfuzz",
            Some(ExternalMode::HonggfuzzPersistent),
            Some("persistent"),
        ),
        (
            "honggfuzz",
            Some(ExternalMode::HonggfuzzStdin),
            Some("stdin"),
        ),
        ("afl++", None, None),
    ] {
        let mut report = external_success();
        report.engine = Some(engine.to_string());
        report.external.as_mut().unwrap().mode = mode;
        let value = serde_json::to_value(&report).expect("serializes");
        assert_eq!(value["engine"], engine);
        assert_eq!(
            value["external"].get("mode"),
            Some(&serde_json::json!(token))
        );
        assert!(value["external"].get("configuration").is_none());
        assert_eq!(serde_json::from_value::<RunReport>(value).unwrap(), report);
    }

    for token in ["libfuzzer-direct", "libfuzzer-fork", "honggfuzz-auto"] {
        let mut value = serde_json::to_value(external_success()).unwrap();
        value["external"]["mode"] = token.into();
        assert!(
            serde_json::from_value::<RunReport>(value).is_err(),
            "{token}"
        );
    }
}

#[test]
fn a_current_external_report_without_snapshot_intervals_still_deserializes() {
    let mut value = serde_json::to_value(external_success()).expect("serializes");
    value["schema_version"] = SCHEMA_VERSION.into();
    value["external"]
        .as_object_mut()
        .expect("external block")
        .remove("snapshot_interval_ms");
    value["external"]
        .as_object_mut()
        .expect("external block")
        .remove("snapshot_complete");

    let report: RunReport = serde_json::from_value(value).expect("additive field may be absent");
    assert_eq!(report.schema_version, SCHEMA_VERSION);
    let external = report.external.expect("external campaign");
    assert_eq!(external.snapshot_interval_ms, None);
    assert_eq!(external.snapshot_complete, None);
}

/// The key set is exact, on every arm — `null` is a present key, never an
/// omitted one. `skip_serializing_if` anywhere in the DTOs fails here.
#[test]
fn every_arm_carries_exactly_the_pinned_keys() {
    for (name, report) in every_arm() {
        let value = serde_json::to_value(&report).expect("serializes");
        let obj = value.as_object().expect("an object");
        for key in KEYS {
            assert!(obj.contains_key(*key), "{name} dropped {key}");
        }
        assert_eq!(obj.len(), KEYS.len(), "{name} grew a key: {obj:?}");
    }
}

/// Every key the `external` block promises.
///
/// The top-level [`KEYS`] pin stops at the root, so this block's shape needs
/// a pin of its own. A consumer reads four of these (`mode`, `duration`,
/// `instrumented`, `instrumentation`) to decide whether a campaign's flags
/// took effect. A key silently dropped here would reach it as a failed lookup
/// rather than as the schema change it was.
const EXTERNAL_KEYS: &[&str] = &[
    "mode",
    "duration",
    "snapshot_interval_ms",
    "snapshot_complete",
    "instrumented",
    "instrumentation",
    "execs",
    "execs_per_sec",
    "out",
    "crashes",
];

#[test]
fn the_external_block_carries_every_key_it_promises() {
    let value = serde_json::to_value(external_success()).expect("serializes");
    let block = value["external"]
        .as_object()
        .expect("an external campaign reports its block");
    for key in EXTERNAL_KEYS {
        assert!(block.contains_key(*key), "external.{key} is missing");
    }
    assert_eq!(
        block.len(),
        EXTERNAL_KEYS.len(),
        "the external block grew a key: {:?}",
        block.keys().collect::<Vec<_>>()
    );
    assert_eq!(block["snapshot_interval_ms"], 30_000);
    assert_eq!(block["snapshot_complete"], true);
}

#[test]
fn the_compatibility_named_external_crashes_block_covers_every_observed_source_version() {
    let value = serde_json::to_value(external_success()).expect("serializes");
    assert_eq!(value["external"]["crashes"]["artifacts"], 215);
    assert_eq!(value["external"]["crashes"]["unique"], 210);
    assert_eq!(value["external"]["crashes"]["replayed"], 210);
    assert_eq!(value["external"]["crashes"]["confirmed"], 1);
    assert_eq!(value["external"]["crashes"]["verdicts"]["survived"], 209);
    assert_eq!(value["findings"]["capped"], false);
}

#[test]
fn a_campaign_finding_requires_a_numeric_postcondition_count() {
    let value = serde_json::to_value(external_success()).expect("serializes");

    let mut null = value.clone();
    null["findings"]["post_failed"] = serde_json::Value::Null;
    assert!(serde_json::from_value::<RunReport>(null).is_err());

    let mut missing = value;
    missing["findings"]
        .as_object_mut()
        .expect("findings is an object")
        .remove("post_failed");
    assert!(serde_json::from_value::<RunReport>(missing).is_err());
}

/// Every key the `error` block promises, pinned for [`EXTERNAL_KEYS`]' reason
/// and one of its own: `kind` and `blame` are what a consumer reads out of
/// every failing run.
const ERROR_KEYS: &[&str] = &["kind", "blame", "message"];

#[test]
fn the_error_block_carries_every_key_it_promises() {
    let value = serde_json::to_value(bare()).expect("serializes");
    let block = value["error"]
        .as_object()
        .expect("a failing run reports its block");
    for key in ERROR_KEYS {
        assert!(block.contains_key(*key), "error.{key} is missing");
    }
    assert_eq!(
        block.len(),
        ERROR_KEYS.len(),
        "the error block grew a key: {:?}",
        block.keys().collect::<Vec<_>>()
    );
}

/// `blame` says who answers for a failed run, and consumers in other
/// languages match on its tokens, so the vocabulary is a contract exactly as
/// `Stage`'s is. This is the half that fails when a variant is added here
/// without those consumers learning it. Off the derived iterator rather than
/// a hand-written array, so a variant inserted mid-enum is caught too.
#[test]
fn the_blame_vocabulary_is_three_tokens() {
    use strum::IntoEnumIterator;

    let tokens: Vec<&str> = Blame::iter().map(Blame::token).collect();
    assert_eq!(tokens, ["spec", "austen", "environment"]);
}

/// The `corpus` block's own keys, pinned for [`EXTERNAL_KEYS`]' reason.
const CORPUS_KEYS: &[&str] = &["artifacts", "unique", "out"];

#[test]
fn the_corpus_block_carries_every_key_it_promises() {
    let value = serde_json::to_value(external_success()).expect("serializes");
    let block = value["corpus"]
        .as_object()
        .expect("a campaign that kept a corpus reports its block");
    for key in CORPUS_KEYS {
        assert!(block.contains_key(*key), "corpus.{key} is missing");
    }
    assert_eq!(
        block.len(),
        CORPUS_KEYS.len(),
        "the corpus block grew a key: {:?}",
        block.keys().collect::<Vec<_>>()
    );
}

/// Internal engines now retain and classify their recorded inputs just like
/// external ones. Only a build-only run has no population at all; an empty
/// running population would be a present block with zero counts.
#[test]
fn an_internal_run_reports_its_sorted_population_but_build_only_reports_none() {
    let internal = serde_json::to_value(internal_success()).expect("serializes");
    assert_eq!(internal["corpus"]["out"], "/run/corpus");
    assert!(internal["corpus"]["unique"].as_u64().is_some_and(|n| n > 0));

    let value = serde_json::to_value(build_only()).expect("serializes");
    assert!(value["corpus"].is_null());
    assert!(
        value.as_object().expect("an object").contains_key("corpus"),
        "null is a present key, never an omitted one"
    );
}

const SUITE_MINIMIZATION_KEYS: &[&str] = &["tool", "harness", "initial", "final"];
const SUITE_PASS_KEYS: &[&str] = &["eligible", "retained", "outcomes", "out"];
const SUITE_OUTCOME_KEYS: &[&str] = &["eligible", "retained", "fallback"];
const SUITE_OUTCOMES: &[&str] = &[
    "crash",
    "passing",
    "postcondition-failing",
    "precondition-failing",
];

fn suite_minimized_success() -> RunReport {
    let outcome = |eligible, retained, fallback| SuiteOutcomeMinimizationReport {
        eligible,
        retained,
        fallback,
    };
    RunReport {
        suite_minimization: Some(SuiteMinimizationReport {
            tool: "afl-cmin".to_string(),
            harness: "/run/cov-harness/harness".into(),
            initial: SuiteMinimizationPassReport {
                eligible: 10,
                retained: 5,
                outcomes: BTreeMap::from([
                    ("crash".to_string(), outcome(2, 2, true)),
                    ("passing".to_string(), outcome(8, 3, false)),
                    ("postcondition-failing".to_string(), outcome(0, 0, false)),
                    ("precondition-failing".to_string(), outcome(0, 0, false)),
                ]),
                out: "/run/suite/initial".into(),
            },
            final_pass: Some(SuiteMinimizationPassReport {
                eligible: 5,
                retained: 4,
                outcomes: BTreeMap::from([
                    ("crash".to_string(), outcome(2, 1, false)),
                    ("passing".to_string(), outcome(3, 3, false)),
                    ("postcondition-failing".to_string(), outcome(0, 0, false)),
                    ("precondition-failing".to_string(), outcome(0, 0, false)),
                ]),
                out: "/run/suite/final".into(),
            }),
        }),
        ..internal_success()
    }
}

/// All nested keys are pinned because a consumer needs to distinguish a
/// successful no-op minimization from a per-outcome fallback, and an initial
/// suite from the post-shrink final one.
#[test]
fn the_suite_minimization_block_carries_both_passes_and_fallback_evidence() {
    let value = serde_json::to_value(suite_minimized_success()).expect("serializes");
    let block = value["suite_minimization"]
        .as_object()
        .expect("a suite-minimized run reports its block");
    for key in SUITE_MINIMIZATION_KEYS {
        assert!(
            block.contains_key(*key),
            "suite_minimization.{key} is missing"
        );
    }
    assert_eq!(block.len(), SUITE_MINIMIZATION_KEYS.len());

    for pass in ["initial", "final"] {
        let pass_block = block[pass].as_object().expect("pass block");
        for key in SUITE_PASS_KEYS {
            assert!(pass_block.contains_key(*key), "{pass}.{key} is missing");
        }
        assert_eq!(pass_block.len(), SUITE_PASS_KEYS.len());
        let outcomes = pass_block["outcomes"].as_object().expect("outcome map");
        assert_eq!(
            outcomes.keys().map(String::as_str).collect::<Vec<_>>(),
            SUITE_OUTCOMES
        );
        for (outcome, outcome_block) in outcomes {
            let outcome_block = outcome_block.as_object().expect("outcome block");
            for key in SUITE_OUTCOME_KEYS {
                assert!(
                    outcome_block.contains_key(*key),
                    "{pass}.{outcome}.{key} is missing"
                );
            }
            assert_eq!(outcome_block.len(), SUITE_OUTCOME_KEYS.len());
        }
    }
    assert_eq!(block["initial"]["outcomes"]["crash"]["fallback"], true);
}

#[test]
fn suite_minimization_is_optional_and_round_trips() {
    let absent = serde_json::to_value(internal_success()).expect("serializes");
    assert!(absent["suite_minimization"].is_null());

    let mut older = absent;
    older
        .as_object_mut()
        .expect("report object")
        .remove("suite_minimization");
    let older: RunReport = serde_json::from_value(older).expect("additive field may be absent");
    assert_eq!(older.suite_minimization, None);

    let report = suite_minimized_success();
    let value = serde_json::to_value(&report).expect("serializes");
    let back: RunReport = serde_json::from_value(value.clone()).expect("deserializes");
    assert_eq!(back, report);
    assert_eq!(serde_json::to_value(back).expect("serializes"), value);
}

/// The `oracle` block's own keys, pinned for [`EXTERNAL_KEYS`]' reason. One
/// per status-page slot, so a slot added on the wire side has to be surfaced
/// here deliberately.
const ORACLE_KEYS: &[&str] = &[
    "parse_rejected",
    "pre_passed",
    "pre_failed",
    "pre_unsupported",
    "pre_internal_error",
    "post_unsupported",
];

/// A campaign carrying unsupported judgments still completes — that is the
/// behavior the block exists to report — so the fixture that pins its keys is
/// a *success* arm with nonzero unsupported counters, and the block is null
/// where no harness claimed the page.
#[test]
fn the_oracle_block_carries_every_key_it_promises_and_is_null_without_a_page() {
    let value = serde_json::to_value(external_success()).expect("serializes");
    let block = value["oracle"]
        .as_object()
        .expect("a campaign whose harness claimed the page reports its block");
    for key in ORACLE_KEYS {
        assert!(block.contains_key(*key), "oracle.{key} is missing");
    }
    assert_eq!(
        block.len(),
        ORACLE_KEYS.len(),
        "the oracle block grew a key: {:?}",
        block.keys().collect::<Vec<_>>()
    );
    assert_eq!(value["oracle"]["pre_unsupported"], 2);
    assert_eq!(value["oracle"]["post_unsupported"], 5);
    assert_eq!(
        value["status"], "ok",
        "unsupported judgments complete a run"
    );

    let value = serde_json::to_value(build_only()).expect("serializes");
    assert!(value["oracle"].is_null());
    assert!(
        value.as_object().expect("an object").contains_key("oracle"),
        "null is a present key, never an omitted one"
    );
}

/// The `shrink` block's own keys, pinned like the external one's: both are
/// nested objects a reader indexes by name, so both owe an exact set.
const SHRINK_KEYS: &[&str] = &[
    "tool",
    "harness",
    "stored",
    "eligible",
    "attempted",
    "shrunk",
    "unchanged",
    "rejected",
    "bytes_before",
    "bytes_after",
    "capped",
    "verdicts",
    "out",
];

/// A run that shrank what it found.
fn shrunk_success() -> RunReport {
    RunReport {
        shrink: Some(ShrinkReport {
            tool: "afl-tmin".to_string(),
            // Deliberately not the run's own `harness`: this block exists to be
            // able to say so, and a fixture where the two agreed would pass
            // whether or not the key was carried through.
            harness: "/run/shrink-harness/harness".into(),
            stored: 3,
            eligible: 3,
            attempted: 3,
            shrunk: 2,
            unchanged: 0,
            rejected: 1,
            bytes_before: 204,
            bytes_after: 92,
            capped: false,
            verdicts: BTreeMap::from([("crash".to_string(), 2), ("survived".to_string(), 1)]),
            out: "/run/shrunk".into(),
        }),
        ..internal_success()
    }
}

#[test]
fn the_shrink_block_carries_every_key_it_promises() {
    let value = serde_json::to_value(shrunk_success()).expect("serializes");
    let block = value["shrink"]
        .as_object()
        .expect("a shrinking run reports its block");
    for key in SHRINK_KEYS {
        assert!(block.contains_key(*key), "shrink.{key} is missing");
    }
    assert_eq!(
        block.len(),
        SHRINK_KEYS.len(),
        "the shrink block grew a key: {:?}",
        block.keys().collect::<Vec<_>>()
    );
    assert_eq!(block["eligible"], 3);
    assert_eq!(block["attempted"], block["eligible"]);
    assert_eq!(block["capped"], false, "the legacy cap is retired");
}

/// `eligible` is an additive field. Before suite minimization existed,
/// every stored crash was eligible even though the old fixed cap could make
/// `attempted` smaller, so that is the only faithful value a current reader can
/// recover from an older shrink block.
#[test]
fn a_current_shrink_block_without_eligible_still_deserializes() {
    let mut value = serde_json::to_value(shrunk_success()).expect("serializes");
    value["schema_version"] = SCHEMA_VERSION.into();
    value["shrink"]
        .as_object_mut()
        .expect("shrink block")
        .remove("eligible");

    let report: RunReport = serde_json::from_value(value).expect("additive field may be absent");
    let shrink = report.shrink.as_ref().expect("shrink block survives");
    assert_eq!(shrink.eligible, shrink.stored);

    let current = serde_json::to_value(&report).expect("re-serializes in the current shape");
    assert_eq!(current["shrink"]["eligible"], current["shrink"]["stored"]);
    let round_trip: RunReport =
        serde_json::from_value(current).expect("current shape deserializes");
    assert_eq!(round_trip, report);
}

/// The `coverage` block's own keys, pinned for [`EXTERNAL_KEYS`]' reason.
const COVERAGE_KEYS: &[&str] = &[
    "harness",
    "harness_digest",
    "instrumentation",
    "sites",
    "covered",
    "collision_free",
    "map_bytes",
    "snapshot_interval_ms",
    "denominator",
    "corpus",
    "verdicts",
    "trajectory",
    "timing",
    "edges",
    "skipped",
];

const COVERAGE_CORPUS_KEYS: &[&str] = &["entries", "replayed", "capped", "provenance"];

/// A run that measured what it covered.
fn covered_success() -> RunReport {
    RunReport {
        coverage: Some(CoverageReport {
            // Deliberately not the run's own `harness`, for `shrink.harness`'s
            // reason and a stronger one: the evaluation binary is *never* the
            // campaign's, since that one is instrumented by whichever engine
            // ran, so a fixture where the two agreed would be describing a
            // measurement this feature cannot make.
            harness: "/run/cov-harness/harness".into(),
            harness_digest: "0123456789abcdef".to_string(),
            instrumentation: Instrumentation::Compiled,
            sites: Some(37),
            covered: Some(21),
            collision_free: Some(true),
            map_bytes: Some(65536),
            snapshot_interval_ms: Some(1_000),
            denominator: CoverageDenominator::InstrumentedSites,
            corpus: CoverageCorpus {
                entries: 12,
                replayed: 12,
                capped: false,
                provenance: Some(CoverageProvenance::Recorded),
            },
            verdicts: BTreeMap::from([("survived".to_string(), 12)]),
            trajectory: vec![
                CoveragePoint {
                    elapsed_ms: Some(0),
                    covered: 3,
                },
                CoveragePoint {
                    elapsed_ms: Some(140),
                    covered: 21,
                },
            ],
            timing: CoverageTiming::Observed,
            edges: Some("/run/coverage.edges".into()),
            skipped: None,
        }),
        ..internal_success()
    }
}

#[test]
fn the_coverage_block_carries_every_key_it_promises() {
    let value = serde_json::to_value(covered_success()).expect("serializes");
    let block = value["coverage"]
        .as_object()
        .expect("a run that measured coverage reports its block");
    for key in COVERAGE_KEYS {
        assert!(block.contains_key(*key), "coverage.{key} is missing");
    }
    assert_eq!(
        block.len(),
        COVERAGE_KEYS.len(),
        "the coverage block grew a key: {:?}",
        block.keys().collect::<Vec<_>>()
    );
    let corpus = block["corpus"].as_object().expect("the corpus sub-block");
    for key in COVERAGE_CORPUS_KEYS {
        assert!(
            corpus.contains_key(*key),
            "coverage.corpus.{key} is missing"
        );
    }
    assert_eq!(corpus.len(), COVERAGE_CORPUS_KEYS.len());
    assert_eq!(block["snapshot_interval_ms"], 1_000);
}

#[test]
fn a_current_coverage_block_without_snapshot_intervals_still_deserializes() {
    let mut value = serde_json::to_value(covered_success()).expect("serializes");
    value["schema_version"] = SCHEMA_VERSION.into();
    value["coverage"]
        .as_object_mut()
        .expect("coverage block")
        .remove("snapshot_interval_ms");

    let report: RunReport = serde_json::from_value(value).expect("additive field may be absent");
    assert_eq!(report.schema_version, SCHEMA_VERSION);
    assert_eq!(
        report
            .coverage
            .expect("coverage block")
            .snapshot_interval_ms,
        None
    );
}

#[test]
fn external_compatibility_cadence_matches_the_shared_coverage_cadence() {
    let value = serde_json::to_value(external_success()).expect("serializes");
    assert_eq!(
        value["external"]["snapshot_interval_ms"],
        value["coverage"]["snapshot_interval_ms"]
    );
}

/// The field remains for schema compatibility, but the common-evaluation pass
/// no longer truncates its population. Pin a cardinality above the former
/// bound so `capped: false` cannot be maintained accidentally by a tiny
/// fixture.
#[test]
fn coverage_reports_the_complete_recorded_population_without_a_cap() {
    let mut report = covered_success();
    let coverage = report.coverage.as_mut().expect("coverage block");
    coverage.corpus.entries = 257;
    coverage.corpus.replayed = 257;
    coverage.corpus.capped = false;

    let value = serde_json::to_value(report).expect("serializes");
    assert_eq!(value["coverage"]["corpus"]["entries"], 257);
    assert_eq!(value["coverage"]["corpus"]["replayed"], 257);
    assert_eq!(value["coverage"]["corpus"]["capped"], false);
}

/// A measurement that could not be taken carries **a reason**, never a bare
/// null and never a zero: `covered: 0` would say the campaign explored nothing,
/// which is the confusion `AUSTEN_TALLY`'s magic word exists to prevent one
/// level down, and a bare null cannot explain why an unconditional measurement
/// is absent.
#[test]
fn a_coverage_measurement_that_could_not_be_taken_says_why() {
    let mut coverage = CoverageReport::skipped("no clang on this box");
    coverage.snapshot_interval_ms = Some(1_000);
    let report = RunReport {
        coverage: Some(coverage),
        ..internal_success()
    };
    let value = serde_json::to_value(&report).expect("serializes");
    assert_eq!(value["coverage"]["skipped"], "no clang on this box");
    // Nothing was observed, so nothing is claimed — `unknown`, not `absent`,
    // and no denominator.
    assert_eq!(value["coverage"]["instrumentation"], "unknown");
    assert!(value["coverage"]["sites"].is_null());
    assert!(
        value["coverage"]["covered"].is_null(),
        "unavailable coverage is not a measured zero"
    );
    assert!(value["coverage"]["map_bytes"].is_null());
    assert_eq!(value["coverage"]["snapshot_interval_ms"], 1_000);
    assert!(
        serde_json::to_value(internal_success()).expect("serializes")["coverage"]["skipped"]
            .is_string(),
        "a completed run always reports either coverage or why it is unavailable"
    );
}

/// The skipped shape carries the same keys as the measured one, so a reader
/// indexing the block does not have to branch on which arm produced it.
#[test]
fn a_skipped_coverage_block_carries_every_key_a_measured_one_does() {
    let skipped = serde_json::to_value(CoverageReport::skipped("why")).expect("serializes");
    let block = skipped.as_object().expect("an object");
    for key in COVERAGE_KEYS {
        assert!(
            block.contains_key(*key),
            "coverage.{key} is missing when skipped"
        );
    }
    assert_eq!(block.len(), COVERAGE_KEYS.len());
}

/// Both halves asserted, which is the point: a field that serializes but
/// deserializes to a default would pass a `Value` comparison alone.
#[test]
fn a_shrinking_run_round_trips() {
    let report = shrunk_success();
    let value = serde_json::to_value(&report).expect("serializes");
    let back: RunReport = serde_json::from_value(value.clone()).expect("deserializes");
    assert_eq!(back, report);
    assert_eq!(serde_json::to_value(&back).expect("serializes"), value);
}

/// Schema versions remain 1 throughout pre-release development.
#[test]
fn the_schema_version_is_one() {
    assert_eq!(SCHEMA_VERSION, 1);
    let value = serde_json::to_value(bare()).expect("serializes");
    assert_eq!(value["schema_version"], 1);
}
