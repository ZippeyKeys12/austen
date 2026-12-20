//! Lifecycle contract tests for the Austen-owned campaign loop.
//!
//! These use the real one-function forkserver harness, but replace input
//! production with a scripted [`GeneratorFactory`]. The factory enters through
//! the same delegation point as `AnyGenerator`, so the assertions cover the
//! production prepare/spawn/open/poll/finish/archive ordering rather than a
//! test-only copy of it.

mod echo;
mod parsing;

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use austen_lib::external::{ToolOutput, harness_env_for};
use austen_lib::findings::{ArtifactValidator, HarnessValidator};
use austen_lib::gen_dsl::{Entropy, GenModule, passes::PassProfile};
use austen_lib::instrumentation::Instrumentation;
use austen_lib::internal::campaign_with_generator_factory;
use austen_lib::observe::{Cancel, Reporter};
use austen_lib::wire::{AustenInput, TestCaseSize, Trust};
use austen_lib::{
    ArtifactOutcome, Budget, CampaignConfig, CampaignError, CampaignFunction, GenerateCx,
    GeneratePoll, Generator, GeneratorBuild, GeneratorError, GeneratorFactory, GeneratorPhase,
    PreparedGenerator, Rejections, StopReason,
};

#[derive(Debug, Clone, Copy)]
enum Script {
    BuildOnly,
    FatalAfterInput,
    FindingThenAnother,
    CrossDeadline,
    NonfatalOutcomes,
    Cancelled,
    Interrupted,
    FunctionDeadlines,
    LateFunctionInputs,
}

#[derive(Debug, Clone, Copy)]
struct PollContext {
    cancelled: bool,
    replay: bool,
    observed_at: Instant,
    wake_at: Instant,
    function_position: Option<usize>,
}

#[derive(Debug, Default)]
struct Calls {
    prepare: AtomicUsize,
    open: AtomicUsize,
    poll: AtomicUsize,
    rejected: AtomicUsize,
    finish: AtomicUsize,
    stop: Mutex<Option<StopReason>>,
    contexts: Mutex<Vec<PollContext>>,
}

struct ScriptedFactory {
    script: Script,
    calls: Arc<Calls>,
}

impl GeneratorFactory for ScriptedFactory {
    fn descriptor(&self) -> austen_lib::EngineDescriptor {
        let raw = austen_lib::engine::RAW_GENERATOR_DESCRIPTOR;
        let selects_functions = matches!(
            self.script,
            Script::FunctionDeadlines | Script::LateFunctionInputs
        );
        austen_lib::EngineDescriptor {
            function_selection: if selects_functions {
                austen_lib::FunctionSelectionOwner::Austen
            } else {
                raw.function_selection
            },
            ..raw
        }
    }

    fn name(&self) -> &'static str {
        "scripted"
    }

    fn display_name(&self) -> &'static str {
        "Scripted"
    }

    fn profiles(&self) -> Vec<PassProfile> {
        vec![PassProfile::NONE]
    }

    fn prepare(
        &self,
        _cfg: &CampaignConfig,
        _journal: &mut austen_lib::Journal,
    ) -> Result<Box<dyn PreparedGenerator>, CampaignError> {
        self.calls.prepare.fetch_add(1, Ordering::SeqCst);
        Ok(Box::new(ScriptedPrepared {
            script: self.script,
            calls: self.calls.clone(),
        }))
    }
}

struct ScriptedPrepared {
    script: Script,
    calls: Arc<Calls>,
}

impl PreparedGenerator for ScriptedPrepared {
    fn name(&self) -> &'static str {
        "scripted"
    }

    fn trust(&self) -> Trust {
        Trust::Checked
    }

    fn open(self: Box<Self>, build: GeneratorBuild) -> Result<Box<dyn Generator>, CampaignError> {
        self.calls.open.fetch_add(1, Ordering::SeqCst);
        assert_eq!(build.incoming.heap().size, parsing::HEAP_BYTES);
        Ok(Box::new(ScriptedGenerator {
            script: self.script,
            calls: self.calls,
            functions: build
                .functions
                .into_iter()
                .map(|function| austen_lib::FunctionStats {
                    id: function.target_id,
                    name: function.name,
                    members: vec![austen_lib::MemberStats::new("scripted-member")],
                    ..Default::default()
                })
                .collect(),
            last_attempt: None,
        }))
    }
}

struct ScriptedGenerator {
    script: Script,
    calls: Arc<Calls>,
    functions: Vec<austen_lib::FunctionStats>,
    last_attempt: Option<austen_lib::AttemptStats>,
}

impl Generator for ScriptedGenerator {
    fn name(&self) -> &'static str {
        "scripted"
    }

    fn trust(&self) -> Trust {
        Trust::Checked
    }

    fn poll_next(&mut self, cx: GenerateCx<'_>) -> Result<GeneratePoll, GeneratorError> {
        self.calls
            .contexts
            .lock()
            .expect("poll-context lock")
            .push(PollContext {
                cancelled: cx.cancel().is_cancelled(),
                replay: cx.is_replay(),
                observed_at: Instant::now(),
                wake_at: cx.wake_at(),
                function_position: cx.function_position(),
            });
        let poll = self.calls.poll.fetch_add(1, Ordering::SeqCst);
        match (self.script, poll) {
            (Script::FunctionDeadlines | Script::LateFunctionInputs, _) => {
                let selected = cx
                    .function_position()
                    .expect("a function window owns selection");
                assert!(
                    poll < self.functions.len(),
                    "all function windows should be spent"
                );
                while !cx.is_stopped() {
                    std::thread::sleep(Duration::from_millis(1));
                }
                if matches!(self.script, Script::FunctionDeadlines) {
                    return Ok(GeneratePoll::Interrupted);
                }
                let function = &mut self.functions[selected];
                function.inputs += 1;
                function.members[0].inputs += 1;
                self.last_attempt = Some(austen_lib::AttemptStats {
                    function_id: function.id,
                    engine: "scripted-member",
                    ..Default::default()
                });
                Ok(GeneratePoll::Input(AustenInput::from_parts(
                    function.id,
                    TestCaseSize::MAX,
                    42_u32.to_le_bytes(),
                )))
            }
            (Script::FatalAfterInput, 0) => Ok(GeneratePoll::Input(AustenInput::from_parts(
                0,
                TestCaseSize::MAX,
                42_u32.to_le_bytes(),
            ))),
            (Script::FatalAfterInput, _) => {
                Err(GeneratorError::Tool("scripted transport failure".into()))
            }
            (Script::FindingThenAnother, 0 | 1) => Ok(GeneratePoll::Input(
                AustenInput::from_parts(0, TestCaseSize::MAX, (poll as u32).to_le_bytes()),
            )),
            (Script::FindingThenAnother, _) => Ok(GeneratePoll::Exhausted),
            (Script::CrossDeadline, 0) => {
                std::thread::sleep(Duration::from_millis(1_100));
                Ok(GeneratePoll::Input(AustenInput::from_parts(
                    0,
                    TestCaseSize::MAX,
                    42_u32.to_le_bytes(),
                )))
            }
            (Script::CrossDeadline, _) => panic!("a strict campaign polled after its deadline"),
            (Script::NonfatalOutcomes, 0) => {
                self.calls.rejected.fetch_add(1, Ordering::SeqCst);
                Ok(GeneratePoll::Rejected("scripted-rejection"))
            }
            (Script::NonfatalOutcomes, 1) => Ok(GeneratePoll::Pending),
            (Script::NonfatalOutcomes, 2) => Ok(GeneratePoll::Input(AustenInput::from_parts(
                0,
                TestCaseSize::MAX,
                42_u32.to_le_bytes(),
            ))),
            (Script::NonfatalOutcomes, _) => Ok(GeneratePoll::Exhausted),
            (Script::BuildOnly, _) => panic!("a build-only campaign polled its generator"),
            (Script::Cancelled, _) => panic!("a pre-cancelled campaign polled its generator"),
            (Script::Interrupted, _) => {
                cx.cancel().request();
                Ok(GeneratePoll::Interrupted)
            }
        }
    }

    fn replay_remaining(&self) -> Option<usize> {
        None
    }

    fn rejections(&self) -> Rejections {
        Rejections::from_pairs([(
            "scripted-rejection",
            self.calls.rejected.load(Ordering::SeqCst) as u64,
        )])
    }

    fn per_function(&self) -> Option<Vec<austen_lib::FunctionStats>> {
        matches!(self.script, Script::LateFunctionInputs).then(|| self.functions.clone())
    }

    fn last_attempt(&self) -> Option<&austen_lib::AttemptStats> {
        self.last_attempt.as_ref()
    }

    fn finish(&mut self, reason: StopReason) -> Result<(), GeneratorError> {
        self.calls.finish.fetch_add(1, Ordering::SeqCst);
        *self.calls.stop.lock().expect("stop-reason lock") = Some(reason);
        match self.script {
            Script::FatalAfterInput => Err(GeneratorError::Tool("scripted cleanup failure".into())),
            Script::BuildOnly
            | Script::FindingThenAnother
            | Script::CrossDeadline
            | Script::NonfatalOutcomes
            | Script::Cancelled
            | Script::Interrupted
            | Script::FunctionDeadlines
            | Script::LateFunctionInputs => Ok(()),
        }
    }
}

struct Suite {
    _staged: echo::Scratch,
    cfg: CampaignConfig,
}

fn suite(dir: &std::path::Path, budget: Budget, calls: Arc<Calls>) -> Suite {
    suite_with_harness(
        dir,
        budget,
        calls,
        std::path::PathBuf::from(env!("CARGO_BIN_EXE_austen-harness-test-one")),
    )
}

fn suite_with_harness(
    dir: &std::path::Path,
    budget: Budget,
    calls: Arc<Calls>,
    harness: std::path::PathBuf,
) -> Suite {
    std::fs::create_dir_all(dir.join("work")).expect("campaign work directory");
    let (spec, ctx) = parsing::scalar_def_and_ctx();
    let fixture = parsing::GeneratorFixture { spec, ctx };
    let bundle = parsing::harness_module(&fixture);
    let staged = parsing::stage_module("generator-campaign", &bundle);
    let validation_tally = dir.join("validation-tally");
    let checked_validator = HarnessValidator::new(
        &harness,
        harness_env_for(
            staged.path(),
            Trust::Checked,
            parsing::HEAP_BYTES,
            &validation_tally,
            false,
        ),
    );
    let validator = move |source: &std::path::Path, bytes: &[u8]| {
        if !matches!(budget, Budget::Build) {
            assert_eq!(
                calls.finish.load(Ordering::SeqCst),
                1,
                "retained-input validation began before explicit generator finalization"
            );
            assert!(calls.stop.lock().expect("stop-reason lock").is_some());
        }
        checked_validator.validate(source, bytes)
    };
    let function = &bundle.functions[0];
    let module: GenModule = bundle.generator_module;
    Suite {
        cfg: CampaignConfig {
            functions: vec![CampaignFunction {
                post_defaults: function.post_defaults.clone(),
                target_id: function.target_id,
                name: function.name.clone(),
                generator: function.generator.clone(),
            }],
            function_selector: austen_lib::FunctionSelectorKind::RoundRobin,
            size_selector: Default::default(),
            wire_module: module.clone(),
            production_modules: austen_lib::ProductionModules::single(
                PassProfile::NONE,
                Arc::new(module),
            ),
            generator_path: staged.path().to_path_buf(),
            harness,
            work: dir.join("work"),
            crashes: dir.join("crashes"),
            corpus: dir.join("corpus"),
            journal: dir.join("corpus.journal"),
            caller_protected_paths: Vec::new(),
            validator: Arc::new(validator),
            heap_bytes: parsing::HEAP_BYTES,
            allow_unstable_addresses: false,
            max_array_length: austen_lib::gen_dsl::passes::DEFAULT_MAX_ARRAY_LENGTH,
            generator_timeout: None,
            chain_discard_limit: None,
            max_test_case_size: TestCaseSize::new(austen_lib::gen_dsl::rand_like::DEFAULT_MAX_SIZE)
                .expect("the default test-case size is valid"),
            budget,
            exit_fast: false,
            strict_duration: false,
            corpus_snapshot_interval: Duration::from_secs(1),
            instrumented: true,
            instrumentation: Instrumentation::Compiled,
            coverage_guards: None,
            seed: 0,
            entropy: Entropy::seeded(0),
            record: None,
            tyche: None,
            debug_child: false,
            tool_output: ToolOutput::Silence,
            reporter: Reporter::silent(),
            cancel: Cancel::never(),
        },
        _staged: staged,
    }
}

/// [`Harness::spawn`] publishes its coverage map through the process
/// environment (`__AFL_SHM_ID`), so two campaigns spawned concurrently from
/// one test process race on it — the reason `forkserver_direct_race.rs` is a
/// file of its own. These tests share one binary instead, so each campaign
/// holds this lock for its whole run rather than relying on libtest's
/// scheduling to keep the spawns apart.
fn locked_campaign(
    factory: &dyn austen_lib::GeneratorFactory,
    cfg: CampaignConfig,
) -> Result<austen_lib::CampaignReport, CampaignError> {
    static SPAWN: Mutex<()> = Mutex::new(());
    let _serial = SPAWN
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    campaign_with_generator_factory(factory, cfg)
}

#[test]
fn build_only_prepares_and_handshakes_without_opening_the_generator() {
    let dir = tempfile::tempdir().expect("campaign scratch");
    let calls = Arc::new(Calls::default());
    let Suite { cfg, _staged } = suite(dir.path(), Budget::Build, calls.clone());
    let factory = ScriptedFactory {
        script: Script::BuildOnly,
        calls: calls.clone(),
    };

    let report = locked_campaign(&factory, cfg).expect("build-only campaign");

    assert_eq!(calls.prepare.load(Ordering::SeqCst), 1);
    assert_eq!(calls.open.load(Ordering::SeqCst), 0);
    assert_eq!(calls.poll.load(Ordering::SeqCst), 0);
    assert_eq!(calls.finish.load(Ordering::SeqCst), 0);
    assert_eq!(report.engine, Some("scripted"));
    assert_eq!(report.internal.expect("Austen-driven stats").inputs, 0);
    assert!(report.corpus.is_none());
    assert!(report.external.is_none());
}

#[test]
fn a_fatal_poll_is_finished_then_archived_and_returned_with_its_report() {
    let dir = tempfile::tempdir().expect("campaign scratch");
    let calls = Arc::new(Calls::default());
    let Suite { cfg, _staged } = suite(dir.path(), Budget::Unbounded, calls.clone());
    let factory = ScriptedFactory {
        script: Script::FatalAfterInput,
        calls: calls.clone(),
    };

    let error = locked_campaign(&factory, cfg)
        .expect_err("the scripted fatal error must fail the campaign");
    let CampaignError::WithReport { source, report } = error else {
        panic!("fatal generator error lost its report: {error}");
    };

    assert!(matches!(
        source.as_ref(),
        CampaignError::Generator {
            generator: "scripted",
            phase: GeneratorPhase::Live,
            ..
        }
    ));
    let message = source.to_string();
    assert!(message.contains("scripted transport failure"));
    assert!(message.contains("generator finalization also failed: scripted cleanup failure"));
    assert_eq!(calls.prepare.load(Ordering::SeqCst), 1);
    assert_eq!(calls.open.load(Ordering::SeqCst), 1);
    assert_eq!(calls.poll.load(Ordering::SeqCst), 2);
    assert_eq!(calls.finish.load(Ordering::SeqCst), 1);
    assert_eq!(
        *calls.stop.lock().expect("stop-reason lock"),
        Some(StopReason::Failure)
    );

    let stats = report.internal.as_ref().expect("Austen-driven stats");
    assert_eq!(stats.inputs, 1);
    assert_eq!(stats.rejected, 0);
    assert!(stats.retention_complete);
    assert_eq!(report.engine, Some("scripted"));
    assert!(report.external.is_none());
    assert_eq!(report.tally.expect("live tally").dispatched, 1);
    assert_eq!(report.oracle.expect("live oracle").pre_passed, 1);
    assert_eq!(report.retained.len(), 1);
    let retained = report
        .retained
        .for_outcome(ArtifactOutcome::Passing)
        .next()
        .expect("the pre-failure input was archived as passing");
    assert_eq!(
        std::fs::read(&retained.path).expect("read retained input"),
        AustenInput::from_parts(0, TestCaseSize::MAX, 42_u32.to_le_bytes()).as_bytes()
    );
    let corpus = report.corpus.expect("running campaign has a corpus report");
    assert_eq!(corpus.artifacts, 1);
    assert_eq!(corpus.unique, 1);
}

#[test]
fn nonfatal_poll_outcomes_continue_until_exhaustion() {
    let dir = tempfile::tempdir().expect("campaign scratch");
    let calls = Arc::new(Calls::default());
    let Suite { cfg, _staged } = suite(dir.path(), Budget::Unbounded, calls.clone());
    let factory = ScriptedFactory {
        script: Script::NonfatalOutcomes,
        calls: calls.clone(),
    };

    let report = locked_campaign(&factory, cfg).expect("finite scripted campaign");

    assert_eq!(calls.prepare.load(Ordering::SeqCst), 1);
    assert_eq!(calls.open.load(Ordering::SeqCst), 1);
    assert_eq!(calls.poll.load(Ordering::SeqCst), 4);
    assert_eq!(calls.finish.load(Ordering::SeqCst), 1);
    assert_eq!(
        *calls.stop.lock().expect("stop-reason lock"),
        Some(StopReason::Budget)
    );
    let contexts = calls.contexts.lock().expect("poll-context lock");
    assert_eq!(contexts.len(), 4);
    assert!(contexts.iter().all(|cx| !cx.cancelled));
    assert!(contexts.iter().all(|cx| !cx.replay));
    assert!(contexts.iter().all(|cx| cx.wake_at >= cx.observed_at));

    let stats = report.internal.expect("Austen-driven stats");
    assert_eq!(stats.inputs, 1);
    assert_eq!(stats.rejected, 1);
    let rejections = stats.rejections.expect("generator rejection histogram");
    assert_eq!(rejections.nonzero(), [("scripted-rejection", 1)]);
    assert_eq!(report.tally.expect("live tally").dispatched, 1);
    assert_eq!(report.retained.len(), 1);
}

#[test]
fn exit_fast_accounts_for_the_finding_then_finishes_and_archives() {
    let dir = tempfile::tempdir().expect("campaign scratch");
    let calls = Arc::new(Calls::default());
    let Suite { mut cfg, _staged } = suite_with_harness(
        dir.path(),
        Budget::Unbounded,
        calls.clone(),
        std::path::PathBuf::from(env!("CARGO_BIN_EXE_austen-harness-test-kill")),
    );
    let recording = dir.path().join("recording.entropy");
    let tyche = dir.path().join("tyche.jsonl");
    cfg.exit_fast = true;
    cfg.record = Some(recording.clone());
    cfg.tyche = Some(tyche.clone());
    let factory = ScriptedFactory {
        script: Script::FindingThenAnother,
        calls: calls.clone(),
    };

    let report = locked_campaign(&factory, cfg).expect("exit-fast campaign");

    assert_eq!(calls.poll.load(Ordering::SeqCst), 1);
    assert_eq!(calls.finish.load(Ordering::SeqCst), 1);
    assert_eq!(
        *calls.stop.lock().expect("stop-reason lock"),
        Some(StopReason::Finding)
    );
    let stats = report.internal.as_ref().expect("Austen-driven stats");
    assert_eq!(stats.inputs, 1);
    assert_eq!(stats.rejected, 0);
    assert!(stats.retention_complete);
    assert_eq!(report.tally.expect("live tally").dispatched, 1);
    assert_eq!(report.findings.artifacts, 1);
    assert_eq!(report.findings.confirmed(), 1);
    assert_eq!(
        report.retained.for_outcome(ArtifactOutcome::Crash).count(),
        1
    );

    let recorded = std::fs::read(recording).expect("flushed entropy recording");
    assert_eq!(
        austen_lib::gen_dsl::rand_like::recording::unframe(&recorded)
            .expect("valid entropy recording")
            .len(),
        1
    );
    let rows: Vec<serde_json::Value> = std::fs::read_to_string(tyche)
        .expect("flushed Tyche output")
        .lines()
        .map(|line| serde_json::from_str(line).expect("Tyche row"))
        .collect();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0]["status"], "failed");
}

#[test]
fn strict_duration_drops_a_completed_late_input_before_every_observation_boundary() {
    let dir = tempfile::tempdir().expect("campaign scratch");
    let calls = Arc::new(Calls::default());
    let Suite { mut cfg, _staged } = suite(dir.path(), Budget::Seconds(1), calls.clone());
    let recording = dir.path().join("recording.entropy");
    let tyche = dir.path().join("tyche.jsonl");
    cfg.strict_duration = true;
    cfg.record = Some(recording.clone());
    cfg.tyche = Some(tyche.clone());
    let factory = ScriptedFactory {
        script: Script::CrossDeadline,
        calls: calls.clone(),
    };

    let report = locked_campaign(&factory, cfg).expect("strict campaign");

    assert_eq!(calls.poll.load(Ordering::SeqCst), 1);
    assert_eq!(calls.finish.load(Ordering::SeqCst), 1);
    assert_eq!(
        *calls.stop.lock().expect("stop-reason lock"),
        Some(StopReason::Budget)
    );
    let stats = report.internal.as_ref().expect("Austen-driven stats");
    assert_eq!(stats.inputs, 0);
    assert_eq!(stats.rejected, 0);
    assert_eq!(report.tally.expect("live tally").dispatched, 0);
    assert_eq!(report.findings.confirmed(), 0);
    assert!(report.retained.is_empty());
    assert_eq!(
        austen_lib::gen_dsl::rand_like::recording::unframe(
            &std::fs::read(recording).expect("flushed empty entropy recording")
        )
        .expect("valid entropy recording")
        .len(),
        0
    );
    assert!(
        std::fs::read(tyche)
            .expect("flushed empty Tyche output")
            .is_empty()
    );
}

#[test]
fn interrupted_production_never_dispatches_or_records_a_partial_input() {
    let dir = tempfile::tempdir().expect("campaign scratch");
    let calls = Arc::new(Calls::default());
    let Suite { mut cfg, _staged } = suite(dir.path(), Budget::Unbounded, calls.clone());
    cfg.cancel = Cancel::new();
    let recording = dir.path().join("recording.entropy");
    cfg.record = Some(recording.clone());
    let factory = ScriptedFactory {
        script: Script::Interrupted,
        calls: calls.clone(),
    };
    let report = locked_campaign(&factory, cfg).expect("interrupted campaign report");
    assert_eq!(calls.poll.load(Ordering::SeqCst), 1);
    assert_eq!(calls.finish.load(Ordering::SeqCst), 1);
    assert_eq!(*calls.stop.lock().unwrap(), Some(StopReason::Cancelled));
    let stats = report.internal.expect("Austen-driven stats");
    assert_eq!(stats.inputs, 0);
    assert_eq!(stats.rejected, 0);
    assert_eq!(report.tally.expect("live tally").dispatched, 0);
    assert!(report.retained.is_empty());
    assert_eq!(
        std::fs::read_to_string(recording).unwrap(),
        format!(
            "{}\n",
            austen_lib::gen_dsl::rand_like::recording::header_line()
        )
    );
}

#[test]
fn a_pre_requested_cancel_opens_but_never_polls() {
    let dir = tempfile::tempdir().expect("campaign scratch");
    let calls = Arc::new(Calls::default());
    let Suite { mut cfg, _staged } = suite(dir.path(), Budget::Unbounded, calls.clone());
    let cancel = Cancel::new();
    cancel.request();
    cfg.cancel = cancel;
    let factory = ScriptedFactory {
        script: Script::Cancelled,
        calls: calls.clone(),
    };

    let report = locked_campaign(&factory, cfg).expect("cancelled campaign");

    assert_eq!(calls.prepare.load(Ordering::SeqCst), 1);
    assert_eq!(calls.open.load(Ordering::SeqCst), 1);
    assert_eq!(calls.poll.load(Ordering::SeqCst), 0);
    assert_eq!(calls.finish.load(Ordering::SeqCst), 1);
    assert_eq!(
        *calls.stop.lock().expect("stop-reason lock"),
        Some(StopReason::Cancelled)
    );
    assert!(calls.contexts.lock().expect("poll-context lock").is_empty());
    let stats = report.internal.expect("Austen-driven stats");
    assert_eq!(stats.inputs, 0);
    assert_eq!(stats.rejected, 0);
    assert!(report.retained.is_empty());
}

fn two_function_windows(cfg: &mut CampaignConfig) {
    // Both scripts stop before target dispatch. A second dispatch mapping
    // therefore exercises scheduling and accounting without inventing another
    // C arm in the one-function echo harness.
    let first = &cfg.functions[0];
    cfg.functions.push(CampaignFunction {
        post_defaults: first.post_defaults.clone(),
        target_id: 7,
        name: "second".into(),
        generator: first.generator.clone(),
    });
    cfg.budget = Budget::FunctionSeconds {
        seconds: std::num::NonZeroU64::new(1).unwrap(),
        functions: std::num::NonZeroUsize::new(2).unwrap(),
    };
}

#[test]
fn cooperative_function_deadlines_continue_to_the_next_function() {
    let dir = tempfile::tempdir().expect("campaign scratch");
    let calls = Arc::new(Calls::default());
    let Suite { mut cfg, _staged } = suite(dir.path(), Budget::Unbounded, calls.clone());
    two_function_windows(&mut cfg);
    let factory = ScriptedFactory {
        script: Script::FunctionDeadlines,
        calls: calls.clone(),
    };
    let report = locked_campaign(&factory, cfg).expect("function-window campaign");
    let contexts = calls.contexts.lock().unwrap();
    assert_eq!(
        contexts
            .iter()
            .map(|cx| cx.function_position)
            .collect::<Vec<_>>(),
        vec![Some(0), Some(1)]
    );
    assert_eq!(calls.poll.load(Ordering::SeqCst), 2);
    assert_eq!(*calls.stop.lock().unwrap(), Some(StopReason::Budget));
    assert_eq!(report.internal.unwrap().inputs, 0);
    assert_eq!(report.tally.unwrap().dispatched, 0);
}

#[test]
fn strict_function_deadlines_drop_each_late_input_and_correct_every_member_count() {
    let dir = tempfile::tempdir().expect("campaign scratch");
    let calls = Arc::new(Calls::default());
    let Suite { mut cfg, _staged } = suite(dir.path(), Budget::Unbounded, calls.clone());
    two_function_windows(&mut cfg);
    cfg.strict_duration = true;
    let recording = dir.path().join("recording.entropy");
    let tyche = dir.path().join("tyche.jsonl");
    cfg.record = Some(recording.clone());
    cfg.tyche = Some(tyche.clone());
    let factory = ScriptedFactory {
        script: Script::LateFunctionInputs,
        calls: calls.clone(),
    };
    let report = locked_campaign(&factory, cfg).expect("strict function-window campaign");
    let contexts = calls.contexts.lock().unwrap();
    assert_eq!(
        contexts
            .iter()
            .map(|cx| cx.function_position)
            .collect::<Vec<_>>(),
        vec![Some(0), Some(1)]
    );
    assert_eq!(calls.poll.load(Ordering::SeqCst), 2);
    assert_eq!(*calls.stop.lock().unwrap(), Some(StopReason::Budget));
    let stats = report.internal.unwrap();
    assert_eq!(stats.inputs, 0);
    for function in stats.functions.unwrap() {
        assert_eq!(function.inputs, 0);
        assert_eq!(function.members[0].inputs, 0);
    }
    assert_eq!(report.tally.unwrap().dispatched, 0);
    assert!(report.retained.is_empty());
    assert!(std::fs::read(tyche).unwrap().is_empty());
    assert_eq!(
        austen_lib::gen_dsl::rand_like::recording::unframe(&std::fs::read(recording).unwrap())
            .unwrap()
            .len(),
        0
    );
}

#[test]
fn function_budgets_validate_the_count_and_selector_before_preparation() {
    let dir = tempfile::tempdir().expect("campaign scratch");
    let calls = Arc::new(Calls::default());
    let Suite { mut cfg, _staged } = suite(dir.path(), Budget::Unbounded, calls.clone());
    cfg.budget = Budget::FunctionSeconds {
        seconds: std::num::NonZeroU64::new(1).unwrap(),
        functions: std::num::NonZeroUsize::new(2).unwrap(),
    };
    let factory = ScriptedFactory {
        script: Script::FunctionDeadlines,
        calls: calls.clone(),
    };
    let error = locked_campaign(&factory, cfg).expect_err("mismatched selected count");
    assert!(error.to_string().contains("count does not match"));
    assert_eq!(calls.prepare.load(Ordering::SeqCst), 0);

    let other = dir.path().join("raw");
    std::fs::create_dir(&other).unwrap();
    let Suite { mut cfg, _staged } = suite(&other, Budget::Unbounded, calls.clone());
    two_function_windows(&mut cfg);
    let factory = ScriptedFactory {
        script: Script::NonfatalOutcomes,
        calls: calls.clone(),
    };
    let error = locked_campaign(&factory, cfg).expect_err("raw source owns its function bytes");
    assert!(
        error
            .to_string()
            .contains("Austen-owned tree function selector")
    );
    assert_eq!(calls.prepare.load(Ordering::SeqCst), 0);
}
