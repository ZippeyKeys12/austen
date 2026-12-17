use std::{collections::BTreeMap, path::PathBuf, time::Duration};

use serde::Serialize;

stable_tokens! {
    pub enum Phase {
        Runtime => "runtime",
        Shim => "shim",
        CompileTarget => "compile-target",
        CompileHarness => "compile-harness",
        Convert => "convert",
        Spawn => "spawn",
        Campaign => "campaign",
        ValidateSeeds => "validate-seeds",
        ImportFindings => "import-findings",
        Coverage => "coverage",
        MinimizeSuite => "minimize-suite",
        Shrink => "shrink",
        ReminimizeSuite => "reminimize-suite",
    }
}

impl Phase {
    pub fn label(self) -> &'static str {
        match self {
            Phase::Runtime => "locating the runtime",
            Phase::Shim => "generating the shim",
            Phase::CompileTarget => "compiling the target",
            Phase::CompileHarness => "linking the harness",
            Phase::Convert => "converting the specification",
            Phase::Spawn => "spawning the harness",
            Phase::Campaign => "testing",
            Phase::ValidateSeeds => "validating launch seeds",
            Phase::ImportFindings => "importing findings",
            Phase::Coverage => "measuring coverage",
            Phase::MinimizeSuite => "minimizing suites",
            Phase::Shrink => "shrinking findings",
            Phase::ReminimizeSuite => "reminimizing suites",
        }
    }
}

stable_tokens! {
    pub enum SuitePass {
        Initial => "initial",
        Final => "final",
    }
}

stable_tokens! {
    pub enum RunMode {
        Campaign => "campaign",
        Replay => "replay",
        SingleInput => "single-input",
        Build => "build",
    }
}

stable_tokens! {
    pub enum Outcome {
        Completed => "completed",
        Failed => "failed",
        Interrupted => "interrupted",
    }
}

stable_tokens! {
    #[derive(Default)]
    pub enum CampaignKind {
        #[default]
        Internal => "internal",
        External => "external",
    }
}

#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct RunStarted {
    pub spec: PathBuf,
    pub target: Option<PathBuf>,
    pub harness: Option<PathBuf>,
    pub work: PathBuf,
    pub engine: Option<String>,
    pub mode: RunMode,
    pub budget_secs: Option<u64>,
}

pub const SNAPSHOT_TICK: Duration = Duration::from_millis(250);

#[derive(Debug, Clone, Copy, PartialEq, Default, Serialize)]
pub struct CampaignSnapshot {
    pub kind: CampaignKind,
    pub elapsed: Duration,
    pub budget: Option<Duration>,
    pub function_progress: Option<FunctionProgress>,

    pub inputs: Option<u64>,
    pub rejected: Option<u64>,
    pub rejections_total: Option<u64>,
    pub replay_left: Option<u64>,

    pub seen: Option<u64>,
    pub selected: Option<u64>,
    pub dispatched: Option<u64>,

    pub execs: Option<u64>,
    pub execs_per_sec: Option<f64>,

    pub crashes: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Serialize)]
pub struct FunctionProgress {
    pub index: usize,
    pub count: usize,
    pub elapsed: Duration,
    pub budget: Duration,
}

#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct InertCoverage {
    pub carries: String,
    pub usable_by: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(tag = "warning", rename_all = "kebab-case")]
pub enum Warning {
    StaleRuntime {
        dir: PathBuf,
        installed: String,
        running: String,
    },
    ForeignRuntime {
        dir: PathBuf,
        staged_from: String,
        running_from: String,
        overridden: bool,
    },
    FindingsCapped {
        unique: usize,
        replaying: usize,
    },
    ReplayFailed {
        message: String,
    },
    HeapBaseMoved {
        base: u64,
        default: u64,
    },
    ReportWriteFailed {
        path: PathBuf,
        message: String,
    },
    TycheWriteFailed {
        path: PathBuf,
        message: String,
    },
    UninstrumentedTarget {
        target: PathBuf,
        engine: String,
        inert: Option<InertCoverage>,
    },
    InstrumentationUnknown {
        target: PathBuf,
        message: String,
    },
    StaticFunctionInPrebuiltArchive {
        function: String,
    },
    ExternalConfigurationFallback {
        engine: String,
        from: String,
        to: String,
        message: String,
    },
    LinkLineUnreadable {
        entry: PathBuf,
        message: String,
    },
    HarnessKindUnknown {
        harness: PathBuf,
        message: String,
    },
    ShrinkFailed {
        input: PathBuf,
        message: String,
    },
    ShrinkRejected {
        input: PathBuf,
        verdict: String,
    },
    ShrinkCapped {
        stored: usize,
        shrinking: usize,
    },
    SuiteMinimizationFailed {
        pass: SuitePass,
        outcome: Option<String>,
        message: String,
    },
    CoverageUnavailable {
        message: String,
    },
    FinalizationFailed {
        during: &'static str,
        message: String,
    },
    CoverageTimingDegraded {
        message: String,
    },
    CoverageCapped {
        entries: usize,
        replaying: usize,
    },
    CoverageAliased {
        sites: u64,
        map_bytes: u64,
    },
    CoverageEntriesLost {
        verdicts: BTreeMap<String, usize>,
    },
    CoverageReplayFailed {
        entry: PathBuf,
        message: String,
    },
    CoverageDenominatorMissing {
        harness: PathBuf,
    },
    CoverageEdgesWriteFailed {
        path: PathBuf,
        message: String,
    },
    OracleUnsupported {
        pre_unsupported: u64,
        post_unsupported: u64,
    },
    UnsupportedBranchPruned {
        generator: String,
        condition: String,
        when: bool,
        blocked_in: String,
        site: &'static str,
        unsupported: &'static str,
        detail: String,
        #[serde(skip_serializing_if = "std::ops::Not::not")]
        error: bool,
    },
    UnsupportedGenerator {
        function: String,
        blocked_in: String,
        site: &'static str,
        unsupported: &'static str,
        detail: String,
        #[serde(skip_serializing_if = "std::ops::Not::not")]
        error: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(tag = "event", rename_all = "kebab-case")]
pub enum RunEvent {
    ToolSelected {
        name: String,
        path: PathBuf,
        version: Option<String>,
    },
    BuildCommand {
        directory: PathBuf,
        role: String,
        program: PathBuf,
        arguments: Vec<String>,
        environment: BTreeMap<String, String>,
        working_directory: Option<PathBuf>,
    },
    RunStarted(RunStarted),

    PhaseStarted {
        phase: Phase,
    },
    PhaseFinished {
        phase: Phase,
        elapsed: Duration,
    },

    StderrInherited {
        active: bool,
    },

    StageStarted {
        index: usize,
        count: usize,
        engine: String,
        budget_secs: Option<u64>,
        seed: Option<u64>,
    },

    HarnessReused {
        harness: PathBuf,
    },

    CompilerCoverage {
        engine: String,
        controls: Vec<String>,
        flavors: Vec<String>,
    },

    ReplayLoaded {
        path: PathBuf,
        inputs: usize,
        bytes: usize,
    },

    HeapPublished {
        base: u64,
        size: u64,
    },

    Snapshot(CampaignSnapshot),

    CrashObserved {
        index: u64,
        input_bytes: usize,
    },

    ValidationProgress {
        validated: usize,
        total: usize,
    },

    ImportProgress {
        replayed: usize,
        total: usize,
    },

    ShrinkProgress {
        shrunk: usize,
        total: usize,
    },

    SuiteMinimizationProgress {
        pass: SuitePass,
        outcome: String,
        retained: usize,
        total: usize,
    },

    Warning(Warning),

    RunFinished {
        outcome: Outcome,
        elapsed: Duration,
    },
}

impl RunEvent {
    pub fn tool_selected(name: &str, path: PathBuf) -> Self {
        RunEvent::ToolSelected {
            name: name.to_string(),
            path,
            version: None,
        }
    }
}
