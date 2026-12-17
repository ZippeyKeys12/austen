use austen_lib::observe;
use std::time::{Duration, Instant};

use austen_lib::observe::{
    CampaignSnapshot, Outcome, Phase, RunEvent, RunMode, RunObserver, RunStarted, Warning,
};
use indicatif::{MultiProgress, ProgressBar, ProgressDrawTarget, ProgressStyle};

use super::{Output, Verbosity, count, counted, rate, style};

mod ticker;

const REDRAW_HZ: u8 = (1000 / observe::SNAPSHOT_TICK.as_millis() as u64) as u8;

const STATUS_INTERVAL: Duration = Duration::from_secs(30);

pub struct HumanRenderer {
    multi: MultiProgress,
    progress: std::sync::Arc<std::sync::Mutex<Progress>>,
    ticker: std::sync::OnceLock<ticker::Ticker>,
    dynamic: bool,
    color: bool,
    verbosity: Verbosity,
    single_input: std::sync::atomic::AtomicBool,
    next_status: std::sync::Mutex<Instant>,
    announced_crash: std::sync::atomic::AtomicBool,
}

struct Progress {
    owner: Option<Phase>,
    spinner: ProgressBar,
    started: Option<Instant>,
    idle_since: Option<Instant>,
    drawn: bool,
    last_diagnostic: Option<Instant>,
    inherited_stderr: usize,
    phases: Vec<Phase>,
    last_line_phase: Option<&'static str>,
}

impl Default for Progress {
    fn default() -> Self {
        let spinner = ProgressBar::hidden();
        spinner.set_style(
            ProgressStyle::with_template("{spinner} {prefix}  {wide_msg}")
                .expect("a valid template"),
        );
        Self {
            owner: None,
            spinner,
            started: None,
            idle_since: None,
            drawn: false,
            last_diagnostic: None,
            inherited_stderr: 0,
            phases: Vec::new(),
            last_line_phase: None,
        }
    }
}

impl Progress {
    fn finish(&mut self, multi: &MultiProgress) {
        self.phases.clear();
        self.clear_bar(multi);
    }

    fn clear_bar(&mut self, multi: &MultiProgress) {
        self.owner = None;
        self.started = None;
        self.idle_since = None;
        self.detach(multi);
    }

    fn detach(&mut self, multi: &MultiProgress) {
        multi.remove(&self.spinner);
        if self.drawn {
            let _ = multi.clear();
            self.drawn = false;
        }
    }

    fn tick(&mut self, multi: &MultiProgress, now: Instant) -> bool {
        if self.owner.is_none() {
            if self
                .idle_since
                .is_some_and(|idle| now.saturating_duration_since(idle) < observe::SNAPSHOT_TICK)
            {
                return true;
            }
            self.clear_bar(multi);
            return false;
        }
        if self
            .last_diagnostic
            .is_some_and(|last| now.saturating_duration_since(last) < observe::SNAPSHOT_TICK)
        {
            return true;
        }
        if let Some(started) = self.started
            && now.saturating_duration_since(started) >= observe::SNAPSHOT_TICK
        {
            if !self.drawn {
                multi.add(self.spinner.clone());
                self.drawn = true;
            }
            self.spinner.tick();
        }
        true
    }
}

impl Drop for HumanRenderer {
    fn drop(&mut self) {
        drop(self.ticker.take());
        self.finish_progress();
        self.progress
            .lock()
            .expect("the progress lock")
            .spinner
            .finish_and_clear();
    }
}

impl HumanRenderer {
    pub(super) fn with_diagnostic<T>(&self, write: impl FnOnce() -> T) -> T {
        let mut progress = self.progress.lock().expect("the progress lock");
        progress.last_diagnostic = Some(Instant::now());
        if progress.drawn {
            progress.detach(&self.multi);
        }
        write()
    }

    pub fn new(out: &Output) -> Self {
        let dynamic = out.dynamic();
        let multi = MultiProgress::with_draw_target(if dynamic {
            ProgressDrawTarget::stderr_with_hz(REDRAW_HZ)
        } else {
            ProgressDrawTarget::hidden()
        });
        Self {
            multi,
            progress: std::sync::Arc::new(std::sync::Mutex::new(Progress::default())),
            ticker: std::sync::OnceLock::new(),
            dynamic,
            color: out.colors_on(),
            verbosity: out.verbosity,
            single_input: std::sync::atomic::AtomicBool::new(false),
            next_status: std::sync::Mutex::new(Instant::now() + STATUS_INTERVAL),
            announced_crash: std::sync::atomic::AtomicBool::new(false),
        }
    }

    fn line(&self, text: impl AsRef<str>) {
        if self.dynamic {
            self.multi.suspend(|| eprintln!("{}", text.as_ref()));
        } else {
            eprintln!("{}", text.as_ref());
        }
    }

    fn styled(&self, style: anstyle::Style, text: &str) -> String {
        if self.color {
            format!("{style}{text}{style:#}")
        } else {
            text.to_string()
        }
    }

    fn started(&self, run: &RunStarted) {
        self.single_input.store(
            run.mode == RunMode::SingleInput,
            std::sync::atomic::Ordering::Relaxed,
        );
        if !self.verbose() {
            return;
        }
        let target = run
            .target
            .as_deref()
            .or(run.harness.as_deref())
            .map(|path| path.display().to_string())
            .unwrap_or_default();
        self.line(format!(
            "{} {} {}",
            self.styled(style::HEADING, "austen test"),
            run.spec.display(),
            self.styled(style::DIM, &target),
        ));
        self.line(format!(
            "  {} {}",
            self.styled(style::DIM, "run directory:"),
            run.work.display()
        ));
    }

    fn verbose(&self) -> bool {
        self.verbosity.verbose()
    }

    fn drawing(&self) -> bool {
        self.dynamic && !self.multi.is_hidden()
    }

    fn phase_label(&self, phase: Phase) -> &'static str {
        if phase == Phase::Campaign {
            "Testing"
        } else if self.verbose() {
            phase.label()
        } else {
            compact_phase_label(phase)
        }
    }

    fn compact_activity(progress: &Progress) -> Option<Phase> {
        let phase = *progress.phases.last()?;
        let parent = progress
            .phases
            .iter()
            .rev()
            .skip(1)
            .copied()
            .find(|parent| compact_phase_label(*parent) != "preparing");
        if compact_phase_label(phase) == "preparing" {
            parent.or(Some(phase))
        } else {
            Some(phase)
        }
    }

    fn display_phase(&self, progress: &Progress) -> Option<Phase> {
        if progress.inherited_stderr > 0 {
            return None;
        }
        if self.verbose() {
            return progress
                .phases
                .iter()
                .rev()
                .copied()
                .find(|phase| *phase == Phase::Campaign);
        }
        Self::compact_activity(progress)
    }

    fn sync_display(&self, progress: &mut Progress) {
        if !self.drawing() {
            progress.clear_bar(&self.multi);
            self.park_ticker();
            return;
        }
        let Some(phase) = self.display_phase(progress) else {
            if progress.inherited_stderr == 0
                && progress.phases.is_empty()
                && progress
                    .owner
                    .is_some_and(|owner| self.phase_label(owner) == "preparing")
            {
                progress.owner = None;
                progress.idle_since = Some(Instant::now());
            } else {
                progress.clear_bar(&self.multi);
                self.park_ticker();
            }
            return;
        };
        if progress.owner == Some(phase) {
            return;
        }
        let label = self.phase_label(phase);
        let continuing_preparation = label == "preparing"
            && progress.started.is_some()
            && progress.spinner.prefix() == label;
        if !continuing_preparation {
            progress.clear_bar(&self.multi);
            progress.spinner.set_prefix(label);
            progress.spinner.set_message("");
            progress.started = Some(Instant::now());
        }
        progress.owner = Some(phase);
        progress.idle_since = None;
        self.ticker
            .get_or_init(|| {
                let progress = std::sync::Arc::downgrade(&self.progress);
                let multi = self.multi.clone();
                ticker::Ticker::new(observe::SNAPSHOT_TICK, move || {
                    if let Some(progress) = progress.upgrade() {
                        progress
                            .lock()
                            .expect("the progress lock")
                            .tick(&multi, Instant::now())
                    } else {
                        false
                    }
                })
            })
            .wake();
        progress.last_line_phase = Some(label);
    }

    fn park_ticker(&self) {
        if let Some(ticker) = self.ticker.get() {
            ticker.park();
        }
    }

    fn inherited_stderr(&self, active: bool) {
        let mut progress = self.progress.lock().expect("the progress lock");
        if active {
            progress.inherited_stderr += 1;
        } else {
            progress.inherited_stderr = progress.inherited_stderr.saturating_sub(1);
        }
        self.sync_display(&mut progress);
    }

    fn phase_started(&self, phase: Phase) {
        if self.single_input.load(std::sync::atomic::Ordering::Relaxed) {
            return;
        }
        let mut progress = self.progress.lock().expect("the progress lock");
        progress.phases.push(phase);
        if progress.owner == Some(phase) && self.phase_label(phase) != "preparing" {
            progress.clear_bar(&self.multi);
        }
        self.sync_display(&mut progress);
        if self.drawing()
            && progress.inherited_stderr == 0
            && (!self.verbose() || phase == Phase::Campaign)
        {
            return;
        }
        let activity = if self.verbose() {
            phase
        } else {
            Self::compact_activity(&progress).expect("the phase just started")
        };
        let label = self.phase_label(activity);
        if progress.last_line_phase != Some(label) {
            progress.last_line_phase = Some(label);
            self.line(format!("  {}", self.styled(style::PHASE, label)));
        }
    }

    fn phase_finished(&self, phase: Phase) {
        let mut progress = self.progress.lock().expect("the progress lock");
        let Some(index) = progress.phases.iter().rposition(|active| *active == phase) else {
            return;
        };
        progress.phases.remove(index);
        if progress.phases.contains(&phase)
            && progress.owner == Some(phase)
            && self.phase_label(phase) != "preparing"
        {
            progress.clear_bar(&self.multi);
        }
        self.sync_display(&mut progress);
    }

    fn finish_progress(&self) {
        let mut progress = self.progress.lock().expect("the progress lock");
        progress.finish(&self.multi);
        self.park_ticker();
    }

    fn snapshot(&self, snap: &CampaignSnapshot) {
        if self.drawing() {
            let progress = self.progress.lock().expect("the progress lock");
            if progress.owner == Some(Phase::Campaign) {
                progress
                    .spinner
                    .set_message(summarize(snap, self.verbose()));
            }
            if progress.inherited_stderr == 0 {
                return;
            }
        }
        let mut due = self.next_status.lock().expect("the status lock");
        if Instant::now() >= *due {
            *due = Instant::now() + STATUS_INTERVAL;
            self.line(format!("  Testing  {}", summarize(snap, self.verbose())));
        }
    }

    fn campaign_message(&self, message: String) {
        if self.drawing() {
            let progress = self.progress.lock().expect("the progress lock");
            if progress.owner.is_some() {
                progress.spinner.set_message(message);
            }
        }
    }

    fn warn(&self, warning: &Warning) {
        self.line(format!(
            "{} {}",
            self.styled(style::WARN, "austen: warning:"),
            warning_text(warning)
        ));
    }
}

fn warning_text(warning: &Warning) -> String {
    match warning {
        Warning::StaleRuntime {
            dir,
            installed,
            running,
        } => format!(
            "the runtime in {} was installed by austen {installed}, but this is \
                 {running}; reinstall with `cargo install --path crates/austen`",
            dir.display()
        ),
        Warning::ForeignRuntime {
            dir,
            staged_from,
            running_from,
            overridden: true,
        } => format!(
            "AUSTEN_RUNTIME points at {}, staged from {staged_from} rather than this \
                 austen's checkout ({running_from}); that is the documented way to test an \
                 uninstalled build — unset it to link this checkout's own install",
            dir.display()
        ),
        Warning::ForeignRuntime {
            dir,
            staged_from,
            running_from,
            overridden: false,
        } => format!(
            "the INSTALLED runtime in {} claims it was staged from {staged_from}, but this \
                 austen was built in {running_from} — that should be unreachable, since every \
                 checkout stages into its own keyed directory, so something else wrote that \
                 directory; reinstall with `cargo install --path crates/austen` and check \
                 what shares the prefix",
            dir.display()
        ),
        Warning::FindingsCapped { unique, replaying } => format!(
            "{unique} distinct crash inputs, replaying the first {replaying} \
                 (the rest are imported but unclassified)"
        ),
        Warning::ReplayFailed { message } => {
            format!("a crash replay could not run ({message}); counting it as harness-error")
        }
        Warning::HeapBaseMoved { base, default } => format!(
            "the pointer heap is at 0x{base:x}, not the default 0x{default:x}; \
                 absolute-pointer tapes from this run replay only against a harness \
                 whose heap sits there"
        ),
        Warning::TycheWriteFailed { path, message } => {
            format!("could not write Tyche log {}: {message}", path.display())
        }
        Warning::ReportWriteFailed { path, message } => {
            format!("could not write {}: {message}", path.display())
        }
        Warning::UninstrumentedTarget {
            target,
            engine,
            inert: None,
        } => {
            let engine = crate::engine_label(engine);
            format!(
                "{} carries no coverage instrumentation {engine} can steer by — \
                     austen can only instrument a `.c` source it compiles itself",
                target.display()
            )
        }
        Warning::UninstrumentedTarget {
            target,
            engine,
            inert: Some(inert),
        } => {
            let engine = crate::engine_label(engine);
            let fix = if inert.usable_by.is_empty() {
                String::new()
            } else {
                format!(
                    " ({} would)",
                    inert
                        .usable_by
                        .iter()
                        .map(|e| crate::engine_label(e))
                        .collect::<Vec<_>>()
                        .join(" or ")
                )
            };
            format!(
                "{} carries `{}` instrumentation, which {engine} does not \
                     steer by{fix} — running blind",
                target.display(),
                inert.carries,
            )
        }
        Warning::InstrumentationUnknown { target, message } => format!(
            "could not read {}'s symbol table ({message}); reporting the \
                 build's intent rather than a measurement",
            target.display()
        ),
        Warning::StaticFunctionInPrebuiltArchive { function } => format!(
            "archive contains static function `{function}`, but Austen cannot access static \
             functions in a prebuilt archive"
        ),
        Warning::ExternalConfigurationFallback {
            engine,
            from,
            to,
            message,
        } => format!(
            "{} fell back from `{from}` to `{to}` ({message})",
            crate::engine_label(engine)
        ),
        Warning::HarnessKindUnknown { harness, message } => format!(
            "could not read {}'s symbol table ({message}); which minimizer \
                 can drive it is unchecked, and a bare --shrink assumes the \
                 ordinary forkserver harness — name one with --shrink=<tool> to \
                 be sure",
            harness.display()
        ),
        Warning::ShrinkFailed { input, message } => format!(
            "could not shrink {} ({message}); keeping it as it was found",
            input.display()
        ),
        Warning::ShrinkRejected { input, verdict } => format!(
            "the reduction of {} replayed as `{verdict}` rather than a crash; \
                 keeping the original",
            input.display()
        ),
        Warning::ShrinkCapped { stored, shrinking } => format!(
            "{stored} stored crash inputs, shrinking the first {shrinking} \
                 (the rest are kept as they were found)"
        ),
        Warning::SuiteMinimizationFailed {
            pass,
            outcome,
            message,
        } => match outcome {
            None => format!(
                "{} suite output failed ({message}); its published \
                     directory may be missing, incomplete, or stale",
                pass.token()
            ),
            Some(outcome) => format!(
                "{} suite minimization failed for `{outcome}` ({message}); \
                     retaining all eligible inputs for that outcome",
                pass.token()
            ),
        },
        Warning::LinkLineUnreadable { entry, message } => format!(
            "could not read {} from the harness link line ({message}); what \
                 it defines is not counted, so an unusable instrumentation may \
                 be refused rather than run blind",
            entry.display()
        ),
        Warning::CoverageUnavailable { message } => {
            format!("coverage: N/A ({message}); the run is unaffected")
        }
        Warning::FinalizationFailed { during, message } => {
            format!("{during} also failed after the campaign error: {message}")
        }
        Warning::CoverageTimingDegraded { message } => {
            format!("coverage-over-time input chronology: incomplete ({message})")
        }
        Warning::CoverageCapped { entries, replaying } => format!(
            "{entries} kept inputs, replaying the first {replaying} \
                 (so the covered count is a lower bound)"
        ),
        Warning::CoverageAliased { sites, map_bytes } => format!(
            "the evaluation binary instruments {sites} blocks into {map_bytes} \
                 map slots, so distinct blocks share an index — the covered count \
                 undercounts, and must not be compared with one taken on a target \
                 that fits"
        ),
        Warning::CoverageEntriesLost { verdicts } => {
            let what = verdicts
                .iter()
                .map(|(v, n)| format!("{n} {v}"))
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "{what} among the inputs replayed for coverage, so their edges \
                     are missing from the total"
            )
        }
        Warning::CoverageReplayFailed { entry, message } => format!(
            "could not replay {} for coverage ({message}); its edges are \
                 missing from the total",
            entry.display()
        ),
        Warning::CoverageDenominatorMissing { harness } => format!(
            "{} published a coverage page but no instrumented-site \
                 denominator, so the observed edges have no exact site count to \
                 be reported against",
            harness.display()
        ),
        Warning::CoverageEdgesWriteFailed { path, message } => format!(
            "could not write the coverage edge set to {} ({message}); the \
                 covered count stands, the id-set artifact is missing",
            path.display()
        ),
        Warning::OracleUnsupported {
            pre_unsupported,
            post_unsupported,
        } => format!(
            "the oracle could not evaluate {} judgment(s) \
                 ({pre_unsupported} precondition, {post_unsupported} postcondition); \
                 those inputs are capability evidence in the report's `oracle` \
                 block, not findings",
            pre_unsupported + post_unsupported
        ),
        Warning::UnsupportedBranchPruned {
            generator,
            condition,
            when,
            blocked_in,
            site,
            detail,
            error,
            ..
        } => format!(
            "no input will take the branch of `{generator}` where `{condition}` is {when}: \
                 {}; the branch was removed from generation",
            blocked_cause(site, generator, blocked_in, detail, *error),
        ),
        Warning::UnsupportedGenerator {
            function,
            blocked_in,
            site,
            detail,
            error,
            ..
        } => format!(
            "no input can be generated for `{function}`. The `{blocked_in}` generator has no \
             valid path. For example, {}.",
            blocked_cause(site, blocked_in, blocked_in, detail, *error),
        ),
    }
}

fn blocked_cause(site: &str, within: &str, blocked_in: &str, detail: &str, error: bool) -> String {
    let position = blocked_position(site, within, blocked_in);
    if error {
        format!("{position} fails ({detail})")
    } else {
        format!("{position} cannot evaluate {detail}")
    }
}

fn blocked_position(site: &str, within: &str, blocked_in: &str) -> String {
    let position = match site {
        "draw-type" => "a draw",
        "assert" => "an assertion",
        "forall-domain" => "a quantified assertion's range",
        "choice-write" | "choice-type" => "a recorded choice",
        "ite-condition" => "a branch condition",
        "call-argument" => "a call argument",
        "call-signature" => "a generator call",
        "map-domain" => "a map's iteration domain",
        "scope-index" => "a scope index",
        "return-value" => "a return value",
        "asgn-address" => "an assigned address",
        "asgn-value" => "an assigned value",
        "asgn-type" => "an assignment",
        other => other,
    };
    if blocked_in == within {
        position.to_string()
    } else {
        format!("{position} in `{blocked_in}`")
    }
}

impl RunObserver for HumanRenderer {
    fn event(&self, event: RunEvent) {
        match event {
            RunEvent::ToolSelected { .. } | RunEvent::BuildCommand { .. } => {}
            RunEvent::RunStarted(run) => self.started(&run),

            RunEvent::PhaseStarted { phase } => self.phase_started(phase),

            RunEvent::PhaseFinished { phase, .. } => self.phase_finished(phase),

            RunEvent::StderrInherited { active } => self.inherited_stderr(active),

            RunEvent::HarnessReused { .. } => {
                if self.verbose() {
                    self.line(format!(
                        "  {}",
                        self.styled(style::DIM, "harness up to date, not rebuilt")
                    ));
                }
            }

            RunEvent::CompilerCoverage {
                engine,
                controls,
                flavors,
            } => {
                let text = compiler_coverage_summary(&engine, &controls, &flavors);
                self.line(format!("  {}", self.styled(style::DIM, &text)));
            }

            RunEvent::ReplayLoaded {
                path,
                inputs,
                bytes,
            } => self.line(format!(
                "  replaying {inputs} recorded input{} ({bytes} bytes of entropy) from {}",
                if inputs == 1 { "" } else { "s" },
                path.display()
            )),

            RunEvent::HeapPublished { base, size } => {
                if self.verbose() {
                    self.line(format!(
                        "  {} base 0x{base:x}, {size} bytes",
                        self.styled(style::DIM, "harness heap:")
                    ));
                }
            }

            RunEvent::Snapshot(snap) => self.snapshot(&snap),

            RunEvent::CrashObserved { index, .. } => {
                if !self
                    .announced_crash
                    .swap(true, std::sync::atomic::Ordering::Relaxed)
                {
                    self.line(format!(
                        "  {} at input {index}",
                        self.styled(style::FINDING, "crash")
                    ));
                }
            }

            RunEvent::ValidationProgress { validated, total } => {
                self.campaign_message(format!("validated {validated}/{total}"));
            }

            RunEvent::ImportProgress { replayed, total } => {
                self.campaign_message(format!("replayed {replayed}/{total}"));
            }

            RunEvent::ShrinkProgress { shrunk, total } => {
                self.campaign_message(format!("shrunk {shrunk}/{total}"));
            }

            RunEvent::SuiteMinimizationProgress {
                pass,
                outcome,
                retained,
                total,
            } => {
                self.campaign_message(format!(
                    "{} `{outcome}` suite retained {retained}/{total}",
                    pass.token()
                ));
            }

            RunEvent::StageStarted {
                index,
                count,
                engine,
                budget_secs,
                seed,
            } => {
                let budget = budget_secs.map_or_else(
                    || "until interrupted".to_string(),
                    |secs| format!("{secs} s"),
                );
                let seed = seed
                    .filter(|_| self.verbose())
                    .map_or_else(String::new, |seed| format!(", seed {seed}"));
                self.line(format!(
                    "  {} {}",
                    self.styled(style::PHASE, &format!("stage {}/{count}:", index + 1)),
                    self.styled(style::DIM, &format!("{engine} ({budget}{seed})")),
                ));
            }

            RunEvent::Warning(warning) => self.warn(&warning),

            RunEvent::RunFinished { outcome, .. } => {
                self.finish_progress();
                if outcome == Outcome::Interrupted {
                    self.line(format!(
                        "  {}",
                        self.styled(style::WARN, "interrupted — reporting what ran")
                    ));
                }
            }
        }
    }
}

fn compact_phase_label(phase: Phase) -> &'static str {
    match phase {
        Phase::Runtime
        | Phase::Shim
        | Phase::CompileTarget
        | Phase::CompileHarness
        | Phase::Convert
        | Phase::Spawn
        | Phase::ValidateSeeds => "preparing",
        _ => phase.label(),
    }
}

fn compiler_coverage_summary(engine: &str, controls: &[String], flavors: &[String]) -> String {
    let engine = crate::engine_label(engine);
    let controls = controls
        .iter()
        .map(|control| {
            if control.chars().any(char::is_control) {
                format!("{control:?}")
            } else {
                crate::harness::shell_quote(control)
            }
        })
        .collect::<Vec<_>>()
        .join(" ");
    if flavors.is_empty() {
        format!("compiler coverage: none ({engine} runs blind; from {controls})")
    } else {
        format!(
            "compiler coverage: {} (supported by {engine}; from {controls})",
            flavors.join(", "),
        )
    }
}

fn summarize(snap: &CampaignSnapshot, verbose: bool) -> String {
    let per_sec = Some(snap.elapsed.as_secs_f64()).filter(|secs| *secs > 0.5);
    let mut parts = Vec::new();
    if let Some(function) = snap.function_progress {
        parts.push(format!(
            "function {}/{} ({}/{} s)",
            function.index + 1,
            function.count,
            function.elapsed.as_secs(),
            function.budget.as_secs(),
        ));
    } else if let Some(budget) = snap.budget {
        parts.push(format!("{}/{} s", snap.elapsed.as_secs(), budget.as_secs()));
    } else {
        parts.push(format!("{} s", snap.elapsed.as_secs()));
    }
    if let Some(left) = snap.replay_left {
        parts.push(format!("{} inputs left", count(left)));
    }
    if let Some(calls) = snap.dispatched {
        parts.push(counted(calls, "call"));
        if let Some(secs) = per_sec {
            parts.push(format!("{} calls/s", rate(calls as f64 / secs)));
        }
    } else {
        parts.push("calls unavailable".to_string());
    }
    parts.push(format!(
        "{} crash{}",
        count(snap.crashes),
        if snap.crashes == 1 { "" } else { "es" },
    ));
    if !verbose {
        return parts.join(" · ");
    }
    if let Some(inputs) = snap.inputs {
        parts.push(format!("{} inputs", count(inputs)));
        if let Some(secs) = per_sec {
            parts.push(format!("{} inputs/s", rate(inputs as f64 / secs)));
        }
    }
    if let Some(execs) = snap.execs {
        parts.push(format!("{} execs", count(execs)));
    }
    if let Some(execs_per_sec) = snap.execs_per_sec {
        parts.push(format!("{} execs/s", rate(execs_per_sec)));
    }
    if let Some(rejected) = snap.rejected.filter(|n| *n > 0) {
        parts.push(format!("{} rejected", count(rejected)));
    }
    if let Some(backtracks) = snap.rejections_total {
        parts.push(format!("{} backtracks", count(backtracks)));
    }
    if matches!(snap.kind, observe::CampaignKind::External)
        && let Some(seen) = snap.seen
    {
        parts.push(format!("{} seen", count(seen)));
    }
    if let Some(selected) = snap.selected {
        parts.push(format!("{} selected", count(selected)));
    }
    parts.join(" · ")
}
