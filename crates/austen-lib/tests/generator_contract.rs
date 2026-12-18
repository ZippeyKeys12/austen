use std::{collections::VecDeque, time::Instant};

use austen_lib::observe::Cancel;
use austen_lib::wire::{AustenInput, Trust};
use austen_lib::{GenerateCx, GeneratePoll, Generator, GeneratorError, Rejections, StopReason};

#[derive(Clone)]
enum FinishResult {
    Ok,
    Error(GeneratorError),
}

struct FakeGenerator {
    polls: VecDeque<Result<GeneratePoll, GeneratorError>>,
    trust: Trust,
    replay_remaining: Option<usize>,
    rejections: Rejections,
    finish_result: FinishResult,
    finish_calls: usize,
    cleanup_runs: usize,
    first_stop: Option<StopReason>,
    saw_cancelled: bool,
    saw_wake_at: Option<Instant>,
}

impl FakeGenerator {
    fn scripted(polls: impl IntoIterator<Item = Result<GeneratePoll, GeneratorError>>) -> Self {
        Self {
            polls: polls.into_iter().collect(),
            trust: Trust::Checked,
            replay_remaining: None,
            rejections: Rejections::default(),
            finish_result: FinishResult::Ok,
            finish_calls: 0,
            cleanup_runs: 0,
            first_stop: None,
            saw_cancelled: false,
            saw_wake_at: None,
        }
    }
}

impl Generator for FakeGenerator {
    fn name(&self) -> &'static str {
        "fake"
    }

    fn poll_next(&mut self, cx: GenerateCx<'_>) -> Result<GeneratePoll, GeneratorError> {
        self.saw_cancelled = cx.cancel().is_cancelled();
        self.saw_wake_at = Some(cx.wake_at());
        self.polls
            .pop_front()
            .unwrap_or(Ok(GeneratePoll::Exhausted))
    }

    fn trust(&self) -> Trust {
        self.trust
    }

    fn rejections(&self) -> Rejections {
        self.rejections.clone()
    }

    fn replay_remaining(&self) -> Option<usize> {
        self.replay_remaining
    }

    fn finish(&mut self, reason: StopReason) -> Result<(), GeneratorError> {
        self.finish_calls += 1;
        if self.first_stop.is_none() {
            self.first_stop = Some(reason);
            self.cleanup_runs += 1;
        }
        match &self.finish_result {
            FinishResult::Ok => Ok(()),
            FinishResult::Error(error) => Err(error.clone()),
        }
    }
}

fn poll(generator: &mut dyn Generator) -> Result<GeneratePoll, GeneratorError> {
    let cancel = Cancel::never();
    generator.poll_next(GenerateCx::new(&cancel, Instant::now(), false))
}

#[test]
fn generator_is_object_safe_and_preserves_every_nonfatal_poll_outcome() {
    let input = AustenInput::from_bytes([0, 1, 2, 3]);
    let expected = input.clone();
    let mut scripted = FakeGenerator::scripted([
        Ok(GeneratePoll::Input(input)),
        Ok(GeneratePoll::Rejected("fake-rejection")),
        Ok(GeneratePoll::Pending),
        Ok(GeneratePoll::Exhausted),
    ]);
    scripted.rejections = Rejections::from_pairs([("fake-rejection", 1)]);
    let mut generator: Box<dyn Generator> = Box::new(scripted);

    assert_eq!(generator.name(), "fake");
    assert_eq!(poll(&mut *generator), Ok(GeneratePoll::Input(expected)));
    assert_eq!(
        poll(&mut *generator),
        Ok(GeneratePoll::Rejected("fake-rejection"))
    );
    assert_eq!(poll(&mut *generator), Ok(GeneratePoll::Pending));
    assert_eq!(poll(&mut *generator), Ok(GeneratePoll::Exhausted));
    assert_eq!(generator.rejections().nonzero(), [("fake-rejection", 1)]);
}

#[test]
fn fatal_error_is_not_collapsed_into_an_ordinary_rejection() {
    let fatal = GeneratorError::Tool("generator transport failed".into());
    let mut generator = FakeGenerator::scripted([Err(fatal.clone())]);

    assert_eq!(poll(&mut generator), Err(fatal));
}

#[test]
fn generate_context_exposes_the_exact_wake_and_live_cancel_state() {
    let cancel = Cancel::new();
    let wake_at = Instant::now();
    let mut generator = FakeGenerator::scripted([Ok(GeneratePoll::Pending)]);

    cancel.request();
    assert_eq!(
        generator.poll_next(GenerateCx::new(&cancel, wake_at, true)),
        Ok(GeneratePoll::Pending)
    );
    assert!(generator.saw_cancelled);
    assert_eq!(generator.saw_wake_at, Some(wake_at));

    let cx = GenerateCx::new(&cancel, wake_at, true);
    assert!(cx.cancel().is_cancelled());
    assert_eq!(cx.wake_at(), wake_at);
    assert!(cx.is_replay());
}

#[test]
fn trust_replay_budget_and_rejection_tally_belong_to_the_generator() {
    let mut generator = FakeGenerator::scripted([]);
    generator.trust = Trust::Producer;
    generator.replay_remaining = Some(7);
    generator.rejections = Rejections::from_pairs([("oversized-output", 2), ("unused", 0)]);

    assert_eq!(generator.trust(), Trust::Producer);
    assert_eq!(generator.replay_remaining(), Some(7));
    assert_eq!(generator.rejections().nonzero(), [("oversized-output", 2)]);
    assert_eq!(generator.rejections().total(), 2);
}

#[test]
fn finish_is_explicit_and_can_be_idempotent_on_success_or_failure() {
    let mut successful = FakeGenerator::scripted([]);
    assert_eq!(successful.finish(StopReason::Budget), Ok(()));
    assert_eq!(successful.finish(StopReason::Cancelled), Ok(()));
    assert_eq!(successful.first_stop, Some(StopReason::Budget));
    assert_eq!(successful.finish_calls, 2);
    assert_eq!(successful.cleanup_runs, 1);

    let cleanup_error = GeneratorError::Tool("generator reap failed".into());
    let mut failing = FakeGenerator::scripted([]);
    failing.finish_result = FinishResult::Error(cleanup_error.clone());
    assert_eq!(
        failing.finish(StopReason::Failure),
        Err(cleanup_error.clone())
    );
    assert_eq!(failing.finish(StopReason::Failure), Err(cleanup_error));
    assert_eq!(failing.first_stop, Some(StopReason::Failure));
    assert_eq!(failing.finish_calls, 2);
    assert_eq!(failing.cleanup_runs, 1);
}

#[test]
fn function_windows_supply_a_position_without_overriding_entropy_replay() {
    let cancel = Cancel::never();
    let now = Instant::now();
    let live = GenerateCx::new(&cancel, now, false).with_function_position(Some(2));
    assert_eq!(live.function_position(), Some(2));
    assert_eq!(
        GenerateCx::new(&cancel, now, false).function_position(),
        None
    );
    let replay = GenerateCx::new(&cancel, now, true).with_function_position(Some(2));
    assert_eq!(replay.function_position(), None);
}
