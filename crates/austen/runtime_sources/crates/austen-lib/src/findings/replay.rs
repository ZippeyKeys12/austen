use std::collections::BTreeMap;
use std::io::Write as _;
use std::num::NonZeroUsize;
use std::panic::AssertUnwindSafe;
use std::path::{Path, PathBuf};
use std::process::{ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, PoisonError, mpsc};

use crate::wire::{
    COVER_ENV, CoverPage, INCOMING_ENV, INPUT_TIMEOUT, ORACLE_STATUS_ENV, OracleStatus, TALLY_ENV,
    Tally, standalone_command, wait_within,
};

use super::{FindingsError, Verdict};

pub struct Replay<'a> {
    pub harness: &'a Path,
    pub env: &'a [(String, String)],
    pub tally: &'a Path,
    pub cover: Option<&'a Path>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Measured {
    pub verdict: Verdict,
    pub cover: Option<CoverPage>,
    pub post: bool,
}

impl Replay<'_> {
    pub fn classify(&self, bytes: &[u8]) -> Result<Verdict, FindingsError> {
        Ok(self.measure(bytes)?.verdict)
    }

    pub fn measure(&self, bytes: &[u8]) -> Result<Measured, FindingsError> {
        Tally::stage(self.tally).map_err(|source| FindingsError::Io {
            path: self.tally.to_path_buf(),
            source,
        })?;
        let oracle_status_path = oracle_status_page(self.tally);
        OracleStatus::stage(&oracle_status_path).map_err(|source| FindingsError::Io {
            path: oracle_status_path.clone(),
            source,
        })?;
        if let Some(path) = self.cover {
            let _ = std::fs::remove_file(path);
        }

        let mut command = standalone_command(self.harness);
        command.envs(self.env.iter().map(|(k, v)| (k.as_str(), v.as_str())));
        command
            .env_remove(INCOMING_ENV)
            .env_remove(COVER_ENV)
            .env(TALLY_ENV, self.tally)
            .env(ORACLE_STATUS_ENV, &oracle_status_path)
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        crate::tools::process::configure_campaign_process_group(&mut command);
        if let Some(path) = self.cover {
            command.env(COVER_ENV, path);
        }

        let mut child = command.spawn().map_err(|source| FindingsError::Spawn {
            program: self.harness.display().to_string(),
            source,
        })?;
        if let Some(mut stdin) = child.stdin.take() {
            let bytes = bytes.to_vec();
            if let Err(source) = std::thread::Builder::new().spawn(move || {
                let _ = stdin.write_all(&bytes);
            }) {
                crate::tools::process::stop_unverified(&mut child);
                return Err(FindingsError::Spawn {
                    program: self.harness.display().to_string(),
                    source,
                });
            }
        }

        match wait_within(child, INPUT_TIMEOUT) {
            Some(Ok(status)) => {
                let tally = Tally::read(self.tally);
                let verdict = account_for_oracle(
                    verdict_of(status, tally),
                    OracleStatus::read(&oracle_status_path),
                );
                let post = verdict == Verdict::Crash && tally.is_some_and(|t| t.post_failed > 0);
                Ok(Measured {
                    verdict,
                    cover: self.cover.and_then(CoverPage::read),
                    post,
                })
            }
            Some(Err(source)) => Err(FindingsError::Spawn {
                program: self.harness.display().to_string(),
                source,
            }),
            None => Ok(Measured {
                verdict: Verdict::Timeout,
                cover: None,
                post: false,
            }),
        }
    }
}

fn replay_jobs() -> NonZeroUsize {
    std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN)
}

const IN_FLIGHT_PER_JOB: usize = 8;

fn oracle_status_page(tally: &Path) -> PathBuf {
    tally.with_extension("oracle-status")
}

fn worker_scratch(tally: &Path) -> std::io::Result<tempfile::TempDir> {
    let mut builder = tempfile::Builder::new();
    builder.prefix(".austen-replay-");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        builder.permissions(std::fs::Permissions::from_mode(0o700));
    }
    builder.tempdir_in(tally.parent().unwrap_or(Path::new(".")))
}

struct Dispatch<'a, T> {
    tx: mpsc::Sender<T>,
    stopped: &'a AtomicBool,
}

impl<T> Drop for Dispatch<'_, T> {
    fn drop(&mut self) {
        self.stopped.store(true, Ordering::Release);
    }
}

fn next_work<T>(rx: &Mutex<mpsc::Receiver<T>>, stopped: &AtomicBool) -> Option<T> {
    let item = rx
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .recv()
        .ok()?;
    (!stopped.load(Ordering::Acquire)).then_some(item)
}

type Done<T> = (
    usize,
    T,
    std::thread::Result<Result<Measured, FindingsError>>,
);

fn needs_serial_check(result: &Result<Measured, FindingsError>) -> bool {
    matches!(
        result,
        Err(_)
            | Ok(Measured {
                verdict: Verdict::Timeout | Verdict::HarnessError,
                ..
            })
    )
}

impl Replay<'_> {
    pub fn measure_each<T: Send, E>(
        &self,
        items: impl Iterator<Item = Result<T, E>>,
        bytes: impl Fn(&T) -> &[u8] + Sync,
        fold: impl FnMut(T, Result<Measured, FindingsError>) -> Result<(), E>,
    ) -> Result<(), E> {
        self.measure_each_on(replay_jobs(), items, bytes, fold)
    }

    fn measure_serial<T, E>(
        &self,
        items: impl Iterator<Item = Result<T, E>>,
        bytes: impl Fn(&T) -> &[u8],
        mut fold: impl FnMut(T, Result<Measured, FindingsError>) -> Result<(), E>,
    ) -> Result<(), E> {
        for item in items {
            let item = item?;
            let measured = self.measure(bytes(&item));
            fold(item, measured)?;
        }
        Ok(())
    }

    pub(super) fn measure_each_on<T: Send, E>(
        &self,
        jobs: NonZeroUsize,
        items: impl Iterator<Item = Result<T, E>>,
        bytes: impl Fn(&T) -> &[u8] + Sync,
        mut fold: impl FnMut(T, Result<Measured, FindingsError>) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut items = items.fuse().peekable();
        let mut prefix = Vec::new();
        while prefix.len() < jobs.get() && matches!(items.peek(), Some(Ok(_))) {
            prefix.push(items.next().expect("peeked an item"));
        }
        let jobs = prefix.len();
        let mut items = prefix.into_iter().chain(items);
        if jobs < 2 {
            return self.measure_serial(items, bytes, fold);
        }
        let Ok(scratch) = worker_scratch(self.tally) else {
            return self.measure_serial(items, bytes, fold);
        };
        let pages: Vec<_> = (0..jobs)
            .map(|id| {
                if id == 0 {
                    (self.tally.to_owned(), self.cover.map(Path::to_owned))
                } else {
                    (
                        scratch.path().join(format!("tally-{id}")),
                        self.cover
                            .map(|_| scratch.path().join(format!("coverage-{id}"))),
                    )
                }
            })
            .collect();
        let window = jobs * IN_FLIGHT_PER_JOB;
        let (work_tx, work_rx) = mpsc::channel::<(usize, T)>();
        let work_rx = Mutex::new(work_rx);
        let cancelled = AtomicBool::new(false);
        let (done_tx, done_rx) = mpsc::channel::<Done<T>>();
        let mut stopped = None;
        let mut deferred = Vec::new();
        std::thread::scope(|scope| {
            let dispatch = Dispatch {
                tx: work_tx,
                stopped: &cancelled,
            };
            for (tally, cover) in &pages {
                let worker = Replay {
                    harness: self.harness,
                    env: self.env,
                    tally,
                    cover: cover.as_deref(),
                };
                let (work_rx, done_tx, bytes) = (&work_rx, done_tx.clone(), &bytes);
                let cancelled = &cancelled;
                let started = std::thread::Builder::new().spawn_scoped(scope, move || {
                    while let Some((index, item)) = next_work(work_rx, cancelled) {
                        let measured = std::panic::catch_unwind(AssertUnwindSafe(|| {
                            worker.measure(bytes(&item))
                        }));
                        if done_tx.send((index, item, measured)).is_err() {
                            break;
                        }
                    }
                });
                if started.is_err() {
                    return Ok(());
                }
            }
            drop(done_tx);

            let mut ready = BTreeMap::new();
            let (mut sent, mut received) = (0, 0);
            loop {
                while deferred.is_empty() && stopped.is_none() && sent - received < window {
                    match items.next() {
                        Some(Ok(item)) => {
                            dispatch
                                .tx
                                .send((sent, item))
                                .expect("the workers outlive the work queue");
                            sent += 1;
                        }
                        Some(Err(error)) => stopped = Some(error),
                        None => break,
                    }
                }
                if received == sent {
                    return Ok(());
                }
                let (item, measured) = loop {
                    if let Some(done) = ready.remove(&received) {
                        break done;
                    }
                    let (index, item, measured) =
                        done_rx.recv().expect("a worker answers every queued input");
                    ready.insert(index, (item, measured));
                };
                received += 1;
                if !deferred.is_empty() || measured.as_ref().is_ok_and(needs_serial_check) {
                    deferred.push((item, measured));
                } else {
                    fold(
                        item,
                        measured.unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
                    )?;
                }
            }
        })?;
        for (item, measured) in deferred {
            let mut measured = measured.unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            if needs_serial_check(&measured) {
                measured = self.measure(bytes(&item));
            }
            fold(item, measured)?;
        }
        if let Some(error) = stopped {
            return Err(error);
        }
        self.measure_serial(items, bytes, fold)
    }
}

fn account_for_oracle(verdict: Verdict, status: Option<OracleStatus>) -> Verdict {
    match status {
        Some(status)
            if status.pre_unsupported > 0
                || status.pre_internal_error > 0
                || status.post_unsupported > 0 =>
        {
            Verdict::HarnessError
        }
        None if verdict == Verdict::NoSuchFunction => verdict,
        Some(status)
            if !matches!(
                verdict,
                Verdict::NoSuchFunction | Verdict::HarnessError | Verdict::Timeout
            ) && status.observed() == 1 =>
        {
            verdict
        }
        _ if matches!(verdict, Verdict::HarnessError | Verdict::Timeout) => verdict,
        _ => Verdict::HarnessError,
    }
}

#[cfg(unix)]
fn killed_by_signal(status: ExitStatus) -> bool {
    use std::os::unix::process::ExitStatusExt;
    status.signal().is_some()
}

#[cfg(not(unix))]
fn killed_by_signal(_status: ExitStatus) -> bool {
    false
}

fn verdict_of(status: ExitStatus, tally: Option<Tally>) -> Verdict {
    if killed_by_signal(status) {
        return Verdict::Crash;
    }
    if !status.success() {
        return Verdict::HarnessError;
    }
    match tally {
        Some(t) if t.dispatched > 0 => Verdict::Survived,
        Some(t) if t.selected > 0 => Verdict::NotDispatched,
        Some(t) if t.seen > 0 => Verdict::NoSuchFunction,
        Some(_) => Verdict::HarnessError,
        None => Verdict::HarnessError,
    }
}
