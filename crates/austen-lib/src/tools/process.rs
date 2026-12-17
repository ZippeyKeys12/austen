use std::process::{Child, Command, ExitStatus};
use std::time::{Duration, Instant};

pub const GRACE: Duration = Duration::from_secs(2);

pub const POLL_SLEEP: Duration = Duration::from_millis(5);

#[cfg(unix)]
pub fn configure_campaign_process_group(command: &mut Command) {
    use std::os::unix::process::CommandExt as _;

    command.process_group(0);
}

#[cfg(not(unix))]
pub fn configure_campaign_process_group(_command: &mut Command) {}

pub fn stop_unverified(child: &mut Child) {
    let _ = child.kill();
    let _ = child.wait();
}

#[cfg(unix)]
#[derive(Debug, Clone, Copy)]
pub struct CampaignProcessGroup {
    id: libc::pid_t,
}

#[cfg(unix)]
impl CampaignProcessGroup {
    pub fn of(child: &Child) -> std::io::Result<CampaignProcessGroup> {
        let id = libc::pid_t::try_from(child.id()).map_err(|_| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("child PID {} does not fit pid_t", child.id()),
            )
        })?;
        if id <= 1 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("refusing unsafe campaign process-group id {id}"),
            ));
        }
        let actual = unsafe { libc::getpgid(id) };
        if actual == -1 {
            return Err(std::io::Error::last_os_error());
        }
        if actual != id {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!(
                    "launched child {id} is in process group {actual}, not its required dedicated group"
                ),
            ));
        }
        Ok(CampaignProcessGroup { id })
    }

    fn target(self) -> libc::pid_t {
        self.id
            .checked_neg()
            .expect("a positive process-group id has a negative kill target")
    }

    pub fn signal(self, signal: libc::c_int) -> std::io::Result<()> {
        if unsafe { libc::kill(self.target(), signal) } == 0 {
            return Ok(());
        }
        let source = std::io::Error::last_os_error();
        if source.raw_os_error() == Some(libc::ESRCH) {
            Ok(())
        } else {
            Err(source)
        }
    }

    fn has_members(self) -> std::io::Result<bool> {
        if unsafe { libc::kill(self.target(), 0) } == 0 {
            return Ok(true);
        }
        let source = std::io::Error::last_os_error();
        match source.raw_os_error() {
            Some(libc::ESRCH) => Ok(false),
            Some(libc::EPERM) => Ok(true),
            _ => Err(source),
        }
    }

    fn quiesce(self) -> std::io::Result<()> {
        if !self.has_members()? {
            return Ok(());
        }
        self.signal(libc::SIGKILL)?;
        let deadline = Instant::now().checked_add(GRACE).ok_or_else(|| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "process-group quiescence deadline overflowed the monotonic clock",
            )
        })?;
        loop {
            if !self.has_members()? {
                return Ok(());
            }
            if Instant::now() >= deadline {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::TimedOut,
                    format!(
                        "campaign process group {} remained present after SIGKILL",
                        self.id
                    ),
                ));
            }
            std::thread::sleep(POLL_SLEEP);
        }
    }
}

pub struct CampaignChild {
    child: Child,
    #[cfg(unix)]
    group: CampaignProcessGroup,
}

impl CampaignChild {
    pub fn new(child: Child) -> std::io::Result<CampaignChild> {
        #[cfg(unix)]
        {
            let mut child = child;
            let group = match CampaignProcessGroup::of(&child) {
                Ok(group) => group,
                Err(source) => {
                    stop_unverified(&mut child);
                    return Err(source);
                }
            };
            Ok(CampaignChild { child, group })
        }
        #[cfg(not(unix))]
        {
            Ok(CampaignChild { child })
        }
    }

    pub fn id(&self) -> u32 {
        self.child.id()
    }

    pub fn try_wait(&mut self) -> std::io::Result<Option<ExitStatus>> {
        self.child.try_wait()
    }

    pub fn wait(&mut self) -> std::io::Result<ExitStatus> {
        self.child.wait()
    }

    pub fn kill_and_reap(&mut self) {
        let _ = self.force_terminate();
        let _ = self.child.wait();
    }

    pub fn interrupt(&mut self) -> std::io::Result<()> {
        #[cfg(unix)]
        {
            self.group.signal(libc::SIGINT)
        }
        #[cfg(not(unix))]
        {
            Ok(())
        }
    }

    pub fn force_terminate(&mut self) -> std::io::Result<()> {
        #[cfg(unix)]
        {
            self.group.signal(libc::SIGKILL)
        }
        #[cfg(not(unix))]
        {
            self.child.kill()
        }
    }

    pub fn quiesce_after_exit(&self) -> std::io::Result<()> {
        #[cfg(unix)]
        {
            self.group.quiesce()
        }
        #[cfg(not(unix))]
        {
            Ok(())
        }
    }

    pub fn stop_and_quiesce(&mut self) -> std::io::Result<()> {
        self.force_terminate()?;
        let _ = self.child.wait()?;
        self.quiesce_after_exit()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutputStream {
    Stdout,
    Stderr,
}

impl OutputStream {
    pub const fn name(self) -> &'static str {
        match self {
            OutputStream::Stdout => "stdout",
            OutputStream::Stderr => "stderr",
        }
    }
}

#[derive(Debug)]
pub struct BoundedOutput {
    pub status: ExitStatus,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

#[derive(Debug)]
pub enum BoundedOutputError {
    Spawn(std::io::Error),
    Read(std::io::Error),
    Wait(std::io::Error),
    TooLarge(OutputStream),
    TimedOut,
}

#[cfg(unix)]
pub fn bounded_output(
    command: &mut Command,
    deadline: Instant,
    stream_bytes: usize,
) -> Result<BoundedOutput, BoundedOutputError> {
    use std::process::Stdio;

    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    configure_campaign_process_group(command);
    let mut child = loop {
        match command.spawn() {
            Ok(child) => break child,
            Err(source)
                if source.raw_os_error() == Some(libc::ETXTBSY) && Instant::now() < deadline =>
            {
                std::thread::sleep(POLL_SLEEP);
            }
            Err(source) => return Err(BoundedOutputError::Spawn(source)),
        }
    };
    let group = CampaignProcessGroup::of(&child).ok();
    let mut stdout = child.stdout.take().expect("piped stdout");
    let mut stderr = child.stderr.take().expect("piped stderr");
    let outcome = capture_bounded(&child, &mut stdout, &mut stderr, deadline, stream_bytes);
    let leader_was_reaped = matches!(
        &outcome,
        Err(BoundedOutputError::Wait(source)) if source.raw_os_error() == Some(libc::ECHILD)
    );
    if !leader_was_reaped {
        if let Some(group) = group {
            let _ = group.signal(libc::SIGKILL);
        }
        stop_unverified(&mut child);
    }
    outcome
}

#[cfg(not(unix))]
pub fn bounded_output(
    _command: &mut Command,
    _deadline: Instant,
    _stream_bytes: usize,
) -> Result<BoundedOutput, BoundedOutputError> {
    Err(BoundedOutputError::Spawn(std::io::Error::new(
        std::io::ErrorKind::Unsupported,
        "bounded tool queries are unavailable on this platform",
    )))
}

#[cfg(unix)]
fn capture_bounded(
    child: &Child,
    stdout: &mut std::process::ChildStdout,
    stderr: &mut std::process::ChildStderr,
    deadline: Instant,
    stream_bytes: usize,
) -> Result<BoundedOutput, BoundedOutputError> {
    use std::os::fd::AsRawFd as _;

    for fd in [stdout.as_raw_fd(), stderr.as_raw_fd()] {
        let flags = unsafe { libc::fcntl(fd, libc::F_GETFL) };
        if flags < 0 || unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) } < 0 {
            return Err(BoundedOutputError::Read(std::io::Error::last_os_error()));
        }
    }
    let mut captured = [Vec::new(), Vec::new()];
    let mut ended = [false, false];
    loop {
        let readers: [(&mut dyn std::io::Read, OutputStream); 2] = [
            (&mut *stdout, OutputStream::Stdout),
            (&mut *stderr, OutputStream::Stderr),
        ];
        for (index, (reader, stream)) in readers.into_iter().enumerate() {
            while !ended[index] {
                let mut buffer = [0; 1024];
                match reader.read(&mut buffer) {
                    Ok(0) => ended[index] = true,
                    Ok(count) => {
                        captured[index].extend_from_slice(&buffer[..count]);
                        if captured[index].len() > stream_bytes {
                            return Err(BoundedOutputError::TooLarge(stream));
                        }
                    }
                    Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => break,
                    Err(error) if error.kind() == std::io::ErrorKind::Interrupted => {}
                    Err(error) => return Err(BoundedOutputError::Read(error)),
                }
            }
        }
        if ended == [true, true]
            && let Some(status) = peek_exit(child).map_err(BoundedOutputError::Wait)?
        {
            let [stdout, stderr] = captured;
            return Ok(BoundedOutput {
                status,
                stdout,
                stderr,
            });
        }
        if Instant::now() >= deadline {
            return Err(BoundedOutputError::TimedOut);
        }
        std::thread::sleep(POLL_SLEEP);
    }
}

#[cfg(unix)]
fn peek_exit(child: &Child) -> std::io::Result<Option<ExitStatus>> {
    use std::os::unix::process::ExitStatusExt as _;
    let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
    let result = unsafe {
        libc::waitid(
            libc::P_PID,
            child.id() as libc::id_t,
            &mut info,
            libc::WEXITED | libc::WNOHANG | libc::WNOWAIT,
        )
    };
    if result < 0 {
        return Err(std::io::Error::last_os_error());
    }
    if unsafe { info.si_pid() } == 0 {
        return Ok(None);
    }
    let status = unsafe { info.si_status() };
    let raw = match info.si_code {
        libc::CLD_EXITED => status << 8,
        libc::CLD_KILLED => status,
        libc::CLD_DUMPED => status | 0x80,
        _ => return Err(std::io::Error::other("unexpected probe child status")),
    };
    Ok(Some(ExitStatus::from_raw(raw)))
}
