use std::sync::mpsc::{self, RecvTimeoutError, Sender};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

pub(super) struct Ticker {
    control: Sender<Control>,
    worker: Option<JoinHandle<()>>,
}

enum Control {
    Wake,
    Park,
    Stop,
}

impl Ticker {
    pub(super) fn new(interval: Duration, mut tick: impl FnMut() -> bool + Send + 'static) -> Self {
        let (control, receiver) = mpsc::channel();
        let worker = thread::Builder::new()
            .name("austen-progress".into())
            .spawn(move || {
                let mut active = false;
                let mut next = Instant::now();
                loop {
                    let event = if active {
                        receiver.recv_timeout(next.saturating_duration_since(Instant::now()))
                    } else {
                        receiver.recv().map_err(|_| RecvTimeoutError::Disconnected)
                    };
                    match event {
                        Ok(Control::Wake) => {
                            if !active {
                                next = Instant::now() + interval;
                                active = true;
                            }
                        }
                        Ok(Control::Park) => active = false,
                        Ok(Control::Stop) | Err(RecvTimeoutError::Disconnected) => break,
                        Err(RecvTimeoutError::Timeout) => {
                            active = tick();
                            next = Instant::now() + interval;
                        }
                    }
                }
            })
            .expect("start the progress ticker");
        Self {
            control,
            worker: Some(worker),
        }
    }

    pub(super) fn wake(&self) {
        let _ = self.control.send(Control::Wake);
    }

    pub(super) fn park(&self) {
        let _ = self.control.send(Control::Park);
    }
}

impl Drop for Ticker {
    fn drop(&mut self) {
        let _ = self.control.send(Control::Stop);
        if let Some(worker) = self.worker.take() {
            let _ = worker.join();
        }
    }
}
