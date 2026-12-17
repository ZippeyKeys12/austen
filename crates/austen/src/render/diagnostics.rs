use std::cell::RefCell;
use std::io::{self, Write};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, Weak};

use super::HumanRenderer;

static RENDERER: Registration = Registration::new();

thread_local! {
    static CACHED_RENDERER: RefCell<CachedRenderer> = const {
        RefCell::new(CachedRenderer { generation: 0, renderer: Weak::new() })
    };
}

struct Registration {
    generation: AtomicU64,
    renderer: Mutex<Weak<HumanRenderer>>,
}

impl Registration {
    const fn new() -> Self {
        Self {
            generation: AtomicU64::new(1),
            renderer: Mutex::new(Weak::new()),
        }
    }

    fn set(&self, renderer: Option<&Arc<HumanRenderer>>) {
        let mut registered = self.renderer.lock().expect("the diagnostic renderer lock");
        *registered = renderer.map_or_else(Weak::new, Arc::downgrade);
        self.generation.fetch_add(1, Ordering::Release);
    }

    fn get(&self, cached: &mut CachedRenderer) -> Option<Arc<HumanRenderer>> {
        if cached.generation != self.generation.load(Ordering::Acquire) {
            let registered = self.renderer.lock().expect("the diagnostic renderer lock");
            cached.renderer = registered.clone();
            cached.generation = self.generation.load(Ordering::Relaxed);
        }
        cached.renderer.upgrade()
    }
}

struct CachedRenderer {
    generation: u64,
    renderer: Weak<HumanRenderer>,
}

pub(super) fn set_renderer(renderer: Option<&Arc<HumanRenderer>>) {
    RENDERER.set(renderer);
}

pub(crate) fn writer() -> DiagnosticWriter<io::Stderr> {
    let renderer = CACHED_RENDERER.with(|cached| RENDERER.get(&mut cached.borrow_mut()));
    DiagnosticWriter::new(renderer, io::stderr())
}

pub(crate) struct DiagnosticWriter<W: Write> {
    renderer: Option<Arc<HumanRenderer>>,
    destination: W,
    bytes: Vec<u8>,
}

impl<W: Write> DiagnosticWriter<W> {
    fn new(renderer: Option<Arc<HumanRenderer>>, destination: W) -> Self {
        Self {
            renderer,
            destination,
            bytes: Vec::new(),
        }
    }

    fn emit(&mut self) -> io::Result<()> {
        if self.bytes.is_empty() {
            return Ok(());
        }
        let mut write = || {
            self.destination.write_all(&self.bytes)?;
            self.destination.flush()
        };
        let result = match &self.renderer {
            Some(renderer) => renderer.with_diagnostic(write),
            None => write(),
        };
        self.bytes.clear();
        result
    }
}

impl<W: Write> Write for DiagnosticWriter<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.bytes.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        self.emit()
    }
}

impl<W: Write> Drop for DiagnosticWriter<W> {
    fn drop(&mut self) {
        let _ = self.emit();
    }
}
