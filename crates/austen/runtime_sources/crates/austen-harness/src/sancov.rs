use std::sync::atomic::{AtomicU8, Ordering::Relaxed};
use std::sync::{Mutex, PoisonError};

use libafl_targets::{EDGES_MAP_ALLOCATED_SIZE, EDGES_MAP_PTR, MAX_EDGES_FOUND};

struct Ranges<T>(Mutex<Vec<(usize, usize, T)>>);

impl<T: Copy> Ranges<T> {
    const fn new() -> Self {
        Ranges(Mutex::new(Vec::new()))
    }

    fn admit(&self, start: usize, stop: usize, value: T) -> Option<T> {
        let mut seen = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(&(.., earlier)) = seen.iter().find(|&&(s, e, _)| (s, e) == (start, stop)) {
            return Some(earlier);
        }
        seen.push((start, stop, value));
        None
    }

    fn bytes(&self) -> usize {
        let seen = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        seen.iter().map(|(start, stop, _)| stop - start).sum()
    }
}

static GUARD_RANGES: Ranges<usize> = Ranges::new();
static PC_TABLE_RANGES: Ranges<()> = Ranges::new();

const PC_ENTRY_WORDS: usize = 2;

unsafe fn register_guards(
    seen: &Ranges<usize>,
    next: &mut usize,
    map_len: usize,
    mut start: *mut u32,
    stop: *mut u32,
) {
    if start == stop {
        return;
    }
    let earlier = seen.admit(start.addr(), stop.addr(), *next);
    let mut number = earlier.unwrap_or(*next);
    while start < stop {
        unsafe {
            start.write(number as u32);
            start = start.add(1);
        }
        number = number.wrapping_add(1) % map_len;
    }
    if earlier.is_none() {
        *next = number;
    }
}

fn register_pc_table(seen: &Ranges<()>, start: *const usize, stop: *const usize) {
    let bytes = stop
        .addr()
        .checked_sub(start.addr())
        .expect("invalid sanitizer coverage PC table bounds");
    assert!(
        start.is_aligned() && stop.is_aligned(),
        "unaligned sanitizer coverage PC table"
    );
    assert!(
        bytes.is_multiple_of(PC_ENTRY_WORDS * size_of::<usize>()),
        "incomplete sanitizer coverage PC entry"
    );
    if bytes > 0 {
        seen.admit(start.addr(), stop.addr(), ());
    }
}

fn sites(seen: &Ranges<()>) -> usize {
    seen.bytes() / (PC_ENTRY_WORDS * size_of::<usize>())
}

pub(super) fn pc_table_sites() -> Option<u64> {
    let sites = sites(&PC_TABLE_RANGES);
    (sites > 0).then_some(sites as u64)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn __sanitizer_cov_trace_pc_guard_init(start: *mut u32, stop: *mut u32) {
    let next = &raw mut MAX_EDGES_FOUND;
    unsafe {
        register_guards(
            &GUARD_RANGES,
            &mut *next,
            EDGES_MAP_ALLOCATED_SIZE,
            start,
            stop,
        );
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn __sanitizer_cov_trace_pc_guard(guard: *const u32) {
    let counter = unsafe { AtomicU8::from_ptr(EDGES_MAP_PTR.add(*guard as usize)) };
    #[allow(deprecated)]
    let _ = counter.fetch_update(Relaxed, Relaxed, |hits| hits.checked_add(1));
}

#[unsafe(no_mangle)]
unsafe extern "C" fn __sanitizer_cov_pcs_init(start: *const usize, stop: *const usize) {
    register_pc_table(&PC_TABLE_RANGES, start, stop);
}
