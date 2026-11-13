//! A test binary's allocator: it counts and measures allocations on the
//! calling thread, and can refuse large requests. Include it with
//! `#[path]` as a module of the binary; it installs itself as the global
//! allocator. tests/it uses it, and the replays' cost bounds
//! (cost.rs beside it) read it.
//!
//! Every block carries the [`Owner`] of the measurement it was allocated
//! in, in a header before it. A measurement counts only its owner's
//! blocks: what it allocates, what it frees of that, and how those grow.
//! Freeing a fixture made outside it, or by another owner, changes
//! nothing it counts, so it cannot hide what it holds behind what it
//! freed.

// Each binary that includes it uses only part of it.
#![allow(dead_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicU64, Ordering};

struct RefusingAllocator;

std::thread_local! {
    static REFUSE_LARGE: Cell<bool> = const { Cell::new(false) };
    pub(crate) static MEASUREMENT: Cell<Option<Measurement>> = const { Cell::new(None) };
}

/// Whose blocks a measurement counts. Each one made is new, so blocks
/// allocated under one are never counted by another. A session of steps
/// measures every step as one owner, which frees in one step what it
/// allocated in another.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Owner(u64);

impl Owner {
    /// The tag of a block allocated outside any measurement.
    const NONE: u64 = 0;

    /// An owner no block has yet.
    pub(crate) fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        Self(NEXT.fetch_add(1, Ordering::Relaxed))
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct AllocationStats {
    // Allocation and reallocation requests, including refused requests.
    pub allocations: usize,
    pub bytes_requested: usize,
    // Peak net live bytes of the owner's blocks, above what they were at
    // scope entry.
    pub peak_live_bytes: usize,
    pub largest_request: usize,
}

#[derive(Clone, Copy)]
pub(crate) struct Measurement {
    owner: u64,
    stats: AllocationStats,
    moving: bool,
    // Signed because a scope can free blocks its owner allocated in an
    // earlier scope.
    live: i128,
}

/// The active measurement's owner, or [`Owner::NONE`].
fn current_owner() -> u64 {
    MEASUREMENT
        .try_with(|cell| cell.get().map_or(Owner::NONE, |m| m.owner))
        .unwrap_or(Owner::NONE)
}

fn record(request: Option<usize>, live_change: i128) {
    // TLS may be unavailable during thread teardown, after the scope ended.
    MEASUREMENT
        .try_with(|cell| {
            if let Some(mut measurement) = cell.get() {
                if let Some(size) = request {
                    let stats = &mut measurement.stats;
                    stats.allocations = stats.allocations.saturating_add(1);
                    stats.bytes_requested = stats.bytes_requested.saturating_add(size);
                    stats.largest_request = stats.largest_request.max(size);
                }
                measurement.live = measurement.live.saturating_add(live_change);
                measurement.stats.peak_live_bytes = measurement
                    .stats
                    .peak_live_bytes
                    .max(usize::try_from(measurement.live.max(0)).unwrap_or(usize::MAX));
                cell.set(Some(measurement));
            }
        })
        .unwrap_or(());
}

fn refuses(size: usize) -> bool {
    size >= 1024 && REFUSE_LARGE.try_with(Cell::get).unwrap_or(false)
}

/// Where the block the caller sees starts in the system's block, whose
/// last eight bytes before it hold the owner's tag; and the system
/// block's layout for `size` bytes. The offset is a multiple of the
/// caller's alignment, so the caller's block keeps it.
fn framed(layout: Layout, size: usize) -> (usize, Layout) {
    let offset = layout.align().max(size_of::<u64>());
    let framed = Layout::from_size_align(size + offset, offset).expect("a block's layout");
    (offset, framed)
}

/// The tag in the header before the caller's block at `ptr`.
///
/// # Safety
///
/// `ptr` is a block this allocator handed out.
unsafe fn tag_of(ptr: *mut u8) -> *mut u64 {
    // SAFETY: every block handed out has its tag in the eight bytes before
    // it, aligned to eight (`framed`).
    unsafe { ptr.sub(size_of::<u64>()).cast::<u64>() }
}

// SAFETY: Accepted requests and all deallocations use System with the
// framed layout of the original request. Refused requests return null, as
// the allocator contract permits. The block handed out lies inside the
// system block, at an offset that keeps its alignment.
unsafe impl GlobalAlloc for RefusingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record(Some(layout.size()), 0);
        if refuses(layout.size()) {
            return std::ptr::null_mut();
        }
        let (offset, framed) = framed(layout, layout.size());
        // SAFETY: the framed layout is nonzero and valid.
        let base = unsafe { System.alloc(framed) };
        if base.is_null() {
            return base;
        }
        let owner = current_owner();
        // SAFETY: the offset is within the system block, past its tag.
        let ptr = unsafe { base.add(offset) };
        // SAFETY: the tag lies in the header of the block just allocated.
        unsafe { tag_of(ptr).write(owner) };
        if owner != Owner::NONE {
            record(None, layout.size() as i128);
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: ptr is a live block of this allocator.
        let owner = unsafe { tag_of(ptr).read() };
        if owner != Owner::NONE && owner == current_owner() {
            record(None, -(layout.size() as i128));
        }
        let (offset, framed) = framed(layout, layout.size());
        // SAFETY: ptr lies `offset` into the system block allocated with
        // `framed`.
        unsafe { System.dealloc(ptr.sub(offset), framed) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        record(Some(size), 0);
        if refuses(size) {
            return std::ptr::null_mut();
        }
        // SAFETY: ptr is a live block of this allocator.
        let was = unsafe { tag_of(ptr).read() };
        let (offset, framed) = framed(layout, layout.size());
        // SAFETY: the caller guarantees a live allocation, matching layout
        // and valid new size; the system block is `offset` before it, with
        // the framed layout, and grows to the framed new size.
        let base = unsafe { System.realloc(ptr.sub(offset), framed, size + offset) };
        if base.is_null() {
            return base;
        }
        // SAFETY: the offset is within the system block, past its tag.
        let next = unsafe { base.add(offset) };
        let owner = current_owner();
        // Outside a measurement the block keeps its owner. Inside one, a
        // block it owns grows or shrinks by the difference, and any other
        // block moves into storage it asked for, which it now owns whole.
        if owner != Owner::NONE {
            // A moving reallocation can hold both blocks at once. Count
            // that conservative peak before releasing the old allocation.
            if MEASUREMENT.with(|cell| cell.get().is_some_and(|m| m.moving)) {
                record(None, size as i128);
                if was == owner {
                    record(None, -(layout.size() as i128));
                }
            } else {
                let change = if was == owner {
                    size as i128 - layout.size() as i128
                } else {
                    size as i128
                };
                record(None, change);
            }
            // SAFETY: the tag lies in the header of the block just moved.
            unsafe { tag_of(next).write(owner) };
        }
        next
    }
}

#[global_allocator]
static ALLOCATOR: RefusingAllocator = RefusingAllocator;

pub(crate) fn refusing_large<T>(write: impl FnOnce() -> T) -> T {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            REFUSE_LARGE.set(false);
        }
    }
    REFUSE_LARGE.set(true);
    let _reset = Reset;
    write()
}

// Build fixtures before calling. Only allocator events on this thread count.
// Reallocation requests count their full new size; live bytes change only on
// success. Freeing fixture storage changes nothing it counts.
pub(crate) fn measuring<T>(operation: impl FnOnce() -> T) -> (T, AllocationStats) {
    let (result, measurement) = measure(Owner::new(), operation);
    let stats = measurement.stats;
    assert!(
        stats.allocations < usize::MAX
            && stats.bytes_requested < usize::MAX
            && stats.peak_live_bytes < usize::MAX
            && stats.largest_request < usize::MAX
            && measurement.live > i128::MIN,
        "allocation measurement saturated"
    );
    (result, stats)
}

/// As [`measuring`], for `owner`: blocks it allocated in earlier scopes
/// count when this one frees them. Also gives the bytes `operation` left
/// allocated of `owner`'s, below zero when it freed more of them than it
/// allocated.
pub(crate) fn measuring_as<T>(
    owner: Owner,
    operation: impl FnOnce() -> T,
) -> (T, AllocationStats, i128) {
    let (result, measurement) = measure(owner, operation);
    (result, measurement.stats, measurement.live)
}

/// Measures an owner's step with a conservative peak that includes both
/// old and new storage during each successful reallocation.
pub(crate) fn measuring_moving_as<T>(
    owner: Owner,
    operation: impl FnOnce() -> T,
) -> (T, AllocationStats, i128) {
    measuring_as(owner, || {
        MEASUREMENT.with(|cell| {
            let mut measurement = cell.get().expect("active allocation measurement");
            measurement.moving = true;
            cell.set(Some(measurement));
        });
        operation()
    })
}

/// Live bytes added in the current measurement, including frees of the
/// same owner's earlier blocks. A refund callback can inspect this before
/// returning payment, when an end-of-step balance would be too late.
pub(crate) fn live_now() -> i128 {
    MEASUREMENT.with(|cell| cell.get().expect("active allocation measurement").live)
}

/// Runs `f` and counts the allocations and reallocations it makes on this
/// thread.
pub(crate) fn allocations<T>(f: impl FnOnce() -> T) -> (T, usize) {
    let (value, stats) = measuring(f);
    (value, stats.allocations)
}

/// Runs `operation` and returns the bytes it left allocated on this
/// thread: what it allocated less what it freed of that.
pub(crate) fn left_allocated<T>(operation: impl FnOnce() -> T) -> (T, i128) {
    let (result, measurement) = measure(Owner::new(), operation);
    (result, measurement.live)
}

/// Runs `f` with this thread's measurement, if any, set aside: what `f`
/// allocates and frees is not counted.
pub(crate) fn unmeasured<T>(f: impl FnOnce() -> T) -> T {
    struct Restore(Option<Measurement>);
    impl Drop for Restore {
        fn drop(&mut self) {
            MEASUREMENT.set(self.0.take());
        }
    }
    let _restore = Restore(MEASUREMENT.take());
    f()
}

fn measure<T>(owner: Owner, operation: impl FnOnce() -> T) -> (T, Measurement) {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            MEASUREMENT.set(None);
        }
    }
    MEASUREMENT.with(|cell| {
        assert!(cell.get().is_none(), "nested allocation measurement");
        cell.set(Some(Measurement {
            owner: owner.0,
            stats: AllocationStats::default(),
            moving: false,
            live: 0,
        }));
    });
    let _reset = Reset;
    let result = operation();
    let measurement = MEASUREMENT.take().expect("active allocation measurement");
    (result, measurement)
}
