//! What every Fictionet benchmark shares.
//!
//! A benchmark is a [divan] benchmark. This crate adds four things to it:
//!
//! - divan's [`AllocProfiler`](divan::AllocProfiler) as the global
//!   allocator, so divan reports allocations per call next to the time;
//! - a check that a steady-state operation allocates nothing:
//!   [`Bench::steady_state`] makes the benchmark fail, as a test under
//!   `cargo test --benches` too, when a call after the first allocates;
//! - the instructions per call, counted in process around a loop of calls
//!   and printed in a table after divan's. Instruction counts change little
//!   from run to run and from machine load, so they are the number to
//!   compare between two versions. On Linux the count is this thread's
//!   user-space instructions, from `perf_event_open`. On Apple silicon it is
//!   the whole process's instructions, user and kernel, from
//!   `proc_pid_rusage`, which needs no rights; it reads a little higher.
//!   Elsewhere, or where the kernel refuses the counter, the table says so
//!   and the benchmarks still run;
//! - beside each instruction count, the cycles of the same calls, and on
//!   AMD Zen 3 and later the loads that waited on a store they could not
//!   forward from (`ls_bad_status2.stli_other`). Instructions do not show
//!   time spent waiting: copying a large value and reading it back soon
//!   after costs few instructions and many cycles. A change that saves
//!   instructions has made the work faster only if the cycles fall too.
//!   Cycles grow with machine load, so compare them on an idle core;
//! - throughput: [`Bench::bytes`] and [`Bench::items`] give divan a counter,
//!   so it shows bytes or items per second.
//!
//! [`Counter`] is the counter itself, for a benchmark that counts parts of
//! one call apart (each layer of a stack, say); it reads [`Counts`].
//! [`Pooled`] is the buffer a benchmark's world hands its engines: it is
//! recycled when its last handle goes, so a warm world allocates nothing.
//!
//! # Adding a benchmark
//!
//! In the crate's `Cargo.toml`:
//!
//! ```toml
//! [dev-dependencies]
//! divan = "0.1"
//! fictionet-bench-support = { path = "../../bench-support" }
//!
//! [[bench]]
//! name = "parse"
//! harness = false
//! ```
//!
//! (divan's macros name the `divan` crate, so the benchmark's crate lists it
//! too.) In `benches/parse.rs`, one function per workload, its sizes or
//! cases as divan `args` (or `consts`, for sizes that are types):
//!
//! ```no_run
//! use divan::Bencher;
//! use fictionet_bench_support::Bench;
//!
//! fn main() {
//!     fictionet_bench_support::main();
//! }
//!
//! #[divan::bench(args = [64, 1460, 16384])]
//! fn sum(bencher: Bencher, size: usize) {
//!     let bytes = vec![1u8; size];
//!     // Check the work once before timing it.
//!     assert_eq!(bytes.iter().map(|&b| u64::from(b)).sum::<u64>(), size as u64);
//!     Bench::new(bencher)
//!         .case(size)
//!         .bytes(size)
//!         .run(|| divan::black_box(&bytes).iter().map(|&b| u64::from(b)).sum::<u64>());
//! }
//! ```
//!
//! The closure is one call: it should do a whole operation and give back a
//! value that depends on the work (a count, a sum, the bytes delivered), so
//! that the optimizer cannot drop it. Check that value, before timing or
//! after with the number of calls [`Bench::run`] returns, so that the
//! benchmark cannot time an empty loop. State that lasts across calls (a
//! buffer, an engine) lives outside the closure; an input each call must
//! have fresh comes from [`Bench::run_with`].
//!
//! An operation of a few dozen instructions is as small as the call around
//! it. Run a loop of them in one call and give `items` the loop's length.
//! Put that loop in a function that takes the state as `&mut` arguments,
//! not in the closure itself: state reached through a closure's captures
//! may alias whatever `black_box` sees, so the compiler reloads it around
//! every `black_box`, and the count grows by tens of instructions per
//! operation (`engines/tls-shape/benches/records.rs` does this).
//!
//! A per-packet or per-record operation on state built beforehand should
//! allocate nothing: its buffers come from the constructor. Mark its
//! benchmark with [`Bench::steady_state`]. The first call may still
//! allocate (a buffer filled on first use); every later call must not.
//!
//! Run them with `cargo bench -p <crate> --bench parse`; divan's arguments
//! follow `--`, such as a name filter. `cargo test --benches` runs each
//! once, as a test, without counting instructions.

use std::fmt::Display;
use std::hint::black_box;
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, Instant};

use divan::Bencher;
use divan::counter::{BytesCount, ItemsCount};

#[global_allocator]
static ALLOCATOR: divan::AllocProfiler<allocations::Counting> =
    divan::AllocProfiler::new(allocations::Counting);

/// Runs the benchmarks of this executable, then prints the instruction
/// table.
pub fn main() {
    divan::main();
    let rows = ROWS.lock().unwrap_or_else(PoisonError::into_inner);
    if rows.is_empty() || testing() {
        return;
    }
    println!();
    match Counter::open() {
        None => println!("Instructions per call: no counter here."),
        Some(_) => println!(
            "Instructions, cycles and store-forwarding failures per call ({}; - where not counted):",
            Counter::WHAT
        ),
    }
    let width = rows.iter().map(|row| row.name.len()).max().unwrap_or(0);
    println!(
        "  {:width$}  {:>14}  {:>14}  {:>10}  instructions per unit",
        "", "instructions", "cycles", "stlf"
    );
    for row in rows.iter() {
        let Some(per_call) = row.per_call else {
            println!("  {:width$}  not counted", row.name);
            continue;
        };
        let column = |count: Option<f64>, width: usize| {
            count.map_or_else(|| format!("{:>width$}", "-"), |c| format!("{c:>width$.1}"))
        };
        print!(
            "  {:width$}  {:>14.1}  {}  {}",
            row.name,
            per_call.instructions,
            column(per_call.cycles, 14),
            column(per_call.store_forward_failures, 10),
        );
        match row.unit {
            Some((unit, count)) if count > 0 => {
                println!(
                    "  {:>10.3} per {unit}",
                    per_call.instructions / as_float(count)
                );
            }
            _ => println!(),
        }
    }
}

/// A count as a float for a ratio. Counts here stay far below 2^52, where
/// an `f64` stops holding every integer.
#[allow(
    clippy::cast_precision_loss,
    reason = "counts of calls and bytes stay below 2^52"
)]
const fn as_float(count: u64) -> f64 {
    count as f64
}

/// One benchmark's line in the instruction table.
struct Row {
    name: String,
    per_call: Option<counts::PerCall>,
    unit: Option<(&'static str, u64)>,
}

static ROWS: Mutex<Vec<Row>> = Mutex::new(Vec::new());

/// One benchmark: divan times it, and it counts its instructions.
pub struct Bench<'a, 'b> {
    bencher: Bencher<'a, 'b>,
    case: String,
    unit: Option<(&'static str, u64)>,
    steady_state: bool,
}

/// The calls a steady-state check makes after the first, uncounted, call.
const STEADY_STATE_CALLS: u64 = 64;

impl<'a, 'b> Bench<'a, 'b> {
    /// A benchmark on divan's `bencher`, with no case name or counter yet.
    #[must_use]
    pub const fn new(bencher: Bencher<'a, 'b>) -> Self {
        Self {
            bencher,
            case: String::new(),
            unit: None,
            steady_state: false,
        }
    }

    /// Names the case in the instruction table: the divan argument, or
    /// whatever tells this call of the function from the others.
    #[must_use]
    pub fn case(mut self, case: impl Display) -> Self {
        self.case = case.to_string();
        self
    }

    /// Each call handles `count` bytes.
    #[must_use]
    pub fn bytes(mut self, count: usize) -> Self {
        self.bencher = self.bencher.counter(BytesCount::new(count));
        self.unit = Some(("byte", count as u64));
        self
    }

    /// Each call handles `count` items (messages, lookups, packets).
    #[must_use]
    pub fn items(mut self, count: usize) -> Self {
        self.bencher = self.bencher.counter(ItemsCount::new(count));
        self.unit = Some(("item", count as u64));
        self
    }

    /// The operation is steady state: after its first call, a call
    /// allocates nothing. [`Bench::run`] and [`Bench::run_with`] then make
    /// one call, then [`STEADY_STATE_CALLS`] more with this thread's
    /// allocations counted, and panic if any allocated. The check runs
    /// under `cargo test --benches` as well as `cargo bench`.
    #[must_use]
    pub const fn steady_state(mut self) -> Self {
        self.steady_state = true;
        self
    }

    /// Times `call` and counts its instructions. Gives the number of times
    /// `call` ran, for checks on the state it changed.
    ///
    /// # Panics
    ///
    /// If the benchmark is [steady state](Bench::steady_state) and a call
    /// after the first allocates.
    pub fn run<O, F: FnMut() -> O>(self, mut call: F) -> u64 {
        let mut calls = 0u64;
        if self.steady_state {
            black_box(call());
            let allocated = allocations::during(|| {
                for _ in 0..STEADY_STATE_CALLS {
                    black_box(call());
                }
            });
            calls += 1 + STEADY_STATE_CALLS;
            self.check_steady_state::<F>(allocated);
        }
        let mut counted = |n: u64| {
            for _ in 0..n {
                black_box(call());
            }
            calls += n;
        };
        let per_call = if testing() {
            None
        } else {
            counts::per_call(|counter, n| {
                counter.enable();
                counted(n);
                counter.disable();
            })
        };
        self.record::<F>(per_call);
        self.bencher.bench_local(|| {
            calls += 1;
            call()
        });
        calls
    }

    /// Times `call` on a fresh input from `input` each time; making the
    /// input is neither timed nor counted. Gives the number of calls.
    ///
    /// # Panics
    ///
    /// If the benchmark is [steady state](Bench::steady_state) and a call
    /// after the first allocates. Making the inputs is not counted.
    pub fn run_with<I, O, F: FnMut(I) -> O>(
        self,
        mut input: impl FnMut() -> I,
        mut call: F,
    ) -> u64 {
        const BATCH: u64 = 256;
        let mut calls = 0u64;
        if self.steady_state {
            black_box(call(input()));
            let mut inputs = (0..STEADY_STATE_CALLS)
                .map(|_| input())
                .collect::<Vec<I>>()
                .into_iter();
            let allocated = allocations::during(|| {
                for one in inputs.by_ref() {
                    black_box(call(one));
                }
            });
            drop(inputs);
            calls += 1 + STEADY_STATE_CALLS;
            self.check_steady_state::<F>(allocated);
        }
        let per_call = if testing() {
            None
        } else {
            counts::per_call(|counter, n| {
                let mut left = n;
                while left > 0 {
                    let take = left.min(BATCH);
                    // The batch's storage is freed after the counter stops.
                    let mut batch = (0..take).map(|_| input()).collect::<Vec<I>>().into_iter();
                    counter.enable();
                    for one in batch.by_ref() {
                        black_box(call(one));
                    }
                    counter.disable();
                    drop(batch);
                    left -= take;
                }
                calls += n;
            })
        };
        self.record::<F>(per_call);
        self.bencher
            .with_inputs(&mut input)
            .bench_local_values(|one| {
                calls += 1;
                call(one)
            });
        calls
    }

    fn record<F>(&self, per_call: Option<counts::PerCall>) {
        let mut name = benchmark_name::<F>();
        if !self.case.is_empty() {
            name.push(' ');
            name.push_str(&self.case);
        }
        let row = Row {
            name,
            per_call,
            unit: self.unit,
        };
        ROWS.lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(row);
    }

    /// Fails a steady-state benchmark whose counted calls allocated.
    fn check_steady_state<F>(&self, allocated: u64) {
        assert_eq!(
            allocated,
            0,
            "{} {}: allocations in {STEADY_STATE_CALLS} steady-state calls; \
             a steady-state call allocates nothing",
            benchmark_name::<F>(),
            self.case,
        );
    }
}

/// The benchmark function's name, with its type and const arguments, from
/// the type name of the closure it passed (divan does not tell us the
/// name). Every path is cut to its last part:
/// `seal::<fictionet_crypto::aead::Aes128Gcm, 64>::{{closure}}` gives
/// `seal<Aes128Gcm, 64>`.
fn benchmark_name<F>() -> String {
    let mut name = std::any::type_name::<F>();
    while let Some(outer) = name.strip_suffix("::{{closure}}") {
        name = outer;
    }
    let mut short = String::new();
    let mut word = String::new();
    for c in name.chars() {
        if matches!(c, '<' | '>' | ',' | ' ' | '&' | '(' | ')' | '[' | ']' | ';') {
            short.push_str(last_part(&word));
            word.clear();
            short.push(c);
        } else {
            word.push(c);
        }
    }
    short.push_str(last_part(&word));
    short
}

fn last_part(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path)
}

/// Divan runs each benchmark once, as a test, when `cargo test` starts it or
/// it is given `--test`; `cargo bench` gives `--bench`.
fn testing() -> bool {
    let mut bench = false;
    for argument in std::env::args().skip(1) {
        match argument.as_str() {
            "--test" => return true,
            "--bench" => bench = true,
            _ => {}
        }
    }
    !bench
}

/// Buffers a benchmark's world hands its engines and its links, recycled
/// as a world's allocator recycles them.
///
/// [`Pooled::take`] gives `len` zero octets: the storage of a buffer of
/// that length whose last handle has gone, or new storage (one allocation)
/// when none is free. When the last handle goes, its storage goes back to
/// this thread's free list, so a world that keeps as many buffers live as
/// it frees, of the lengths it takes, allocates nothing once warm.
///
/// A handle is the same shared slice as an `Rc<[u8]>`, so reading one
/// costs what reading an `Rc<[u8]>` costs: the length is in the handle and
/// the octets one pointer away.
///
/// The engines assume only the buffer laws: a taken buffer holds exactly
/// `len` zero octets and is unshared, so its mutable view is all of it.
pub mod pool {
    use std::cell::RefCell;
    use std::mem::ManuallyDrop;
    use std::rc::Rc;

    /// The most free buffers kept of one length. One more freed of that
    /// length goes back to the system allocator.
    const KEPT: usize = 256;

    /// The most lengths kept. A new length past them takes the place of the
    /// length used least lately, whose buffers go back to the system
    /// allocator, so an earlier benchmark's lengths do not crowd out the
    /// ones the running one takes.
    const LENGTHS: usize = 64;

    /// The free buffers of one length.
    struct Length {
        len: usize,
        /// Storage whose last handle has gone. Its own storage is reserved
        /// when the length is first freed, so a free allocates nothing.
        free: Vec<Rc<[u8]>>,
    }

    thread_local! {
        /// The free buffers by length, the lengths used most lately first.
        static FREE: RefCell<Vec<Length>> = const { RefCell::new(Vec::new()) };
    }

    /// Finds `len`'s list and moves it one place toward the front, so the
    /// lengths a world takes and frees most are found first. Gives where
    /// the list is now.
    fn find(lengths: &mut [Length], len: usize) -> Option<usize> {
        let at = lengths.iter().position(|length| length.len == len)?;
        if at == 0 {
            return Some(0);
        }
        lengths.swap(at, at - 1);
        Some(at - 1)
    }

    /// Owned octets behind a shared handle, cheap to clone.
    #[derive(Clone)]
    pub struct Pooled {
        /// Dropped only by [`Pooled`]'s own drop, which recycles it when it
        /// is the last handle. No `Weak` of it is ever made.
        bytes: ManuallyDrop<Rc<[u8]>>,
    }

    impl Pooled {
        /// `len` zero octets, unshared.
        ///
        /// # Panics
        ///
        /// Never: the free lists hold only storage no handle shares.
        #[must_use]
        pub fn take(len: usize) -> Self {
            let free = FREE.with_borrow_mut(|lengths| {
                let at = find(lengths, len)?;
                lengths[at].free.pop()
            });
            let bytes = free.map_or_else(
                || std::iter::repeat_n(0u8, len).collect(),
                |mut bytes| {
                    Rc::get_mut(&mut bytes)
                        .expect("free storage is unshared")
                        .fill(0);
                    bytes
                },
            );
            Self {
                bytes: ManuallyDrop::new(bytes),
            }
        }

        /// A buffer holding a copy of `octets`: a packet the benchmark
        /// builds, or an application's write.
        #[must_use]
        pub fn copy_of(octets: &[u8]) -> Self {
            let mut taken = Self::take(octets.len());
            taken.as_mut().copy_from_slice(octets);
            taken
        }
    }

    impl AsRef<[u8]> for Pooled {
        fn as_ref(&self) -> &[u8] {
            &self.bytes
        }
    }

    impl std::ops::Deref for Pooled {
        type Target = [u8];

        fn deref(&self) -> &[u8] {
            &self.bytes
        }
    }

    impl AsMut<[u8]> for Pooled {
        /// All the octets of an unshared buffer.
        ///
        /// # Panics
        ///
        /// If another handle shares the buffer.
        fn as_mut(&mut self) -> &mut [u8] {
            Rc::get_mut(&mut self.bytes).expect("a buffer written is unshared")
        }
    }

    impl Drop for Pooled {
        #[allow(
            unsafe_code,
            reason = "ManuallyDrop::take moves the handle's Rc out in its own drop"
        )]
        // Inline, so that dropping a handle that is not the last costs only
        // the count's test beside the `Rc`'s own drop.
        #[inline]
        fn drop(&mut self) {
            // SAFETY: this is the handle's drop, so `bytes` is never used
            // again after it is taken.
            let bytes = unsafe { ManuallyDrop::take(&mut self.bytes) };
            if Rc::strong_count(&bytes) == 1 {
                recycle(bytes);
            }
        }
    }

    /// Puts the storage of a last handle on its length's free list.
    #[inline(never)]
    fn recycle(bytes: Rc<[u8]>) {
        let _ = FREE.try_with(|lengths| {
            let Ok(mut lengths) = lengths.try_borrow_mut() else {
                return;
            };
            let len = bytes.len();
            let at = find(&mut lengths, len).unwrap_or_else(|| {
                let length = Length {
                    len,
                    free: Vec::with_capacity(KEPT),
                };
                if lengths.capacity() == 0 {
                    lengths.reserve_exact(LENGTHS);
                }
                if lengths.len() == LENGTHS {
                    lengths[LENGTHS - 1] = length;
                } else {
                    lengths.push(length);
                }
                lengths.len() - 1
            });
            let free = &mut lengths[at].free;
            if free.len() < KEPT {
                free.push(bytes);
            }
        });
    }
}

pub use pool::Pooled;

pub use counts::{Counter, Counts};

/// The allocations this thread has made so far, reallocations included:
/// subtract two readings to count the allocations of a part of one call.
#[must_use]
pub fn allocations_made() -> u64 {
    allocations::made()
}

mod allocations {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::cell::Cell;

    thread_local! {
        /// The allocations this thread has made, reallocations
        /// included. A const-initialized cell needs no allocation itself.
        static MADE: Cell<u64> = const { Cell::new(0) };
    }

    /// The allocations this thread makes while `run` runs.
    pub fn during(run: impl FnOnce()) -> u64 {
        let before = made();
        run();
        made() - before
    }

    pub fn made() -> u64 {
        MADE.with(Cell::get)
    }

    /// Counts one allocation on this thread. A thread being torn down has
    /// no count left, and its allocations go uncounted.
    fn tally() {
        let _ = MADE.try_with(|made| made.set(made.get() + 1));
    }

    /// The system allocator, counting each allocation on the thread that
    /// makes it. divan's profiler wraps it, so divan reports its own counts
    /// as well.
    pub struct Counting;

    // SAFETY: every call goes to the system allocator with the same
    // arguments; counting touches only a thread-local cell and never
    // allocates.
    #[allow(
        unsafe_code,
        reason = "a global allocator is an unsafe trait implementation"
    )]
    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            tally();
            // SAFETY: the caller's contract for `alloc` is passed on.
            unsafe { System.alloc(layout) }
        }

        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            tally();
            // SAFETY: the caller's contract for `alloc_zeroed` is passed on.
            unsafe { System.alloc_zeroed(layout) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            // SAFETY: the caller's contract for `dealloc` is passed on.
            unsafe { System.dealloc(ptr, layout) }
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            // Growing or shrinking, a reallocation may move the storage.
            tally();
            // SAFETY: the caller's contract for `realloc` is passed on.
            unsafe { System.realloc(ptr, layout, new_size) }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;

    use super::Pooled;
    use super::allocations::during;

    #[test]
    fn counts_allocations_and_growth() {
        let made = during(|| {
            let mut bytes = black_box(Vec::<u8>::with_capacity(4));
            bytes.extend_from_slice(black_box(&[0; 64]));
            black_box(bytes);
        });
        assert_eq!(made, 2, "one allocation, then one growing reallocation");
    }

    #[test]
    fn counts_shrinking_reallocations() {
        let mut bytes = Vec::<u8>::with_capacity(64);
        bytes.push(1);
        let made = during(|| bytes.shrink_to_fit());
        assert_eq!(made, 1, "one shrinking reallocation");
        assert_eq!(bytes.capacity(), 1);
    }

    #[test]
    fn counts_nothing_without_allocations() {
        let mut bytes = Vec::<u8>::with_capacity(64);
        let made = during(|| bytes.extend_from_slice(black_box(&[0; 64])));
        assert_eq!(made, 0);
        assert_eq!(bytes.len(), 64, "the bytes went into the existing capacity");
    }

    #[test]
    fn a_freed_buffer_comes_back_zeroed_without_allocating() {
        let mut first = Pooled::take(64);
        first.as_mut().fill(9);
        let shared = first.clone();
        drop(first);
        assert_eq!(shared.as_ref(), [9; 64], "a shared buffer is not freed");
        drop(shared);
        let mut kept = None;
        let again = during(|| kept = Some(Pooled::take(64)));
        assert_eq!(again, 0, "the freed storage is reused");
        assert_eq!(kept.expect("taken").as_ref(), [0; 64]);
    }

    #[test]
    fn another_length_is_new_storage() {
        drop(Pooled::copy_of(&[5; 16]));
        let mut kept = None;
        let made = during(|| kept = Some(Pooled::take(48)));
        assert_eq!(made, 1, "one allocation, the handle's and the octets'");
        assert_eq!(kept.expect("taken").as_ref(), [0; 48]);
        let mut same = None;
        let made = during(|| same = Some(Pooled::take(16)));
        assert_eq!(made, 0, "the freed 16 octets are reused");
        assert_eq!(same.expect("taken").as_ref(), [0; 16]);
    }

    #[test]
    fn an_old_length_does_not_crowd_out_a_new_one() {
        let old: Vec<Pooled> = (0..300).map(|_| Pooled::take(8)).collect();
        drop(old);
        drop(Pooled::take(40));
        let mut kept = None;
        let made = during(|| kept = Some(Pooled::take(40)));
        assert_eq!(made, 0, "the new length has its own list");
        assert_eq!(kept.expect("taken").as_ref(), [0; 40]);
    }

    #[test]
    fn a_copy_holds_its_octets() {
        assert_eq!(Pooled::copy_of(&[1, 2, 3]).as_ref(), [1, 2, 3]);
    }
}

mod counts {
    use super::{Duration, Instant, as_float};

    /// How long one counted loop runs: long enough that the counter's own
    /// start and stop are lost in it.
    const LOOP: Duration = Duration::from_millis(20);

    /// What a [`Counter`] counted: instructions always, cycles and
    /// store-to-load forwarding failures where the machine counts them.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct Counts {
        /// Instructions retired.
        pub instructions: u64,
        /// Core cycles: the time the work took, in the core's own clock.
        /// Unlike instructions, they grow with machine load and with what
        /// the instructions wait for (memory, a store a load must wait on).
        pub cycles: Option<u64>,
        /// Loads that could not take their value from an older store and
        /// waited for it to reach the cache (AMD Zen 3 and later,
        /// `ls_bad_status2.stli_other`). A copy of a large value read back
        /// soon after it is written shows here.
        pub store_forward_failures: Option<u64>,
    }

    impl Counts {
        /// The least of each count over `self` and `other`.
        fn least(self, other: Self) -> Self {
            Self {
                instructions: self.instructions.min(other.instructions),
                cycles: least(self.cycles, other.cycles),
                store_forward_failures: least(
                    self.store_forward_failures,
                    other.store_forward_failures,
                ),
            }
        }
    }

    fn least(a: Option<u64>, b: Option<u64>) -> Option<u64> {
        match (a, b) {
            (Some(a), Some(b)) => Some(a.min(b)),
            _ => a.or(b),
        }
    }

    /// The counts of one call, averaged over a loop of calls.
    #[derive(Clone, Copy, Debug)]
    pub struct PerCall {
        /// Instructions per call.
        pub instructions: f64,
        /// Cycles per call, where counted.
        pub cycles: Option<f64>,
        /// Store-to-load forwarding failures per call, where counted.
        pub store_forward_failures: Option<f64>,
    }

    /// Counts per call of `run(counter, n)`, which makes `n` calls and has
    /// the counter running only while they run: for each count, the least
    /// of three loops, each long enough to take [`LOOP`].
    pub fn per_call(mut run: impl FnMut(&Counter, u64)) -> Option<PerCall> {
        let counter = Counter::open()?;
        run(&counter, 1);
        let mut calls = 1u64;
        loop {
            let start = Instant::now();
            run(&counter, calls);
            if start.elapsed() >= LOOP || calls >= 1 << 32 {
                break;
            }
            calls *= 2;
        }
        let mut fewest: Option<Counts> = None;
        for _ in 0..3 {
            counter.reset();
            run(&counter, calls);
            let counts = counter.read();
            fewest = Some(fewest.map_or(counts, |f| f.least(counts)));
        }
        let fewest = fewest?;
        let per = |count: u64| as_float(count) / as_float(calls);
        Some(PerCall {
            instructions: per(fewest.instructions),
            cycles: fewest.cycles.map(per),
            store_forward_failures: fewest.store_forward_failures.map(per),
        })
    }

    #[cfg(target_os = "linux")]
    pub use linux::Counter;

    #[cfg(target_os = "macos")]
    pub use macos::Counter;

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    pub use elsewhere::Counter;

    #[cfg(target_os = "linux")]
    #[allow(
        unsafe_code,
        reason = "perf_event_open, ioctl and read on its descriptor are libc calls"
    )]
    mod linux {
        use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

        use super::Counts;

        /// The first 64 bytes of `struct perf_event_attr`
        /// (`PERF_ATTR_SIZE_VER0`); the kernel takes the rest as zero.
        #[repr(C)]
        struct Attributes {
            kind: u32,
            size: u32,
            config: u64,
            sample_period: u64,
            sample_type: u64,
            read_format: u64,
            flags: u64,
            wakeup_events: u32,
            bp_type: u32,
            config1: u64,
        }

        /// The size of [`Attributes`], which the kernel reads from its
        /// `size` field.
        const PERF_ATTR_SIZE_VER0: u32 = 64;
        const _: () = assert!(size_of::<Attributes>() == PERF_ATTR_SIZE_VER0 as usize);
        const PERF_TYPE_HARDWARE: u32 = 0;
        const PERF_TYPE_RAW: u32 = 4;
        const PERF_COUNT_HW_CPU_CYCLES: u64 = 0;
        const PERF_COUNT_HW_INSTRUCTIONS: u64 = 1;
        /// AMD's `ls_bad_status2.stli_other`: event 0x24, unit mask 0x02.
        const AMD_STLI_OTHER: u64 = 0x24 | (0x02 << 8);
        const PERF_FORMAT_GROUP: u64 = 1 << 3;
        const DISABLED: u64 = 1 << 0;
        const EXCLUDE_KERNEL: u64 = 1 << 5;
        const EXCLUDE_HV: u64 = 1 << 6;
        const PERF_FLAG_FD_CLOEXEC: libc::c_ulong = 1 << 3;
        const ENABLE: libc::c_ulong = 0x2400;
        const DISABLE: libc::c_ulong = 0x2401;
        const RESET: libc::c_ulong = 0x2403;
        /// Applies an `ioctl` to every event of the leader's group.
        const PERF_IOC_FLAG_GROUP: libc::c_ulong = 1;

        /// Opens one event on this thread's user space, in `group` when
        /// given (as its leader otherwise, stopped), or `None` where the
        /// kernel refuses it.
        fn open_event(kind: u32, config: u64, group: Option<&OwnedFd>) -> Option<OwnedFd> {
            let leader = if group.is_none() { DISABLED } else { 0 };
            let attributes = Attributes {
                kind,
                size: PERF_ATTR_SIZE_VER0,
                config,
                sample_period: 0,
                sample_type: 0,
                read_format: PERF_FORMAT_GROUP,
                flags: leader | EXCLUDE_KERNEL | EXCLUDE_HV,
                wakeup_events: 0,
                bp_type: 0,
                config1: 0,
            };
            // SAFETY: the attributes live across the call and their size
            // field gives their length; pid 0 and cpu -1 count this thread
            // on any CPU, and the group descriptor, if any, is open.
            let fd = unsafe {
                libc::syscall(
                    libc::SYS_perf_event_open,
                    &raw const attributes,
                    0 as libc::pid_t,
                    -1 as libc::c_int,
                    group.map_or(-1, AsRawFd::as_raw_fd),
                    PERF_FLAG_FD_CLOEXEC,
                )
            };
            // A refusal is -1; a descriptor is an int.
            let fd = libc::c_int::try_from(fd).ok().filter(|&fd| fd >= 0)?;
            // SAFETY: the kernel gave this descriptor to us alone.
            Some(unsafe { OwnedFd::from_raw_fd(fd) })
        }

        /// Whether this CPU has `ls_bad_status2.stli_other`: AMD family
        /// 19h (Zen 3 and 4) and later. A raw event means something else on
        /// another CPU, so it is opened only here.
        fn counts_store_forwarding() -> bool {
            let Ok(info) = std::fs::read_to_string("/proc/cpuinfo") else {
                return false;
            };
            let field = |name: &str| {
                info.lines()
                    .find(|line| line.split(':').next().map(str::trim) == Some(name))
                    .and_then(|line| line.split(':').nth(1))
                    .map(str::trim)
            };
            field("vendor_id") == Some("AuthenticAMD")
                && field("cpu family")
                    .and_then(|family| family.parse::<u32>().ok())
                    .is_some_and(|family| family >= 0x19)
        }

        /// A counter of this thread's user space, stopped until
        /// [`Counter::enable`].
        ///
        /// It counts instructions, and cycles and store-forwarding
        /// failures where the kernel and CPU count them. The events are
        /// one group, so they run over the same instructions.
        pub struct Counter {
            /// Instructions, the group's leader.
            leader: OwnedFd,
            /// Cycles, in the group.
            cycles: Option<OwnedFd>,
            /// Store-to-load forwarding failures, in the group.
            store_forward_failures: Option<OwnedFd>,
        }

        impl Counter {
            /// What the count covers.
            pub const WHAT: &str = "user space, this thread, perf_event_open";

            /// A stopped counter, or `None` where the kernel refuses one.
            #[must_use]
            pub fn open() -> Option<Self> {
                let leader = open_event(PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS, None)?;
                let cycles =
                    open_event(PERF_TYPE_HARDWARE, PERF_COUNT_HW_CPU_CYCLES, Some(&leader));
                let store_forward_failures = if counts_store_forwarding() {
                    open_event(PERF_TYPE_RAW, AMD_STLI_OTHER, Some(&leader))
                } else {
                    None
                };
                Some(Self {
                    leader,
                    cycles,
                    store_forward_failures,
                })
            }

            fn control(&self, request: libc::c_ulong) {
                // SAFETY: a perf event descriptor takes these requests with
                // a flags argument.
                let done =
                    unsafe { libc::ioctl(self.leader.as_raw_fd(), request, PERF_IOC_FLAG_GROUP) };
                assert_eq!(done, 0, "perf event ioctl {request:#x}");
            }

            /// Starts counting.
            pub fn enable(&self) {
                self.control(ENABLE);
            }

            /// Stops counting; the count stays.
            pub fn disable(&self) {
                self.control(DISABLE);
            }

            /// Sets the count to zero.
            pub fn reset(&self) {
                self.control(RESET);
            }

            /// The counts so far.
            ///
            /// # Panics
            ///
            /// If the kernel does not give one count for each event.
            #[must_use]
            pub fn read(&self) -> Counts {
                // A group read: the number of events, then their counts in
                // the order they joined (the leader first).
                let mut group = [0u64; 4];
                let events = 1
                    + usize::from(self.cycles.is_some())
                    + usize::from(self.store_forward_failures.is_some());
                let want = (1 + events) * size_of::<u64>();
                // SAFETY: the buffer holds four u64s and the kernel writes
                // at most `want` bytes of them.
                let read =
                    unsafe { libc::read(self.leader.as_raw_fd(), group.as_mut_ptr().cast(), want) };
                assert_eq!(usize::try_from(read).ok(), Some(want), "perf event read");
                assert_eq!(group[0], events as u64, "one count per event");
                let mut next = group[1..=events].iter().copied();
                let instructions = next.next().unwrap_or(0);
                let cycles = self.cycles.as_ref().and_then(|_| next.next());
                let store_forward_failures = self
                    .store_forward_failures
                    .as_ref()
                    .and_then(|_| next.next());
                Counts {
                    instructions,
                    cycles,
                    store_forward_failures,
                }
            }
        }
    }

    #[cfg(target_os = "macos")]
    #[allow(unsafe_code, reason = "proc_pid_rusage is a libc call")]
    mod macos {
        use std::cell::Cell;

        use super::Counts;

        /// The instructions and cycles this process has run so far, user
        /// and kernel, as `proc_pid_rusage` reports them: no rights needed.
        /// Apple silicon counts them; an Intel Mac reports zero, and then
        /// there is no counter.
        fn retired() -> Option<(u64, u64)> {
            // SAFETY: an all-zero rusage_info_v4 is a valid value of it.
            let mut info: libc::rusage_info_v4 = unsafe { std::mem::zeroed() };
            // SAFETY: the buffer is a rusage_info_v4, the flavor asked for,
            // and lives across the call.
            let done = unsafe {
                libc::proc_pid_rusage(
                    libc::getpid(),
                    libc::RUSAGE_INFO_V4,
                    (&mut info as *mut libc::rusage_info_v4).cast(),
                )
            };
            if done != 0 {
                return None;
            }
            Some((info.ri_instructions, info.ri_cycles))
        }

        /// The process's instructions and cycles between `enable` and
        /// `disable`, added up. It counts every thread and the kernel's
        /// work for the process, the call that reads it included, so it
        /// reads a little above the Linux counter on the same work.
        pub struct Counter {
            started: Cell<(u64, u64)>,
            total: Cell<(u64, u64)>,
        }

        impl Counter {
            /// What the count covers.
            pub const WHAT: &str = "user and kernel, whole process, proc_pid_rusage";

            /// A stopped counter, or `None` where the machine counts none.
            #[must_use]
            pub fn open() -> Option<Self> {
                match retired() {
                    Some((0, _)) | None => None,
                    Some(_) => Some(Self {
                        started: Cell::new((0, 0)),
                        total: Cell::new((0, 0)),
                    }),
                }
            }

            /// Starts counting.
            pub fn enable(&self) {
                self.started.set(retired().unwrap_or((0, 0)));
            }

            /// Stops counting; the counts stay.
            pub fn disable(&self) {
                let (instructions, cycles) = retired().unwrap_or((0, 0));
                let (from_instructions, from_cycles) = self.started.get();
                let (total_instructions, total_cycles) = self.total.get();
                self.total.set((
                    total_instructions + instructions.saturating_sub(from_instructions),
                    total_cycles + cycles.saturating_sub(from_cycles),
                ));
            }

            /// Sets the counts to zero.
            pub fn reset(&self) {
                self.total.set((0, 0));
            }

            /// The counts so far. The Mac counts no store-forwarding
            /// failures here.
            #[must_use]
            pub fn read(&self) -> Counts {
                let (instructions, cycles) = self.total.get();
                Counts {
                    instructions,
                    cycles: Some(cycles),
                    store_forward_failures: None,
                }
            }
        }
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    mod elsewhere {
        use super::Counts;

        /// No instruction counter off Linux: `open` gives `None`.
        pub enum Counter {}

        impl Counter {
            /// What the count covers.
            pub const WHAT: &str = "none";

            /// A stopped counter, or `None` where the kernel refuses one.
            #[must_use]
            pub fn open() -> Option<Self> {
                None
            }

            /// Starts counting.
            pub fn enable(&self) {
                match *self {}
            }

            /// Stops counting; the count stays.
            pub fn disable(&self) {
                match *self {}
            }

            /// Sets the count to zero.
            pub fn reset(&self) {
                match *self {}
            }

            /// The counts so far.
            #[must_use]
            pub fn read(&self) -> Counts {
                match *self {}
            }
        }
    }
}
