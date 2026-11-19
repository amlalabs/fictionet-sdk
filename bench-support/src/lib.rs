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
//! - throughput: [`Bench::bytes`] and [`Bench::items`] give divan a counter,
//!   so it shows bytes or items per second.
//!
//! [`Counter`] is the instruction counter itself, for a benchmark that
//! counts parts of one call apart (each layer of a stack, say).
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
        Some(_) => println!("Instructions per call ({}):", Counter::WHAT),
    }
    let width = rows.iter().map(|row| row.name.len()).max().unwrap_or(0);
    for row in rows.iter() {
        let Some(per_call) = row.per_call else {
            println!("  {:width$}  not counted", row.name);
            continue;
        };
        print!("  {:width$}  {per_call:>14.1}", row.name);
        match row.unit {
            Some((unit, count)) if count > 0 => {
                println!("  {:>10.3} per {unit}", per_call / as_float(count));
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
    per_call: Option<f64>,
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
            instructions::per_call(|counter, n| {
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
            instructions::per_call(|counter, n| {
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

    fn record<F>(&self, per_call: Option<f64>) {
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

pub use instructions::Counter;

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
}

mod instructions {
    use super::{Duration, Instant, as_float};

    /// How long one counted loop runs: long enough that the counter's own
    /// start and stop are lost in it.
    const LOOP: Duration = Duration::from_millis(20);

    /// Instructions per call of `run(counter, n)`, which makes `n` calls and
    /// has the counter running only while they run: the least of three
    /// loops, each long enough to take [`LOOP`].
    pub fn per_call(mut run: impl FnMut(&Counter, u64)) -> Option<f64> {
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
        let mut least = u64::MAX;
        for _ in 0..3 {
            counter.reset();
            run(&counter, calls);
            least = least.min(counter.read());
        }
        Some(as_float(least) / as_float(calls))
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
        const PERF_COUNT_HW_INSTRUCTIONS: u64 = 1;
        const DISABLED: u64 = 1 << 0;
        const EXCLUDE_KERNEL: u64 = 1 << 5;
        const EXCLUDE_HV: u64 = 1 << 6;
        const PERF_FLAG_FD_CLOEXEC: libc::c_ulong = 1 << 3;
        const ENABLE: libc::c_ulong = 0x2400;
        const DISABLE: libc::c_ulong = 0x2401;
        const RESET: libc::c_ulong = 0x2403;

        /// A counter of this thread's user-space instructions, stopped
        /// until [`Counter::enable`].
        pub struct Counter {
            fd: OwnedFd,
        }

        impl Counter {
            /// What the count covers.
            pub const WHAT: &str = "user space, this thread, perf_event_open";

            /// A stopped counter, or `None` where the kernel refuses one.
            #[must_use]
            pub fn open() -> Option<Self> {
                let attributes = Attributes {
                    kind: PERF_TYPE_HARDWARE,
                    size: PERF_ATTR_SIZE_VER0,
                    config: PERF_COUNT_HW_INSTRUCTIONS,
                    sample_period: 0,
                    sample_type: 0,
                    read_format: 0,
                    flags: DISABLED | EXCLUDE_KERNEL | EXCLUDE_HV,
                    wakeup_events: 0,
                    bp_type: 0,
                    config1: 0,
                };
                // SAFETY: the attributes live across the call and their
                // size field gives their length; pid 0 and cpu -1 count
                // this thread on any CPU.
                let fd = unsafe {
                    libc::syscall(
                        libc::SYS_perf_event_open,
                        &raw const attributes,
                        0 as libc::pid_t,
                        -1 as libc::c_int,
                        -1 as libc::c_int,
                        PERF_FLAG_FD_CLOEXEC,
                    )
                };
                // A refusal is -1; a descriptor is an int.
                let Ok(fd) = libc::c_int::try_from(fd) else {
                    return None;
                };
                if fd < 0 {
                    return None;
                }
                // SAFETY: the kernel gave this descriptor to us alone.
                Some(Self {
                    fd: unsafe { OwnedFd::from_raw_fd(fd) },
                })
            }

            fn control(&self, request: libc::c_ulong) {
                // SAFETY: a perf event descriptor takes these requests with
                // no argument.
                let done = unsafe { libc::ioctl(self.fd.as_raw_fd(), request, 0) };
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

            /// The count so far.
            ///
            /// # Panics
            ///
            /// If the kernel does not give the count's eight bytes.
            #[must_use]
            pub fn read(&self) -> u64 {
                let mut count = 0u64;
                // SAFETY: with no read format bits the kernel writes one u64.
                let read = unsafe {
                    libc::read(
                        self.fd.as_raw_fd(),
                        (&raw mut count).cast(),
                        size_of::<u64>(),
                    )
                };
                assert_eq!(
                    usize::try_from(read).ok(),
                    Some(size_of::<u64>()),
                    "perf event read"
                );
                count
            }
        }
    }

    #[cfg(target_os = "macos")]
    #[allow(unsafe_code, reason = "proc_pid_rusage is a libc call")]
    mod macos {
        use std::cell::Cell;

        /// The instructions this process has retired, user and kernel, as
        /// `proc_pid_rusage` reports them: no rights needed. Apple silicon
        /// counts them; an Intel Mac reports zero, and then there is no
        /// counter.
        fn retired() -> Option<u64> {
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
            Some(info.ri_instructions)
        }

        /// The process's retired instructions between `enable` and
        /// `disable`, added up. It counts every thread and the kernel's
        /// work for the process, the call that reads it included, so it
        /// reads a little above the Linux counter on the same work.
        pub struct Counter {
            started: Cell<u64>,
            total: Cell<u64>,
        }

        impl Counter {
            /// What the count covers.
            pub const WHAT: &str = "user and kernel, whole process, proc_pid_rusage";

            /// A stopped counter, or `None` where the machine counts none.
            #[must_use]
            pub fn open() -> Option<Self> {
                match retired() {
                    Some(0) | None => None,
                    Some(_) => Some(Self {
                        started: Cell::new(0),
                        total: Cell::new(0),
                    }),
                }
            }

            /// Starts counting.
            pub fn enable(&self) {
                self.started.set(retired().unwrap_or(0));
            }

            /// Stops counting; the count stays.
            pub fn disable(&self) {
                let now = retired().unwrap_or(0);
                let counted = now.saturating_sub(self.started.get());
                self.total.set(self.total.get() + counted);
            }

            /// Sets the count to zero.
            pub fn reset(&self) {
                self.total.set(0);
            }

            /// The count so far.
            #[must_use]
            pub fn read(&self) -> u64 {
                self.total.get()
            }
        }
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    mod elsewhere {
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

            /// The count so far.
            #[must_use]
            pub fn read(&self) -> u64 {
                match *self {}
            }
        }
    }
}
