//! [`run`] and [`lab`]: async world code, run as the procs of a world.
//!
//! A run is a `World<AsyncState, Async>`: each task is an [`Async`] proc,
//! and the future [`run`] returns takes one turn of that world each time
//! it is polled. The world orders the tasks, keeps the clock, and holds
//! the links of every [`pair`](crate::pair). A task reaches it through
//! the [`Env`](crate::world::Env) its step was given, which it lends to
//! the code it polls ([`Cx::run`]).

use fictionet::sync::Mutex;
use std::future::Future;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering, fence};
use std::task::{Context, Poll, Waker};

use crate::time::{Duration, Instant};
use crate::world::{Edge, Env, LinkEnd, World};
use crate::{Cx, Result, Seed};

mod lend;
mod region;
mod task;

pub(crate) use self::lend::Lend;
pub(crate) use self::region::{RegionId, RegionKey};
pub use self::task::{Async, AsyncState};

/// The proc type of the run's world, named here and nowhere else:
/// [`RunStep`](crate::RunStep), the public bound, is a step of a world
/// with this proc type.
pub(crate) type RunProc = Async;

/// The world a run's tasks are procs of.
pub(crate) type RunWorld = World<AsyncState, RunProc>;

/// What a [`Cx`], an interface or a wait used outside its run says.
pub(crate) const OUTSIDE: &str = "a Cx, and the interfaces and waits made with it, work only \
     inside the tasks of their run, while the run polls them";

/// The clock mode of a world.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunMode {
    /// Time follows the host's monotonic clock.
    Real,
    /// Time starts at zero and advances when all runnable work has drained.
    Lab,
}

/// Runs a world in real time.
///
/// `world` is called with the [`Cx`] of a new [region](Cx#regions), and
/// becomes the first task in it. Every task the world starts with
/// [`Cx::spawn`] is a proc of one world, a `World<AsyncState, Async>`,
/// stepped inside this same future, so `run` needs no executor of its own.
/// Poll it with [`block_on`](crate::block_on).
///
/// Time is the wall clock. That is what a run with a real sandbox needs,
/// because the sandbox's kernel and programs time out on real time.
/// Because the clock is real, timings vary a little from run to run.
/// [`lab`] runs the same world on simulated time instead.
///
/// Randomness comes from `seed`: every random number the world draws
/// through its [`Cx`] is the next part of one stream started from it. Use
/// [`Seed::random`](crate::Seed::random) for a fresh seed, or
/// [`Seed::from_u64`](crate::Seed::from_u64) for a fixed one.
///
/// # Taking turns
///
/// Each poll of the future is one turn of the world: the tasks woken since
/// the last turn are stepped in the order they were woken, then the tasks
/// spawned since, in the order they were spawned. A task gives the thread
/// back whenever it waits. A task that always has more to do, such as a
/// loop on a busy [`Interface`](crate::Interface) whose `recv` is always
/// ready, calls [`Cx::yield_now`](crate::Cx::yield_now) now and then.
/// Every stdlib task yields after at most 64 packets or messages in a row.
/// Code that blocks the thread stops every task in the run.
///
/// When no task is ready, the future waits on its own thread, inside its
/// poll, until the world's next deadline or until something wakes one of
/// its tasks. So it holds the thread that polls it for as long as the
/// world runs: poll it with [`block_on`](crate::block_on), or on a thread
/// of its own. One run uses one core. To use more cores, start more runs:
/// one per sample. In a browser a thread cannot wait, and the future
/// returns at once, to be polled again: poll it with `block_on`.
///
/// A [`Cx`], an interface from [`pair`](crate::pair) and the waits on
/// them work only inside the run's own tasks, while the run polls them.
/// Polled anywhere else, such as in a tokio task, they panic with a
/// message that says so. A task waits on work outside the run, such as a
/// database query on tokio, by polling that work as any future: the
/// work's waker readies the task.
///
/// # When the future finishes
///
/// When `world` returns `Ok`, the tasks it started keep running, and the
/// future finishes once all of them have ended. A world that only wires its
/// network and returns `Ok(())` therefore runs until it is stopped from
/// outside.
///
/// When `world`, or any task in its region, returns an error, the region
/// is cancelled. The future returns the first error once all of the
/// region's tasks have ended. A task that ends with
/// [`Cancelled`](crate::Cancelled) has not failed (see [`Cx::spawn`]).
/// After [`Cx::cancel`](crate::Cx::cancel), the future returns `Ok(())`,
/// unless a task failed before the cancel.
///
/// A panic in the world or in any of its tasks is not caught. It unwinds
/// out of the future, and the run ends there, as if it were dropped.
///
/// Dropping the future stops everything immediately: the world and all of
/// its tasks are dropped, without waiting for them, in the order they were
/// spawned. A harness that runs the world in its own process can drop the
/// future when a sample ends.
///
/// ```no_run
/// fn main() -> fictionet::Result {
///     let (attacher, attachments) = fictionet::attachments();
///     let socket = fictionet::WorldSocket::UnixSocket("/run/fictionet/world.sock".into());
///     let _listening = fictionet::listen(socket, attacher)?;
///     fictionet::block_on(fictionet::run(fictionet::Seed::random(), |fcx| async move {
///         // Build the world with `fcx` and `attachments`.
/// #       let _ = (fcx, attachments);
///         Ok(())
///     }))
/// }
/// ```
pub async fn run<F, Fut>(seed: Seed, world: F) -> Result
where
    F: FnOnce(Cx) -> Fut + Send,
    Fut: Future<Output = Result> + Send + 'static,
{
    run_with(seed, RunMode::Real, world)?.await
}

/// Runs a closed world on simulated time, for tests.
///
/// A lab runs the world as [`run`] does, with randomness from `seed` in
/// the same way. Only the clock differs. It starts at zero, and when no
/// task is ready it jumps to the world's next deadline, waking the tasks
/// due at the same instant in the order they set their wakes. With a
/// closed world, the same seed and ordered inputs give the same results
/// and packets. This requires the world to use the run's clock, randomness
/// and task scheduling. [Repeatable
/// runs](crate::guide::running#repeatable-runs) lists the requirements and
/// runtime boundaries.
///
/// A lab never waits on its thread: when no task is ready and nothing is
/// due, it returns, to be polled again when work outside it wakes one of
/// its tasks. So it runs on any executor.
///
/// The test plays the sandboxes as tasks of the lab, through
/// [`attachments`](crate::attachments). A lab whose tasks all wait with no
/// deadline ends with an error that says so. Host I/O, including
/// [`listen`](crate::listen) and web upstreams, is allowed. Its timing and
/// inputs are up to the world author.
///
/// When every task has ended, a lab checks that every budget its world made
/// with [`Cx::budget`] counts nothing, and panics naming where each one
/// that still counts bytes was made. Bytes charged when nothing in the
/// world is left to hold them were lost.
pub async fn lab<F, Fut>(seed: Seed, world: F) -> Result
where
    F: FnOnce(Cx) -> Fut + Send,
    Fut: Future<Output = Result> + Send + 'static,
{
    run_with(seed, RunMode::Lab, world)?.await
}

/// A run of `world` on the clock `mode` names, as one future.
fn run_with<F, Fut>(
    seed: Seed,
    mode: RunMode,
    world: F,
) -> std::io::Result<impl Future<Output = Result> + Send>
where
    F: FnOnce(Cx) -> Fut + Send,
    Fut: Future<Output = Result> + Send + 'static,
{
    let mut state = RunState::new(seed, mode)?;
    let root = state.world.state_mut().regions.add(None);
    let key = RegionKey::new(root, &state.world.state().regions, &state.shared);
    state.root = Some(key.clone());
    let shared = state.shared.clone();
    let cx = Cx {
        run: shared.clone(),
        region: key,
        job_lease: None,
    };
    let future = world(cx);
    let admitted = state.world.state_mut().admit(root, Box::pin(future));
    debug_assert!(
        admitted.is_some(),
        "a new root region admits its first task"
    );
    Ok(std::future::poll_fn(move |cx| state.poll(cx)))
}

/// The part of a run that wakers and every [`Cx`] share. Another thread
/// reaches only this: to wake a task, to cancel a region, to drop a
/// handle, or to read the time.
pub(crate) struct RunShared {
    pub(crate) environment: crate::environment::RunEnvironment,
    pub(crate) mode: RunMode,
    /// A real run's clock.
    real: crate::world::RealClock,
    /// A lab's time, as the last turn left it, for reading outside a
    /// step.
    lab_now: LabNow,
    queue: Mutex<Queue>,
    /// What wakes a real run that waits on its thread.
    #[cfg(not(target_arch = "wasm32"))]
    bell: Option<crate::world::Bell>,
    /// The `Env` of the task being polled, lent to the steps it runs.
    pub(crate) lend: Lend<AsyncState, RunProc>,
}

/// What reaches a run from outside its tasks' steps, for its next turn.
#[derive(Default)]
struct Queue {
    /// Tasks woken, by their place in spawn order, in the order they were
    /// woken.
    woken: Vec<u64>,
    /// Handles dropped where the run's state was out of reach.
    released: Vec<Release>,
    /// Regions cancelled where the run's state was out of reach, and
    /// whether each was stopped with [`Cx::cancel`].
    cancels: Vec<(RegionId, bool)>,
    /// The waker of whatever polls the run.
    outer: Option<Waker>,
    /// The run is being polled now, so it looks at this queue before it
    /// returns and a wake need not wake `outer`.
    polling: bool,
}

impl Queue {
    fn is_empty(&self) -> bool {
        self.woken.is_empty() && self.released.is_empty() && self.cancels.is_empty()
    }
}

/// A handle into the run's state that went where the state was out of
/// reach.
pub(crate) enum Release {
    /// The last context of a region.
    Region(RegionId),
    /// The [`Task`](crate::Task) of the task spawned with this place.
    Join(u64),
    /// An interface's end of a link.
    End(LinkEnd),
}

impl RunShared {
    /// The time on the run's clock: the host's monotonic clock since the
    /// run started, or a lab's time.
    pub(crate) fn now(&self) -> Instant {
        match self.mode {
            RunMode::Real => self.real.now(),
            RunMode::Lab => Instant::from_since_start(self.lab_now.get()),
        }
    }

    /// Steps `step` with the `Env` of the task being polled, as a wait
    /// polled with `cx`. A wait left pending under a waker that is not the
    /// task's own leaves that waker with the task, which wakes it at the
    /// start of its next step, so whatever polls the wait polls it again.
    ///
    /// # Panics
    ///
    /// Outside the run's tasks, where no `Env` is lent.
    pub(crate) fn step_in<R>(
        &self,
        cx: &Context<'_>,
        step: impl for<'a, 'w> FnOnce(&'a mut Env<'w, AsyncState, RunProc>) -> Poll<R>,
    ) -> Poll<R> {
        let own = self.lend.is_polling(cx.waker());
        let polled = self.lend.borrow(|env| {
            let polled = step(env);
            if polled.is_pending() && !own {
                env.state().leave_stray(cx.waker());
            }
            polled
        });
        polled.unwrap_or_else(|| panic!("{OUTSIDE}"))
    }

    /// Calls `with` with the run's state, from inside one of its tasks.
    ///
    /// # Panics
    ///
    /// Outside the run's tasks.
    pub(crate) fn state<R>(&self, with: impl FnOnce(&mut AsyncState) -> R) -> R {
        self.try_state(with).unwrap_or_else(|| panic!("{OUTSIDE}"))
    }

    /// Calls `with` with the run's state if this is inside one of its
    /// tasks, and gives back what it returns; `None` outside.
    pub(crate) fn try_state<R>(&self, with: impl FnOnce(&mut AsyncState) -> R) -> Option<R> {
        self.lend.borrow(|env| with(env.state()))
    }

    /// Notes that task `seq` was woken, for the next turn to answer its
    /// ask.
    fn schedule(&self, seq: u64) {
        self.push(|q| q.woken.push(seq));
    }

    /// Hands the next turn `release`.
    pub(crate) fn release(&self, release: Release) {
        self.push(|q| q.released.push(release));
    }

    /// Hands the next turn a cancel of `region`.
    pub(crate) fn cancel_later(&self, region: RegionId, stop: bool) {
        self.push(|q| q.cancels.push((region, stop)));
    }

    /// Puts something in the queue, and wakes the run if it is not being
    /// polled.
    fn push(&self, put: impl FnOnce(&mut Queue)) {
        let outer = {
            let mut q = self.queue.lock();
            put(&mut q);
            if q.polling { None } else { q.outer.clone() }
        };
        if let Some(outer) = outer {
            outer.wake();
            #[cfg(not(target_arch = "wasm32"))]
            if let Some(bell) = &self.bell {
                bell.ring();
            }
        }
    }
}

/// The state of a run that only the future returned by [`run`] touches:
/// the world its tasks are procs of.
struct RunState {
    shared: Arc<RunShared>,
    world: RunWorld,
    /// The root region, which the world function runs in, held so that it
    /// stays while the run does.
    root: Option<Arc<RegionKey>>,
    /// The run's world has no attachments: its tasks reach sandboxes
    /// through interfaces.
    edge: Edge,
    /// A real run's wait for its deadline or its bell.
    #[cfg(not(target_arch = "wasm32"))]
    real: Option<crate::world::Real>,
    /// How many tasks the last idle point woke, until a turn steps more
    /// tasks than that: a turn that steps only those tasks, which then wait
    /// for the run to go idle again, found no work, and their new idle
    /// waits belong to the next idle point.
    idle_woken: Option<usize>,
    /// A real run's last turn left nothing to do: the next poll waits for
    /// the world's deadline or the bell before its turn.
    wait_first: bool,
    /// The queue's contents, swapped out at the start of each turn, so
    /// neither allocates again once both have grown to what the run
    /// needs.
    taken: Queue,
}

impl RunState {
    fn new(seed: Seed, mode: RunMode) -> std::io::Result<RunState> {
        #[cfg(not(target_arch = "wasm32"))]
        let real = match mode {
            RunMode::Real => Some(crate::world::Real::new()?),
            RunMode::Lab => None,
        };
        let shared = Arc::new(RunShared {
            environment: crate::environment::RunEnvironment::new(seed, mode),
            mode,
            #[cfg(not(target_arch = "wasm32"))]
            real: real
                .as_ref()
                .map_or_else(crate::world::RealClock::new, crate::world::Real::clock),
            #[cfg(target_arch = "wasm32")]
            real: crate::world::RealClock::new(),
            lab_now: LabNow::default(),
            queue: Mutex::new(Queue::default()),
            #[cfg(not(target_arch = "wasm32"))]
            bell: real.as_ref().map(crate::world::Real::bell),
            lend: Lend::new(),
        });
        Ok(RunState {
            shared,
            world: World::new(AsyncState::default()),
            root: None,
            edge: Edge::new(),
            #[cfg(not(target_arch = "wasm32"))]
            real,
            idle_woken: None,
            wait_first: false,
            taken: Queue::default(),
        })
    }

    /// One turn: answers the asks of the tasks woken since the last turn,
    /// in the order they were woken, applies what came from outside, makes
    /// the tasks spawned since procs, in the order they were spawned, and
    /// steps the world until no task is ready. Then either ends the run,
    /// comes back for another turn, wakes the idle waits, or waits for the
    /// next deadline: a lab moves its clock there, and a real run waits on
    /// its thread.
    fn poll(&mut self, cx: &mut Context<'_>) -> Poll<Result> {
        // A real run whose last turn left nothing to do waits on this
        // thread until its world's deadline, or until a wake rings its
        // bell, with the world's own wait.
        if std::mem::take(&mut self.wait_first) {
            #[cfg(not(target_arch = "wasm32"))]
            if let Some(real) = &mut self.real
                && let Err(error) = real.wait(&self.world, &self.edge)
            {
                return Poll::Ready(Err(error.into()));
            }
        }
        let old = {
            let mut q = self.shared.queue.lock();
            let old = match &q.outer {
                Some(w) if w.will_wake(cx.waker()) => None,
                _ => q.outer.replace(cx.waker().clone()),
            };
            q.polling = true;
            std::mem::swap(&mut q.woken, &mut self.taken.woken);
            std::mem::swap(&mut q.released, &mut self.taken.released);
            std::mem::swap(&mut q.cancels, &mut self.taken.cancels);
            old
        };
        drop(old);
        self.begin();
        let before = self.world.state().tasks.stepped;
        let now = self.shared.now().max(self.world.now());
        crate::world::turn(&mut self.world, &mut self.edge, now)
            .expect("a run's clock never moves back");
        let stepped = self.world.state().tasks.stepped - before;
        if self.shared.mode == RunMode::Lab {
            self.shared.lab_now.set(now.since_start());
        }

        let more = {
            let mut q = self.shared.queue.lock();
            q.polling = false;
            !q.is_empty()
        };
        let root = self.root.as_ref().expect("a run has its root region").id;
        let state = self.world.state_mut();
        if state.regions.live(root) == 0 && state.tasks.incoming.is_empty() {
            return Poll::Ready(self.end(root));
        }
        let more = more || !state.tasks.incoming.is_empty() || state.wake_all;
        // An idle wait that follows another with no work in between waits
        // for the next idle point, so a task that loops on idle lets time
        // pass.
        let repeated = self
            .idle_woken
            .take()
            .is_some_and(|woken| stepped <= woken as u64);
        if !more && !state.idle.is_empty() && !repeated {
            self.idle_woken = Some(state.idle.len());
            for waker in std::mem::take(&mut state.idle).into_values() {
                waker.wake();
            }
            cx.waker().wake_by_ref();
            return Poll::Pending;
        }
        if more {
            // Give the executor its turn too, then come back.
            cx.waker().wake_by_ref();
            return Poll::Pending;
        }
        match self.shared.mode {
            RunMode::Lab => {
                let Some(at) = self.world.deadline() else {
                    return Poll::Ready(Err(std::io::Error::other(
                        "lab deadlock: live tasks have no runnable work or finite deadline",
                    )
                    .into()));
                };
                // smoltcp represents elapsed time as signed microseconds.
                if at.since_start() > Duration::from_micros(i64::MAX as u64) {
                    return Poll::Ready(Err(std::io::Error::other(
                        "lab time exceeds the signed microsecond clock range",
                    )
                    .into()));
                }
                self.shared.lab_now.set(at.since_start());
            }
            // The next poll waits first, so this one returns once its turn
            // is done.
            RunMode::Real => self.wait_first = true,
        }
        cx.waker().wake_by_ref();
        Poll::Pending
    }

    /// The start of a turn: what came from outside the tasks' steps since
    /// the last turn, then the tasks spawned since.
    fn begin(&mut self) {
        for release in self.taken.released.drain(..) {
            let state = self.world.state_mut();
            match release {
                Release::Region(id) => state.regions.release(id),
                Release::Join(seq) => drop(state.joins.remove(&seq)),
                Release::End(end) => {
                    state.closed_at(end);
                    self.world.close(end);
                }
            }
        }
        for (region, stop) in self.taken.cancels.drain(..) {
            self.world.state_mut().cancel_region(region, stop);
        }
        for seq in self.taken.woken.drain(..) {
            let ask = self
                .world
                .state()
                .tasks
                .live
                .get(&seq)
                .and_then(|entry| entry.ask);
            if let Some(ask) = ask {
                self.world.answer(ask);
            }
        }
        let state = self.world.state_mut();
        if std::mem::take(&mut state.wake_all) {
            let asks: Vec<_> = state
                .tasks
                .live
                .values()
                .filter_map(|entry| entry.ask)
                .collect();
            for ask in asks {
                self.world.answer(ask);
            }
        }
        let incoming = std::mem::take(&mut self.world.state_mut().tasks.incoming);
        for new in incoming {
            let task = Async::new(&self.shared, new.seq, new.future);
            let id = self.world.spawn(None, task);
            if let Some(entry) = self.world.state_mut().tasks.live.get_mut(&new.seq) {
                entry.proc = Some(id);
            }
        }
    }

    /// The end of a run whose tasks have all ended: the root region's first
    /// error, if any.
    fn end(&mut self, root: RegionId) -> Result {
        let result = match self.world.state_mut().regions.take_error(root) {
            Some(e) => Err(e),
            None => Ok(()),
        };
        if let Err(still) = self.shared.environment.budgets.check_at_zero() {
            let ended = match &result {
                Ok(()) => "The world ended without an error".to_string(),
                Err(e) => format!("The world ended with an error: {e}"),
            };
            panic!(
                "the lab ended with bytes still charged, held by nothing in the world: {still}. A \
                 charge was forgotten, or what holds it is kept alive by a reference cycle. \
                 {ended}"
            );
        }
        result
    }
}

impl Drop for RunState {
    fn drop(&mut self) {
        // Every task, dropped in spawn order. A task never placed is
        // dropped with the world's state.
        let procs: Vec<_> = self
            .world
            .state()
            .tasks
            .live
            .values()
            .filter_map(|entry| entry.proc)
            .collect();
        for id in procs {
            self.world.cancel(id);
        }
        // Whatever polled the run is not woken again.
        let outer = self.shared.queue.lock().outer.take();
        drop(outer);
    }
}

/// A lab's time, readable without a lock. One writer, the run's own
/// future, and any number of readers: a sequence lock over atomics. The
/// sequence is odd while a write is under way, and a reader that saw it
/// odd, or saw it change, reads again.
#[derive(Default)]
struct LabNow {
    sequence: AtomicU64,
    secs: AtomicU64,
    nanos: AtomicU32,
}

impl LabNow {
    fn get(&self) -> Duration {
        loop {
            let before = self.sequence.load(Ordering::Acquire);
            let secs = self.secs.load(Ordering::Relaxed);
            let nanos = self.nanos.load(Ordering::Relaxed);
            fence(Ordering::Acquire);
            let after = self.sequence.load(Ordering::Relaxed);
            if before == after && before.is_multiple_of(2) {
                return Duration::new(secs, nanos);
            }
            std::hint::spin_loop();
        }
    }

    /// Sets the time. Only the run's future writes it.
    fn set(&self, now: Duration) {
        let sequence = self.sequence.load(Ordering::Relaxed);
        self.sequence
            .store(sequence.wrapping_add(1), Ordering::Relaxed);
        fence(Ordering::Release);
        self.secs.store(now.as_secs(), Ordering::Relaxed);
        self.nanos.store(now.subsec_nanos(), Ordering::Relaxed);
        self.sequence
            .store(sequence.wrapping_add(2), Ordering::Release);
    }
}

#[cfg(test)]
mod tests;
