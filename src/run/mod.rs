//! [`run`] and [`lab`]: async world code, run as the procs of a world.
//!
//! A run is a `World<AsyncState, Proc<AsyncProcs>>`: each task is an [`Async`] proc,
//! and the future [`run`] returns takes one turn of that world each time
//! it is polled. The world orders the tasks, keeps the clock, and holds
//! the links of every [`pair`](crate::pair). A task reaches it through
//! the [`Env`](crate::world::Env) its step was given, which it lends to
//! the code it polls ([`Cx::run`]).

use fictionet::sync::Mutex;
use std::future::Future;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::task::{Context, Poll, Waker};

use crate::time::{Duration, Instant};
use crate::world::{AskId, Edge, Env, LinkEnd, Turn, World};
use crate::{Cx, Result, Seed};

pub mod fabric;
pub(crate) mod http;
pub use http::{Later, UpgradeHandler, serve_http};
mod stack;
mod tls;
pub use stack::{RunTunnel, StreamRun, datagrams, stream, tunnel, tunnel_step};
#[cfg(feature = "explore")]
pub use stack::{datagrams_explored, datagrams_recreated, stream_explored};
pub use tls::{TlsFactory, TlsOpening, tls_state};
mod lend;
mod quic;
mod region;
mod task;

mod job;
pub(crate) use job::{RegionWork, in_job_region};
mod keeping;
pub use keeping::{Keeping, KeptWorks, WorkProc};
mod outside;
pub use self::job::{
    InRegion, JobRegion, JobStart, KeptAsk, RunBoxed, RunBoxedWork, RunPickStep, RunWork, Spawn,
    Spawned, TaskWorks, Waking,
};
pub use self::outside::{Outside, outside};

pub(crate) use self::lend::Lend;
pub(crate) use self::region::{RegionId, RegionKey};
pub use self::task::{Async, AsyncProcs, AsyncState, RunOwn, RunWake};

/// The proc type of the run's world: the stdlib's proc enum, with the
/// run's tasks as its own procs and boxed stacks above its connections.
/// [`RunStep`](crate::RunStep) bounds a step of a world with this proc
/// type, and a connection of a run is a [`RunConnection`].
pub type RunProc = crate::stdlib::Proc<AsyncProcs>;

/// A connection that works in the run's world, which async code moves on
/// with [`Cx::until_cancelled`]: a
/// [`Connection<AsyncState, RunProc>`](crate::stdlib::network::Connection),
/// by a shorter name, as [`RunStep`](crate::RunStep) is for a step.
/// Every such connection is one.
pub trait RunConnection: crate::stdlib::network::Connection<AsyncState, RunProc> {}

impl<C: crate::stdlib::network::Connection<AsyncState, RunProc> + ?Sized> RunConnection for C {}

/// A datagram socket that works in the run's world: a
/// [`DatagramSocket<AsyncState, RunProc>`](crate::stdlib::network::DatagramSocket),
/// by a shorter name. Every such socket is one.
pub trait RunDatagramSocket: crate::stdlib::network::DatagramSocket<AsyncState, RunProc> {}

impl<D: crate::stdlib::network::DatagramSocket<AsyncState, RunProc> + ?Sized> RunDatagramSocket
    for D
{
}

/// A connection of the run's world of any type, boxed, as lists of
/// connections of different types hold them.
pub type BoxedConnection = Box<dyn crate::stdlib::network::Connection<AsyncState, RunProc>>;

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
/// [`Cx::spawn`] is a proc of one world, a `World<AsyncState, Proc<AsyncProcs>>`,
/// stepped inside this same future, so `run` needs no executor of its own.
/// With timers, poll it with [`block_on`](crate::block_on) on its own thread; from tokio use `std::thread::spawn(|| fictionet::block_on(fictionet::run(..)))`.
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
/// Each poll of the future is one turn of the world. A turn starts with the
/// tasks woken since the last turn, in the order they were woken, then the
/// tasks spawned since, in the order they were spawned. A task the world
/// readies during the turn, as a packet sent to its [`End`](crate::End)
/// does, is polled in that same turn, in the order the world readied it,
/// so a packet crosses a chain of tasks in one turn. What a waker wakes,
/// such as a join, a timer, [`Cx::yield_now`](crate::Cx::yield_now) or
/// work outside the run, is polled in the next turn, since a waker can
/// fire from any thread.
///
/// A turn is not a length of time. A lab moves its clock only when no
/// task is ready, and a real run reads its clock once a turn, so which
/// turn a packet arrives in says nothing about when. A packet takes time
/// only where the world gives it some: a link through a
/// [`Shaper`](crate::stdlib::network::Shaper) adds its delay, and
/// an end from [`pair`](crate::pair) adds none.
///
/// A task gives the thread back whenever it waits. The run polls a task at
/// most 64 times in one turn for the world's readies, and then leaves it
/// for the next turn, so two tasks that answer each other forever still
/// let the run read its clock and apply cancels from outside. A task that
/// always has more to do, such as a loop on a busy `End` whose
/// [`Cx::recv`](crate::Cx::recv) is always ready, calls `yield_now` now
/// and then. Every stdlib task yields after at most 64 packets or messages
/// in a row. Code that blocks the thread stops every task in the run.
///
/// When no task is ready, the future returns pending without waking
/// itself. It reports its next deadline to [`block_on`](crate::block_on),
/// which waits until that deadline or a task's waker wakes it. A run with
/// a timer panics outside `block_on`; a run waiting only on wakers works
/// on any executor. One run uses one core. In a browser `block_on` polls
/// repeatedly because the thread cannot sleep.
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
    run_with(seed, RunMode::Real, world).await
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
    run_with(seed, RunMode::Lab, world).await
}

/// A run of `world` on the clock `mode` names, as one future.
fn run_with<F, Fut>(seed: Seed, mode: RunMode, world: F) -> impl Future<Output = Result> + Send
where
    F: FnOnce(Cx) -> Fut + Send,
    Fut: Future<Output = Result> + Send + 'static,
{
    let mut state = RunState::new(seed, mode);
    let root = state.world.state_mut().regions.add(None);
    let key = RegionKey::new(root, &mut state.world.state_mut().regions, &state.shared);
    state.root = Some(key.clone());
    let shared = state.shared.clone();
    let cx = Cx {
        run: shared.clone(),
        region: key,
        job_lease: None,
    };
    // The world function runs before any task: what it does with its `Cx`
    // reaches the state through the run's setup slot.
    *shared.setup.lock() = Some(std::mem::take(state.world.state_mut()));
    let future = world(cx);
    *state.world.state_mut() = shared
        .setup
        .lock()
        .take()
        .expect("the setup slot holds the state until the world function returns");
    let admitted = state.world.state_mut().admit(root, Box::pin(future));
    debug_assert!(
        admitted.is_some(),
        "a new root region admits its first task"
    );
    std::future::poll_fn(move |cx| state.poll(cx))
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
    queue: Arc<Inbox>,
    /// The `Env` of the task being polled, lent to the steps it runs.
    pub(crate) lend: Lend<AsyncState, RunProc>,
    /// The run's state while the world function itself runs, before the
    /// run's first turn: its setup reaches the state here, since no task
    /// is polled yet. `None` from then on.
    setup: Mutex<Option<AsyncState>>,
    /// Connections from attach whose sandboxes the world's tasks took
    /// since the last turn, which the next turn starts moving frames for.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    attached: Mutex<Vec<crate::listen::Socket>>,
}

/// What reaches a run from outside its tasks' steps, for its next turn.
#[derive(Default)]
struct Queue {
    /// Tasks woken, by their place in spawn order, in the order they were
    /// woken.
    woken: Vec<u64>,
    /// Asks of steps that are not tasks, answered by the wakers of their
    /// jobs ([`Spawned`]), in the order they were answered.
    asks: Vec<AskId>,
    /// Outside work woken, by the ask of its step ([`Outside`]), in the
    /// order it was woken.
    outside: Vec<AskId>,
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
        self.woken.is_empty()
            && self.asks.is_empty()
            && self.outside.is_empty()
            && self.released.is_empty()
            && self.cancels.is_empty()
    }
}

/// The [`Queue`], shared by the run and the wakers of its tasks. A waker
/// holds it, not the whole [`RunShared`], so a wake reaches it without
/// upgrading a weak handle: it holds nothing that leads back to a waker.
/// A wake after the run has gone lands in a queue nothing reads.
#[derive(Default)]
pub(super) struct Inbox(Mutex<Queue>);

impl Inbox {
    fn lock(&self) -> crate::sync::MutexGuard<'_, Queue> {
        self.0.lock()
    }

    /// Puts something in the queue, and wakes the run if it is not being
    /// polled.
    fn push(&self, put: impl FnOnce(&mut Queue)) {
        let outer = {
            let mut q = self.lock();
            put(&mut q);
            if q.polling { None } else { q.outer.clone() }
        };
        if let Some(outer) = outer {
            outer.wake();
        }
    }

    /// Notes that task `seq` was woken, for the next turn to answer its
    /// ask.
    pub(super) fn schedule(&self, seq: u64) {
        self.push(|q| q.woken.push(seq));
    }

    /// Notes that ask `ask` of a step that is not a task was answered,
    /// for the next turn to hand the world.
    pub(super) fn answer(&self, ask: AskId) {
        self.push(|q| q.asks.push(ask));
    }

    /// Notes that the outside work of ask `ask` was woken, for the next
    /// turn to poll it ([`Outside`]).
    pub(super) fn outside(&self, ask: AskId) {
        self.push(|q| q.outside.push(ask));
    }
}

/// A handle into the run's state that went where the state was out of
/// reach.
pub(crate) enum Release {
    /// The last context of a region.
    Region(RegionId),
    /// The [`Task`](crate::Task) of the task spawned with this place.
    Join(u64),
    /// An ask kept outside the steps of the proc that made it ([`KeptAsk`]).
    Ask(AskId),
    /// Outside work whose waiting step was dropped.
    Outside(AskId),
    /// A resource owner whose handle was released outside a step.
    Proc(crate::world::ProcId),
    /// A reset whose native transport must run even after its last frontend drops.
    ConnectionReset(
        crate::world::ProcId,
        Option<crate::stdlib::services::stack::TunnelConn>,
    ),
    /// A machine command submitted while its fabric was out of reach.
    Fabric(
        crate::stdlib::network::net::FabricId,
        crate::stdlib::network::net::Change,
    ),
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
        let polled = polled.unwrap_or_else(|| panic!("{OUTSIDE}"));
        self.cancel_queued();
        polled
    }

    /// Applies the cancels made while the task's `Env` was out, as by a
    /// connection that cancels a region in its call: a cancel inside the
    /// run is seen once the call returns, not at the next turn.
    pub(crate) fn cancel_queued(&self) {
        let cancels = std::mem::take(&mut self.queue.lock().cancels);
        if cancels.is_empty() {
            return;
        }
        let applied = self.lend.borrow(|env| {
            for &(region, stop) in &cancels {
                env.state().cancel_region(region, stop);
            }
        });
        if applied.is_none() {
            // The `Env` is out further up: the next turn applies them.
            self.queue.lock().cancels.extend(cancels);
        }
    }

    /// Calls `with` with the run's state, from inside one of its tasks or
    /// from the world function, before the run's first turn.
    ///
    /// # Panics
    ///
    /// Outside the run's tasks.
    pub(crate) fn state<R>(&self, with: impl FnOnce(&mut AsyncState) -> R) -> R {
        self.try_state(with).unwrap_or_else(|| panic!("{OUTSIDE}"))
    }

    /// Calls `with` with the run's state if this is inside one of its
    /// tasks, or in the world function before the run's first turn, and gives
    /// back what it returns; `None` elsewhere.
    pub(crate) fn try_state<R>(&self, with: impl FnOnce(&mut AsyncState) -> R) -> Option<R> {
        let mut with = Some(with);
        let lent = self
            .lend
            .borrow(|env| with.take().map(|with| with(env.state())));
        match lent.flatten() {
            Some(result) => Some(result),
            None => {
                let with = with?;
                self.setup.lock().as_mut().map(with)
            }
        }
    }

    /// Hands the next turn `release`.
    pub(crate) fn release(&self, release: Release) {
        self.queue.push(|q| q.released.push(release));
    }

    /// Hands the run `socket`, attached to its world by a task, to move
    /// its frames from the next turn on.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    pub(crate) fn attached(&self, socket: crate::listen::Socket) {
        self.attached.lock().push(socket);
    }

    /// Hands the next turn a cancel of `region`.
    pub(crate) fn cancel_later(&self, region: RegionId, stop: bool) {
        self.queue.push(|q| q.cancels.push((region, stop)));
    }
}

/// The state of a run that only the future returned by [`run`] touches:
/// the world its tasks are procs of.
struct RunState {
    /// The deadline handed to the executor, cleared whenever this run polls.
    wait: Arc<crate::block_on::Wait>,
    shared: Arc<RunShared>,
    world: RunWorld,
    /// The root region, which the world function runs in, held so that it
    /// stays while the run does.
    root: Option<Arc<RegionKey>>,
    /// The loop's side of the world's attachments: the lanes of each
    /// connection from attach a task took ([`Socket`](crate::listen::Socket)).
    /// Sandboxes from [`Attacher::attach`](crate::Attacher::attach) reach
    /// the world through ends of a [`pair`](crate::pair) instead.
    edge: Edge,
    /// The connections from attach the world's attachments move frames
    /// through.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    sockets: Vec<crate::listen::Socket>,
    /// The world ends of detached attachments under which the run left a
    /// note of how they ended, until each end has closed.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    noted: Vec<LinkEnd>,
    /// How many tasks the last idle point woke, until a turn steps more
    /// tasks than that: a turn that steps only those tasks, which then wait
    /// for the run to go idle again, found no work, and their new idle
    /// waits belong to the next idle point.
    idle_woken: Option<usize>,
    /// The queue's contents, swapped out at the start of each turn, so
    /// neither allocates again once both have grown to what the run
    /// needs.
    taken: Queue,
    /// The outside work the run polls on its own side ([`Outside`]).
    outside: outside::Jobs,
}

impl RunState {
    fn new(seed: Seed, mode: RunMode) -> RunState {
        let shared = Arc::new(RunShared {
            environment: crate::environment::RunEnvironment::new(seed, mode),
            mode,
            real: crate::world::RealClock::new(),
            lab_now: LabNow::default(),
            queue: Arc::default(),
            lend: Lend::new(),
            setup: Mutex::new(None),
            #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
            attached: Mutex::new(Vec::new()),
        });
        let mut tasks = AsyncState::default();
        tasks.run = Arc::downgrade(&shared);
        RunState {
            wait: Arc::default(),
            world: World::new(tasks),
            shared,
            root: None,
            edge: Edge::new(),
            #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
            sockets: Vec::new(),
            #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
            noted: Vec::new(),
            idle_woken: None,
            taken: Queue::default(),
            outside: outside::Jobs::default(),
        }
    }

    /// One turn: answers the asks of the tasks woken since the last turn,
    /// in the order they were woken, applies what came from outside, makes
    /// the tasks spawned since procs, in the order they were spawned, and
    /// steps the world until no task is ready. Then either ends the run,
    /// comes back for another turn, wakes the idle waits, or waits for the
    /// next deadline: a lab moves its clock there, and a real run reports
    /// it to the executor.
    ///
    /// # Panics
    ///
    /// If the world ends a task for a misstep: the run steps a task again
    /// only when it has work, so a task cannot misstep, and one that does
    /// marks a bug in the runtime.
    fn poll(&mut self, cx: &mut Context<'_>) -> Poll<Result> {
        self.wait.clear();
        let old = {
            let mut q = self.shared.queue.lock();
            let old = match &q.outer {
                Some(w) if w.will_wake(cx.waker()) => None,
                _ => q.outer.replace(cx.waker().clone()),
            };
            q.polling = true;
            std::mem::swap(&mut q.woken, &mut self.taken.woken);
            std::mem::swap(&mut q.asks, &mut self.taken.asks);
            std::mem::swap(&mut q.outside, &mut self.taken.outside);
            std::mem::swap(&mut q.released, &mut self.taken.released);
            std::mem::swap(&mut q.cancels, &mut self.taken.cancels);
            old
        };
        drop(old);
        self.begin();
        #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
        self.read_sockets(cx.waker());
        let now = self.shared.now().max(self.world.now());
        self.edge.offer(&mut self.world);
        self.world
            .advance(now)
            .expect("a run's clock never moves back");
        let mut stepped = 0;
        loop {
            if let Some((id, misstep)) = self.world.next_misstep() {
                settled(Turn::Ended(id, misstep));
            }
            let Some(turn) = self.world.step_one() else {
                break;
            };
            stepped += 1;
            if let Some(misstep) = turn.misstep {
                settled(Turn::Ended(turn.id, misstep));
            }
        }
        assert!(
            self.world.deadline().is_none_or(|at| at > now),
            "a settled turn waits for a future time"
        );
        self.edge.pull(&mut self.world);
        #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
        self.write_sockets();
        if self.shared.mode == RunMode::Lab {
            self.shared.lab_now.set(now.since_start());
        }

        let more = {
            let mut q = self.shared.queue.lock();
            q.polling = false;
            !q.is_empty()
        };
        // Frames that can move without time moving come in the next turn:
        // a turn offers the world at most a turn's frames of each
        // attachment, so a sandbox that always has more lets time pass.
        let more = more || self.edge.busy(&self.world) || self.sockets_unread();
        let root = self.root.as_ref().expect("a run has its root region").id;
        let state = self.world.state_mut();
        if state.regions.live(root) == 0 && state.tasks.incoming.is_empty() {
            #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
            self.flush_sockets();
            return Poll::Ready(self.end(root));
        }
        let more =
            more || !state.tasks.incoming.is_empty() || state.wake_all || !state.outside.is_empty();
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
                    // Outside work in flight wakes the run when it is done.
                    if !self.outside.is_empty() {
                        return Poll::Pending;
                    }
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
                if at.since_start().as_nanos() > u128::from(u64::MAX) {
                    return Poll::Ready(Err(std::io::Error::other(
                        "lab time exceeds the unsigned nanosecond clock range",
                    )
                    .into()));
                }
                self.shared.lab_now.set(at.since_start());
                cx.waker().wake_by_ref();
            }
            RunMode::Real => {
                if let Some(at) = self.world.deadline() {
                    crate::block_on::deadline(&self.wait, self.shared.real, at, cx.waker());
                }
            }
        }
        Poll::Pending
    }

    /// The start of a turn: what came from outside the tasks' steps since
    /// the last turn, then the tasks spawned since.
    fn begin(&mut self) {
        self.world.state_mut().tasks.turn += 1;
        for release in self.taken.released.drain(..) {
            let state = self.world.state_mut();
            match release {
                Release::Region(id) => state.regions.release(id),
                Release::Join(seq) => drop(state.joins.remove(&seq)),
                Release::End(end) => self.world.close(end),
                Release::Ask(ask) => self.world.forget(ask),
                Release::Proc(proc) => self.world.ring(proc),
                Release::ConnectionReset(proc, stream) => {
                    crate::stdlib::network::Network::network(state).abort(proc);
                    drop(stream);
                    self.world.ring(proc);
                }
                Release::Fabric(fabric, change) => {
                    crate::stdlib::network::net::change(&mut self.world, fabric, change);
                }
                Release::Outside(ask) => {
                    state.outside.cancelled.push(ask);
                    self.world.forget(ask);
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
        self.outside
            .turn(&mut self.world, &self.shared.queue, &mut self.taken.outside);
        for ask in self.taken.asks.drain(..) {
            self.world.answer(ask);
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
            let waker = task.waker().clone();
            let id = self.world.spawn(None, task);
            if let Some(entry) = self.world.state_mut().tasks.live.get_mut(&new.seq) {
                entry.proc = Some(id);
                entry.waker = Some(waker);
            }
        }
    }

    /// Starts moving the frames of the connections the world's tasks
    /// attached since the last turn, and reads each connection into its
    /// ingress lane while the lane has room. `waker` is woken when one has
    /// more to read.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    fn read_sockets(&mut self, waker: &Waker) {
        self.place_sockets();
        for socket in &mut self.sockets {
            socket.read(waker);
        }
    }

    /// Starts moving the frames of the connections the world's tasks
    /// attached since this was last called.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    fn place_sockets(&mut self) {
        let arrived = std::mem::take(&mut *self.shared.attached.lock());
        for socket in arrived {
            self.edge
                .add(socket.id, socket.ingress.clone(), socket.egress.clone());
            self.sockets.push(socket);
        }
    }

    /// Writes out everything the world sent to its sandboxes, for a run
    /// that has ended: no turn comes to pull it, and what the world sent
    /// before it ended reaches the sandbox, as a send on a socket does
    /// before the socket is closed.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    fn flush_sockets(&mut self) {
        self.place_sockets();
        loop {
            self.edge.pull(&mut self.world);
            let pulled = self.sockets.iter().any(|socket| !socket.egress.is_empty());
            for socket in &mut self.sockets {
                socket.write();
            }
            if !pulled {
                return;
            }
        }
    }

    /// Writes what the turn pulled from the world to each connection, and
    /// lets go of each attachment that is over: one whose world end world
    /// code closed, and one whose sandbox has gone once every frame it
    /// sent has been offered. Its attachment is detached, so world code
    /// reads what came in before and then `Closed`, and its node is
    /// retired.
    ///
    /// When the sandbox has gone, the run first leaves a note of the frames
    /// it sent that were dropped before world code could read them, under
    /// the attachment's world end, for the fabric that reads that end
    /// ([`NetState::end_with`](crate::stdlib::network::NetState::end_with)).
    /// A note no fabric took is forgotten once that end has closed.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    fn write_sockets(&mut self) {
        use crate::stdlib::network::Network;
        use crate::stdlib::network::net::{Dropped, Ending};
        let (world, edge, noted) = (&mut self.world, &mut self.edge, &mut self.noted);
        self.sockets.retain_mut(|socket| {
            socket.write();
            let open = world.attachment_open(socket.id);
            let over = !open || socket.done();
            if over {
                let dropped = Dropped {
                    oversized: world.dropped(socket.id).unwrap_or(0),
                    unpaid: socket.unpaid(),
                };
                if let Some(end) = world.end(socket.id)
                    && open
                    && dropped != Dropped::default()
                {
                    world
                        .state_mut()
                        .network()
                        .end_with(end, Ending { dropped });
                    noted.push(end);
                }
                edge.remove(socket.id);
                world.detach(socket.id);
                world.retire_budget(socket.node);
            }
            !over
        });
        noted.retain(|&end| {
            let open = world.end_open(end);
            if !open {
                world.state_mut().network().ended(end);
            }
            open
        });
    }

    /// Whether a connection has packets to read that nothing will wake the
    /// run for: one a task attached since the last turn, or one whose read
    /// stopped at a full lane that the world has taken from since.
    fn sockets_unread(&self) -> bool {
        #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
        return !self.shared.attached.lock().is_empty()
            || self.sockets.iter().any(crate::listen::Socket::unread);
        #[cfg(not(all(feature = "listen", not(target_arch = "wasm32"))))]
        false
    }

    fn retire_fabrics(&mut self) {
        use crate::stdlib::network::Network;
        let fabrics: Vec<_> = self.world.state_mut().network().fabric_procs().collect();
        for id in fabrics {
            self.world.cancel(id);
        }
    }

    /// The end of a run whose tasks have all ended: the root region's first
    /// error, if any.
    fn end(&mut self, root: RegionId) -> Result {
        let result = match self.world.state_mut().regions.take_error(root) {
            Some(e) => Err(e),
            None => Ok(()),
        };
        self.retire_fabrics();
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
        self.retire_fabrics();
        // Whatever polled the run is not woken again.
        let outer = self.shared.queue.lock().outer.take();
        drop(outer);
    }
}

/// A lab's elapsed nanoseconds, readable without a lock.
#[derive(Default)]
struct LabNow(AtomicU64);

impl LabNow {
    fn get(&self) -> Duration {
        Duration::from_nanos(self.0.load(Ordering::Relaxed))
    }

    /// Sets the time. Only the run's future writes it.
    fn set(&self, now: Duration) {
        self.0.store(
            u64::try_from(now.as_nanos()).expect("lab time fits its nanosecond clock"),
            Ordering::Relaxed,
        );
    }
}

/// Takes the turn a run's world took, which is settled: a task cannot
/// misstep, since the run steps it again only when it has work.
///
/// # Panics
///
/// On a turn the world ended for a misstep, which marks a bug in the
/// runtime.
fn settled(turned: Turn) {
    match turned {
        Turn::Settled => {}
        Turn::Ended(proc, misstep) => {
            panic!("a run's task {proc:?} misstepped, a bug in the runtime: {misstep}")
        }
    }
}

#[cfg(test)]
mod tests;
