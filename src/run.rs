use fictionet::sync::Mutex;
use std::collections::{BTreeMap, VecDeque};
use std::future::Future;
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering};
use std::sync::{Arc, Weak};
use std::task::{Context, Poll, Wake, Waker};

use crate::JoinError;
use crate::cx::{JoinState, Region, is_cancel};
use crate::{Cx, Result, Seed};

/// Runs a world in real time, as one future that any executor can poll.
///
/// `world` is called with the [`Cx`] of a new [region](Cx#regions), and
/// becomes the first task in it. Every task the world starts with
/// [`Cx::spawn`] is polled inside this same future, so `run` needs no
/// executor of its own. Without tokio, poll it with
/// [`block_on`](crate::block_on).
///
/// Time is the wall clock. That is what a run with a real sandbox needs,
/// because the sandbox's kernel and programs time out on real time. Real
/// sockets, Redis and the internet all work, and their times agree with
/// [`Cx::now`]. Libraries built on tokio need a tokio runtime to poll the
/// world, not [`block_on`](crate::block_on). Because the clock is real,
/// timings vary a little from run to run. [`lab`] runs the same world on
/// simulated time instead.
///
/// Randomness comes from `seed`: every random number the world draws
/// through its [`Cx`] is the next part of one stream started from it. Use
/// [`Seed::random`](crate::Seed::random) for a fresh seed, or
/// [`Seed::from_u64`](crate::Seed::from_u64) for a fixed one.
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
/// [`Cancelled`](crate::Cancelled) has not failed (see
/// [`Cx::spawn`]). After
/// [`Cx::cancel`](crate::Cx::cancel), the future returns `Ok(())`, unless a
/// task failed before the cancel.
///
/// A panic in the world or in any of its tasks is not caught. It unwinds
/// out of the future, and the run ends there, as if it were dropped.
///
/// Dropping the future stops everything immediately: the world and all of
/// its tasks are dropped, without waiting for them. Its regions count as
/// cancelled from then on, so a wait outside the run on one of its `Cx`
/// clones, such as in a tokio task, returns
/// [`Cancelled`](crate::Cancelled). A harness that runs the world in its
/// own process can drop the future when a sample ends.
///
/// The future is `Send`, so it runs on any tokio runtime, and world code can
/// hand [`Interface`](crate::Interface)s to tokio tasks. All of the world's
/// own tasks are still polled inside this one future, on one thread.
///
/// # Taking turns
///
/// `run` polls the tasks that are ready in turns, round-robin, so every
/// task gets a turn. That only works if each task gives the thread back,
/// which it does whenever it waits. A task that always has more to do, such
/// as a loop on a busy [`Interface`](crate::Interface) whose `recv` is
/// always ready, calls [`Cx::yield_now`](crate::Cx::yield_now) now and
/// then. Every stdlib task yields after at most 64 packets or messages in a
/// row, as tokio's tasks do with their budget. Code that blocks the thread
/// stops every task in the run.
///
/// One run uses one core. To use more cores, start more runs: one per
/// sample.
///
/// This `main` connects to a database before the world starts, and hands
/// the pool to the world. It uses tokio, because the database client does:
///
/// ```no_run
/// # mod sqlx {
/// #     pub struct PgPool;
/// #     impl PgPool {
/// #         pub async fn connect(_: &str) -> fictionet::Result<PgPool> { Ok(PgPool) }
/// #     }
/// # }
/// #[tokio::main]
/// async fn main() -> fictionet::Result {
///     let db = sqlx::PgPool::connect("postgres://...").await?;
///     let (attacher, attachments) = fictionet::attachments();
///     let socket = fictionet::WorldSocket::UnixSocket("/run/fictionet/world.sock".into());
///     let _listening = fictionet::listen(socket, attacher)?;
///     fictionet::run(fictionet::Seed::random(), |fcx| async move {
///         // Build the world with `fcx`, `attachments` and `db`.
/// #       let _ = (fcx, attachments, db);
///         Ok(())
///     }).await
/// }
/// ```
pub async fn run<F, Fut>(seed: Seed, world: F) -> Result
where
    F: FnOnce(Cx) -> Fut + Send,
    Fut: Future<Output = Result> + Send + 'static,
{
    run_with(RunShared::new(seed, crate::RunMode::Real), world).await
}

/// Runs a closed world on simulated time, for tests.
///
/// A lab runs the world on the same executor as [`run`], with randomness
/// from `seed` in the same way. Only the clock differs. It starts at zero,
/// and when every task is waiting it jumps to the earliest deadline, waking
/// timers due at the same instant in the order they were set. With a closed
/// world, the same seed and ordered inputs give the same results and
/// packets. This requires the world to use the run's clock, randomness and
/// task scheduling. [Repeatable runs](crate::guide::running#repeatable-runs)
/// lists the requirements and runtime boundaries.
///
/// The test plays the sandboxes as tasks of the lab, through
/// [`attachments`](crate::attachments). A lab whose tasks all wait with no
/// deadline ends with an error that says so; a wait with no deadline at all
/// never moves the clock. Host I/O, including [`listen`](crate::listen) and
/// web upstreams, is allowed. Its timing and inputs are up to the world author.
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
    run_with(RunShared::new(seed, crate::RunMode::Lab), world).await
}

/// Runs the world using the shared runtime services.
pub(crate) async fn run_with<F, Fut>(shared: Arc<RunShared>, world: F) -> Result
where
    F: FnOnce(Cx) -> Fut + Send,
    Fut: Future<Output = Result> + Send + 'static,
{
    let root = Region::root(Arc::downgrade(&shared));
    let mut state = RunState {
        shared: shared.clone(),
        root: root.clone(),
        tasks: Tasks::default(),
        turn: VecDeque::new(),
        incoming: Vec::new(),
    };
    let cx = Cx {
        run: shared.clone(),
        region: root.clone(),
        job_lease: None,
    };
    let future = world(cx);
    if root.try_start_task() {
        shared.queue.lock().incoming.push(NewTask {
            future: Box::pin(future),
            region: root,
            join: Arc::new(JoinState::default()),
        });
    } else {
        drop(future);
    }
    std::future::poll_fn(move |cx| state.poll(cx)).await
}

type BoxFuture = Pin<Box<dyn Future<Output = Result> + Send>>;

/// The part of a run that wakers and every [`Cx`] share.
pub(crate) struct RunShared {
    pub(crate) environment: Arc<crate::environment::RunEnvironment>,
    queue: Mutex<Queue>,
    /// The waker of the task the run is polling now, as `Waker::data`
    /// gives it, or null between polls.
    current: AtomicPtr<()>,
}

#[derive(Default)]
struct Queue {
    /// Tasks to poll in the next turn, in order.
    ready: VecDeque<TaskKey>,
    /// Tasks spawned since the last turn.
    incoming: Vec<NewTask>,
    /// The waker of whatever polls the run.
    outer: Option<Waker>,
    /// The run is being polled now, so it checks `ready` before it returns
    /// and wakes need not wake `outer`.
    polling: bool,
    /// A region was cancelled: poll every task once.
    wake_all: bool,
    /// The run was dropped.
    closed: bool,
    idle: BTreeMap<u64, Waker>,
    next_idle: u64,
    /// The last turn only ran the tasks an idle point woke, and they found
    /// no work: their new idle waits belong to the next idle point.
    idle_woken: bool,
}

struct NewTask {
    future: BoxFuture,
    region: Arc<Region>,
    join: Arc<JoinState>,
}

impl RunShared {
    pub(crate) async fn idle(&self) {
        struct Wait<'a> {
            run: &'a RunShared,
            key: Option<u64>,
        }
        impl Drop for Wait<'_> {
            fn drop(&mut self) {
                if let Some(key) = self.key {
                    let removed = self.run.queue.lock().idle.remove(&key);
                    drop(removed);
                }
            }
        }
        let mut wait = Wait {
            run: self,
            key: None,
        };
        std::future::poll_fn(|cx| {
            let mut q = self.queue.lock();
            let (key, outer) = if let Some(key) = wait.key {
                if !q.idle.contains_key(&key) {
                    return Poll::Ready(());
                }
                (key, None)
            } else {
                let key = q.next_idle;
                q.next_idle += 1;
                wait.key = Some(key);
                (key, if q.polling { None } else { q.outer.clone() })
            };
            let old = q.idle.insert(key, cx.waker().clone());
            drop(q);
            drop(old);
            if let Some(outer) = outer {
                outer.wake();
            }
            Poll::Pending
        })
        .await
    }

    fn new(seed: Seed, mode: crate::RunMode) -> Arc<Self> {
        let environment = Arc::new(crate::environment::RunEnvironment::new(seed, mode));
        Arc::new(Self {
            environment,
            queue: Mutex::new(Queue::default()),
            current: AtomicPtr::new(std::ptr::null_mut()),
        })
    }

    /// Whether `waker` is the waker of the task this run is polling right
    /// now. Such a task needs no cancel registration: cancelling any
    /// region polls every task of the run.
    pub(crate) fn is_polling(&self, waker: &Waker) -> bool {
        let current = self.current.load(Ordering::Relaxed);
        !current.is_null() && std::ptr::eq(current, waker.data())
    }

    /// Adds a task. Gives the future back if the run is gone.
    pub(crate) fn spawn(
        &self,
        future: BoxFuture,
        region: Arc<Region>,
        join: Arc<JoinState>,
    ) -> std::result::Result<(), BoxFuture> {
        let outer = {
            let mut q = self.queue.lock();
            if q.closed {
                return Err(future);
            }
            q.incoming.push(NewTask {
                future,
                region,
                join,
            });
            if q.polling { None } else { q.outer.clone() }
        };
        if let Some(w) = outer {
            w.wake();
        }
        Ok(())
    }

    fn schedule(&self, key: TaskKey) {
        let outer = {
            let mut q = self.queue.lock();
            if q.closed {
                return;
            }
            q.ready.push_back(key);
            if q.polling { None } else { q.outer.clone() }
        };
        if let Some(w) = outer {
            w.wake();
        }
    }

    /// Polls every task once more. Called when a region is cancelled, so
    /// that every wait sees it.
    pub(crate) fn wake_all(&self) {
        let outer = {
            let mut q = self.queue.lock();
            if q.closed {
                return;
            }
            q.wake_all = true;
            if q.polling { None } else { q.outer.clone() }
        };
        if let Some(w) = outer {
            w.wake();
        }
    }
}

/// The waker of one task: puts the task back in the queue.
struct TaskWaker {
    key: TaskKey,
    /// The task is in `ready` already.
    queued: AtomicBool,
    run: Weak<RunShared>,
}

impl Wake for TaskWaker {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref()
    }

    fn wake_by_ref(self: &Arc<Self>) {
        if !self.queued.swap(true, Ordering::AcqRel)
            && let Some(run) = self.run.upgrade()
        {
            run.schedule(self.key);
        }
    }
}

struct Slot {
    future: BoxFuture,
    task_waker: Arc<TaskWaker>,
    waker: Waker,
    region: Arc<Region>,
    join: Arc<JoinState>,
}

/// Where a task lives in [`Tasks`]: its slot, and which of the slot's tasks
/// it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct TaskKey {
    index: usize,
    generation: u64,
}

/// The live tasks of a run, each in a slot found by its index. A slot a
/// task leaves is used again under the next generation, so a wake for the
/// task that left finds nothing, and the table grows no further than the
/// most tasks live at once. The live tasks are also linked in spawn order,
/// the order a cancel polls them and a dropped run drops them.
#[derive(Default)]
struct Tasks {
    entries: Vec<Entry>,
    /// Slots with no task, the last freed on top.
    free: Vec<usize>,
    /// The oldest and newest live tasks.
    first: Option<usize>,
    last: Option<usize>,
}

struct Entry {
    generation: u64,
    task: Option<Slot>,
    /// The live tasks spawned just before and just after this one.
    before: Option<usize>,
    after: Option<usize>,
}

impl Tasks {
    /// Puts a task in a free slot, after every live task, and returns its
    /// key. `make` builds the task from its key.
    fn insert(&mut self, make: impl FnOnce(TaskKey) -> Slot) -> TaskKey {
        let index = match self.free.pop() {
            Some(index) => index,
            None => {
                self.entries.push(Entry {
                    generation: 0,
                    task: None,
                    before: None,
                    after: None,
                });
                self.entries.len() - 1
            }
        };
        let key = TaskKey {
            index,
            generation: self.entries[index].generation,
        };
        let last = self.last.replace(index);
        match last {
            Some(last) => self.entries[last].after = Some(index),
            None => self.first = Some(index),
        }
        let entry = &mut self.entries[index];
        entry.task = Some(make(key));
        entry.before = last;
        entry.after = None;
        key
    }

    /// The live task `key` names, if it is still there.
    fn get_mut(&mut self, key: TaskKey) -> Option<&mut Slot> {
        self.entries
            .get_mut(key.index)
            .filter(|entry| entry.generation == key.generation)
            .and_then(|entry| entry.task.as_mut())
    }

    /// Takes the live task `key` names out, and frees its slot for the next
    /// generation.
    fn remove(&mut self, key: TaskKey) -> Option<Slot> {
        let entry = self
            .entries
            .get_mut(key.index)
            .filter(|entry| entry.generation == key.generation)?;
        let task = entry.task.take()?;
        entry.generation += 1;
        let (before, after) = (entry.before.take(), entry.after.take());
        match before {
            Some(before) => self.entries[before].after = after,
            None => self.first = after,
        }
        match after {
            Some(after) => self.entries[after].before = before,
            None => self.last = before,
        }
        self.free.push(key.index);
        Some(task)
    }

    fn is_empty(&self) -> bool {
        self.first.is_none()
    }

    /// The live tasks' keys, in spawn order, to `each`.
    fn for_each(&self, mut each: impl FnMut(TaskKey, &Slot)) {
        let mut at = self.first;
        while let Some(index) = at {
            let entry = &self.entries[index];
            let task = entry.task.as_ref().expect("a linked slot holds a task");
            each(
                TaskKey {
                    index,
                    generation: entry.generation,
                },
                task,
            );
            at = entry.after;
        }
    }

    /// Takes the oldest live task out.
    fn pop_first(&mut self) -> Option<Slot> {
        let index = self.first?;
        let key = TaskKey {
            index,
            generation: self.entries[index].generation,
        };
        self.remove(key)
    }
}

/// Notes in the run which task waker it is polling, and clears the note
/// when the poll ends, even by a panic.
struct Polling<'a>(&'a AtomicPtr<()>);

impl<'a> Polling<'a> {
    fn enter(current: &'a AtomicPtr<()>, waker: &Waker) -> Self {
        // Relaxed is enough. The task's own poll reads it on this thread. A
        // waker compared from another thread was made after any waker that
        // once had its address was freed, which was after the store that
        // cleared this, so the load cannot see a freed waker's address.
        current.store(waker.data().cast_mut(), Ordering::Relaxed);
        Polling(current)
    }
}

impl Drop for Polling<'_> {
    fn drop(&mut self) {
        self.0.store(std::ptr::null_mut(), Ordering::Relaxed);
    }
}

/// The state of a run that only the future returned by [`run`] touches.
struct RunState {
    shared: Arc<RunShared>,
    root: Arc<Region>,
    /// Live tasks, including when their futures are dropped.
    tasks: Tasks,
    /// The tasks being polled in this turn. Swapped with the queue's
    /// `ready` at the start of each turn, so neither allocates again once
    /// both have grown to what the run needs.
    turn: VecDeque<TaskKey>,
    /// Tasks spawned since the last turn, swapped out of the queue the same
    /// way.
    incoming: Vec<NewTask>,
}

impl RunState {
    fn poll(&mut self, cx: &mut Context<'_>) -> Poll<Result> {
        let mut turn = std::mem::take(&mut self.turn);
        debug_assert!(turn.is_empty());
        let old = {
            let mut q = self.shared.queue.lock();
            let old = match &q.outer {
                Some(w) if w.will_wake(cx.waker()) => None,
                _ => q.outer.replace(cx.waker().clone()),
            };
            q.polling = true;
            std::mem::swap(&mut q.incoming, &mut self.incoming);
            for new in self.incoming.drain(..) {
                let key = self.tasks.insert(|key| {
                    let task_waker = Arc::new(TaskWaker {
                        key,
                        queued: AtomicBool::new(true),
                        run: Arc::downgrade(&self.shared),
                    });
                    Slot {
                        future: new.future,
                        waker: Waker::from(task_waker.clone()),
                        task_waker,
                        region: new.region,
                        join: new.join,
                    }
                });
                q.ready.push_back(key);
            }
            if std::mem::take(&mut q.wake_all) {
                self.tasks.for_each(|key, task| {
                    if !task.task_waker.queued.swap(true, Ordering::AcqRel) {
                        q.ready.push_back(key);
                    }
                });
            }
            std::mem::swap(&mut q.ready, &mut turn);
            old
        };
        drop(old);

        while let Some(key) = turn.pop_front() {
            let Some(slot) = self.tasks.get_mut(key) else {
                continue;
            };
            slot.task_waker.queued.store(false, Ordering::Release);
            let result = {
                let _polling = Polling::enter(&self.shared.current, &slot.waker);
                slot.future
                    .as_mut()
                    .poll(&mut Context::from_waker(&slot.waker))
            };
            if let Poll::Ready(result) = result {
                let slot = self.tasks.remove(key).expect("the task was just polled");
                let Slot {
                    future,
                    region,
                    join,
                    ..
                } = slot;
                // The order matters, because each step can wake code that
                // calls `Cx::cancel`, and a cancel discards later errors.
                // 1. The region takes the error before anything else runs.
                //    A cancel is not a failure: it is noted, not kept.
                let (joined, failed) = match result {
                    Ok(()) => (Ok(()), false),
                    Err(e) if is_cancel(&*e) => {
                        region.ended_by_cancel();
                        (Err(JoinError::Cancelled), false)
                    }
                    Err(e) => {
                        region.record_error(e.clone());
                        (Err(JoinError::Failed(e)), true)
                    }
                };
                // 2. Drop the work, so its interfaces close before a joiner
                //    or the region sees it as ended.
                drop(future);
                // 3. The joiner's result, before the failure cancels the
                //    region the joiner may be waiting in.
                join.finish(joined);
                // 4. The region counts the task as ended, and a failure
                //    cancels it.
                region.task_done(failed);
            }
        }

        // Keep the emptied queue for the next turn.
        self.turn = turn;
        let mut q = self.shared.queue.lock();
        q.polling = false;
        if self.tasks.is_empty() && q.incoming.is_empty() {
            drop(q);
            let result = match self.root.take_error() {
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
            return Poll::Ready(result);
        }
        let more = !q.ready.is_empty() || !q.incoming.is_empty() || q.wake_all;
        // An idle wait that follows another with no work in between waits for
        // the next idle point, so a task that loops on idle lets time pass.
        let repeated = std::mem::take(&mut q.idle_woken);
        let wake_idle = !more && !q.idle.is_empty() && !repeated;
        if wake_idle {
            q.idle_woken = true;
            let idle = std::mem::take(&mut q.idle);
            drop(q);
            for waker in idle.into_values() {
                waker.wake();
            }
            // A waker outside the run does not wake it, so come back: a lab
            // jumps its clock next if the wakeups gave no task work.
            cx.waker().wake_by_ref();
        } else if !more && self.shared.environment.clock.mode() == crate::RunMode::Lab {
            // Admission and the time jump share this boundary. A spawn or
            // wake cannot slip between checking the queue and advancing.
            let due = match self.shared.environment.clock.advance() {
                Ok(due) => due,
                Err(error) => return Poll::Ready(Err(error)),
            };
            drop(q);
            // Wakers may enqueue work or run arbitrary code: release both
            // queue and clock locks before invoking any of them.
            for waker in due {
                waker.wake();
            }
            cx.waker().wake_by_ref();
        } else if more {
            drop(q);
            // Give the executor its turn too, then come back.
            cx.waker().wake_by_ref();
        } else {
            drop(q);
            // In a browser, `block_on` holds the thread and polls the run over
            // and over, so no `setTimeout` fires: the run fires its own
            // timers as they come due.
            #[cfg(target_arch = "wasm32")]
            if self.shared.environment.clock.fire_due() {
                cx.waker().wake_by_ref();
            }
        }
        Poll::Pending
    }
}

impl Drop for RunState {
    fn drop(&mut self) {
        let (incoming, outer) = {
            let mut q = self.shared.queue.lock();
            q.closed = true;
            (std::mem::take(&mut q.incoming), q.outer.take())
        };
        drop(outer);
        // The dropped work, as its region and joiner see it ending.
        let mut ended: Vec<(Arc<Region>, Arc<JoinState>)> = incoming
            .iter()
            .map(|t| (t.region.clone(), t.join.clone()))
            .collect();
        self.tasks
            .for_each(|_, s| ended.push((s.region.clone(), s.join.clone())));
        for task in incoming {
            let NewTask {
                future,
                region,
                join,
            } = task;
            drop((future, region, join));
        }
        // Task destructors run in spawn order.
        let mut tasks = std::mem::take(&mut self.tasks);
        while let Some(slot) = tasks.pop_first() {
            let Slot {
                future,
                task_waker,
                waker,
                region,
                join,
                ..
            } = slot;
            drop((future, task_waker, waker, region, join));
        }
        // Work spawned while the tasks were dropped.
        let late = std::mem::take(&mut self.shared.queue.lock().incoming);
        drop(late);
        // Every region of the run is cancelled before any of them sees its
        // dropped work end, so a wait outside the run on one of its `Cx`
        // clones reads `Cancelled`.
        self.root.cancel();
        // Waits outside the run end too: joins of the dropped work, and
        // regions waiting for it, which count it as ended by the cancel.
        for (region, join) in ended {
            join.finish(Err(JoinError::Cancelled));
            region.ended_by_cancel();
            region.task_done(false);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::time::ms;
    use crate::{CancelWait, Cancelled, block_on};

    #[test]
    fn outer_waiter_replacement_and_close_release_wakers_outside_the_lock() {
        struct CheckDrop(Weak<RunShared>, Arc<AtomicBool>);
        impl Wake for CheckDrop {
            fn wake(self: Arc<Self>) {
                panic!("replacing or releasing a waiter must not wake it");
            }
        }
        impl Drop for CheckDrop {
            fn drop(&mut self) {
                assert!(self.0.upgrade().unwrap().queue.try_lock().is_some());
                self.1.store(true, Ordering::SeqCst);
            }
        }
        for close in [false, true] {
            let shared = RunShared::new(Seed::from_u64(0), crate::RunMode::Real);
            let root = Region::root(Arc::downgrade(&shared));
            let mut state = RunState {
                shared: shared.clone(),
                root,
                tasks: Tasks::default(),
                turn: VecDeque::new(),
                incoming: Vec::new(),
            };
            let dropped = Arc::new(AtomicBool::new(false));
            shared.queue.lock().outer = Some(Waker::from(Arc::new(CheckDrop(
                Arc::downgrade(&shared),
                dropped.clone(),
            ))));
            if close {
                drop(state);
            } else {
                assert!(
                    state
                        .poll(&mut Context::from_waker(Waker::noop()))
                        .is_ready()
                );
            }
            assert!(dropped.load(Ordering::SeqCst));
        }
    }

    /// The message of the panic `call` makes, if it makes one.
    fn panic_of(call: impl FnOnce()) -> Option<String> {
        let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(call)).err()?;
        panic
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
    }

    /// A lab whose world gives back every byte its budgets counted ends as
    /// usual, whatever its tasks charged on the way.
    #[test]
    fn a_lab_whose_budgets_end_at_zero_ends_as_usual() {
        let out = block_on(lab(Seed::from_u64(0), |fcx| async move {
            let budget = fcx.budget(1024);
            let held = budget.charge(100).unwrap();
            let task = fcx.spawn(move |fcx| async move {
                fcx.sleep(ms(5)).await?;
                drop(held);
                Ok(())
            });
            task.join(&fcx).await?;
            Ok(())
        }));
        assert!(out.is_ok(), "{out:?}");
    }

    /// A charge lost in a lab's world, here forgotten by a task, is still
    /// counted when the lab ends with nothing left to hold it: the lab
    /// panics and names where the budget was made and what it counts.
    #[test]
    fn a_lab_that_ends_with_bytes_still_charged_names_the_budget() {
        let message = panic_of(|| {
            let _ = block_on(lab(Seed::from_u64(0), |fcx| async move {
                let budget = fcx.budget(1024);
                std::mem::forget(budget.charge(100).unwrap());
                Ok(())
            }));
        })
        .expect("the lost bytes fail the lab");
        assert!(message.contains(file!()), "{message}");
        assert!(message.contains("still counts 100 bytes"), "{message}");
    }

    /// A `Cx::idle` polled outside the run, as by a harness that keeps a
    /// clone of the world's `Cx`, is woken when the run goes idle. The lab
    /// must still jump its clock after that, or its sleeping tasks never
    /// wake.
    #[test]
    fn a_lab_keeps_advancing_after_waking_an_idle_wait_outside_the_run() {
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let out = block_on(lab(Seed::from_u64(0), |fcx| async move {
                let outside = fcx.clone();
                let mut idle = Box::pin(async move { outside.idle().await });
                // Polled with a waker that is not this run's task, as a
                // harness thread would poll it.
                assert!(
                    idle.as_mut()
                        .poll(&mut Context::from_waker(Waker::noop()))
                        .is_pending()
                );
                fcx.sleep(ms(10)).await?;
                drop(idle);
                Ok(())
            }));
            #[expect(
                clippy::let_underscore_must_use,
                reason = "the receiver is gone only once recv_timeout below has failed the test"
            )]
            let _ = tx.send(out.map_err(|e| e.to_string()));
        });
        let out = rx
            .recv_timeout(std::time::Duration::from_secs(5))
            .expect("the lab stopped jumping its clock after the idle wakeup");
        assert_eq!(out, Ok(()));
    }

    /// A task that waits on `Cx::idle` until another task's timer has done
    /// its work is waiting too. Once it has seen the run idle, the lab must
    /// jump its clock, or the timer never comes and the lab spins forever.
    #[test]
    fn a_lab_jumps_its_clock_while_a_task_waits_on_idle_in_a_loop() {
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let out = block_on(lab(Seed::from_u64(0), |fcx| async move {
                let fired = Arc::new(AtomicBool::new(false));
                let set = fired.clone();
                fcx.spawn(move |fcx| async move {
                    fcx.sleep(ms(10)).await?;
                    set.store(true, Ordering::SeqCst);
                    Ok(())
                });
                while !fired.load(Ordering::SeqCst) {
                    fcx.idle().await?;
                }
                assert_eq!(fcx.now().since_start(), ms(10));
                Ok(())
            }));
            #[expect(
                clippy::let_underscore_must_use,
                reason = "the receiver is gone only once recv_timeout below has failed the test"
            )]
            let _ = tx.send(out.map_err(|e| e.to_string()));
        });
        let out = rx
            .recv_timeout(std::time::Duration::from_secs(5))
            .expect("the lab never jumped its clock while a task waited on idle");
        assert_eq!(out, Ok(()));
    }

    /// A splitmix64 step.
    fn next(state: &mut u64) -> u64 {
        *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Inserts and removes at random, against a model that keeps the live
    /// tasks in spawn order: a key finds its task while it lives and
    /// nothing after, the live tasks go round in spawn order, and the table
    /// never grows past the most tasks live at once.
    #[test]
    fn task_slots_match_a_spawn_order_model() {
        let shared = RunShared::new(Seed::from_u64(0), crate::RunMode::Lab);
        let root = Region::root(Arc::downgrade(&shared));
        let slot = |key, n: u64| {
            let task_waker = Arc::new(TaskWaker {
                key,
                queued: AtomicBool::new(false),
                run: Weak::new(),
            });
            Slot {
                // The future's output names the task, for the model.
                future: Box::pin(async move { Err(crate::Error::msg(n.to_string())) }),
                waker: Waker::from(task_waker.clone()),
                task_waker,
                region: root.clone(),
                join: Arc::new(JoinState::default()),
            }
        };
        let name = |task: &mut Slot| -> String {
            let mut cx = Context::from_waker(Waker::noop());
            match task.future.as_mut().poll(&mut cx) {
                Poll::Ready(Err(e)) => e.to_string(),
                _ => unreachable!("each test future is ready at once"),
            }
        };
        for seed in 1..=8u64 {
            let mut state = seed;
            let mut tasks = Tasks::default();
            // Live tasks in spawn order: (key, name).
            let mut model: Vec<(TaskKey, u64)> = Vec::new();
            let mut gone: Vec<TaskKey> = Vec::new();
            let mut most = 0;
            for n in 0..2_000u64 {
                let r = next(&mut state);
                if model.is_empty() || r % 5 < 3 {
                    let key = tasks.insert(|key| slot(key, n));
                    model.push((key, n));
                } else {
                    let (key, want) = model.remove((r >> 8) as usize % model.len());
                    let mut task = tasks.remove(key).expect("a live key finds its task");
                    assert_eq!(name(&mut task), want.to_string());
                    assert!(tasks.remove(key).is_none());
                    gone.push(key);
                }
                most = most.max(model.len());
                assert!(tasks.entries.len() <= most, "seed {seed}");
                for &key in &gone[gone.len().saturating_sub(8)..] {
                    assert!(
                        tasks.get_mut(key).is_none(),
                        "seed {seed}: a stale key found a task"
                    );
                }
                let mut order = Vec::new();
                tasks.for_each(|key, _| order.push(key));
                let want: Vec<TaskKey> = model.iter().map(|(key, _)| *key).collect();
                assert_eq!(order, want, "seed {seed}");
                assert_eq!(tasks.is_empty(), model.is_empty());
            }
            for (_, want) in model {
                let mut task = tasks.pop_first().expect("a live task is left");
                assert_eq!(name(&mut task), want.to_string());
            }
            assert!(tasks.is_empty());
        }
    }

    /// Tasks that end free their slots, and the tasks spawned after reuse
    /// them, so slot order and spawn order part. A wake kept from a task
    /// that ended never polls the task in its slot now, and a cancel polls
    /// the live tasks in spawn order.
    #[test]
    fn reused_slots_keep_wakes_apart_and_cancels_in_spawn_order() {
        use fictionet::sync::Mutex;
        block_on(lab(Seed::from_u64(0), |fcx| async move {
            let kept = Arc::new(Mutex::new(Vec::<Waker>::new()));
            for _ in 0..4 {
                let kept = kept.clone();
                let task = fcx.spawn(move |_| {
                    std::future::poll_fn(move |cx| {
                        kept.lock().push(cx.waker().clone());
                        Poll::Ready(Ok(()))
                    })
                });
                assert!(task.join(&fcx).await.is_ok());
            }
            let polls = Arc::new(Mutex::new(0usize));
            let cancels = Arc::new(Mutex::new(Vec::<usize>::new()));
            let (p, c) = (polls.clone(), cancels.clone());
            fcx.region(move |inner| async move {
                // Tasks 1 and 3 end at once; 6 and 7 take their slots.
                let spawn = |n: usize| {
                    let (polls, cancels) = (p.clone(), c.clone());
                    inner.spawn(move |fcx| {
                        std::future::poll_fn(move |_| {
                            *polls.lock() += 1;
                            if n == 1 || n == 3 {
                                return Poll::Ready(Ok(()));
                            }
                            if fcx.is_cancelled() {
                                cancels.lock().push(n);
                                return Poll::Ready(Ok(()));
                            }
                            Poll::Pending
                        })
                    });
                };
                (0..6).for_each(spawn);
                inner.yield_now().await?;
                inner.yield_now().await?;
                (6..8).for_each(spawn);
                inner.yield_now().await?;
                inner.yield_now().await?;
                let before = *p.lock();
                assert_eq!(before, 8, "each task was polled once");
                for waker in kept.lock().iter() {
                    waker.wake_by_ref();
                }
                inner.yield_now().await?;
                inner.yield_now().await?;
                assert_eq!(*p.lock(), before, "a stale wake polled a task");
                inner.cancel();
                Ok(())
            })
            .await?;
            assert_eq!(*cancels.lock(), [0, 2, 4, 5, 6, 7]);
            drop(polls);
            Ok(())
        }))
        .unwrap();
    }

    /// The run itself knows which task it polls. A task registering its own
    /// waker needs no cancel registration; any other waker, here a no-op
    /// one and the waker of another run's task polled inside this one, is
    /// registered. Between polls no waker counts as the task's, and the
    /// task still hears a cancel.
    #[test]
    fn only_the_task_being_polled_skips_the_cancel_registration() {
        block_on(lab(Seed::from_u64(0), |fcx| async move {
            let mut wait = CancelWait::default();
            let mut own = None;
            std::future::poll_fn(|cx| {
                assert!(!fcx.register_cancel(cx.waker(), &mut wait));
                own = Some(cx.waker().clone());
                Poll::Ready(())
            })
            .await;
            assert_eq!(fcx.region.foreign_waits(), 0);
            let own = own.unwrap();
            assert!(!fcx.run.is_polling(Waker::noop()));
            assert!(!fcx.register_cancel(Waker::noop(), &mut wait));
            assert_eq!(fcx.region.foreign_waits(), 1);
            // Another run, polled inside this task, has its own task.
            let outer = fcx.clone();
            block_on(lab(Seed::from_u64(1), move |inner| async move {
                std::future::poll_fn(|cx| {
                    assert!(inner.run.is_polling(cx.waker()));
                    assert!(!outer.run.is_polling(cx.waker()));
                    Poll::Ready(())
                })
                .await;
                Ok(())
            }))?;
            // The waker of this task, once this task is not being polled.
            let checked = Arc::new(AtomicBool::new(false));
            let seen = checked.clone();
            let shared = fcx.run.clone();
            let other = fcx.spawn(move |_| async move {
                seen.store(!shared.is_polling(&own), Ordering::SeqCst);
                Ok(())
            });
            assert!(other.join(&fcx).await.is_ok());
            assert!(checked.load(Ordering::SeqCst));
            Ok(())
        }))
        .unwrap();
    }

    /// `Cx::region` awaited outside the run is a wait on a `Cx` clone:
    /// once the run is dropped it must end with `Cancelled`, even though
    /// the work it spawned was dropped with the run instead of ending.
    #[test]
    fn a_region_outside_the_run_ends_when_the_run_is_dropped() {
        let (tx, rx) = std::sync::mpsc::channel();
        let mut world = Box::pin(run(Seed::from_u64(0), move |fcx| async move {
            tx.send(fcx.clone()).unwrap();
            std::future::pending::<()>().await;
            Ok(())
        }));
        let mut cx = Context::from_waker(Waker::noop());
        assert!(world.as_mut().poll(&mut cx).is_pending());
        let fcx = rx.recv().unwrap();
        let mut region = Box::pin(fcx.region(|fcx| async move {
            fcx.spawn(|fcx| async move {
                fcx.sleep(std::time::Duration::from_secs(60)).await?;
                Ok(())
            });
            fcx.cancelled().await;
            Err(Cancelled.into())
        }));
        assert!(region.as_mut().poll(&mut cx).is_pending());
        drop(world);
        match region.as_mut().poll(&mut cx) {
            Poll::Ready(Err(e)) => assert!(e.is::<Cancelled>(), "{e:?}"),
            Poll::Ready(Ok(())) => panic!("the region was cut short, not finished"),
            Poll::Pending => panic!("the region waits for work the dropped run will never end"),
        }
    }
}
