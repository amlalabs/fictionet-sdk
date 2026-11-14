//! [`Async`]: a task of a run, as a proc of the run's world, and
//! [`AsyncState`], the state of that world.

use std::collections::BTreeMap;
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, Poll, Wake, Waker};

use super::region::{Join, RegionId, Regions};
use super::{Inbox, RunProc, RunShared};
use crate::JoinError;
use crate::cx::is_cancel;
use crate::stdlib::layer::{ByteStream, Datagrams, Top};
use crate::stdlib::network::tcp::NoSegments;
use crate::stdlib::network::{NetState, Network};
use crate::stdlib::proc::Procs;
use crate::stdlib::services::stack::Boxed;
use crate::time::Instant;
use crate::world::{AskId, Env, LinkEnd, ProcId, Step};
use std::convert::Infallible;
use std::net::SocketAddr;

/// The future of a task.
pub(crate) type BoxFuture = Pin<Box<dyn Future<Output = crate::Result> + Send>>;

/// The state of the world that [`run`](crate::run) and [`lab`](crate::lab)
/// run their tasks in, a `World<AsyncState, Proc<AsyncProcs>>`. A step that a task
/// runs with [`Cx::run`](crate::Cx::run) is a [`RunStep`](crate::RunStep),
/// as every step written for any world is, and a caller bounds it by that
/// name. A step that needs a part of the state names it as a bound, and
/// the part is a field here.
///
/// It holds what the run keeps of its tasks: each task's ask and waker,
/// the regions, the joins, and the waits for the run to go idle. And it
/// holds the stdlib's network state, so stdlib steps bounded by
/// [`Network`] run in it.
#[derive(Default)]
pub struct AsyncState {
    pub(super) tasks: Tasks,
    pub(crate) regions: Regions,
    /// The joins of tasks whose [`Task`](crate::Task) is held, by the
    /// task's place in spawn order.
    pub(crate) joins: BTreeMap<u64, Join>,
    /// Waits for the run to go idle, by key.
    pub(crate) idle: BTreeMap<u64, Waker>,
    pub(crate) next_idle: u64,
    /// A region was cancelled: every task is polled once more in the next
    /// turn, so that every wait sees it.
    pub(crate) wake_all: bool,
    /// The wakers left at link ends by receives that found nothing, woken
    /// by the next send to the end or its close.
    pub(crate) at_ends: BTreeMap<LinkEnd, Left>,
    /// The link ends the task being stepped has taken to use, which it
    /// lets go when its poll ends. A pair's end belongs to no proc between
    /// steps, since it moves with its interface from task to task, but
    /// within a step it is taken once, however many packets go through it.
    held: Vec<LinkEnd>,
    /// The stdlib's network state, which its steps reach through
    /// [`Network`].
    network: NetState,
}

impl Network for AsyncState {
    fn network(&mut self) -> &mut NetState {
        &mut self.network
    }
}

/// A waker left at a link end. It stays there once woken, disarmed, so
/// the next receive at the end under the same waker, as a task makes over
/// and over, arms it again without cloning it. It goes when the link
/// closes.
pub(crate) struct Left {
    waker: Waker,
    /// It waits for the next send: woken by it, then disarmed.
    armed: bool,
}

/// The run's tasks, as its state keeps them.
#[derive(Default)]
pub(super) struct Tasks {
    /// Each task that has not ended, by its place in spawn order.
    pub(super) live: BTreeMap<u64, Entry>,
    /// Tasks spawned since the last turn, which the next turn makes procs.
    pub(super) incoming: Vec<NewTask>,
    /// The place in spawn order of the next task.
    pub(super) next: u64,
    /// The task being polled now.
    pub(super) current: Option<u64>,
    /// How many times a task has been stepped.
    pub(super) stepped: u64,
    /// The last name given to a timer.
    pub(super) next_timer: u64,
}

/// What the state keeps of one task.
pub(super) struct Entry {
    /// Its proc, once the turn after its spawn has placed it.
    pub(super) proc: Option<ProcId>,
    /// The ask its waker answers, once it has been polled.
    pub(super) ask: Option<AskId>,
    pub(super) region: RegionId,
    /// Wakers that steps it ran with [`Cx::run`](crate::Cx::run) waited
    /// under while it was polled, other than its own: the task wakes them
    /// at the start of its next step, so whatever polls those steps polls
    /// them again and they wait afresh.
    pub(super) strays: Vec<Waker>,
    /// The deadlines its [`Timer`](crate::Timer)s were polled for, by
    /// timer, each with the waker it was polled with. Each lasts until it
    /// comes, its timer is polled for another, or its timer goes: the task
    /// asks the world to step it at the earliest, each time it is stepped,
    /// and wakes the waker of each that has come.
    pub(super) timers: BTreeMap<u64, (Instant, Waker)>,
}

/// A task spawned and not yet placed.
pub(super) struct NewTask {
    pub(super) seq: u64,
    pub(super) future: BoxFuture,
}

impl AsyncState {
    /// Admits a task to `region` and gives it its place in spawn order,
    /// with a join kept for it. `None` if the region has completed: the
    /// future is dropped.
    pub(crate) fn admit(&mut self, region: RegionId, future: BoxFuture) -> Option<u64> {
        if !self.regions.try_start_task(region) {
            drop(future);
            return None;
        }
        let seq = self.tasks.next;
        self.tasks.next += 1;
        self.tasks.live.insert(
            seq,
            Entry {
                proc: None,
                ask: None,
                region,
                strays: Vec::new(),
                timers: BTreeMap::new(),
            },
        );
        self.joins.insert(seq, Join::default());
        self.tasks.incoming.push(NewTask { seq, future });
        Some(seq)
    }

    /// Leaves `waker` with the task being polled now, to be woken at the
    /// start of its next step. A waker left already is left once.
    pub(crate) fn leave_stray(&mut self, waker: &Waker) {
        let Some(entry) = self
            .tasks
            .current
            .and_then(|seq| self.tasks.live.get_mut(&seq))
        else {
            return;
        };
        if !entry.strays.iter().any(|left| left.will_wake(waker)) {
            entry.strays.push(waker.clone());
        }
    }

    /// Sets timer `timer`'s deadline to `at`, with `waker` to wake then, in
    /// the task being polled now, taking it out of the task `was` in if
    /// that is another. Returns the task it is in now.
    pub(crate) fn set_timer(
        &mut self,
        timer: u64,
        was: Option<u64>,
        at: Instant,
        waker: &Waker,
    ) -> Option<u64> {
        let seq = self.tasks.current?;
        if let Some(was) = was.filter(|&was| was != seq) {
            self.clear_timer(timer, was);
        }
        let entry = self.tasks.live.get_mut(&seq)?;
        match entry.timers.get_mut(&timer) {
            Some((left_at, left)) => {
                *left_at = at;
                if !left.will_wake(waker) {
                    *left = waker.clone();
                }
            }
            None => {
                entry.timers.insert(timer, (at, waker.clone()));
            }
        }
        Some(seq)
    }

    /// Takes timer `timer`'s deadline out of task `seq`.
    pub(crate) fn clear_timer(&mut self, timer: u64, seq: u64) {
        if let Some(entry) = self.tasks.live.get_mut(&seq) {
            let gone = entry.timers.remove(&timer);
            drop(gone);
        }
    }

    /// When timer `timer` wakes task `seq`, if it is set there.
    #[cfg(feature = "explore")]
    pub(crate) fn timer_at(&self, timer: u64, seq: u64) -> Option<Instant> {
        let entry = self.tasks.live.get(&seq)?;
        entry.timers.get(&timer).map(|&(at, _)| at)
    }

    /// A fresh name for a timer.
    pub(crate) fn timer_id(&mut self) -> u64 {
        self.tasks.next_timer += 1;
        self.tasks.next_timer
    }

    /// Leaves `waker` at `end`, to be woken by the next packet sent to it
    /// or the link's close.
    pub(crate) fn wait_at(&mut self, end: LinkEnd, waker: &Waker) {
        let left = self.at_ends.entry(end).or_insert_with(|| Left {
            waker: waker.clone(),
            armed: true,
        });
        if !left.waker.will_wake(waker) {
            left.waker = waker.clone();
        }
        left.armed = true;
    }

    /// Makes `end` the stepped task's to use until its poll ends, if it is
    /// not already.
    pub(crate) fn hold(env: &mut Env<'_, AsyncState, RunProc>, end: LinkEnd) {
        if !env.state().held.contains(&end) {
            env.take(end);
            env.state().held.push(end);
        }
    }

    /// Lets go of `end` now, if the stepped task holds it: a wait the core
    /// noted there, for a packet or for room, would ready the task in this
    /// same step if the task itself sent or took at the other end. The
    /// task's waker waits instead.
    pub(crate) fn let_go(env: &mut Env<'_, AsyncState, RunProc>, end: LinkEnd) {
        let held = &mut env.state().held;
        if let Some(at) = held.iter().position(|&left| left == end) {
            held.swap_remove(at);
            env.let_go(end);
        }
    }

    /// Lets go of every end the stepped task holds: its poll has ended.
    fn let_go_all(env: &mut Env<'_, AsyncState, RunProc>) {
        while let Some(end) = env.state().held.pop() {
            env.let_go(end);
        }
    }

    /// Wakes the waker left at `end`: a packet was sent to it.
    pub(crate) fn woke_at(&mut self, end: LinkEnd) {
        if let Some(left) = self.at_ends.get_mut(&end)
            && std::mem::take(&mut left.armed)
        {
            left.waker.wake_by_ref();
        }
    }

    /// Wakes the wakers left at both ends of `end`'s link, which go: it
    /// closed.
    pub(crate) fn closed_at(&mut self, end: LinkEnd) {
        for end in [end, end.other()] {
            if let Some(left) = self.at_ends.remove(&end)
                && left.armed
            {
                left.waker.wake();
            }
        }
    }

    /// Cancels `region`, and has every task polled once more.
    pub(crate) fn cancel_region(&mut self, region: RegionId, stop: bool) {
        let cancelled = if stop {
            self.regions.stop(region)
        } else {
            self.regions.cancel(region)
        };
        if cancelled {
            self.wake_everyone();
        }
    }

    /// Has every task polled once more, and wakes every waker left at a
    /// link end now, so that every wait sees a cancel: a part of a task
    /// that is polled only when its own waker is woken too.
    pub(crate) fn wake_everyone(&mut self) {
        self.wake_all = true;
        for left in self.at_ends.values_mut() {
            if std::mem::take(&mut left.armed) {
                left.waker.wake_by_ref();
            }
        }
    }
}

/// A task of a run: a future, polled as a proc of the run's world. A
/// caller bounds the steps it runs with [`Cx::run`](crate::Cx::run) by
/// [`RunStep`](crate::RunStep), not by this proc type.
///
/// When the world steps it, it polls its future once with its own waker,
/// and lends the future the step's [`Env`] for the length of that poll:
/// the steps the future runs with [`Cx::run`](crate::Cx::run), and the
/// interfaces, regions and joins of [`Cx`](crate::Cx), reach the world
/// through it. Each poll that leaves the task pending waits for the
/// answer to an ask, and its waker has the run answer that ask, which
/// readies it: a wake from anywhere reaches the world as an answer from
/// outside. Its timers are wakes of its own proc. It is not
/// [`Fork`](fictionet_buf::Fork): a run does not fork.
pub struct Async {
    /// The future, until it ends.
    future: Option<BoxFuture>,
    /// Its place in spawn order.
    seq: u64,
    wakeup: Arc<Wakeup>,
    waker: Waker,
    run: Arc<RunShared>,
}

impl Async {
    /// The task `seq`th in spawn order of run `run`.
    pub(super) fn new(run: &Arc<RunShared>, seq: u64, future: BoxFuture) -> Async {
        let wakeup = Arc::new(Wakeup {
            seq,
            queued: AtomicBool::new(true),
            queue: run.queue.clone(),
        });
        Async {
            future: Some(future),
            seq,
            waker: Waker::from(wakeup.clone()),
            wakeup,
            run: run.clone(),
        }
    }

    /// Ends the task with `result`. The order matters, because each step
    /// can wake code that cancels, and a cancel discards later errors.
    fn end(&mut self, env: &mut Env<'_, AsyncState, RunProc>, result: crate::Result) {
        let entry = env
            .state()
            .tasks
            .live
            .remove(&self.seq)
            .expect("a task that has not ended is live");
        let region = entry.region;
        // 1. The region takes the error before anything else runs. A
        //    cancel is not a failure: it is noted, not kept.
        let (joined, failed) = match result {
            Ok(()) => (Ok(()), false),
            Err(e) if is_cancel(&*e) => {
                env.state().regions.ended_by_cancel(region);
                (Err(JoinError::Cancelled), false)
            }
            Err(e) => {
                env.state().regions.record_error(region, e.clone());
                (Err(JoinError::Failed(e)), true)
            }
        };
        // 2. Drop the work, so its interfaces close before a joiner or the
        //    region sees it as ended. It may reach the world as it goes.
        let future = self.future.take();
        self.run.lend.lend(env, &self.waker, || drop(future));
        AsyncState::let_go_all(env);
        // 3. The joiner's result, before the failure cancels the region
        //    the joiner may be waiting in.
        if let Some(join) = env.state().joins.get_mut(&self.seq) {
            join.result = Some(joined);
            if let Some(waiter) = join.waiter.take() {
                waiter.wake();
            }
        }
        // 4. The region counts the task as ended, and a failure cancels
        //    it.
        let state = env.state();
        if state.regions.task_done(region, failed) {
            state.wake_everyone();
        }
    }
}

impl Step<AsyncState, RunProc> for Async {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<()> {
        let seq = self.seq;
        // The ask the waker answers: the last one, whose answer, if it
        // came, is taken, and which this waits for again; or, the first
        // time, a fresh one.
        let last = env.state().tasks.live.get(&seq).and_then(|entry| entry.ask);
        let ask = match last {
            Some(ask) if env.ask_again(ask).is_some() => ask,
            _ => {
                let ask = env.ask();
                let answered = env.answered(ask);
                debug_assert!(!answered, "a new ask has no answer");
                ask
            }
        };
        let now = env.now();
        let state = env.state();
        state.tasks.current = Some(seq);
        state.tasks.stepped += 1;
        let entry = state
            .tasks
            .live
            .get_mut(&seq)
            .expect("a task that has not ended is live");
        entry.ask = Some(ask);
        // The wakers its steps waited under last time, other than its own,
        // are woken, so that what polls those steps polls them again, and
        // so are the wakers of the timers whose deadlines have come, which
        // go. Its own waker, woken by them, is passed over: it is about to
        // be polled.
        let strays = std::mem::take(&mut entry.strays);
        let mut due = Vec::new();
        entry.timers.retain(|_, (at, waker)| {
            let come = *at <= now;
            if come {
                due.push(waker.clone());
            }
            !come
        });
        self.wakeup.queued.store(true, Ordering::Release);
        for waker in strays.into_iter().chain(due) {
            waker.wake();
        }
        // A wake from here on, during the poll too, polls the task again.
        self.wakeup.queued.store(false, Ordering::Release);
        let future = self
            .future
            .as_mut()
            .expect("a task is not stepped after it ends");
        let waker = &self.waker;
        let polled = self.run.lend.lend(env, waker, || {
            future.as_mut().poll(&mut Context::from_waker(waker))
        });
        AsyncState::let_go_all(env);
        env.state().tasks.current = None;
        match polled {
            Poll::Pending => {
                // Stepped again at its earliest timer's deadline.
                let next = env
                    .state()
                    .tasks
                    .live
                    .get(&seq)
                    .and_then(|entry| entry.timers.values().map(|&(at, _)| at).min());
                if let Some(at) = next {
                    env.wake_at(at).expect(
                        "a timer is set only for a deadline later than the clock, \
                         which is not earlier than the step's time",
                    );
                }
                Poll::Pending
            }
            Poll::Ready(result) => {
                self.end(env, result);
                Poll::Ready(())
            }
        }
    }

    /// Drops the task with its run.
    fn cancel(mut self, env: &mut Env<'_, AsyncState, RunProc>) {
        env.state().tasks.live.remove(&self.seq);
        let future = self.future.take();
        self.run.lend.lend(env, &self.waker, || drop(future));
        AsyncState::let_go_all(env);
    }
}

/// The open types of the run's [`Proc`](crate::stdlib::Proc): its own
/// procs are its tasks, and the stack above each of its connections is
/// [`Boxed`], since a run holds connections with many different stacks.
pub struct AsyncProcs;

impl Procs for AsyncProcs {
    type Own = Async;
    /// A run's connections run any stack that asks the world for no work:
    /// one whose work is a job stays under its endpoint until jobs become
    /// steps.
    type Stack = Boxed<ByteStream, Top, Infallible>;
    type Segments = NoSegments;
    /// A run's sockets run any stack that asks the world for no work, as
    /// its connections do.
    type Socket = Boxed<Datagrams<SocketAddr>, Top, Infallible>;
}

impl From<Async> for RunProc {
    fn from(task: Async) -> RunProc {
        RunProc::Own(task)
    }
}

/// The waker of a task: has the run answer the task's ask.
pub(super) struct Wakeup {
    seq: u64,
    /// The task's ask is to be answered already, or the task is about to
    /// be polled.
    queued: AtomicBool,
    /// The run's queue, for the next turn.
    queue: Arc<Inbox>,
}

impl Wake for Wakeup {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref()
    }

    fn wake_by_ref(self: &Arc<Self>) {
        if !self.queued.swap(true, Ordering::AcqRel) {
            self.queue.schedule(self.seq);
        }
    }
}
