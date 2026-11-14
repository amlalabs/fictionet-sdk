//! [`Spawned`]: async code run as a task of the run, for a step that is
//! not a task, such as the work a stack hands the proc that runs it.
//!
//! A handler's answer, the next frame of a streamed body, a TLS config
//! picked for a client's hello: such work is async code that calls the
//! functions of a [`Cx`], which need a task of the run. So the step starts
//! a task that runs the code in a region of its own, and waits for its
//! output with an ask, which the task's waker has the run answer.

use std::future::{Future, poll_fn};
use std::pin::Pin;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, Poll, Wake, Waker};

use super::region::RegionKey;
use super::task::BoxFuture;
use super::{AsyncState, Inbox, OUTSIDE, RunProc};
use crate::stdlib::layer::{ByteStream, LayerWork, Top, Works};
use crate::stdlib::services::stack::{Boxed, ErasedWork};
use crate::sync::Mutex;
use crate::world::{AskId, Env, Step};
use crate::{Cancelled, Cx};

/// A world state whose steps can start async code as tasks: the run's
/// [`AsyncState`]. A step that runs async code bounds the state by this.
pub trait Spawn {
    /// Starts `start` as a task, with a region made for its job inside
    /// `parent`. When `parent` is `None`, it goes inside the region of the
    /// runner whose work is stepped now ([`TaskWorks`]), or else of the task
    /// stepped now. The task's waker answers `ask`. Returns the job's region,
    /// or `None` when the job never runs: the run has gone, no region was
    /// given outside a task, or the region takes no more tasks. The task's
    /// waker answers `ask` then too.
    fn spawn_job(
        &mut self,
        ask: AskId,
        start: JobStart,
        parent: Option<&JobRegion>,
    ) -> Option<JobRegion>;

    /// Cancels the region of a job: its code is dropped at its next wait,
    /// and its tasks stop as any cancelled task does.
    fn cancel_job(&mut self, job: &JobRegion);
}

/// The task a [`Spawned`] starts, given the job's context and the waker
/// that answers the step's ask.
pub struct JobStart(Box<dyn FnOnce(Cx, Waker) -> BoxFuture + Send>);

/// A region that the job of a [`Spawned`] runs in, or that jobs are
/// started in ([`Spawned::within`]). The region is kept while this is
/// held.
#[derive(Clone)]
pub struct JobRegion(Arc<RegionKey>);

impl Cx {
    /// This context's [region](Cx#regions), for jobs to start in
    /// ([`Spawned::within`]): what opens connections passes it down to
    /// the work they make, so a failure in that work fails this region,
    /// and cancelling it reaches that work.
    pub fn job_region(&self) -> JobRegion {
        JobRegion(self.region.clone())
    }
}

impl Spawn for AsyncState {
    fn spawn_job(
        &mut self,
        ask: AskId,
        start: JobStart,
        parent: Option<&JobRegion>,
    ) -> Option<JobRegion> {
        let run = self.run.upgrade()?;
        let parent = match parent {
            Some(parent) => parent.0.id,
            None => match &self.job_parent {
                Some(parent) => parent.0.id,
                None => self
                    .tasks
                    .current
                    .and_then(|seq| self.tasks.live.get(&seq))
                    .map(|entry| entry.region)?,
            },
        };
        let id = self.regions.add(Some(parent));
        let key = RegionKey::new(id, &self.regions, &run);
        let job = Cx::for_job(run.clone(), key.clone());
        let waker = Waker::from(Arc::new(Answer {
            ask,
            sent: AtomicBool::new(false),
            queue: run.queue.clone(),
        }));
        if self.admit(parent, (start.0)(job, waker)).is_none() {
            // The job's region goes with the job that never ran in it.
            self.cancel_region(id, false);
            return None;
        }
        Some(JobRegion(key))
    }

    fn cancel_job(&mut self, job: &JobRegion) {
        self.cancel_region(job.0.id, false);
    }
}

/// A world state whose steps can be woken from outside the core and
/// stopped by the region they run in: the run's [`AsyncState`]. A step
/// that hands a [`Waker`] to code that wakes it from outside its calls,
/// such as a stack whose layers keep their
/// [`Env::waker`](crate::stdlib::layer::Env::waker), bounds the state by
/// this.
pub trait Waking {
    /// A waker that has the world answer `ask` each time it is woken. The
    /// step waits for the answer as for any other ([`Env::answered`]).
    /// After the run has gone, it wakes nothing.
    fn answering(&mut self, ask: AskId) -> Waker;

    /// Whether the proc stepped now is being stopped: in a run, whether
    /// the region of the task stepped now is cancelled. A step that runs
    /// for as long as its owner wants it, such as a stack's runner, ends
    /// with a cancel then.
    fn stopping(&mut self) -> bool;

    /// A hold on `ask` for a value that keeps it and may be dropped where
    /// no `Env` is at hand, such as a connection a task holds: dropped,
    /// the hold has the world forget the ask ([`World::forget`]).
    ///
    /// [`World::forget`]: crate::world::World::forget
    fn keep_ask(&mut self, ask: AskId) -> KeptAsk;
}

/// A hold on an ask kept outside the steps of the proc that made it
/// ([`Waking::keep_ask`]): dropped, it has the world forget the ask at the
/// run's next turn. [`let_go`](Self::let_go) lets go of it without that,
/// for an ask its holder forgot itself.
pub struct KeptAsk(Option<(AskId, Arc<Inbox>)>);

impl KeptAsk {
    /// Lets go of the hold: the ask was forgotten through an `Env`.
    pub fn let_go(mut self) {
        self.0 = None;
    }
}

impl Drop for KeptAsk {
    fn drop(&mut self) {
        if let Some((ask, queue)) = self.0.take() {
            queue.push(|q| q.released.push(super::Release::Ask(ask)));
        }
    }
}

impl Waking for AsyncState {
    fn answering(&mut self, ask: AskId) -> Waker {
        match self.run.upgrade() {
            Some(run) => Waker::from(Arc::new(Answering {
                ask,
                queue: run.queue.clone(),
            })),
            None => Waker::noop().clone(),
        }
    }

    fn stopping(&mut self) -> bool {
        // A cancel made while the step had the `Env` out, such as by a
        // connection the step called, waits in the queue: it counts now.
        if let Some(run) = self.run.upgrade() {
            let cancels = std::mem::take(&mut run.queue.lock().cancels);
            for (region, stop) in cancels {
                self.cancel_region(region, stop);
            }
        }
        // A step run in a region of its own ([`InRegion`]) runs there.
        let region = match &self.job_parent {
            Some(parent) => Some(parent.0.id),
            None => self
                .tasks
                .current
                .and_then(|seq| self.tasks.live.get(&seq))
                .map(|entry| entry.region),
        };
        region.is_some_and(|region| self.regions.is_cancelled(region))
    }

    fn keep_ask(&mut self, ask: AskId) -> KeptAsk {
        KeptAsk(self.run.upgrade().map(|run| (ask, run.queue.clone())))
    }
}

/// The waker [`Waking::answering`] makes: has the run answer an ask each
/// time it is woken.
struct Answering {
    ask: AskId,
    queue: Arc<Inbox>,
}

impl Wake for Answering {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref()
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.queue.answer(self.ask);
    }
}

/// The waker of a job's task: has the run answer the ask of the step that
/// waits for the job's output, once.
struct Answer {
    ask: AskId,
    sent: AtomicBool,
    queue: Arc<Inbox>,
}

impl Wake for Answer {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref()
    }

    fn wake_by_ref(self: &Arc<Self>) {
        if !self.sent.swap(true, Ordering::AcqRel) {
            self.queue.answer(self.ask);
        }
    }
}

/// Wakes its waker when dropped: a job's task answers its step's ask
/// however the task ends, with its output or without.
struct AnswerOnDrop(Waker);

impl Drop for AnswerOnDrop {
    fn drop(&mut self) {
        self.0.wake_by_ref();
    }
}

/// Async code run as a task of the run, for a step that is not a task,
/// such as a piece of a stack's work in the proc that runs the stack.
///
/// Its first step starts the task, which runs the code with the [`Cx`] of
/// a region of its own, inside the region given with
/// [`within`](Self::within), or else inside the region of the task stepped
/// then. The step waits for the output with an ask, which the task has the
/// run answer once the output is in. The region outlives the output while
/// contexts of it are held, such as by a streamed body the output carries,
/// and while tasks of it run. A failure in it fails the region it is in.
/// Cancelling the step cancels the region, which drops the code at its
/// next wait.
///
/// The output is [`Cancelled`] when the code never gave one: it never
/// started (outside a task with no region given, or in a region that
/// takes no more tasks), or its region was cancelled first.
pub struct Spawned<T> {
    start: Option<JobStart>,
    parent: Option<JobRegion>,
    output: Arc<Mutex<Option<T>>>,
    ask: Option<AskId>,
    job: Option<JobRegion>,
}

impl<T: Send + 'static> Spawned<T> {
    /// The step that runs `code` with its job's context.
    pub fn new<F, Fut>(code: F) -> Spawned<T>
    where
        F: FnOnce(Cx) -> Fut + Send + 'static,
        Fut: Future<Output = T> + Send + 'static,
    {
        let output = Arc::new(Mutex::new(None));
        let hand = output.clone();
        let start = move |job: Cx, waker: Waker| -> BoxFuture {
            let answer = AnswerOnDrop(waker);
            Box::pin(async move {
                if let Ok(out) = job.race(None, code(job.clone())).await {
                    *hand.lock() = Some(out);
                }
                drop(hand);
                drop(answer);
                // The job ends when the contexts it lent out are gone and
                // its tasks have ended: its region's error is the task's.
                poll_fn(|cx| job.poll_job_context_released(cx)).await;
                poll_fn(|cx| job.poll_region_done(cx)).await;
                match job.take_region_error() {
                    Some(error) => Err(error),
                    None => Ok(()),
                }
            }) as Pin<Box<_>>
        };
        Spawned {
            start: Some(JobStart(Box::new(start))),
            parent: None,
            output,
            ask: None,
            job: None,
        }
    }

    /// The same, with its job's region made inside `parent`.
    pub fn within(mut self, parent: JobRegion) -> Spawned<T> {
        self.parent = Some(parent);
        self
    }
}

impl<S: Spawn, P, T> Step<S, P> for Spawned<T> {
    type Output = Result<T, Cancelled>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<T, Cancelled>> {
        if let Some(start) = self.start.take() {
            let ask = env.ask();
            self.job = env.state().spawn_job(ask, start, self.parent.as_ref());
            if self.job.is_none() {
                env.forget(ask);
                return Poll::Ready(Err(Cancelled));
            }
            self.ask = Some(ask);
        }
        let ask = self
            .ask
            .expect("a job's step is not stepped after its output");
        if !env.answered(ask) {
            return Poll::Pending;
        }
        self.ask = None;
        let output = self.output.lock().take();
        Poll::Ready(output.ok_or(Cancelled))
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        if let Some(ask) = self.ask {
            env.forget(ask);
        }
        if let Some(job) = &self.job {
            env.state().cancel_job(job);
        }
    }
}

/// What the output holds, while it waits for the step, is the step's.
impl<T: fictionet_buf::Audit> fictionet_buf::Audit for Spawned<T> {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        if let Some(output) = &*self.output.lock() {
            output.audit(held);
        }
    }
}

/// A step of the run run in a region of its own, inside `parent`, and
/// stepped in the task that steps it.
///
/// The jobs the step starts with no region given go in its region
/// ([`Spawned`]), and a step that asks whether it is stopped
/// ([`Waking::stopping`]) asks about that region. A failure there stays
/// there: it cancels the region, and it then cancels the step and
/// gives [`Cancelled`]; the region around is not failed. Once the step is
/// done, the region is stopped, and it gives the step's output once
/// every task in the region has ended, so the work the step started does
/// not outlive it. Cancelled, it cancels the step at once, and the
/// region.
///
/// `O` is the step's output, which [`new`](Self::new) names.
pub struct InRegion<T, O> {
    step: Option<T>,
    parent: JobRegion,
    region: Option<JobRegion>,
    /// The step's output, kept while its region's tasks end.
    output: Option<Result<O, Cancelled>>,
    /// What the region's end wakes.
    ask: Option<AskId>,
}

/// Nothing in it is pinned: its step is moved and stepped by `&mut`, and
/// its output is moved out.
impl<T: Unpin, O> Unpin for InRegion<T, O> {}

impl<T, O> InRegion<T, O> {
    /// Runs `step` in a region of its own inside `parent`.
    pub fn new(parent: JobRegion, step: T) -> InRegion<T, O>
    where
        T: Step<AsyncState, RunProc, Output = O>,
    {
        InRegion {
            step: Some(step),
            parent,
            region: None,
            output: None,
            ask: None,
        }
    }

    /// Its region, made inside its parent the first time.
    fn region(&mut self, state: &mut AsyncState) -> Option<JobRegion> {
        if self.region.is_none() {
            let run = state.run.upgrade()?;
            let id = state.regions.add(Some(self.parent.0.id));
            self.region = Some(JobRegion(RegionKey::new(id, &state.regions, &run)));
        }
        self.region.clone()
    }
}

impl<T, O> Step<AsyncState, RunProc> for InRegion<T, O>
where
    T: Step<AsyncState, RunProc, Output = O>,
{
    type Output = Result<O, Cancelled>;

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<Self::Output> {
        let Some(region) = self.region(env.state()) else {
            return Poll::Ready(Err(Cancelled));
        };
        let id = region.0.id;
        if let Some(mut step) = self.step.take() {
            if env.state().regions.is_cancelled(id) {
                step.cancel(env);
                self.output = Some(Err(Cancelled));
            } else {
                let around = env.state().job_parent.replace(region);
                let polled = step.step(env);
                env.state().job_parent = around;
                match polled {
                    Poll::Pending => {
                        self.step = Some(step);
                        return Poll::Pending;
                    }
                    Poll::Ready(output) => self.output = Some(Ok(output)),
                }
            }
            env.state().cancel_region(id, true);
        }
        // The output waits for the region's tasks to end.
        let ask = match self.ask {
            Some(ask) => ask,
            None => *self.ask.insert(env.ask()),
        };
        let _ = env.ask_again(ask);
        let waker = env.state().answering(ask);
        if !env.state().regions.poll_done(id, &waker) {
            return Poll::Pending;
        }
        env.forget(ask);
        self.ask = None;
        Poll::Ready(self.output.take().unwrap_or(Err(Cancelled)))
    }

    fn cancel(mut self, env: &mut Env<'_, AsyncState, RunProc>) {
        if let Some(step) = self.step.take() {
            step.cancel(env);
        }
        if let Some(ask) = self.ask.take() {
            env.forget(ask);
        }
        if let Some(region) = &self.region {
            env.state().cancel_region(region.0.id, false);
        }
    }
}

/// Work a layer hands the run's tasks: a [`LayerWork`] of the run's world
/// that can move between threads with the task that runs it.
///
/// Every piece of layer work of the run's world is one. A runner writes
/// the bound without naming the world's state or proc type, as it writes
/// [`RunStep`](crate::RunStep) for a step.
pub trait RunWork: LayerWork<AsyncState, RunProc> + Send {}

impl<T: LayerWork<AsyncState, RunProc> + Send> RunWork for T {}

/// A boxed stack's work in the run's world, for a stack the world's author
/// picks at run time, such as a host's port: see
/// [`Boxed`](crate::stdlib::services::stack::Boxed).
pub type RunBoxedWork = ErasedWork<AsyncState, RunProc>;

/// A step of the run's world that gives a `T`, behind one type, for a TLS
/// choice the world's author makes at run time, such as a host's
/// certificate: see [`Pick`](crate::stdlib::services::tls::Pick).
pub type RunPickStep<T> = crate::stdlib::services::tls::BoxedStep<AsyncState, RunProc, T>;

/// Any stack between ports `Lo` and `Up` behind one type, whose work runs
/// in the run's tasks: a [`Boxed`] stack with [`RunBoxedWork`].
pub type RunBoxed<Lo = ByteStream, Up = Top> = Boxed<Lo, Up, RunBoxedWork>;

/// The work a stack handed a runner that is an async task of the run, in
/// a [`Works`] table stepped with the `Env` of the task being polled.
///
/// The table's places are charged to that task's node. Dropped, it
/// cancels its work through the `Env` lent then, as a [`Run`](crate::Run)
/// dropped before it is done does; dropped where no `Env` is lent, its
/// work holds what it holds until the world goes.
pub struct TaskWorks<W: RunWork> {
    works: Works<W>,
    fcx: Cx,
}

impl<W: RunWork> TaskWorks<W> {
    /// No work yet, for a runner in the run of `fcx`.
    pub fn new(fcx: &Cx) -> TaskWorks<W> {
        TaskWorks {
            works: Works::new(),
            fcx: fcx.clone(),
        }
    }

    /// The context of the run the work runs in.
    pub fn cx(&self) -> &Cx {
        &self.fcx
    }

    /// How many pieces of work are running.
    pub fn len(&self) -> usize {
        self.works.len()
    }

    /// Whether no work is running.
    pub fn is_empty(&self) -> bool {
        self.works.is_empty()
    }

    /// Takes new work from `next`, as [`Works::take`] does. Returns whether
    /// it took any.
    ///
    /// # Panics
    ///
    /// Outside the run's tasks.
    pub fn take(&mut self, next: impl FnMut() -> Option<W>) -> bool {
        let works = &mut self.works;
        let took = self
            .fcx
            .run
            .lend
            .borrow(|env| works.take(env, next))
            .unwrap_or_else(|| panic!("{OUTSIDE}"));
        self.fcx.run.cancel_queued();
        took
    }

    /// Steps each piece of work once, as [`Works::step`] does, and hands
    /// each output to `done`. Returns whether any finished or was
    /// cancelled. When none did, the work waits under `cx`'s waker too, so
    /// a runner polled by a task other than its own is polled again when
    /// the work can move.
    ///
    /// # Panics
    ///
    /// Outside the run's tasks.
    pub fn step<E>(
        &mut self,
        cx: &Context<'_>,
        mut done: impl FnMut(W::Output) -> Result<(), E>,
    ) -> Result<bool, E> {
        let works = &mut self.works;
        let region = self.fcx.job_region();
        let stepped = self.fcx.run.step_in(cx, |env| {
            // The jobs the work starts are the runner's, wherever the task
            // that polls it is: they end with the runner's region, and fail
            // it, not the task's.
            let around = env.state().job_parent.replace(region);
            let stepped = works.step(env, |_, output| done(output));
            env.state().job_parent = around;
            match stepped {
                Ok(false) => Poll::Pending,
                finished => Poll::Ready(finished),
            }
        });
        match stepped {
            Poll::Ready(finished) => finished,
            Poll::Pending => Ok(false),
        }
    }
}

impl<W: RunWork> Drop for TaskWorks<W> {
    fn drop(&mut self) {
        let works = &mut self.works;
        let _ = self.fcx.run.lend.borrow(|env| works.cancel(env));
    }
}

/// What the work holds of a stack's budget is part of the stack's audit.
impl<W: RunWork + fictionet_buf::Audit> fictionet_buf::Audit for TaskWorks<W> {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.works.audit(held);
    }
}

#[cfg(test)]
mod tests;
