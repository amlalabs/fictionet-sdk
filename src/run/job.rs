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
use std::task::{Poll, Wake, Waker};

use super::region::{RegionId, RegionKey};
use super::task::BoxFuture;
use super::{AsyncState, Inbox};
use crate::Cx;
use crate::sync::Mutex;
use crate::world::{AskId, Env, Step};

/// A world state whose steps can start async code as tasks: the run's
/// [`AsyncState`]. A step that runs async code bounds the state by this.
pub trait Spawn {
    /// Starts `start` as a task, in the region of the task stepped now, or
    /// in the run's root region outside any task, with a region made for
    /// its job inside that one. The task's waker answers `ask`. Returns the
    /// job's region, or `None` if the run has gone or the region takes no
    /// more tasks: the job never runs.
    fn spawn_job(&mut self, ask: AskId, start: JobStart) -> Option<JobRegion>;

    /// Cancels the region of a job: its code is dropped at its next wait,
    /// and its tasks stop as any cancelled task does.
    fn cancel_job(&mut self, job: JobRegion);
}

/// The task a [`Spawned`] starts, given the job's context and the waker
/// that answers the step's ask.
pub struct JobStart(Box<dyn FnOnce(Cx, Waker) -> BoxFuture + Send>);

/// The region a job of a [`Spawned`] runs in.
#[derive(Clone, Copy, Debug)]
pub struct JobRegion(RegionId);

impl Spawn for AsyncState {
    fn spawn_job(&mut self, ask: AskId, start: JobStart) -> Option<JobRegion> {
        let run = self.run.upgrade()?;
        let parent = self
            .tasks
            .current
            .and_then(|seq| self.tasks.live.get(&seq))
            .map(|entry| entry.region)
            .or(self.root)?;
        let id = self.regions.add(Some(parent));
        let job = Cx::for_job(run.clone(), RegionKey::new(id, &self.regions, &run));
        let waker = Waker::from(Arc::new(Answer {
            ask,
            sent: AtomicBool::new(false),
            queue: run.queue.clone(),
        }));
        self.admit(parent, (start.0)(job, waker))?;
        Some(JobRegion(id))
    }

    fn cancel_job(&mut self, job: JobRegion) {
        self.cancel_region(job.0, false);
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

/// Async code run as a task of the run, for a step that is not a task,
/// such as a piece of a stack's work in the proc that runs the stack.
///
/// Its first step starts the task, which runs the code with the [`Cx`] of
/// a region of its own, inside the region of the task stepped then, or
/// the run's root region outside any task. The step waits for the output
/// with an ask, which the task has the run answer once the output is in.
/// The region outlives the output while contexts of it are held, such as
/// by a streamed body the output carries, and while tasks of it run. A
/// failure in it fails the region it is in. Cancelling the step cancels
/// the region, which drops the code at its next wait.
pub struct Spawned<T> {
    start: Option<JobStart>,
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
            Box::pin(async move {
                if let Ok(out) = job.race(None, code(job.clone())).await {
                    *hand.lock() = Some(out);
                    waker.wake();
                }
                drop(hand);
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
            output,
            ask: None,
            job: None,
        }
    }
}

impl<S: Spawn, P, T> Step<S, P> for Spawned<T> {
    type Output = T;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<T> {
        if let Some(start) = self.start.take() {
            let ask = env.ask();
            self.ask = Some(ask);
            self.job = env.state().spawn_job(ask, start);
        }
        let ask = self
            .ask
            .expect("a job's step is not stepped after its output");
        if !env.answered(ask) {
            return Poll::Pending;
        }
        self.ask = None;
        let output = self.output.lock().take();
        Poll::Ready(output.expect("a job's task answers once its output is in"))
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        if let Some(ask) = self.ask {
            env.forget(ask);
        }
        if let Some(job) = self.job {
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

#[cfg(test)]
mod tests;
