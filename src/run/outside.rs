//! [`Outside`]: work outside the world, such as a request to the real
//! internet, done on the run's side while a step of the world waits for
//! its answer with an ask.
//!
//! The step puts the work in the run's state under its ask. Between turns
//! the run takes it out and polls it on its own side, with a waker that
//! brings it back to the run, never to a task. Once it has its answer the
//! run puts the answer where the step reads it and answers the ask. So the
//! world's side sees one ask and one typed answer, and none of the work.

use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};

use crate::sync::Mutex;
use crate::world::{AskId, Env, Step};

use super::{AsyncState, Inbox, KeptAsk, RunProc, RunWorld, Waking};

/// A piece of outside work as the run polls it: the work, with its answer
/// put where its step reads it.
type Job = Pin<Box<dyn Future<Output = ()> + Send>>;

/// The outside work steps handed the run, and the work whose steps were
/// cancelled, since the run last took them. A field of the run's state.
#[derive(Default)]
pub(crate) struct Asked {
    new: Vec<(AskId, Job)>,
    pub(super) cancelled: Vec<AskId>,
}

impl Asked {
    /// Whether the run has work to take.
    pub(super) fn is_empty(&self) -> bool {
        self.new.is_empty() && self.cancelled.is_empty()
    }
}

/// The outside work the run polls on its own side, by the ask of the step
/// that waits for it.
#[derive(Default)]
pub(super) struct Jobs(Vec<(AskId, Job)>);

impl Jobs {
    /// Whether no outside work is in flight.
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Takes the work steps handed the run, drops the work of cancelled
    /// steps, and polls the new work and the work woken since, `woken`.
    /// Answers the ask of each piece that is done.
    pub(super) fn turn(
        &mut self,
        world: &mut RunWorld,
        queue: &Arc<Inbox>,
        woken: &mut Vec<AskId>,
    ) {
        let asked = &mut world.state_mut().outside;
        let cancelled = std::mem::take(&mut asked.cancelled);
        let new = std::mem::take(&mut asked.new);
        self.0.retain(|(ask, _)| !cancelled.contains(ask));
        for (ask, job) in new {
            if !cancelled.contains(&ask) {
                self.0.push((ask, job));
                woken.push(ask);
            }
        }
        for ask in woken.drain(..) {
            let Some(at) = self.0.iter().position(|(held, _)| *held == ask) else {
                continue;
            };
            let waker = Waker::from(Arc::new(Woken {
                ask,
                queue: queue.clone(),
            }));
            if self.0[at]
                .1
                .as_mut()
                .poll(&mut Context::from_waker(&waker))
                .is_ready()
            {
                drop(self.0.remove(at));
                world.answer(ask);
            }
        }
    }
}

/// The waker of a piece of outside work: has the run poll it again.
struct Woken {
    ask: AskId,
    queue: Arc<Inbox>,
}

impl Wake for Woken {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref()
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.queue.outside(self.ask);
    }
}

/// Work outside the world, done on the run's side: a step of the run's
/// world that is ready with the work's answer.
///
/// Its first step hands the work to the run under an ask, and it waits
/// for the ask. The run polls the work between its turns, never in a
/// task, and answers the ask once the work is done. Cancelled, it has the
/// run drop the work. Work that never finishes leaves its step waiting,
/// which whatever stepped it ends, as a handshake's deadline does.
pub struct Outside<T> {
    work: Option<Pin<Box<dyn Future<Output = T> + Send>>>,
    answer: Arc<Mutex<Option<T>>>,
    ask: Option<KeptAsk>,
}

/// The step that does `work` on the run's side: see [`Outside`].
pub fn outside<T: Send + 'static>(work: impl Future<Output = T> + Send + 'static) -> Outside<T> {
    Outside {
        work: Some(Box::pin(work)),
        answer: Arc::default(),
        ask: None,
    }
}

impl<T: Send + 'static> Step<AsyncState, RunProc> for Outside<T> {
    type Output = T;

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<T> {
        if let Some(work) = self.work.take() {
            let ask = env.ask();
            let answer = self.answer.clone();
            let job: Job = Box::pin(async move {
                let done = work.await;
                *answer.lock() = Some(done);
            });
            env.state().outside.new.push((ask, job));
            self.ask = Some(env.state().keep_ask(ask).outside());
        }
        let ask = self
            .ask
            .as_ref()
            .map(KeptAsk::id)
            .expect("outside work is not stepped after its answer");
        if !env.answered(ask) {
            return Poll::Pending;
        }
        self.ask.take().unwrap().let_go();
        let answer = self.answer.lock().take();
        Poll::Ready(answer.expect("the run answers outside work once its answer is in"))
    }

    fn cancel(self, env: &mut Env<'_, AsyncState, RunProc>) {
        if let Some(ask) = self.ask {
            env.forget(ask.id());
            env.state().outside.cancelled.push(ask.id());
            ask.let_go();
        }
    }
}

#[cfg(test)]
mod tests;
