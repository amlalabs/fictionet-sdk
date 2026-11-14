//! Handler and body work supplied independently of the HTTP protocols.

use std::sync::Arc;
use std::task::{Poll, ready};

use fictionet::stdlib::layer::{Budget, Chunk};
use fictionet::sync::Mutex;
use fictionet::world::{Env, Step};
use fictionet::Error;
use fictionet_buf::Audit;

use super::Body;
use crate::stdlib::layer::{ByteStream, Layer, Successor, Top};
use crate::stdlib::web::Response;

/// Chooses the work used to make responses and read streamed bodies.
/// Protocol layers depend on these steps, not on an async runtime.
pub trait Answers: Clone + Audit + Send + Sync + 'static {
    /// Payload carried by a response that hands its connection over.
    type Upgrade: Audit + Send + 'static;
    /// The protocol stack constructed from that payload.
    type Upgraded: Successor<Self::Upgrade> + Layer<Lower = ByteStream, Upper = Top> + Audit;
    /// Work returned by a handler that defers its response.
    type Later: Send + 'static;
    /// The admitted response step.
    type Making: Audit + Send + 'static;
    /// The step that reads one body frame.
    type Frame: Audit + Send + 'static;
    /// Starts a response, applying its allocation budget.
    fn make(later: Self::Later, budget: Option<Budget>) -> Self::Making;
    /// Reads the next frame while retaining the body for audit.
    fn frame(body: Arc<Mutex<Option<Body>>>, budget: Option<Budget>) -> Self::Frame;
}

/// Responses made by application steps in the caller's world.
pub struct Steps<W, U = Tunnel>(std::marker::PhantomData<fn() -> (W, U)>);
impl<W, U> Clone for Steps<W, U> {
    fn clone(&self) -> Self {
        Self(std::marker::PhantomData)
    }
}
impl<W, U> Audit for Steps<W, U> {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}
impl<W: Audit + Send + 'static, U> Answers for Steps<W, U>
where
    U: Audit + Send + 'static + Successor<U> + Layer<Lower = ByteStream, Upper = Top>,
{
    type Upgrade = U;
    type Upgraded = U;
    type Later = W;
    type Making = Making<W>;
    type Frame = Reading;
    fn make(work: W, budget: Option<Budget>) -> Making<W> {
        Making { work, budget }
    }
    fn frame(body: Arc<Mutex<Option<Body>>>, budget: Option<Budget>) -> Reading {
        Reading {
            body,
            budget,
            ask: None,
        }
    }
}

/// An application response step and its admission budget.
#[derive(Audit)]
pub struct Making<W> {
    work: W,
    budget: Option<Budget>,
}
impl<S, P, U, W: Step<S, P, Output = Result<Response<U>, Error>>> Step<S, P> for Making<W> {
    type Output = Result<Response<U>, Error>;
    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        Poll::Ready(ready!(self.work.step(env)).and_then(|mut response| {
            if let Some(budget) = &self.budget {
                if !response.fields.repay(budget) || !response.body.admit(budget) {
                    return Err(Error::msg(
                        "the response body exceeds the connection budget",
                    ));
                }
            }
            Ok(response)
        }))
    }
    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.work.cancel(env);
    }
}

/// A handler's answer or a body's next frame, on its way.
pub(super) enum Answering<A: Answers> {
    /// The handler's code runs with the context of a job of its own.
    Make(A::Making),
    Frame {
        /// The body, polled in place by the job, so the audit sees what
        /// it holds while the job waits for its next frame.
        body: Arc<Mutex<Option<Body>>>,
        next: A::Frame,
    },
}

/// What [`Answering`] gives.
pub(super) enum Answer<U> {
    Made(Result<Response<U>, Error>),
    /// The body back, with its next frame or its end.
    Frame(Body, Option<Result<Chunk, Error>>),
}

impl<A: Answers> Answering<A> {
    /// Makes `later`'s answer. With a `budget`, a body that is all there
    /// once the answer is made is settled, and the response is charged to
    /// the budget: an answer the budget refuses is an error.
    pub(super) fn make(later: A::Later, budget: Option<Budget>) -> Answering<A> {
        Answering::Make(A::make(later, budget))
    }

    /// Takes `body`'s next frame. With a `budget`, the frame is charged to
    /// it: a frame the budget refuses is an error.
    pub(super) fn frame(body: Body, budget: Option<Budget>) -> Answering<A> {
        let body = Arc::new(Mutex::new(Some(body)));
        let polled = body.clone();
        let next = A::frame(polled, budget);
        Answering::Frame { body, next }
    }
}

impl<S, P, A: Answers> Step<S, P> for Answering<A>
where
    A::Making: Step<S, P, Output = Result<Response<A::Upgrade>, Error>>,
    A::Frame: Step<S, P, Output = Option<Result<Chunk, Error>>>,
{
    type Output = Answer<A::Upgrade>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        Poll::Ready(match self {
            Answering::Make(making) => Answer::Made(ready!(making.step(env))),
            Answering::Frame { body, next } => {
                // A job cancelled before its frame ends the body with the cancel.
                let frame = ready!(next.step(env));
                Answer::Frame(body.lock().take().unwrap_or_default(), frame)
            }
        })
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        match self {
            Answering::Make(making) => making.cancel(env),
            Answering::Frame { next, .. } => next.cancel(env),
        }
    }
}

/// A handler's code may keep the request's bytes, in its job, where the
/// audit cannot see: the audit names it. A body waiting for its next frame
/// holds what it holds.
impl<A: Answers> Audit for Answering<A> {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        match self {
            Answering::Make(work) => work.audit(held),
            Answering::Frame { body, .. } => body.lock().audit(held),
        }
    }
}

impl<U: Audit> Audit for Answer<U> {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        match self {
            Answer::Made(Ok(response)) => response.audit(held),
            Answer::Made(Err(_)) => {}
            Answer::Frame(body, frame) => {
                body.audit(held);
                if let Some(Ok(frame)) = frame {
                    frame.audit(held);
                }
            }
        }
    }
}

