//! The work an exchange of an HTTP server hands its runner: a handler's
//! async answer, or the next frame of a streamed body. Both run async code
//! as a task of the run ([`Spawned`]).

use std::future::poll_fn;
use std::sync::Arc;
use std::task::{Poll, ready};

use fictionet::stdlib::layer::{Budget, Chunk};
use fictionet::sync::Mutex;
use fictionet::world::{Env, Step};
use fictionet::{Error, Spawn, Spawned};
use fictionet_buf::Audit;

use super::{Body, Later};
use crate::stdlib::web::Response;

/// A handler's answer or a body's next frame, on its way.
pub(super) enum Answering {
    /// The handler's code runs with the context of a job of its own.
    Make(Spawned<Result<Response, Error>>),
    Frame {
        /// The body, polled in place by the job, so the audit sees what
        /// it holds while the job waits for its next frame.
        body: Arc<Mutex<Option<Body>>>,
        next: Spawned<Option<Result<Chunk, Error>>>,
    },
}

/// What [`Answering`] gives.
pub(super) enum Answer {
    Made(Result<Response, Error>),
    /// The body back, with its next frame or its end.
    Frame(Body, Option<Result<Chunk, Error>>),
}

impl Answering {
    /// Makes `later`'s answer. With a `budget`, a body that is all there
    /// once the answer is made is settled, and the response is charged to
    /// the budget: an answer the budget refuses is an error.
    pub(super) fn make(later: Later, budget: Option<Budget>) -> Answering {
        Answering::Make(Spawned::new(move |fcx| async move {
            let mut response = later(fcx).await?;
            if let Some(budget) = &budget {
                // A body all there now goes out with the head, without
                // work of its own.
                poll_fn(|cx| Poll::Ready(response.body.settle(cx, budget))).await?;
                if !response.fields.repay(budget) || !response.body.admit(budget) {
                    return Err(Error::msg(
                        "the response body exceeds the connection budget",
                    ));
                }
            }
            Ok(response)
        }))
    }

    /// Takes `body`'s next frame. With a `budget`, the frame is charged to
    /// it: a frame the budget refuses is an error.
    pub(super) fn frame(body: Body, budget: Option<Budget>) -> Answering {
        let body = Arc::new(Mutex::new(Some(body)));
        let polled = body.clone();
        let next = Spawned::new(move |_| async move {
            let frame = poll_fn(|cx| match &mut *polled.lock() {
                Some(body) => body.poll_next(cx),
                None => Poll::Ready(None),
            })
            .await;
            frame.map(|frame| {
                frame.and_then(|mut data| match &budget {
                    Some(budget) if !data.repay(budget) => {
                        Err(Error::msg("the body frame exceeds the connection budget"))
                    }
                    _ => Ok(data),
                })
            })
        });
        Answering::Frame { body, next }
    }
}

impl<S: Spawn, P> Step<S, P> for Answering {
    type Output = Answer;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Answer> {
        Poll::Ready(match self {
            Answering::Make(making) => Answer::Made(
                ready!(making.step(env)).unwrap_or_else(|cancelled| Err(cancelled.into())),
            ),
            Answering::Frame { body, next } => {
                // A job cancelled before its frame ends the body with the cancel.
                let frame =
                    ready!(next.step(env)).unwrap_or_else(|cancelled| Some(Err(cancelled.into())));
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
impl Audit for Answering {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        match self {
            Answering::Make(_) => held.unseen::<Later>(),
            Answering::Frame { body, .. } => body.lock().audit(held),
        }
    }
}
