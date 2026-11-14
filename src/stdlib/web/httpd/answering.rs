//! Handler and body work supplied independently of the HTTP protocols.

use std::sync::Arc;
use std::task::{Poll, ready};

use fictionet::stdlib::layer::{Budget, Chunk};
use fictionet::sync::Mutex;
use fictionet::world::{Env, Step};
use fictionet::{Error, KeptAsk, Waking};
use fictionet_buf::Audit;

use super::Body;
use crate::stdlib::layer::{ByteStream, Layer, Successor, Top};
use crate::stdlib::services::stack::Tunnel;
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

/// One body read driven by the caller world's waker.
#[derive(Audit)]
pub struct Reading {
    body: Arc<Mutex<Option<Body>>>,
    budget: Option<Budget>,
    #[audit(skip)]
    ask: Option<KeptAsk>,
}
impl<S: Waking, P> Step<S, P> for Reading {
    type Output = Option<Result<Chunk, Error>>;
    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let ask = self.ask.get_or_insert_with(|| {
            let ask = env.ask();
            env.state().keep_ask(ask)
        });
        let _ = env.ask_again(ask.id());
        let waker = env.state().answering(ask.id());
        let frame = ready!(
            self.body
                .lock()
                .as_mut()
                .unwrap()
                .poll_next(&mut std::task::Context::from_waker(&waker))
        );
        env.forget(ask.id());
        self.ask = None;
        Poll::Ready(frame.map(|frame| {
            frame.and_then(|mut data| match &self.budget {
                Some(budget) if !data.repay(budget) => {
                    Err(Error::msg("the body frame exceeds the connection budget"))
                }
                _ => Ok(data),
            })
        }))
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stdlib::layer::Switch;
    use crate::stdlib::layer::{Admit, Driver, StreamCommand, StreamEvent, Works};
    use crate::stdlib::network::{Connection, TaskWaker};
    use crate::stdlib::services::stack::TunnelConn;
    use crate::stdlib::web::httpd::{Exchange, Handler, Http1, Reply, Upgraded};
    use crate::world::{AskId, Turn, World};
    use crate::{Seed, time::Instant};
    use std::task::{Wake, Waker};
    use std::time::Duration;

    #[derive(Default)]
    struct State {
        notices: Arc<Mutex<Vec<(AskId, bool)>>>,
        finished: bool,
        sent: usize,
        read: usize,
    }
    struct Notice(AskId, Arc<Mutex<Vec<(AskId, bool)>>>);
    impl Wake for Notice {
        fn wake(self: Arc<Self>) {
            self.1.lock().push((self.0, true));
        }
    }
    impl Waking for State {
        fn answering(&mut self, ask: AskId) -> Waker {
            Waker::from(Arc::new(Notice(ask, self.notices.clone())))
        }
        fn stopping(&mut self) -> bool {
            false
        }
        fn keep_ask(&mut self, ask: AskId) -> KeptAsk {
            let notices = self.notices.clone();
            KeptAsk::new(ask, move |ask| notices.lock().push((ask, false)))
        }
    }
    #[derive(Audit)]
    struct ResponseStep {
        response: Option<Response<Tunnel>>,
        at: Option<Instant>,
    }
    impl Step<State, Server> for ResponseStep {
        type Output = Result<Response<Tunnel>, Error>;
        fn step(&mut self, env: &mut Env<'_, State, Server>) -> Poll<Self::Output> {
            let at = *self.at.get_or_insert(env.now() + Duration::from_millis(1));
            if env.now() < at {
                env.wake_at(at).unwrap();
                return Poll::Pending;
            }
            env.state().finished = true;
            Poll::Ready(Ok(self.response.take().unwrap()))
        }
    }
    struct HandlerStep;
    impl Handler<ResponseStep, Tunnel> for HandlerStep {
        fn call(
            &self,
            _: crate::stdlib::web::Request,
            exchange: &mut Exchange<'_>,
        ) -> Reply<ResponseStep, Tunnel> {
            Reply::Later(ResponseStep {
                response: Some(super::super::text(
                    exchange.responses(),
                    http::StatusCode::OK,
                    "answer",
                )),
                at: None,
            })
        }
    }
    type Protocol = Switch<Http1<Steps<ResponseStep>>, Upgraded<Steps<ResponseStep>>>;
    struct Server {
        driver: Driver<Protocol>,
        work: Works<<Protocol as Layer>::Work>,
        conn: Option<TunnelConn>,
    }
    impl TaskWaker<Server> for State {
        fn task_waker(&mut self) -> Waker {
            Waker::noop().clone()
        }
    }
    impl Step<State, Server> for Server {
        type Output = ();
        fn step(&mut self, env: &mut Env<'_, State, Server>) -> Poll<()> {
            self.driver.set_now(env.now());
            loop {
                let mut moved = self.driver.run(env.room()).unwrap();
                moved |= self.work.take(env, |env| self.driver.take_work(env.room()));
                moved |= self
                    .work
                    .step(env, |env, done| {
                        self.driver.complete(env.room(), done)
                    })
                    .unwrap();
                while let Some(command) = self.driver.take_command(env.room()) {
                    moved = true;
                    if let StreamCommand::Write(bytes) = command {
                        env.state().sent += bytes.len();
                        let admitted = self
                            .driver
                            .deliver(env.room(), StreamEvent::Written(bytes.len() as u64))
                            .unwrap();
                        assert!(matches!(admitted, Admit::Taken));
                    }
                }
                if let Some(conn) = &mut self.conn {
                    if let Poll::Ready(Ok(n)) = conn.poll_read(env, &mut [0u8; 32]) {
                        env.state().read += n;
                    }
                }
                if !moved {
                    return Poll::Pending;
                }
            }
        }
        fn cancel(mut self, env: &mut Env<'_, State, Server>) {
            self.work.cancel(env);
        }
    }
    #[test]
    fn a_plain_world_runs_handler_steps_without_an_async_runtime() {
        let mut driver = Driver::new(
            Http1::<Steps<ResponseStep>>::answering(HandlerStep).upgradable(),
            crate::Stream::new(Seed::from_u64(17)),
            Budget::new(1 << 20),
            Instant::ZERO,
        );
        assert!(matches!(
            driver
                .deliver(StreamEvent::Data(Chunk::unpaid(
                    b"GET / HTTP/1.1\r\nHost: example\r\n\r\n"
                )))
                .unwrap(),
            Admit::Taken
        ));
        let mut world = World::<State, Server>::new(State::default());
        let owner = world.spawn(
            None,
            Server {
                driver,
                work: Works::new(),
                conn: None,
            },
        );
        assert!(matches!(world.step(Instant::ZERO).unwrap(), Turn::Settled));
        assert!(!world.state().finished);
        assert_eq!(world.state().sent, 0);
        let deadline = world.deadline().expect("handler waits for its deadline");
        assert!(matches!(world.step(deadline).unwrap(), Turn::Settled));
        assert!(world.state().finished);
        assert!(world.state().sent > 0);
        assert!(world.part(owner).unwrap().work.is_empty());
        world.cancel(owner);
        assert!(world.next_misstep().is_none());
    }
    #[test]
    fn a_plain_world_takes_over_with_a_typed_protocol() {
        struct Upgrade(Mutex<Option<Tunnel>>);
        impl Handler<ResponseStep, Tunnel> for Upgrade {
            fn call(
                &self,
                _: crate::stdlib::web::Request,
                _: &mut Exchange<'_>,
            ) -> Reply<ResponseStep, Tunnel> {
                let mut response = Response::new(Body::empty());
                response.status = http::StatusCode::SWITCHING_PROTOCOLS;
                response.upgrade = self.0.lock().take();
                Reply::Now(response)
            }
        }
        let (tunnel, conn) = Tunnel::bridge();
        let mut driver = Driver::new(
            Http1::<Steps<ResponseStep>>::answering(Upgrade(Mutex::new(Some(tunnel)))).upgradable(),
            crate::Stream::new(Seed::from_u64(19)),
            Budget::new(1 << 20),
            Instant::ZERO,
        );
        assert!(matches!(driver.deliver(StreamEvent::Data(Chunk::unpaid(
            b"GET / HTTP/1.1\r\nHost: example\r\nConnection: upgrade\r\nUpgrade: private\r\n\r\npayload"
        ))).unwrap(), Admit::Taken));
        let mut world = World::<State, Server>::new(State::default());
        let owner = world.spawn(
            None,
            Server {
                driver,
                work: Works::new(),
                conn: Some(conn),
            },
        );
        assert!(matches!(world.step(Instant::ZERO).unwrap(), Turn::Settled));
        assert_eq!(world.state().read, b"payload".len());
        assert!(world.part(owner).unwrap().driver.layer().then().is_some());
        assert!(world.part(owner).unwrap().work.is_empty());
        world.cancel(owner);
        assert!(world.next_misstep().is_none());
    }
}
