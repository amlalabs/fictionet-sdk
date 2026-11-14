//! Runs user HTTP futures on the async side of the world.

use std::future::{Future, poll_fn};
use std::pin::Pin;
use std::sync::Arc;
use std::task::Poll;

use crate::stdlib::services::stack::{StackError, StreamLimits};
use crate::stdlib::web::Response;
use crate::stdlib::web::httpd::Body;
use crate::sync::Mutex;
use crate::{BoxedConnection, Budget, Chunk, Cx, Error, Spawned};

/// Runs handler futures and streamed bodies as jobs of the async run.
#[derive(Clone, fictionet_buf::Audit)]
pub struct AsyncAnswers;
impl crate::stdlib::web::httpd::Answers for AsyncAnswers {
    type Upgrade = crate::stdlib::web::httpd::UpgradeHandler;
    type Upgraded = super::RunTunnel;
    type Later = Later;
    type Making = AnswerJob;
    type Frame = FrameJob;
    fn make(later: Later, budget: Option<Budget>) -> AnswerJob {
        AnswerJob(answer(later, budget))
    }
    fn frame(body: Arc<Mutex<Option<Body>>>, budget: Option<Budget>) -> FrameJob {
        FrameJob(frame(body, budget))
    }
}

/// A handler job whose cancellation becomes a response error.
#[derive(fictionet_buf::Audit)]
pub struct AnswerJob(Spawned<Result<Response, Error>>);
/// A body job whose cancellation ends the body with an error.
#[derive(fictionet_buf::Audit)]
pub struct FrameJob(Spawned<Option<Result<Chunk, Error>>>);
impl<S: crate::Spawn, P> crate::world::Step<S, P> for AnswerJob {
    type Output = Result<Response, Error>;
    fn step(&mut self, env: &mut crate::world::Env<'_, S, P>) -> Poll<Self::Output> {
        self.0
            .step(env)
            .map(|result| result.unwrap_or_else(|cancelled| Err(cancelled.into())))
    }
    fn cancel(self, env: &mut crate::world::Env<'_, S, P>) {
        self.0.cancel(env);
    }
}
impl<S: crate::Spawn, P> crate::world::Step<S, P> for FrameJob {
    type Output = Option<Result<Chunk, Error>>;
    fn step(&mut self, env: &mut crate::world::Env<'_, S, P>) -> Poll<Self::Output> {
        self.0
            .step(env)
            .map(|result| result.unwrap_or_else(|cancelled| Some(Err(cancelled.into()))))
    }
    fn cancel(self, env: &mut crate::world::Env<'_, S, P>) {
        self.0.cancel(env);
    }
}

pub(crate) fn answer(later: Later, budget: Option<Budget>) -> Spawned<Result<Response, Error>> {
    Spawned::new(move |fcx| async move {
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
    })
}

pub(crate) fn frame(
    polled: Arc<Mutex<Option<Body>>>,
    budget: Option<Budget>,
) -> Spawned<Option<Result<Chunk, Error>>> {
    Spawned::new(move |fcx| async move {
        let outside = matches!(&*polled.lock(), Some(Body::Stream(stream)) if stream.outside());
        let next = poll_fn(move |cx| match &mut *polled.lock() {
            Some(body) => body.poll_next(cx),
            None => Poll::Ready(None),
        });
        let frame = if outside {
            fcx.run(crate::outside(next)).await
        } else {
            next.await
        };
        frame.map(|frame| {
            frame.and_then(|mut data| match &budget {
                Some(budget) if !data.repay(budget) => {
                    Err(Error::msg("the body frame exceeds the connection budget"))
                }
                _ => Ok(data),
            })
        })
    })
}

/// Host requests are polled outside the world's tasks and return one answer.
#[cfg(feature = "web-proxy")]
pub(crate) fn upstream(work: Result<crate::stdlib::web::UpstreamFuture, Error>) -> Later {
    Box::new(move |fcx| {
        Box::pin(fcx.run(crate::outside(async move {
            work?.await.map(Response::from_http)
        })))
    })
}

#[cfg(feature = "web-proxy")]
pub(crate) async fn dispatch(
    client: Arc<dyn crate::stdlib::web::Upstream>,
    request: Result<http::Request<Body>, Error>,
    error_context: Option<String>,
) -> Result<http::Response<Body>, Error> {
    let mut response = client.request(request?).await.map_err(|error| {
        crate::stdlib::web::httpd::BadGateway(match error_context {
            Some(context) => format!("{context}: {error}"),
            None => error.to_string(),
        })
    })?;
    crate::stdlib::web::proxy::strip_hop_by_hop(response.headers_mut());
    *response.body_mut() = match std::mem::take(response.body_mut()) {
        Body::Stream(stream) => Body::Stream(Box::pin(HostBody(stream))),
        body => body,
    };
    Ok(response)
}

#[cfg(feature = "web-proxy")]
#[derive(fictionet_buf::Audit)]
struct HostBody(std::pin::Pin<Box<dyn crate::stdlib::web::httpd::BodyStream>>);

#[cfg(feature = "web-proxy")]
impl crate::stdlib::web::httpd::BodyStream for HostBody {
    fn outside(&self) -> bool {
        true
    }
    fn poll_next(
        self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
    ) -> Poll<Option<Result<Chunk, Error>>> {
        self.get_mut().0.as_mut().poll_next(cx)
    }
    fn remaining(&self) -> Option<u64> {
        self.0.remaining()
    }
    fn is_end_stream(&self) -> bool {
        self.0.is_end_stream()
    }
    fn take_trailers(self: std::pin::Pin<&mut Self>) -> Option<crate::stdlib::web::Fields> {
        self.get_mut().0.as_mut().take_trailers()
    }
}

#[cfg(all(test, feature = "web-proxy"))]
mod tests {
    use super::*;
    use crate::stdlib::web::httpd::BodyStream;
    use std::pin::Pin;
    use std::task::Context;

    #[derive(fictionet_buf::Audit)]
    struct ContextBody {
        #[audit(skip)]
        fcx: crate::Cx,
        outside: bool,
    }

    impl BodyStream for ContextBody {
        fn poll_next(
            self: Pin<&mut Self>,
            _: &mut Context<'_>,
        ) -> Poll<Option<Result<Chunk, Error>>> {
            assert_eq!(self.fcx.run.try_state(|_| ()).is_none(), self.outside);
            Poll::Ready(Some(Ok(Chunk::unpaid(b"body".to_vec()))))
        }
    }

    #[test]
    fn host_body_frames_run_outside_and_user_frames_keep_the_task_context() {
        crate::block_on(crate::lab(crate::Seed::from_u64(93), |fcx| async move {
            for outside in [false, true] {
                let stream = Box::pin(ContextBody {
                    fcx: fcx.clone(),
                    outside,
                });
                let body = if outside {
                    Body::Stream(Box::pin(HostBody(stream)))
                } else {
                    Body::Stream(stream)
                };
                let polled = Arc::new(Mutex::new(Some(body)));
                let data = fcx.run(frame(polled, None)).await?.unwrap()?;
                assert!(!data.is_empty());
            }
            Ok(())
        }))
        .unwrap();
    }
}

impl crate::stdlib::layer::Successor<crate::stdlib::web::httpd::UpgradeHandler>
    for super::RunTunnel
{
    fn succeed(handler: crate::stdlib::web::httpd::UpgradeHandler) -> Self {
        super::tunnel(move |fcx, conn| handler.run(fcx, conn))
    }
}

/// Serves one connection with `handler`: HTTP/2 when TLS agreed on `h2`, or
/// when a client without TLS starts with HTTP/2's preface or upgrades with
/// `Upgrade: h2c`; HTTP/1 otherwise. Both versions work with `std`, in one
/// layer stack ([`http_for`](crate::stdlib::web::httpd::http_for)) run by
/// [`fictionet::run::stream`](fictionet::run::stream).
/// `info` supplies connection metadata to the handler.
/// An empty half-close is silent. EOF within an HTTP/2 preface goes through
/// HTTP/1's truncated-head handling and answers 400.
///
/// Returns `Ok(())` when the connection ended, however it ended: a
/// connection's failure ends that connection. Returns [`crate::Cancelled`] if `fcx`'s
/// [region](fictionet::Cx#regions) is cancelled first.
pub fn serve_http<C: crate::RunConnection + Unpin>(
    fcx: &crate::Cx,
    conn: C,
    info: crate::stdlib::network::ConnInfo,
    handler: Arc<dyn crate::stdlib::web::httpd::Handler>,
    opts: &crate::stdlib::web::httpd::HttpOptions,
) -> impl fictionet::RunStep<Output = Result<(), crate::Cancelled>> + fictionet_buf::Audit + Unpin + use<C>
{
    let stack =
        crate::stdlib::web::httpd::http_for(fcx.child_scopes(), handler, opts, &info, fcx.now());
    let budget = match &opts.budget {
        Some(budget) => budget.clone(),
        None => fcx.unlimited_budget(),
    };
    let limits = StreamLimits {
        idle: None,
        write_timeout: Some(opts.limits.write_timeout),
    };
    fictionet::world::map(
        fictionet::run::stream(fcx, conn, &info, stack, budget, limits, |_| {}),
        (),
        |(), ended| match ended {
            Err(StackError::Cancelled) => Err(crate::Cancelled),
            // A layer that gives up ends its connection alone.
            Ok(_)
            | Err(
                StackError::Layer(_)
                | StackError::Timer { .. }
                | StackError::Unmoved { .. }
                | StackError::Panicked(_),
            ) => Ok(()),
        },
    )
}

/// An answer that needs async work: given the connection's [`Cx`], a future
/// of the response. An error answers `500`, or `502` for [`BadGateway`](crate::stdlib::web::httpd::BadGateway);
/// [`Reset`](crate::stdlib::web::httpd::Reset) answers nothing.
pub type Later =
    Box<dyn FnOnce(Cx) -> Pin<Box<dyn Future<Output = Result<Response, Error>> + Send>> + Send>;

/// Runs a protocol after an HTTP/1 response that hands the connection on is
/// written.
///
/// Set this in the `upgrade` field of a `101 Switching Protocols` response,
/// or of a 2xx response to CONNECT. Once the response is written,
/// [`Http1::upgradable`](crate::stdlib::web::httpd::Http1::upgradable) calls it with the rest of
/// the stream as a connection, whose first bytes are those the client sent
/// past the request. It runs once, even if the response is cloned.
#[derive(Clone)]
pub struct UpgradeHandler(Arc<Mutex<Option<UpgradeWork>>>);

type UpgradeWork =
    Box<dyn FnOnce(Cx, BoxedConnection) -> Pin<Box<dyn Future<Output = ()> + Send>> + Send>;

impl UpgradeHandler {
    /// Calls `work` after the response is sent.
    pub fn new<F, Fut>(work: F) -> Self
    where
        F: FnOnce(Cx, BoxedConnection) -> Fut + Send + 'static,
        Fut: Future<Output = ()> + Send + 'static,
    {
        Self(Arc::new(Mutex::new(Some(Box::new(move |fcx, conn| {
            Box::pin(work(fcx, conn))
        })))))
    }

    /// The user's work over `conn`, which the tunnel runs as its job, or
    /// nothing once it has run.
    pub(crate) fn run(
        self,
        fcx: Cx,
        conn: BoxedConnection,
    ) -> Pin<Box<dyn Future<Output = ()> + Send>> {
        let work = self.0.lock().take();
        match work {
            Some(work) => work(fcx, conn),
            None => Box::pin(std::future::ready(())),
        }
    }
}

impl fictionet_buf::Audit for UpgradeHandler {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        held.unseen::<Self>();
    }
}
