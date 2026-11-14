use crate::stdlib::web::Response;
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll, Waker};

use http::StatusCode;

use fictionet::stdlib::network::ConnInfo;
use fictionet::sync::Mutex;
use fictionet::time::Instant;
use fictionet::{BoxedConnection, Cx, Error};

use super::Body;
use crate::stdlib::web::Request;

// ---------------------------------------------------------------------------
// Handlers

/// What a sync handler can use: the clock reading the service took,
/// randomness, and the connection.
pub struct Exchange<'a> {
    now: Instant,
    entropy: &'a dyn fictionet::Entropy,
    conn: &'a ConnInfo,
    responses: Responses,
    alt_svc: Option<AltSvc>,
    client_end: ClientEnd,
}

/// Whether the client has ended its side of the connection a request came
/// over, or reset it: it will send nothing more. A handler that holds its
/// answer, such as one that waits for something to happen, can watch for
/// this and take it as the client giving up, as servers that hold requests
/// commonly do. A client that only half-closed may still read the answer.
///
/// HTTP/1 notes the end ([`Http1`](super::Http1)). It notes a reset before
/// it drops the handler's work, so what that work owns can still tell. On
/// HTTP/2 and HTTP/3 a client that gives up on a request resets its stream,
/// which drops the work, and the end is never noted.
#[derive(Clone, Default)]
pub struct ClientEnd(Option<Arc<Mutex<Ended>>>);

#[derive(Default)]
struct Ended {
    ended: bool,
    /// Tasks waiting for the end, each once.
    waiting: Vec<Waker>,
}

impl ClientEnd {
    #[cfg(feature = "explore")]
    pub(super) fn exploration_key(&self) -> Option<(bool, usize)> {
        self.0.as_ref().map(|shared| {
            let state = shared.lock();
            assert!(
                state.waiting.is_empty(),
                "client end waiters need an exploration key"
            );
            (state.ended, Arc::strong_count(shared))
        })
    }

    /// One that a server ends ([`end`](Self::end)). The default never
    /// ends, and allocates nothing.
    pub(super) fn watched() -> ClientEnd {
        ClientEnd(Some(Arc::default()))
    }

    /// Whether the client has ended its side.
    pub fn is_ended(&self) -> bool {
        self.0.as_ref().is_some_and(|state| state.lock().ended)
    }

    /// Ready once the client has ended its side; until then, `cx`'s waker
    /// is woken when it does.
    pub fn poll_ended(&self, cx: &mut Context<'_>) -> Poll<()> {
        let Some(state) = &self.0 else {
            return Poll::Pending;
        };
        let mut state = state.lock();
        if state.ended {
            return Poll::Ready(());
        }
        if !state.waiting.iter().any(|w| w.will_wake(cx.waker())) {
            state.waiting.push(cx.waker().clone());
        }
        Poll::Pending
    }

    /// Waits for the client to end its side.
    pub async fn ended(&self) {
        std::future::poll_fn(|cx| self.poll_ended(cx)).await
    }

    /// Notes that the client ended its side, and wakes what waits for it.
    pub(super) fn end(&self) {
        let Some(state) = &self.0 else {
            return;
        };
        let waiting = {
            let mut state = state.lock();
            state.ended = true;
            std::mem::take(&mut state.waiting)
        };
        waiting.into_iter().for_each(Waker::wake);
    }
}

/// An alternative service a response advertises (RFC 7838). The server
/// writes it as the response's `Alt-Svc` field, as it writes `Date`, unless
/// the handler set an `alt-svc` field itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum AltSvc {
    /// HTTP/3 at the same host on UDP port 443, good for a day.
    Http3,
}

impl AltSvc {
    /// The field's value.
    pub fn value(self) -> &'static str {
        match self {
            AltSvc::Http3 => r#"h3=":443"; ma=86400"#,
        }
    }
}

impl<'a> Exchange<'a> {
    /// An exchange for a handler called outside a service, such as in a
    /// test.
    pub fn new(
        now: Instant,
        entropy: &'a dyn fictionet::Entropy,
        conn: &'a ConnInfo,
        responses: Responses,
    ) -> Exchange<'a> {
        Exchange {
            now,
            entropy,
            conn,
            responses,
            alt_svc: None,
            client_end: ClientEnd::default(),
        }
    }

    /// Watches `client_end` for this request's client ending its side.
    pub(super) fn watching(mut self, client_end: ClientEnd) -> Exchange<'a> {
        self.client_end = client_end;
        self
    }

    /// Whether, and when, the client ends its side of the connection
    /// ([`ClientEnd`]). One made outside a service never ends.
    pub fn client_end(&self) -> ClientEnd {
        self.client_end.clone()
    }

    /// Advertises `alt_svc` with this request's response, whenever it is
    /// made ([`AltSvc`]).
    pub fn advertise(&mut self, alt_svc: AltSvc) {
        self.alt_svc = Some(alt_svc);
    }

    /// What the response advertises.
    pub fn advertised(&self) -> Option<AltSvc> {
        self.alt_svc
    }

    /// Charged response storage shared with this connection.
    pub fn responses(&self) -> &Responses {
        &self.responses
    }

    /// Memory allowance shared by this connection's request and response storage.
    pub fn budget(&self) -> &fictionet::Budget {
        &self.responses.budget
    }

    /// The run's clock when the request was read.
    pub fn now(&self) -> Instant {
        self.now
    }

    /// A random number from the run's stream, or the standalone harness's stream.
    pub fn random_u64(&mut self) -> u64 {
        self.entropy.random_u64()
    }

    /// The run's randomness, shared with the handler's application.
    pub fn entropy(&self) -> &dyn fictionet::Entropy {
        self.entropy
    }

    /// The connection the request came over.
    pub fn conn(&self) -> &ConnInfo {
        self.conn
    }
}

/// An answer that needs async work: given the connection's [`Cx`], a future
/// of the response. An error answers `500`, or `502` for [`BadGateway`];
/// [`Reset`] answers nothing.
pub type Later =
    Box<dyn FnOnce(Cx) -> Pin<Box<dyn Future<Output = Result<Response, Error>> + Send>> + Send>;

/// What a handler gives back for a request.
pub enum Reply {
    /// The response, now.
    Now(Response),
    /// Work that makes the response.
    Later(Later),
}

/// Answers HTTP requests. See the [module docs](super).
pub trait Handler: Send + Sync + 'static {
    /// Answers `request`; the exchange borrows its connection.
    fn call(&self, request: Request, ex: &mut Exchange<'_>) -> Reply;
}

impl<H: Handler + ?Sized> Handler for Arc<H> {
    fn call(&self, request: Request, ex: &mut Exchange<'_>) -> Reply {
        (**self).call(request, ex)
    }
}

/// The error a handler returns when the site behind it could not be
/// reached. The service answers it with `502 Bad Gateway` instead of
/// `500`.
#[derive(Debug)]
pub struct BadGateway(pub String);

impl std::fmt::Display for BadGateway {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "bad gateway: {}", self.0)
    }
}

impl std::error::Error for BadGateway {}

/// The error a handler returns to give the client no answer at all, as a
/// path to a site that cannot be reached gives none: HTTP/1 closes the
/// connection without a response, and HTTP/2 resets the stream.
#[derive(Debug)]
pub struct Reset(pub String);

impl std::fmt::Display for Reset {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "reset: {}", self.0)
    }
}

impl std::error::Error for Reset {}

pub(super) fn status_only(status: StatusCode) -> Response {
    let mut r = Response::new(Body::empty());
    r.status = status;
    r
}

/// Response storage that can also be retained by asynchronous handlers.
#[derive(Clone)]
pub struct Responses {
    budget: fictionet::Budget,
    pool: Option<fictionet::Pool>,
}

impl Responses {
    /// A reusable cache charged to its owner.
    pub fn new(budget: &fictionet::Budget) -> Self {
        Self::pooled(budget, fictionet::Pool::new(budget, 2048, 4))
    }
    pub(crate) fn pooled(budget: &fictionet::Budget, pool: fictionet::Pool) -> Self {
        Self {
            budget: budget.clone(),
            pool: Some(pool),
        }
    }
    pub(crate) fn unpooled(budget: &fictionet::Budget) -> Self {
        Self {
            budget: budget.clone(),
            pool: None,
        }
    }
    /// An empty field block. Refusal leaves the budget unchanged.
    pub fn fields(&self) -> Option<crate::stdlib::web::Fields> {
        let block = match &self.pool {
            Some(pool) => pool.take(&self.budget, 0)?,
            None => fictionet::Chunk::block(&self.budget, 0, 2048)?,
        };
        Some(crate::stdlib::web::Fields::in_block(block))
    }
    /// Copies bytes into a charged block, reusing small backings.
    pub fn body(&self, bytes: &[u8]) -> Option<Body> {
        if bytes.is_empty() {
            return Some(Body::empty());
        }
        let mut block = if let Some(pool) = &self.pool
            && bytes.len() <= pool.slot()
        {
            pool.take(&self.budget, 0)?
        } else {
            return Some(Body::Full(fictionet::Chunk::copy_of(&self.budget, bytes)?));
        };
        block.extend_within(bytes).ok()?;
        Some(Body::Full(block))
    }
}

/// A short plain-text response, or an empty unavailable response if storage is refused.
pub fn text(storage: &Responses, status: StatusCode, body: &str) -> Response {
    let Some(body) = storage.body(body.as_bytes()) else {
        return status_only(StatusCode::SERVICE_UNAVAILABLE);
    };
    let Some(mut fields) = storage.fields() else {
        return status_only(StatusCode::SERVICE_UNAVAILABLE);
    };
    let written = fields.push_in_place(b"content-type", b"text/plain; charset=utf-8");
    assert!(written, "a small field fits an empty block");
    let mut response = Response::new(body);
    response.status = status;
    response.fields = fields;
    response
}

#[cfg(test)]
mod storage_tests {
    use super::*;

    #[test]
    fn response_storage_preserves_bodies_across_pool_sizes_and_refuses_without_room() {
        for pooled in [false, true] {
            let budget = fictionet::Budget::new(1 << 20);
            let storage = if pooled {
                Responses::new(&budget)
            } else {
                Responses::unpooled(&budget)
            };
            for length in [0, 1, 2048, 2049, 8192] {
                let bytes = "x".repeat(length);
                let response = text(&storage, StatusCode::OK, &bytes);
                assert_eq!(response.status, StatusCode::OK);
                assert_eq!(response.body.bytes().unwrap().as_ref(), bytes.as_bytes());
                assert_eq!(response.fields.iter().count(), 1);
                drop(response);
                assert_eq!(
                    budget.used(),
                    storage.pool.as_ref().map_or(0, |p| p.charged())
                );
            }
            drop(storage);
            assert_eq!(budget.used(), 0);
            let budget = fictionet::Budget::new(0);
            let storage = if pooled {
                Responses::new(&budget)
            } else {
                Responses::unpooled(&budget)
            };
            let response = text(&storage, StatusCode::OK, "unavailable");
            assert_eq!(response.status, StatusCode::SERVICE_UNAVAILABLE);
            assert!(response.body.bytes().unwrap().is_empty());
            assert_eq!(budget.used(), 0);
        }
    }
}

/// Runs a protocol after an HTTP/1 response that hands the connection on is
/// written.
///
/// Set this in the `upgrade` field of a `101 Switching Protocols` response,
/// or of a 2xx response to CONNECT. Once the response is written,
/// [`Http1::upgradable`](super::Http1::upgradable) calls it with the rest of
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
    pub(super) fn run(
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
