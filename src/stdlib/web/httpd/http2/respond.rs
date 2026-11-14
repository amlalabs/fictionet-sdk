//! A [`Handler`] on one HTTP/2 exchange.
use crate::stdlib::web::Response;

use std::convert::Infallible;
use std::sync::Arc;
use std::task::{Context, Poll, ready};
use std::time::SystemTime;

use http::{HeaderMap, HeaderName, HeaderValue, Request, StatusCode};

use fictionet::stdlib::layer::{
    Budget, Chain, Charge, ChargedSegments, Children, Chunk, Env, Layer, LayerWork, ScopeSource,
    Top,
};
use fictionet::stdlib::network::ConnInfo;
use fictionet::stdlib::protocols::http2::{ErrorCode, Setting};
use fictionet::time::Instant;
use fictionet::world::{Env as WorldEnv, Step};

use super::super::AsyncAnswers;
use super::super::answering::{Answer, Answering, Answers};
use super::super::response::{Asked, ResponsePolicy, error_response};
use super::super::{
    AltSvc, Body, Delivery, Exchange, Handler, Limits, Observe, PIECE, Received, Reply, Reset, text,
};
use super::{Ending, ExchangeCommand, ExchangeEvent, Http2, HttpExchange, Opening, ResponseHead};
use fictionet_buf::Audit;

/// HTTP/2 answered by a [`Handler`]: the [`Http2`] connection with a
/// [`Respond`] on each stream. [`Responder::http2`] makes one.
pub type Http2Server<A = AsyncAnswers> = Chain<Http2, Children<Respond<A>, Top, Opening>>;

/// The credit each exchange grants its connection for the request's
/// body: the most of it on its way to the exchange at once, in HTTP/2 the
/// stream's receive window.
const WINDOW: u64 = Http2::WINDOW;

/// How each exchange of a connection is answered: the handler, the limits,
/// the delivery observer, the world's date and the connection.
pub struct Responder<A: Answers = AsyncAnswers> {
    handler: Arc<dyn Handler<A::Later, A::Upgrade>>,
    limits: Limits,
    observe: Option<Observe>,
    date: Option<SystemTime>,
    conn: ConnInfo,
    site: crate::stdlib::web::Site,
    http3: super::super::CheckedHttp3Profile,
}

impl<A: Answers> Clone for Responder<A> {
    fn clone(&self) -> Self {
        Self {
            handler: self.handler.clone(),
            limits: self.limits,
            observe: self.observe.clone(),
            date: self.date,
            conn: self.conn.clone(),
            site: self.site.clone(),
            http3: self.http3.clone(),
        }
    }
}

impl Responder {
    /// Answers requests with runtime handler futures and body jobs.
    pub fn new(handler: impl Handler) -> Self {
        Self::answering(handler)
    }
    /// Answers with a shared runtime handler.
    pub fn shared(handler: Arc<dyn Handler>) -> Self {
        Self::shared_answers(handler)
    }
}

impl<A: Answers> Responder<A> {
    /// Answers with `handler`, with default limits.
    pub fn answering(handler: impl Handler<A::Later, A::Upgrade>) -> Self {
        Self::shared_answers(Arc::new(handler))
    }

    /// Answers with a shared handler.
    pub fn shared_answers(handler: Arc<dyn Handler<A::Later, A::Upgrade>>) -> Self {
        Self {
            handler,
            limits: Limits::default(),
            observe: None,
            date: None,
            conn: ConnInfo::default(),
            site: crate::stdlib::web::Site::connection(&ConnInfo::default()),
            http3: super::super::CheckedHttp3Profile::default(),
        }
    }

    /// With these limits and timers.
    pub fn limits(mut self, limits: Limits) -> Self {
        self.limits = limits;
        self
    }

    /// Receives response completion and cancellation observations.
    pub fn observe(mut self, observe: Observe) -> Self {
        self.observe = Some(observe);
        self
    }

    /// Sends a `Date` header with each response: `start`, the world's date
    /// and time at the start of the run, plus the run's clock. See
    /// [Dates](super::super#dates).
    pub fn date(mut self, start: SystemTime) -> Self {
        self.date = Some(start);
        self
    }

    pub(in super::super) fn maybe_date(mut self, start: Option<SystemTime>) -> Self {
        self.date = start;
        self
    }

    pub(in super::super) fn maybe_observe(mut self, observe: Option<Observe>) -> Self {
        self.observe = observe;
        self
    }

    /// Sets the trusted connection metadata, borrowed through [`Exchange`].
    pub fn conn(mut self, conn: ConnInfo) -> Self {
        self.site = crate::stdlib::web::Site::connection(&conn);
        self.conn = conn;
        self
    }

    /// HTTP/2 on one connection, with a [`Respond`] on each stream.
    pub fn http2(&self, scopes: &ScopeSource) -> Http2Server<A> {
        self.server(Http2::new(scopes, self.limits))
    }

    /// What each HTTP/3 connection advertises and how it encodes fields.
    /// The default is [`Http3Standard`](super::super::Http3Standard). A
    /// profile that cannot serve a connection is refused here.
    pub fn http3_profile(
        mut self,
        profile: impl super::super::Http3Profile + 'static,
    ) -> Result<Self, super::super::Http3ProfileError> {
        self.http3 = super::super::CheckedHttp3Profile::new(profile)?;
        Ok(self)
    }

    pub(in super::super) fn shared_http3_profile(
        mut self,
        profile: super::super::CheckedHttp3Profile,
    ) -> Self {
        self.http3 = profile;
        self
    }

    /// HTTP/3 over an established QUIC stream carrier, with a handler on each request.
    pub fn http3(&self, scopes: &ScopeSource) -> super::super::Http3Server<A> {
        let mut connection =
            super::super::Http3::new(scopes, self.limits).profile(self.http3.clone());
        if let Some(start) = self.date {
            connection = connection.date(start);
        }
        let shared = Arc::new(self.clone());
        Chain::new(
            connection,
            Children::new(
                (self.limits.streams as usize).min(4096),
                WINDOW,
                move |_, opening, budget| Respond::new(shared.clone(), opening, budget),
            ),
        )
    }

    /// HTTP/3 for every connection `listener` accepts on one UDP socket:
    /// [`http3`](Self::http3) on each, with that connection's metadata,
    /// and charged to that connection's budget
    /// ([`Accepted::budget`](fictionet::stdlib::services::quic::Accepted::budget)).
    pub fn http3_listener<D, W: Default>(
        &self,
        scopes: &ScopeSource,
        listener: fictionet::stdlib::services::quic::Listener,
        socket: D,
        entropy: fictionet::Stream,
        budget: Budget,
    ) -> super::super::Http3Listener<D, W, A> {
        let responder = self.clone();
        let scopes = scopes.clone();
        listener.serve(socket, entropy, budget, move |accepted| {
            responder.clone().conn(accepted.info).http3(&scopes)
        })
    }

    /// HTTP/2 after an HTTP/1 `Upgrade: h2c`: `request`, whose whole body
    /// came over HTTP/1, is stream 1, and the client's `settings` apply.
    pub(in super::super) fn upgraded(
        &self,
        scopes: &ScopeSource,
        settings: &[Setting],
        request: crate::stdlib::web::Request,
    ) -> Option<Http2Server<A>> {
        let parts = request.head.to_http().ok()?;
        let head = Request::from_parts(parts, ());
        let body = request
            .body
            .bytes()
            .filter(|bytes| !bytes.is_empty())
            .map(|bytes| Chunk::unpaid(bytes.to_vec()));
        Some(self.server(Http2::upgraded(scopes, self.limits, settings, head, body).ok()?))
    }

    fn server(&self, mut connection: Http2) -> Http2Server<A> {
        // The connection dates each head as it frames it, so its streams
        // share one header per second.
        if let Some(start) = self.date {
            connection = connection.date(start);
        }
        let shared = Arc::new(self.clone());
        let limit = (self.limits.streams as usize).min(4096);
        Chain::new(
            connection,
            Children::new(limit, WINDOW, move |_, opening, budget| {
                Respond::new(shared.clone(), opening, budget)
            }),
        )
    }
}

/// A [`Handler`] on one [`HttpExchange`]: the application's side of one
/// HTTP/2 stream.
///
/// It collects the request's body within the body limit, the body deadline
/// and the budget, then calls the handler, or answers `413`, `408` or `503`
/// without it. A handler's async answer and each frame of a streamed body
/// are its [`Work`]. The response's head goes down with the framing the
/// shared response policy chose, then its body within the connection's
/// credit, then its trailers or its end. The response replaces the request
/// in the budget; one the budget cannot hold gets `503`, and a streamed
/// chunk it cannot hold resets this stream alone.
///
/// The handler takes a [`Head`](crate::stdlib::web::Head) that is the
/// block the connection decoded the request's head into, with its charge:
/// nothing is copied or converted, and the block goes back to the
/// connection when the handler drops the head. A stream whose
/// pseudo-fields are not visible ASCII is reset with `PROTOCOL_ERROR`.
#[derive(Audit)]
pub struct Respond<A: Answers = AsyncAnswers> {
    #[audit(skip)]
    responder: Arc<Responder<A>>,
    head: Option<crate::stdlib::web::Head>,
    /// What this exchange holds besides the request's head and body: the
    /// response's head. Response chunks carry their own charge.
    charge: Option<Charge>,
    /// The request's body as it is collected, in segments charged before
    /// they are allocated, at most its length or the body limit.
    body: ChargedSegments,
    /// The body's length, when `content-length` gave it.
    length: Option<usize>,
    /// When the request's body is due, from when its stream opened, until
    /// the first call arms it.
    body_due: Option<Instant>,
    /// The request ended before it was answered.
    ended: bool,
    stage: Stage<A::Upgrade>,
    #[audit(skip)]
    wants: Asked,
    /// What the response advertises, as the handler's exchange said.
    #[audit(skip)]
    alt_svc: Option<AltSvc>,
    #[audit(skip)]
    delivery: Option<Delivery>,
    /// The next command, for the connection to take.
    next: Option<ExchangeCommand>,
    /// Body bytes held in full, not yet sent.
    rest: Chunk,
    generation: u64,
    work: Option<Work<A>>,
}

#[derive(Audit)]
enum Stage<U> {
    /// Collecting the request's body.
    Collecting,
    /// The handler's work is making the response.
    Making,
    /// The response, to start.
    Made(Response<U>),
    /// The head is out; a streamed body's next frames, if it streams.
    Body(Option<Body>),
    /// The next frame is being polled.
    Polling,
    /// The trailers or the end, once the body is out.
    Ending(#[audit(skip)] Option<Box<HeaderMap>>),
    /// Nothing more to send.
    Done,
}

/// Synchronous exchange state, with opaque handler state supplied by its owner.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RespondKey<H> {
    handler: H,
    handler_owners: usize,
    responder_owners: usize,
    limits: Limits,
    date: Option<SystemTime>,
    conn: ConnInfo,
    site: crate::stdlib::web::Site,
    head: Option<crate::stdlib::web::request::HeadKey>,
    charge: Option<fictionet_buf::ChargeKey>,
    body: crate::stdlib::layer::ChargedSegmentsKey,
    length: Option<usize>,
    body_due: Option<i128>,
    ended: bool,
    stage: RespondStageKey,
    wants: Asked,
    alt_svc: Option<AltSvc>,
    next: Option<super::exchange::ExchangeCommandKey>,
    rest: fictionet_buf::ChunkKey,
    generation: u64,
}

#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum RespondStageKey {
    Collecting,
    Made(crate::stdlib::web::response::ResponseKey),
    Body(Option<super::super::BodyKey>),
    Ending(Option<super::exchange::HeaderMapKey>),
    Done,
}

impl<A: Answers> Respond<A> {
    /// Captures synchronous HTTP exchange state. Observers and pending async
    /// work require keys from the environment and are rejected here. The
    /// responder's HTTP/3 factory profile is never consulted by an exchange.
    #[cfg(feature = "explore")]
    pub fn exploration_key<H>(
        &self,
        now: Instant,
        storage: &mut fictionet_buf::Exploration,
        handler: impl FnOnce(&dyn Handler<A::Later, A::Upgrade>) -> H,
    ) -> RespondKey<H> {
        assert!(
            self.responder.observe.is_none() && self.delivery.is_none(),
            "observers need an environment key"
        );
        assert!(self.work.is_none(), "pending work needs a runner key");
        RespondKey {
            handler: handler(self.responder.handler.as_ref()),
            handler_owners: Arc::strong_count(&self.responder.handler),
            responder_owners: Arc::strong_count(&self.responder),
            limits: self.responder.limits,
            date: self.responder.date,
            conn: self.responder.conn.clone(),
            site: self.responder.site.clone(),
            head: self.head.as_ref().map(|head| head.exploration_key(storage)),
            charge: self.charge.as_ref().map(|charge| storage.charge(charge)),
            body: self.body.exploration_key(storage),
            length: self.length,
            body_due: self.body_due.map(|at| {
                at.since_start().as_nanos() as i128 - now.since_start().as_nanos() as i128
            }),
            ended: self.ended,
            stage: match &self.stage {
                Stage::Collecting => RespondStageKey::Collecting,
                Stage::Made(response) => RespondStageKey::Made(response.exploration_key(storage)),
                Stage::Body(body) => {
                    RespondStageKey::Body(body.as_ref().map(|body| body.exploration_key(storage)))
                }
                Stage::Ending(headers) => RespondStageKey::Ending(
                    headers
                        .as_ref()
                        .map(|headers| super::exchange::HeaderMapKey::capture(headers)),
                ),
                Stage::Done => RespondStageKey::Done,
                Stage::Making | Stage::Polling => panic!("pending work needs a runner key"),
            },
            wants: self.wants,
            alt_svc: self.alt_svc,
            next: self.next.as_ref().map(|next| next.exploration_key(storage)),
            rest: storage.chunk(&self.rest),
            generation: self.generation,
        }
    }

    /// The exchange `opening` starts, its head the block the connection
    /// decoded it into, with the room to answer `503` charged to `budget`
    /// first. `None`, with nothing charged, when the budget has no room for
    /// it: the stream is refused before its handler runs.
    fn new(responder: Arc<Responder<A>>, opening: Opening, budget: &Budget) -> Option<Respond<A>> {
        let reserve = budget.charge(answer_reserve())?;
        let body_due = (!opening.ended).then(|| opening.at + responder.limits.body_timeout);
        let version = opening.head.version();
        let length = opening
            .head
            .content_length()
            .map(|n| usize::try_from(n).unwrap_or(usize::MAX));
        // The connection owns body framing. The handler's head additionally
        // requires visible ASCII in its pseudo-fields.
        let head = crate::stdlib::web::Head::multiplexed(opening.head.into_fields(), version);
        let (stage, next) = match head {
            Some(_) => (Stage::Collecting, None),
            None => (
                Stage::Done,
                Some(ExchangeCommand::Reset(ErrorCode::ProtocolError)),
            ),
        };
        Some(Respond {
            body: body_storage(budget, length, responder.limits.body),
            responder,
            head,
            charge: Some(reserve),
            length,
            body_due: body_due.filter(|_| next.is_none()),
            ended: opening.ended,
            stage,
            wants: Asked::Body,
            alt_svc: None,
            delivery: None,
            next,
            rest: Chunk::default(),
            generation: 0,
            work: None,
        })
    }

    /// Arms the body deadline in the first call. One that has come
    /// already, as it can have for a stream whose exchange was made late,
    /// or with no time at all, answers `408` at once.
    fn arm_body(&mut self, env: &mut Env<'_, Infallible>) {
        if let Some(at) = self.body_due.take() {
            if at > env.now() {
                let _ = env.arm((), at);
            } else {
                self.dispatch(env, Received::Timeout);
            }
        }
    }

    /// Charges `bytes` in place of what is charged now. Returns whether it
    /// fits.
    fn hold(&mut self, env: &Env<'_, Infallible>, bytes: usize) -> bool {
        // More than the whole budget never fits, and this exchange answers
        // that itself (`503`): it is not asked for, so it is not taken for
        // a need of the child's that no release could meet.
        if bytes > env.budget().limit() {
            return false;
        }
        match &mut self.charge {
            Some(charge) if bytes < charge.bytes() => {
                charge.shrink_to(bytes);
                true
            }
            Some(charge) => charge.grow_to(bytes),
            None => {
                self.charge = env.budget().charge(bytes);
                self.charge.is_some()
            }
        }
    }

    /// The request's body grows by `chunk`, into room charged before it is
    /// allocated. A body whose `content-length` passes the limit is too
    /// large at its first bytes. The connection validates body framing.
    fn collect(&mut self, env: &mut Env<'_, Infallible>, chunk: Chunk) {
        let limit = self.responder.limits.body;
        let len = self.body.len().saturating_add(chunk.len());
        if len > limit || self.length.is_some_and(|n| n > limit) {
            return self.dispatch(env, Received::TooLarge);
        }
        if !self.body.append(&chunk) {
            self.dispatch(env, Received::Budget);
        }
    }

    /// Answers the request: with the handler for a whole one, or with the
    /// status for one that could not be received.
    fn dispatch(&mut self, env: &mut Env<'_, Infallible>, received: Received) {
        let Some(head) = self.head.take() else {
            return;
        };
        env.disarm(&());
        let responder = self.responder.clone();
        let collected = std::mem::replace(&mut self.body, ChargedSegments::new(env.budget(), 0));
        // A body not received whole is never read: its storage goes now,
        // before the answer is made, which may need the room.
        let whole = (received == Received::Complete).then_some(collected);
        let body = whole.map(Body::from_segments).unwrap_or_default();
        let request = crate::stdlib::web::Request {
            head,
            body,
            site: responder.site.clone(),
        };
        self.wants = Asked::of(request.head.method());
        let now = env.now();
        let (request, delivery) =
            Delivery::new(&responder.observe, request, &responder.conn, now, received);
        self.delivery = delivery;
        let responses = super::super::Responses::unpooled(env.budget());
        let reply = match received {
            Received::Complete => {
                let mut exchange =
                    Exchange::new(now, env.entropy(), &responder.conn, responses.clone());
                let reply = responder.handler.call(request, &mut exchange);
                self.alt_svc = exchange.advertised();
                reply
            }
            refused => {
                // Nothing reads a request that was not received whole: its
                // head goes too before the answer is made.
                drop(request);
                let (status, why) = match refused {
                    Received::TooLarge => (
                        StatusCode::PAYLOAD_TOO_LARGE,
                        "The request body is too large.\n",
                    ),
                    Received::Budget => (
                        StatusCode::SERVICE_UNAVAILABLE,
                        "The server cannot hold this request now.\n",
                    ),
                    Received::Timeout => (
                        StatusCode::REQUEST_TIMEOUT,
                        "The request body took too long.\n",
                    ),
                    Received::CutOff => {
                        (StatusCode::BAD_REQUEST, "The request body was cut off.\n")
                    }
                    Received::Complete => unreachable!("a whole request goes to the handler"),
                };
                Reply::Now(text(&responses, status, why))
            }
        };
        match reply {
            Reply::Now(response) => self.made(env, response, false),
            Reply::Later(later) => {
                // Only work still making its response holds the request.
                self.generation += 1;
                self.work = Some(Work {
                    generation: self.generation,
                    op: Answering::make(later, None),
                });
                self.stage = Stage::Making;
            }
        }
    }

    /// The response replaces the request in the budget. One the budget
    /// cannot hold gets `503` instead, so it does not end the connection's
    /// other streams.
    fn made(
        &mut self,
        env: &Env<'_, Infallible>,
        mut response: Response<A::Upgrade>,
        settle: bool,
    ) {
        let budget = env.budget().clone();
        // Storage past the whole limit never fits, and this exchange
        // answers that itself with `503`: it is not charged, so it is not
        // taken for a need of the child's that no release could meet. A
        // body poll's refusal instead belongs to the child runner.
        let storable = response.fields.capacity() <= budget.limit()
            && response.body.capacity() <= budget.limit();
        let fits = storable && self.hold(env, response_held(&response));
        let settled = if fits && settle && matches!(response.body, Body::Stream(_)) {
            let waker = env.waker();
            response
                .body
                .settle(&mut Context::from_waker(&waker), &budget)
                .is_ok()
        } else {
            fits
        };
        let response = if settled && response.fields.repay(&budget) && response.body.admit(&budget)
        {
            response
        } else {
            drop(response);
            let mut response = over_budget(&super::super::Responses::unpooled(&budget));
            if !self.hold(env, response_held(&response))
                || !response.fields.repay(&budget)
                || !response.body.admit(&budget)
            {
                self.reset();
                return;
            }
            response
        };
        self.stage = Stage::Made(response);
    }

    /// The response's head, with the framing fields the shared policy
    /// chose.
    fn start(&mut self, response: Response<A::Upgrade>) {
        let mut parts = response;
        let body = std::mem::take(&mut parts.body);
        if let Some(delivery) = &mut self.delivery {
            delivery.response(&parts);
        }
        // No `Date` here: the connection adds it when it frames the head.
        let policy =
            ResponsePolicy::new(&parts, body.remaining(), self.wants, || None, self.alt_svc);
        // Room for the length and the advertisement the policy may add.
        let Ok(mut headers) =
            HeaderMap::try_with_capacity(parts.fields.iter().len().saturating_add(2))
        else {
            self.reset();
            return;
        };
        for (name, value) in parts.fields.iter() {
            let (Ok(name), Ok(value)) =
                (HeaderName::from_bytes(name), HeaderValue::from_bytes(value))
            else {
                self.reset();
                return;
            };
            if matches!(
                name.as_str(),
                "connection" | "proxy-connection" | "keep-alive" | "transfer-encoding" | "upgrade"
            ) {
                continue;
            }
            headers.append(name, value);
        }
        // Preserve a valid field that agrees with the response policy. On
        // 304 it describes the selected representation, not the absent body.
        let supplied = super::content_length(&headers)
            .ok()
            .flatten()
            .filter(|&length| {
                policy.len == Some(length) || parts.status == StatusCode::NOT_MODIFIED
            })
            .and_then(|_| headers.get("content-length").cloned());
        headers.remove(http::header::CONTENT_LENGTH);
        if let Some(length) = supplied {
            headers.insert(http::header::CONTENT_LENGTH, length);
        } else if let Some(length) = policy.len {
            headers.insert(http::header::CONTENT_LENGTH, HeaderValue::from(length));
        }
        if let Some(alt_svc) = policy.alt_svc {
            headers.append(
                http::header::ALT_SVC,
                HeaderValue::from_static(alt_svc.value()),
            );
        }
        let end = policy.bodiless || body.is_end_stream();
        self.next = Some(ExchangeCommand::Head(Box::new(ResponseHead {
            status: parts.status,
            headers,
            end,
        })));
        if end {
            self.stage = Stage::Done;
            return;
        }
        self.stage = match body {
            Body::Full(bytes) => {
                self.rest = bytes;
                Stage::Body(None)
            }
            stream => Stage::Body(Some(stream)),
        };
    }

    /// Splits a body without copying; its backing retains the reservation.
    fn piece(&mut self) -> Chunk {
        let piece = self.rest.split_to(self.rest.len().min(PIECE));
        if self.rest.is_empty() {
            self.rest = Chunk::default();
        }
        piece
    }

    fn reset(&mut self) {
        self.stage = Stage::Done;
        self.rest = Chunk::default();
        self.work = None;
        self.next = Some(ExchangeCommand::Reset(ErrorCode::InternalError));
    }

    /// Moves the response on by one command, once the last was taken.
    fn respond(&mut self) -> bool {
        if self.next.is_some() {
            return false;
        }
        match std::mem::replace(&mut self.stage, Stage::Done) {
            Stage::Made(response) => {
                self.start(response);
                true
            }
            Stage::Body(body) if !self.rest.is_empty() => {
                self.stage = Stage::Body(body);
                self.next = Some(ExchangeCommand::Data(self.piece()));
                true
            }
            Stage::Body(Some(body)) => {
                self.generation += 1;
                self.work = Some(Work {
                    generation: self.generation,
                    op: Answering::frame(body, None),
                });
                self.stage = Stage::Polling;
                true
            }
            Stage::Body(None) => {
                self.next = Some(ExchangeCommand::End);
                true
            }
            Stage::Ending(trailers) => {
                self.next = Some(match trailers {
                    Some(trailers) => ExchangeCommand::Trailers(trailers),
                    None => ExchangeCommand::End,
                });
                true
            }
            stage => {
                self.stage = stage;
                false
            }
        }
    }
}

impl<A: Answers> Layer for Respond<A> {
    type Lower = HttpExchange;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Work<A>;
    type Done = Done<A::Upgrade>;
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: ExchangeEvent,
    ) -> Result<fictionet::stdlib::layer::Admit<ExchangeEvent>, Infallible> {
        self.arm_body(env);
        let collecting = matches!(self.stage, Stage::Collecting) && !self.ended;
        match event {
            ExchangeEvent::Data(chunk) if collecting => self.collect(env, chunk),
            // A body past its answer is dropped as it comes.
            ExchangeEvent::Data(_) => {}
            ExchangeEvent::Trailers(_) | ExchangeEvent::End if collecting => {
                self.dispatch(env, Received::Complete);
            }
            ExchangeEvent::Trailers(_) | ExchangeEvent::End => {}
            // The body limit comes before the budget, as it does for
            // bytes the connection could hold.
            ExchangeEvent::Overflow(dropped) if collecting => {
                let len = (self.body.len() as u64).saturating_add(dropped);
                if len > self.responder.limits.body as u64 {
                    self.dispatch(env, Received::TooLarge);
                } else {
                    self.dispatch(env, Received::Budget);
                }
            }
            ExchangeEvent::Overflow(_) => {}
            ExchangeEvent::Written(n) => {
                if let Some(delivery) = &mut self.delivery {
                    delivery.written(n);
                }
            }
            ExchangeEvent::Closed { why, written } => {
                if let Some(mut delivery) = self.delivery.take() {
                    delivery.written(written);
                    delivery.end(why == Ending::Done);
                }
                self.stage = Stage::Done;
                self.work = None;
                self.next = None;
                env.disarm(&());
            }
        }
        Ok(fictionet::stdlib::layer::Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<fictionet::stdlib::layer::Admit<Infallible>, Infallible> {
        match command {}
    }

    /// The body deadline: the body did not come in time, and the request
    /// is answered `408`. It is disarmed once the request is answered or
    /// the exchange closes, so when it fires the body is still awaited.
    fn on_timer(&mut self, env: &mut Env<'_, Infallible>, _: ()) -> Result<(), Infallible> {
        self.dispatch(env, Received::Timeout);
        Ok(())
    }

    fn on_done(
        &mut self,
        env: &mut Env<'_, Infallible>,
        done: Done<A::Upgrade>,
    ) -> Result<(), Infallible> {
        if done.generation != self.generation {
            return Ok(());
        }
        match done.answer {
            Answer::Made(_) if !matches!(self.stage, Stage::Making) => {}
            Answer::Made(Ok(response)) => self.made(env, response, true),
            // An error on the stream's work resets it unanswered.
            Answer::Made(Err(error)) if error.is::<Reset>() => self.reset(),
            Answer::Made(Err(error)) => self.made(
                env,
                error_response(&super::super::Responses::unpooled(env.budget()), &error),
                false,
            ),
            Answer::Frame(..) if !matches!(self.stage, Stage::Polling) => {}
            Answer::Frame(body, Some(Ok(mut chunk))) => {
                if chunk.repay(env.budget()) {
                    self.rest = chunk;
                    self.stage = Stage::Body(Some(body));
                } else {
                    self.reset();
                }
            }
            Answer::Frame(mut body, None) => {
                let trailers = body.take_trailers().map(|fields| {
                    let mut headers = HeaderMap::new();
                    for (name, value) in fields.iter() {
                        headers.append(
                            HeaderName::from_bytes(name).expect("validated name"),
                            HeaderValue::from_bytes(value).expect("validated value"),
                        );
                    }
                    Box::new(headers)
                });
                self.stage = Stage::Ending(trailers);
            }
            Answer::Frame(_, Some(Err(_))) => self.reset(),
        }
        Ok(())
    }

    fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
        self.arm_body(env);
        if matches!(self.stage, Stage::Collecting) && self.ended && self.head.is_some() {
            self.dispatch(env, Received::Complete);
            env.took_input();
            return Ok(true);
        }
        let responded = self.respond();
        if responded {
            env.made_output();
        }
        Ok(responded)
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<ExchangeCommand> {
        self.next.take()
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }

    fn take_work(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Work<A>> {
        self.work.take()
    }
}

/// Work [`Respond`] asks the world to do: make a handler's async answer, or
/// take a streamed body's next frame.
#[derive(Audit)]
pub struct Work<A: Answers = AsyncAnswers> {
    generation: u64,
    op: Answering<A>,
}

/// The result of [`Work`].
#[derive(Audit)]
pub struct Done<U = super::super::UpgradeHandler> {
    generation: u64,
    answer: Answer<U>,
}

impl<S, P, A: Answers> Step<S, P> for Work<A>
where
    A::Making: Step<S, P, Output = Result<Response<A::Upgrade>, fictionet::Error>>,
    A::Frame: Step<S, P, Output = Option<Result<Chunk, fictionet::Error>>>,
{
    type Output = Done<A::Upgrade>;

    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<Self::Output> {
        let answer = ready!(self.op.step(env));
        Poll::Ready(Done {
            generation: self.generation,
            answer,
        })
    }

    fn cancel(self, env: &mut WorldEnv<'_, S, P>) {
        self.op.cancel(env);
    }
}

impl<S, P, A: Answers> LayerWork<S, P> for Work<A>
where
    A::Making: Step<S, P, Output = Result<Response<A::Upgrade>, fictionet::Error>>,
    A::Frame: Step<S, P, Output = Option<Result<Chunk, fictionet::Error>>>,
{
}

/// The storage a request body is collected in, charged to `budget` as it
/// grows and moving nothing it keeps: at most its `length`, when
/// `content-length` gave it, and the body `limit`. A body whose length is
/// known takes, with its first bytes, one segment of that length or of
/// the exchange's [`WINDOW`] if that is less: the most the client may send
/// before it is granted more. The rest of it, and a body of unknown
/// length, grows by a segment at a time ([`ChargedSegments::append`]).
fn body_storage(budget: &Budget, length: Option<usize>, limit: usize) -> ChargedSegments {
    let most = length.map_or(limit, |n| n.min(limit));
    ChargedSegments::new(budget, most).first(length.map_or(0, |n| n.min(WINDOW as usize)))
}

pub(super) fn response_held<U>(response: &Response<U>) -> usize {
    fields_held(response.fields.len(), response.fields.octets())
}

/// What the head of a response with `count` fields of `octets` name and
/// value bytes holds once its fields are in a header map: the map's
/// rounded capacity plus duplicate slots, under the same public-size
/// accounting as `headers_held`, and the octets. Field backing storage
/// carries its own reservation until conversion finishes.
fn fields_held(count: usize, octets: usize) -> usize {
    count
        .saturating_add(1)
        .saturating_mul(4)
        .saturating_mul(std::mem::size_of::<(HeaderName, HeaderValue)>())
        .saturating_add(20)
        .saturating_add(octets)
}

/// What a stream holds from its opening so that it can always answer
/// `503`: the head of [`over_budget`]'s response, which has one field. A
/// stream the budget has no room for this is refused before its handler
/// runs.
fn answer_reserve() -> usize {
    fields_held(1, "content-type".len() + "text/plain; charset=utf-8".len())
}

fn over_budget<U>(storage: &super::super::Responses) -> Response<U> {
    text(
        storage,
        StatusCode::SERVICE_UNAVAILABLE,
        "The server cannot hold this response now.\n",
    )
}

/// Counted proofs of how a request body is collected (Resource properties
/// in verification/README.md).
#[cfg(kani)]
#[path = "../../../../../verification/http/kani/collect.rs"]
mod collect_proofs;

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::stdlib::layer::FIRST_PLACES;

    /// A body whose `content-length` is known, within the window, takes
    /// one allocation of that length with its first bytes, and every later
    /// piece goes in it: the budget holds the length and the first places
    /// from the first piece to the last, and nothing moves. Before, the
    /// body doubled as it came, and each growth needed the old allocation
    /// beside the new.
    #[test]
    fn a_body_of_known_length_is_reserved_once() {
        const LENGTH: usize = 8800;
        let held = LENGTH + FIRST_PLACES * ChargedSegments::PLACE;
        let budget = Budget::new(held);
        let mut body = body_storage(&budget, Some(LENGTH), usize::MAX);
        let mut at = None;
        for piece in [b'e'; LENGTH].chunks(37) {
            assert!(body.append(piece));
            let segments: Vec<*const u8> = body.pieces().slices().map(<[u8]>::as_ptr).collect();
            assert_eq!(segments.len(), 1);
            assert_eq!(
                *at.get_or_insert(segments[0]),
                segments[0],
                "the body moved"
            );
            assert!(budget.used() <= held);
        }
        let body = Body::from_segments(body);
        assert_eq!(
            body.bytes().unwrap().as_ptr(),
            at.unwrap(),
            "handed on where it lies"
        );
        assert_eq!(body.remaining(), Some(LENGTH as u64));
        drop(body);
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn a_promised_body_starts_in_the_room_available() {
        let budget = Budget::new(20 << 10);
        let mut body = body_storage(&budget, Some(60 << 10), usize::MAX);
        assert!(body.append(&[b'x'; 100]));
        assert_eq!(body.len(), 100);
        assert!(body.capacity() <= budget.limit());
        drop(body);
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn a_body_larger_than_its_window_is_handed_on_without_a_second_copy() {
        const LENGTH: usize = 160 << 10;
        let budget = Budget::new(ChargedSegments::most_charged(LENGTH));
        let mut segments = body_storage(&budget, Some(LENGTH), usize::MAX);
        for part in [b'x'; LENGTH].chunks(4096) {
            assert!(segments.append(part));
        }
        let pointers: Vec<_> = segments.pieces().slices().map(<[u8]>::as_ptr).collect();
        assert!(pointers.len() > 1);
        let mut body = Body::from_segments(segments);
        assert_eq!(body.remaining(), Some(LENGTH as u64));
        let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
        let mut received = 0;
        for pointer in pointers {
            let std::task::Poll::Ready(Some(Ok(chunk))) = body.poll_next(&mut cx) else {
                panic!("a complete body has its next segment");
            };
            assert_eq!(
                chunk.as_ptr(),
                pointer,
                "the received allocation was retained"
            );
            assert!(chunk.iter().all(|byte| *byte == b'x'));
            received += chunk.len();
        }
        assert_eq!(received, LENGTH);
        assert!(body.is_end_stream());
        assert_eq!(budget.used(), 0);
    }

    /// A body is held to what has come of it, not to what its
    /// `content-length` promises: its first byte reserves at most the
    /// window, and the rest grows by segments as it comes. Before, one
    /// byte reserved the whole length, so a client that sent one byte on
    /// each of a few streams held the budget.
    #[test]
    fn a_promised_length_reserves_at_most_the_window() {
        const LENGTH: usize = 64 << 20;
        let budget = Budget::unlimited();
        let mut body = body_storage(&budget, Some(LENGTH), usize::MAX);
        assert!(body.append(b"e"));
        let window = WINDOW as usize;
        let places = ChargedSegments::most_charged(window) - window;
        assert!(
            budget.used() <= window + places,
            "one byte held {} bytes",
            budget.used()
        );
        let piece = [b'e'; 16 << 10];
        while body.len() + piece.len() <= 4 * window {
            assert!(body.append(&piece));
        }
        let share = (body.len() / ChargedSegments::SHARE).max(ChargedSegments::LEAST_SEGMENT);
        assert!(
            body.capacity() <= body.len() + share,
            "{} held for {} bytes",
            body.capacity(),
            body.len()
        );
    }
}
