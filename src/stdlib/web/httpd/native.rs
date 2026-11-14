use crate::stdlib::web::Response;
use std::collections::VecDeque;
use std::convert::Infallible;
use std::io::Write as _;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Poll, ready};
use std::time::SystemTime;

use http::{HeaderValue, StatusCode, Version};

use fictionet::Error;
use fictionet::stdlib::codec::{Fail, base64};
use fictionet::stdlib::layer::{
    Admit, Armed, Budget, ByteStream, Charge, ChargedBytes, Chunk, CommandOf, Env, Handoff,
    Handover, Layer, LayerWork, OwnedWork, Side, StreamCommand, StreamEvent, Successor, Switch,
    Top, WorkOwner,
};
use fictionet::stdlib::network::ConnInfo;
use fictionet::stdlib::protocols::http1::{self, Event as H1, RequestError};
use fictionet::stdlib::protocols::http2::{DEFAULT_FRAME_SIZE, MAX_WINDOW, Setting};
use fictionet::stdlib::web::Head;
use fictionet::time::Instant;
use fictionet::world::{Env as WorldEnv, Step};

use super::AltSvc;
use super::answering::{Answer, Answering, Answers};
use super::handlers::status_only;
use super::http2::{Http2Server, Responder};
use super::response::{Asked, Dates, ResponsePolicy};
use super::{Body, Delivery, Exchange, Handler, Limits, PIECE, Received, Reply, Reset};
use crate::stdlib::web::{Request, Site};
use fictionet_buf::Audit;

// ---------------------------------------------------------------------------
// HTTP/1 as a layer

const HEADROOM: usize = 64;

/// The slot of a connection's small pool, for heads and answers.
const SMALL_SLOT: usize = 2048;

/// The slot of a connection's large pool, for heads and answers too long
/// for a small slot: 16 KiB and the headroom before it.
const LARGE_SLOT: usize = 16384 + HEADROOM;

/// HTTP/1 request deadlines.
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Timer {
    /// Waiting for the request head.
    Head,
    /// Waiting for the request body.
    Body,
}
/// When each of a head and a body is due, while it is waited for.
/// A time for each of a head and a body.
#[derive(Clone, Copy, Debug, Default)]
struct Waits {
    head: Option<Instant>,
    body: Option<Instant>,
}

impl Waits {
    fn get(&mut self, timer: Timer) -> &mut Option<Instant> {
        match timer {
            Timer::Head => &mut self.head,
            Timer::Body => &mut self.body,
        }
    }
}

/// What [`Http1`] reports about a connection.
#[derive(Audit, Debug)]
pub enum Report {
    /// The request bytes could not be read as HTTP/1. The client was
    /// answered when it could be, and the connection closes.
    Failed(Fail<RequestError>),
    /// A handler's work or a response body failed with this error, or a
    /// handler asked for no answer at all ([`Reset`]). The connection closes.
    Work(#[audit(skip)] Error),
    /// The connection is closing, and why.
    Closing(Closing),
}

/// Why an HTTP/1 connection closed.
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Closing {
    /// An exchange said so: the request's or the handler's
    /// `Connection: close`, HTTP/1.0, a body that ends with the
    /// connection, or a CONNECT that nothing took over.
    Done,
    /// The client sent everything, and every request was answered.
    PeerEnded,
    /// The request bytes could not be read.
    Failed,
    /// The request's head or body took longer than its deadline.
    Timeout(Timer),
    /// The connection held more than its budget allows.
    Budget,
    /// A handler's work or a response body failed ([`Report::Work`]).
    Work,
    /// The connection was reset.
    Reset,
}

/// What runs on an HTTP/1 connection once HTTP/1 is over: the code a
/// response handed the connection to with an [`UpgradeHandler`], or HTTP/2.
#[derive(Audit)]
pub enum Next<A: Answers = AsyncAnswers> {
    /// A `101 Switching Protocols` answer to an upgrade, such as to
    /// WebSocket.
    Upgrade(A::Upgrade),
    /// A 2xx answer to CONNECT: a tunnel.
    Connect(A::Upgrade),
    /// A `101` answer to `Upgrade: h2c`: HTTP/2, with the request that
    /// asked as its stream 1.
    H2c(Box<Http2Server<A>>),
}

/// What runs after HTTP/1 hands its connection on: a tunnel to code
/// written against a connection, or HTTP/2.
pub type Upgraded<A = AsyncAnswers> = Side<<A as Answers>::Upgraded, Http2Server<A>>;

impl<A: Answers> Successor<Next<A>> for Upgraded<A> {
    fn succeed(next: Next<A>) -> Upgraded<A> {
        match next {
            Next::Upgrade(handler) | Next::Connect(handler) => {
                Side::Lower(A::Upgraded::succeed(handler))
            }
            Next::H2c(server) => Side::Upper(*server),
        }
    }
}

/// Where a connection is.
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Phase {
    /// Nothing has happened yet: the connection is not yet charged.
    Opening,
    /// Reading requests.
    Reading,
    /// Answering the request read last.
    Answering,
    /// HTTP is over and what comes next is ready to take over.
    Switching,
    /// Writing what is left before the end.
    Closing,
    /// Ended, handed over, or reset.
    Closed,
}

/// How HTTP/1 field names are written.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum FieldCase {
    /// Capitalize each word in the field name.
    #[default]
    Title,
    /// Write every field name in lowercase.
    Lower,
}

/// Where a generated field appears relative to application fields.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum FieldPosition {
    /// Before application fields. Date precedes length when both come first.
    First,
    /// After application fields.
    #[default]
    Last,
    /// Before the named application field, or last if it is absent.
    Before(&'static str),
}

/// Presentation of an HTTP/1 response head, independent of its semantics.
/// Application fields keep their order, except for a date moved to the front.
/// Framing fields are still calculated by the server from the body.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct HeadFormat {
    /// Case of all field names, including generated fields.
    pub names: FieldCase,
    /// `First` moves any date before application fields. Other positions append
    /// generated dates and leaves application dates in their supplied position.
    pub date: FieldPosition,
    /// Position of the calculated content length. Chunked framing stays last.
    pub length: FieldPosition,
}

/// HTTP/1.0 and 1.1 for one connection, answering with a [`Handler`]: a
/// [`Layer`] over an ordered byte stream, with nothing above it.
///
/// It reads one request at a time and answers it before it reads the
/// next; requests pipelined behind it wait in its input buffer, and input
/// past that buffer waits below. A handler's async answer and each frame of
/// a streamed body are its [`Work`], which whatever runs it polls. Each
/// piece of a response is handed down once the one before it was written,
/// so delivery is counted in written pieces.
///
/// Input storage, decoded heads, owned bodies and wire output are reserved
/// before allocation. Full bodies carry their backing's reservation;
/// admission transfers it, copying only when shared storage needs a new
/// payer. Opaque HTTP body frames are copied into reserved storage.
/// Handler and body-stream internals and world-owned facts remain outside
/// this byte accounting. Past the budget
/// the connection closes with nothing more written.
///
/// A response that hands the connection on with an [`UpgradeHandler`] (a
/// `101`, or a 2xx to CONNECT) ends HTTP: [`upgradable`](Self::upgradable)
/// runs what comes next, through [`Switch`], with the bytes the client sent
/// past the request.
#[derive(Audit)]
pub struct Http1<A: Answers = AsyncAnswers> {
    #[audit(skip)]
    pub(super) observe: Option<super::Observe>,
    #[audit(skip)]
    handler: Arc<dyn Handler<A::Later, A::Upgrade>>,
    #[audit(skip)]
    opts: Limits,
    /// `Date` headers, from the world's date at the start of the run.
    #[audit(skip)]
    pub(super) dates: Dates,
    #[audit(skip)]
    head_format: HeadFormat,
    #[audit(skip)]
    conn: ConnInfo,
    #[audit(skip)]
    site: Site,
    /// Whether `Upgrade: h2c` hands the connection to HTTP/2.
    h2c: Option<crate::stdlib::layer::ScopeSource>,
    pub(super) first_head_deadline: Option<Instant>,
    /// When the head and the body waited for now are due, if they are.
    #[audit(skip)]
    due: Waits,
    /// The head and body deadlines' timers.
    head_timer: Armed,
    body_timer: Armed,
    stream: http1::RequestStream,
    /// Bytes past the end of HTTP, kept for what comes next.
    after: ChargedBytes,
    phase: Phase,
    head: Option<Head>,
    body: Chunk,
    too_big: bool,
    responding: Option<Responding<A::Upgrade>>,
    out: VecDeque<StreamCommand>,
    /// Bytes put in `out`, handed below, and written, since the start.
    queued: u64,
    handed: u64,
    written: u64,
    work: Option<Work<A>>,
    work_owner: WorkOwner,
    /// Numbers each piece of work, so a result for one that no longer
    /// matters is ignored.
    generation: u64,
    peer_ended: bool,
    /// What handlers watch for the client ending its side or resetting.
    #[audit(skip)]
    client_end: ClientEnd,
    next: Option<Next<A>>,
    /// What the successor gets, once HTTP is over.
    leftover: Vec<StreamEvent>,
    charge: Option<Charge>,
    output_pools: Option<(fictionet::Pool, fictionet::Pool)>,
}










impl Http1 {
    /// Answers requests with runtime handler futures and body jobs.
    pub fn new(handler: impl Handler) -> Self {
        Self::answering(handler)
    }
    /// Answers with a shared runtime handler and explicit limits.
    pub fn with(handler: Arc<dyn Handler>, opts: Limits) -> Self {
        Self::with_answers(handler, opts)
    }
}

impl<A: Answers> Http1<A> {

    /// Answers with `handler`, with default options.
    pub fn answering(handler: impl Handler<A::Later, A::Upgrade>) -> Http1<A> {
        Self::with_answers(Arc::new(handler), Limits::default())
    }

    /// Answers with `handler` and `opts`.
    pub fn with_answers(handler: Arc<dyn Handler<A::Later, A::Upgrade>>, opts: Limits) -> Http1<A> {
        Http1 {
            observe: None,
            handler,
            opts,
            dates: Dates::new(None),
            head_format: HeadFormat::default(),
            conn: ConnInfo::default(),
            site: Site::connection(&ConnInfo::default()),
            h2c: None,
            first_head_deadline: None,
            due: Waits::default(),
            head_timer: Armed::default(),
            body_timer: Armed::default(),
            stream: http1::RequestStream::new(http1::RequestEvents::with_limits(opts.head)),
            after: ChargedBytes::new(&Budget::unlimited()),
            charge: None,
            output_pools: None,
            phase: Phase::Opening,
            head: None,
            body: Chunk::default(),
            too_big: false,
            responding: None,
            out: VecDeque::new(),
            queued: 0,
            handed: 0,
            written: 0,
            work: None,
            work_owner: WorkOwner::new(),
            generation: 0,
            peer_ended: false,
            client_end: ClientEnd::watched(),
            next: None,
            leftover: Vec::new(),
        }
    }





    /// Sends a `Date` header with each response: `start`, the world's date
    /// and time at the start of the run, plus the run's clock. See
    /// [Dates](super#dates).
    pub fn date(mut self, start: SystemTime) -> Http1<A> {
        self.dates = Dates::new(Some(start));
        self
    }

    /// Chooses field case and the position of date and content length on
    /// HTTP/1 response heads, including responses to rejected requests.
    /// This has no effect after an upgrade to HTTP/2.
    pub fn head_format(mut self, format: HeadFormat) -> Self {
        self.head_format = format;
        self
    }

    /// Receives response completion and cancellation observations.
    pub fn observe(mut self, observe: super::Observe) -> Self {
        self.observe = Some(observe);
        self
    }

    /// Sets the trusted connection metadata, borrowed through [`Exchange`].
    pub fn conn(mut self, conn: ConnInfo) -> Self {
        self.site = Site::connection(&conn);
        self.conn = conn;
        self
    }

    /// Accepts HTTP/2 by `Upgrade: h2c` (RFC 7540 section 3.2), as a
    /// server without TLS may: an HTTP/1.1 request that asks for it, with
    /// valid `HTTP2-Settings`, gets `101 Switching Protocols` instead of
    /// the handler, and once that is written the connection is HTTP/2 with
    /// the request as stream 1, answered by the same handler. A request
    /// whose upgrade headers or settings are not valid stays on HTTP/1.
    pub fn h2c(mut self, scopes: &crate::stdlib::layer::ScopeSource) -> Http1<A> {
        self.h2c = Some(scopes.clone());
        self
    }

    /// This connection, with what a response hands it on to running after
    /// HTTP/1.
    pub fn upgradable(self) -> Switch<Http1<A>, Upgraded<A>> {
        Switch::new(self)
    }

    /// HTTP/2 for this connection after `Upgrade: h2c`.
    fn http2(&self, settings: &[Setting], request: Request) -> Option<Http2Server<A>> {
        let server = Responder::<A>::shared_answers(self.handler.clone())
            .limits(self.opts)
            .maybe_observe(self.observe.clone())
            .maybe_date(self.dates.start())
            .conn(self.conn.clone())
            .upgraded(self.h2c.as_ref()?, settings, request)?;
        Some(server)
    }

    /// Takes the first charge and starts waiting for the first head.
    fn open(&mut self, env: &mut Env<'_, Report, Timer>) {
        self.phase = Phase::Reading;
        // Input, heads and bodies carry their own backing reservations.
        // Only the rejected-request record and date state need separate room.
        let bytes = size_of::<http1::RejectedRequest>().saturating_add(self.dates.held());
        let Some(charge) = env.budget().charge(bytes) else {
            return self.over_budget(env);
        };
        self.charge = Some(charge);
        let small = fictionet::Pool::new(env.budget(), SMALL_SLOT, 4);
        let large = fictionet::Pool::new(env.budget(), LARGE_SLOT, 2);
        // Reserve the reusable small head at open, so its cache is part of
        // the connection's idle storage rather than an outstanding response.
        let Some(head) = small.take(env.budget(), HEADROOM) else {
            return self.over_budget(env);
        };
        drop(head);
        self.stream
            .decoder()
            .storage(env.budget().clone(), small.clone(), large.clone());
        self.output_pools = Some((small, large));
        self.body = Chunk::default();
        self.after = ChargedBytes::new(env.budget());
        let at = self
            .first_head_deadline
            .take()
            .unwrap_or(env.now() + self.opts.header_timeout);
        self.set(env, Timer::Head, at);
    }

    /// Arms `timer` for `at`. A deadline that has come already closes the
    /// connection at once: the first head's, counted from the connection's
    /// start, can have come by the time HTTP/1 opens, and so has one of no
    /// time at all.
    ///
    /// The timer has only to fire no later than `at` ([`Armed`]): one
    /// armed for an earlier time stays, fires, finds the wait not run out,
    /// and arms `at` then. Each request moves the head deadline later, and
    /// this keeps that from re-arming every time.
    fn set(&mut self, env: &mut Env<'_, Report, Timer>, timer: Timer, at: Instant) {
        if at <= env.now() {
            return self.close(env, Closing::Timeout(timer));
        }
        *self.due.get(timer) = Some(at);
        let _ = self.timer(timer).by(env, timer, at);
    }

    /// The timer for `timer`'s wait.
    fn timer(&mut self, timer: Timer) -> &mut Armed {
        match timer {
            Timer::Head => &mut self.head_timer,
            Timer::Body => &mut self.body_timer,
        }
    }

    /// What `timer` was armed for has come. Its timer stays armed, and
    /// when it fires it finds nothing waited for.
    fn stop(&mut self, timer: Timer) {
        *self.due.get(timer) = None;
    }

    /// Disarms both timers.
    fn disarm_all(&mut self, env: &mut Env<'_, Report, Timer>) {
        self.head_timer.disarm(env, &Timer::Head);
        self.body_timer.disarm(env, &Timer::Body);
        self.due = Waits::default();
    }

    /// Queues bytes whose allocation was reserved before encoding.
    fn push_out(&mut self, bytes: impl Into<Chunk>) {
        let bytes = bytes.into();
        self.queued += bytes.len() as u64;
        self.out.push_back(StreamCommand::Write(bytes));
    }

    /// Whether everything queued has been handed below and written.
    fn all_written(&self) -> bool {
        self.out.is_empty() && self.written >= self.handed
    }

    /// Starts closing: what is queued is written, then the direction ends.
    fn close(&mut self, env: &mut Env<'_, Report, Timer>, why: Closing) {
        if matches!(self.phase, Phase::Closing | Phase::Closed) {
            return;
        }
        env.report(Report::Closing(why));
        self.disarm_all(env);
        self.head = None;
        self.body = Chunk::default();
        self.responding = None;
        self.work = None;
        self.work_owner.cancel();
        self.generation += 1;
        self.next = None;
        self.phase = Phase::Closing;
        self.out.push_back(StreamCommand::End);
        env.made_output();
    }

    /// The connection holds more than its budget allows: nothing more is
    /// written, and it closes.
    fn over_budget(&mut self, env: &mut Env<'_, Report, Timer>) {
        self.out.clear();
        self.close(env, Closing::Budget);
    }

    /// Reads one item of the request, if one is there.
    fn read(&mut self, env: &mut Env<'_, Report, Timer>) -> bool {
        match self.stream.next() {
            None if self.stream.is_done() => {
                let why = if self.peer_ended
                    && self.stream.unread().is_empty()
                    && self.after.is_empty()
                {
                    Closing::PeerEnded
                } else {
                    Closing::Done
                };
                self.close(env, why);
                true
            }
            None => false,
            Some(Ok(H1::Head(head))) => {
                self.stop(Timer::Head);
                if head.expects_continue() {
                    let bytes = b"HTTP/1.1 100 Continue\r\n\r\n";
                    let Some(out) = ChargedBytes::copy_of(env.budget(), bytes) else {
                        self.over_budget(env);
                        return true;
                    };
                    self.push_out(out);
                }
                self.head = Some(head);
                self.body = Chunk::default();
                self.too_big = false;
                self.set(env, Timer::Body, env.now() + self.opts.body_timeout);
                true
            }
            Some(Ok(H1::Body(bytes))) => {
                let need = self.body.len() + bytes.len();
                if need > self.opts.body {
                    self.too_big = true;
                    return true;
                }
                if !self.append_body(bytes, env.budget()) {
                    self.over_budget(env);
                }
                true
            }
            Some(Ok(H1::Done)) => {
                let bytes = self.take_body();
                let body = Body::from(bytes);
                let close = self.too_big;
                self.dispatch(env, body, close, Closing::Done);
                true
            }
            Some(Err(fail)) => {
                self.fail(env, fail);
                true
            }
        }
    }

    /// Move the body's reservation into its shared backing storage. Handler
    /// clones and streams may outlive both this layer and its current job.
    fn take_body(&mut self) -> Chunk {
        std::mem::take(&mut self.body)
    }

    fn append_body(&mut self, bytes: Chunk, budget: &Budget) -> bool {
        if bytes.is_empty() {
            return true;
        }
        if self.body.is_empty() {
            self.body = bytes;
            return self.body.repay(budget);
        }
        if self.body.extend_within(&bytes).is_ok() {
            return true;
        }
        let need = self.body.len() + bytes.len();
        let capacity = need
            .max(self.body.len().saturating_mul(2))
            .min(self.opts.body);
        let Some(mut joined) = ChargedBytes::with_capacity(budget, capacity) else {
            return false;
        };
        joined.extend_within(&self.body).expect("reserved body");
        joined.extend_within(&bytes).expect("reserved body");
        self.body = joined.into();
        true
    }

    /// Answers the request whose head is pending, with `body`. `close`
    /// closes the connection after the answer, for the reason `then`.
    fn dispatch(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        body: Body,
        close: bool,
        then: Closing,
    ) {
        let Some(head) = self.head.take() else {
            return self.close(env, Closing::Done);
        };
        let version = version_of(&head);
        let keep_alive = !close && head.keep_alive().unwrap_or(false) && head.method() != "CONNECT";
        let request = Request {
            head,
            body,
            site: self.site.clone(),
        };
        let wants = Asked::of(request.head.method());
        let now = env.now();
        // RFC 9112 section 3.2: an HTTP/1.1 request without Host gets 400
        // from the service, unless its body is too large. The decoder
        // refuses such a head, so only a failure brings one here.
        let lacks_host = version == Version::HTTP_11 && request.head.field(b"host").is_none();
        let received = if self.too_big {
            Received::TooLarge
        } else if close {
            Received::CutOff
        } else {
            Received::Complete
        };
        let (request, mut delivery) =
            Delivery::new(&self.observe, request, &self.conn, now, received);
        let h2c = (self.h2c.is_some() && keep_alive && !self.too_big && !lacks_host)
            .then(|| h2c_settings(&request))
            .flatten();
        let responses = super::Responses::pooled(
            env.budget(),
            self.output_pools.as_ref().expect("open pools").0.clone(),
        );
        let mut alt_svc = None;
        let reply = if self.too_big {
            Reply::Now(status_only(StatusCode::PAYLOAD_TOO_LARGE))
        } else if lacks_host {
            Reply::Now(no_host(&responses))
        } else if request.head.field(b"upgrade").is_some()
            && matches!(&request.body, Body::Stream(_))
        {
            Reply::Now(status_only(StatusCode::BAD_REQUEST))
        } else if let Some(settings) = h2c {
            // The request is HTTP/2's stream 1, observed there: the 101
            // is not its answer.
            if let Some(server) = self.http2(&settings, request) {
                delivery = None;
                self.next = Some(Next::H2c(Box::new(server)));
                let mut switching = status_only(StatusCode::SWITCHING_PROTOCOLS);
                switching.fields = crate::stdlib::web::Fields::unpaid([("upgrade", b"h2c")]);
                Reply::Now(switching)
            } else {
                Reply::Now(status_only(StatusCode::BAD_REQUEST))
            }
        } else {
            let mut exchange = Exchange::new(now, env.entropy(), &self.conn, responses)
                .watching(self.client_end.clone());
            let reply = self.handler.call(request, &mut exchange);
            alt_svc = exchange.advertised();
            reply
        };
        let stage = match reply {
            Reply::Now(mut response) => {
                if !response.fields.repay(env.budget()) || !response.body.admit(env.budget()) {
                    return self.over_budget(env);
                }
                Stage::Made(response)
            }
            Reply::Later(later) => {
                self.generation += 1;
                self.work = Some(Work {
                    generation: self.generation,
                    lease: self.work_owner.own(()),
                    op: Answering::make(later, Some(env.budget().clone())),
                });
                Stage::Making
            }
        };
        self.stop(Timer::Body);
        self.responding = Some(Responding {
            delivery,
            version,
            wants,
            alt_svc,
            close: !keep_alive || lacks_host,
            then,
            chunked: false,
            stage,
            rest: Chunk::default(),
            base: self.queued,
        });
        self.phase = Phase::Answering;
    }

    /// The request bytes failed to decode with `fail`.
    fn fail(&mut self, env: &mut Env<'_, Report, Timer>, fail: Fail<RequestError>) {
        if matches!(&fail, Fail::Protocol(error) if error.reason() == http1::Error::Budget) {
            return self.over_budget(env);
        }
        if self.head.is_some() {
            // The body was cut off: the handler still sees what came, as a
            // body that ends in an error. Of the unread bytes, only body
            // data counts: chunk framing and later requests are not body.
            let room = self.opts.body.saturating_sub(self.body.len());
            let buffered = self.stream.unread().len();
            let pending = self.stream.decoder().pending_body_len(buffered);
            let added = pending.min(room);
            if !self.append_body(self.stream.pending(added), env.budget()) {
                return self.over_budget(env);
            }
            let bytes = self.take_body();
            let body = partial(bytes, "the request body was cut off");
            self.dispatch(env, body, true, Closing::Failed);
            env.report(Report::Failed(fail));
            return;
        }
        if let Fail::Protocol(RequestError::Rejected(rejected)) = &fail
            && rejected.error == http1::Error::Host
            && rejected.framing.is_ok()
            && rejected.head.header("host").is_none()
        {
            self.too_big = rejected.received_body_bytes > self.opts.body;
            self.head = Some(rejected.head.clone());
            self.dispatch(env, Body::empty(), true, Closing::Failed);
            env.report(Report::Failed(fail));
            return;
        }
        let date = self.dates.at(env.now());
        let status = if matches!(
            &fail,
            Fail::Protocol(error) if error.reason() == http1::Error::UnsupportedTransferCoding
        ) {
            StatusCode::NOT_IMPLEMENTED
        } else {
            StatusCode::BAD_REQUEST
        };
        env.report(Report::Failed(fail));
        let Some(out) = simple_output(env, Version::HTTP_11, status, date, self.head_format) else {
            return self.over_budget(env);
        };
        self.push_out(out);
        self.close(env, Closing::Failed);
    }

    /// Moves the response on by one piece, once the last one is written.
    fn respond(&mut self, env: &mut Env<'_, Report, Timer>) -> bool {
        if !self.all_written() {
            return false;
        }
        let Some(mut r) = self.responding.take() else {
            return false;
        };
        if let Some(delivery) = &mut r.delivery {
            delivery.update(self.written.saturating_sub(r.base));
        }
        match std::mem::replace(&mut r.stage, Stage::Body(None)) {
            stage @ (Stage::Making | Stage::Polling) => {
                r.stage = stage;
                self.responding = Some(r);
                false
            }
            Stage::Made(response) => {
                self.start(env, r, response);
                true
            }
            body if !r.rest.is_empty() => {
                r.stage = body;
                let piece = r.take_piece();
                if !r.chunked {
                    let body_len = piece.len();
                    self.piece(env, r, piece, body_len);
                    return true;
                }
                let framed = ChargedBytes::with_capacity(
                    env.budget(),
                    piece.len() + 2 * size_of::<usize>() + 4,
                )
                .and_then(|mut out| {
                    out.fill(|out| {
                        r.frame(&piece, out);
                        Ok::<_, Infallible>(())
                    })
                    .ok()?;
                    Some(out)
                });
                let Some(out) = framed else {
                    self.over_budget(env);
                    return true;
                };
                let body_len = piece.len();
                drop(piece);
                self.piece(env, r, out.into(), body_len);
                true
            }
            Stage::Body(Some(body)) => {
                self.generation += 1;
                self.work = Some(Work {
                    generation: self.generation,
                    lease: self.work_owner.own(()),
                    op: Answering::frame(body, Some(env.budget().clone())),
                });
                r.stage = Stage::Polling;
                self.responding = Some(r);
                true
            }
            Stage::Body(None) if r.chunked => {
                r.chunked = false;
                let bytes = b"0\r\n\r\n";
                let Some(out) = ChargedBytes::copy_of(env.budget(), bytes) else {
                    self.over_budget(env);
                    return true;
                };
                self.piece(env, r, out.into(), 0);
                true
            }
            Stage::Body(None) => {
                self.finish(env, r);
                true
            }
        }
    }

    /// Writes the head of `response`, with the first piece of a body held
    /// in full.
    fn start(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        mut r: Responding<A::Upgrade>,
        response: Response<A::Upgrade>,
    ) {
        let mut parts = response;
        let body = std::mem::take(&mut parts.body);
        if let Some(delivery) = &mut r.delivery {
            delivery.response(&parts);
        }
        let hands_on = parts.status == StatusCode::SWITCHING_PROTOCOLS
            || (r.wants == Asked::Tunnel && parts.status.is_success());
        if matches!(self.next, Some(Next::H2c(_))) {
            // The service's own 101 to `Upgrade: h2c`.
            r.close = false;
        } else if hands_on && let Some(handler) = parts.upgrade.take() {
            self.next = Some(if parts.status == StatusCode::SWITCHING_PROTOCOLS {
                Next::Upgrade(handler)
            } else {
                Next::Connect(handler)
            });
            r.close = false;
        } else if parts.status == StatusCode::SWITCHING_PROTOCOLS {
            // A 101 ends HTTP on the connection (RFC 9110 section 15.2.2):
            // with nothing to take it over, the connection closes.
            r.close = true;
        }
        let policy = ResponsePolicy::new(
            &parts,
            body.remaining(),
            r.wants,
            || self.dates.at(env.now()),
            r.alt_svc,
        );
        let Some(bound) = head_bound(&parts, &policy) else {
            return self.over_budget(env);
        };
        let (small, large) = self.output_pools.as_ref().expect("opened connection");
        let head = if bound <= small.slot() - HEADROOM {
            small.take(env.budget(), HEADROOM)
        } else if bound <= large.slot() - HEADROOM {
            large.take(env.budget(), HEADROOM)
        } else {
            bound.checked_add(HEADROOM).and_then(|size| {
                fictionet::Pool::new(env.budget(), size, 0).take(env.budget(), HEADROOM)
            })
        };
        let Some(mut head) = head else {
            return self.over_budget(env);
        };
        let mut encoded = None;
        head.fill(|room| {
            let length = room.len();
            let mut out = room;
            encoded = Some(encode(
                &mut out,
                r.version,
                &parts,
                &policy,
                r.close,
                self.head_format,
            ));
            length - out.len()
        });
        match encoded {
            Some(Ok(close)) => r.close = close,
            _ => return self.over_budget(env),
        }
        r.chunked = !policy.bodiless && policy.len.is_none() && r.version != Version::HTTP_10;
        let mut body_len = 0;
        if !policy.bodiless {
            match body {
                Body::Full(bytes) if bytes.len() <= head.room() => {
                    body_len = bytes.len();
                    head.extend_within(&bytes).expect("body fits head block");
                }
                Body::Full(bytes) => r.rest = bytes,
                stream => r.stage = Stage::Body(Some(stream)),
            }
        }
        self.piece(env, r, head, body_len)
    }

    /// Queues `bytes` of the response, of which `body` are body bytes.
    fn piece(
        &mut self,
        _env: &mut Env<'_, Report, Timer>,
        mut r: Responding<A::Upgrade>,
        bytes: Chunk,
        body: usize,
    ) {
        if let Some(delivery) = &mut r.delivery {
            delivery.piece(bytes.len(), body);
        }
        self.responding = Some(r);
        self.push_out(bytes);
    }

    /// The response is written: wait for the next request, close, or
    /// hand the connection on.
    fn finish(&mut self, env: &mut Env<'_, Report, Timer>, mut r: Responding<A::Upgrade>) {
        if let Some(mut delivery) = r.delivery.take() {
            delivery.finish(self.written.saturating_sub(r.base), true);
        }
        if self.next.is_some() {
            self.hand_on(env);
        } else if r.close {
            self.close(env, r.then);
        } else {
            self.phase = Phase::Reading;
            self.set(env, Timer::Head, env.now() + self.opts.header_timeout);
        }
    }

    /// Gathers what the successor reads first: the bytes past the request,
    /// with their charge, and the client's end if it came.
    fn hand_on(&mut self, env: &mut Env<'_, Report, Timer>) {
        self.disarm_all(env);
        let keep_unread = true;
        let end_last = true;
        if self.peer_ended && !end_last {
            self.leftover.push(StreamEvent::Ended);
        }
        let unread = self.stream.unread();
        if !unread.is_empty() && keep_unread {
            let Some(bytes) = ChargedBytes::copy_of(env.budget(), unread) else {
                return self.over_budget(env);
            };
            self.leftover.push(StreamEvent::Data(Chunk::from(bytes)));
        }
        if !self.after.is_empty() && keep_unread {
            let mut bytes = std::mem::replace(&mut self.after, ChargedBytes::new(env.budget()));
            bytes.trim();
            self.leftover.push(StreamEvent::Data(Chunk::from(bytes)));
        }
        let hand_end = true;
        if self.peer_ended && end_last && hand_end {
            self.leftover.push(StreamEvent::Ended);
        }
        self.phase = Phase::Switching;
    }
}

/// A response being made or written.
#[derive(Audit)]
struct Responding<U> {
    /// The observation being made, with its independent reservation.
    #[audit(skip)]
    delivery: Option<Delivery>,
    #[audit(skip)]
    version: Version,
    #[audit(skip)]
    wants: Asked,
    /// What the response advertises, as the handler's exchange said.
    #[audit(skip)]
    alt_svc: Option<AltSvc>,
    close: bool,
    /// Why the connection closes after it, if it does.
    then: Closing,
    chunked: bool,
    stage: Stage<U>,
    /// Body bytes not yet written. Full bodies carry their own reservation;
    /// every body piece carries its backing reservation.
    rest: Chunk,
    /// Where the response starts among the bytes queued.
    base: u64,
}

#[derive(Audit)]
enum Stage<U> {
    /// A handler's work is making the response.
    Making,
    /// The response, to start.
    Made(Response<U>),
    /// The head is out; the body's next frames, if it streams.
    Body(Option<Body>),
    /// The next frame is being polled.
    Polling,
}

impl<U> Responding<U> {
    fn take_piece(&mut self) -> Chunk {
        let piece = self.rest.split_to(self.rest.len().min(PIECE));
        if self.rest.is_empty() {
            self.rest = Chunk::default();
        }
        piece
    }

    /// `piece` as it goes on the wire: a chunk, when chunked.
    fn frame(&self, piece: &[u8], out: &mut Vec<u8>) {
        if self.chunked {
            write!(out, "{:x}\r\n", piece.len()).expect("writing into a vector succeeds");
            out.extend_from_slice(piece);
            out.extend_from_slice(b"\r\n");
        } else {
            out.extend_from_slice(piece);
        }
    }
}

impl<A: Answers> Layer for Http1<A> {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Report;
    type Timer = Timer;
    type Work = Work<A>;
    type Done = Done<A::Upgrade>;
    type Error = std::convert::Infallible;

    fn report_bytes(report: &Report) -> Option<usize> {
        match report {
            Report::Work(_) => None,
            Report::Failed(Fail::Protocol(RequestError::Rejected(_))) => {
                // The head backing carries its own reservation.
                Some(size_of::<http1::RejectedRequest>())
            }
            Report::Failed(_) | Report::Closing(_) => Some(0),
        }
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Self::Error> {
        if self.phase == Phase::Opening {
            self.open(env);
        }
        match event {
            StreamEvent::Data(mut chunk) => {
                if matches!(self.phase, Phase::Closing | Phase::Closed) || self.peer_ended {
                    return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                }
                if chunk.is_empty() {
                    return Ok(Admit::Taken);
                }
                if self.phase == Phase::Switching {
                    // Keep bounded staging room until Switch advances; EOF
                    // has its own final slot after preceding data.
                    if self.leftover.len() >= 4 {
                        return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                    }
                    if !chunk.repay(env.budget()) {
                        self.over_budget(env);
                        return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                    }
                    self.leftover.push(StreamEvent::Data(chunk));
                    return Ok(Admit::Taken);
                }
                if self.stream.is_done() {
                    // Past the end of HTTP: what comes next reads it.
                    if self.after.len() >= self.stream.limit() {
                        return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                    }
                    let n = chunk.len().min(self.stream.limit() - self.after.len());
                    let need = self.after.len() + n;
                    if need > self.after.capacity() {
                        let cap = need
                            .max(self.after.capacity().saturating_mul(2))
                            .min(self.stream.limit());
                        if !self.after.grow_to(cap) {
                            self.over_budget(env);
                            return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                        }
                    }
                    self.after
                        .extend_within(&chunk[..n])
                        .expect("handoff growth reserved room");
                    chunk.advance(n);
                    return Ok(if chunk.is_empty() {
                        Admit::Taken
                    } else {
                        Admit::Partial(StreamEvent::Data(chunk))
                    });
                }
                let n = self.stream.push(&mut chunk);
                Ok(if n == 0 {
                    Admit::Blocked(StreamEvent::Data(chunk))
                } else if !chunk.is_empty() {
                    Admit::Partial(StreamEvent::Data(chunk))
                } else {
                    Admit::Taken
                })
            }
            StreamEvent::Written(n) => {
                self.written += n;
                Ok(Admit::Taken)
            }
            StreamEvent::Ended => {
                if !self.peer_ended {
                    self.peer_ended = true;
                    self.client_end.end();
                    if self.phase == Phase::Switching {
                        self.leftover.push(StreamEvent::Ended);
                    } else if !self.stream.is_done() {
                        self.stream.end();
                    }
                }
                Ok(Admit::Taken)
            }
            StreamEvent::Reset => {
                if self.phase != Phase::Closed {
                    env.report(Report::Closing(Closing::Reset));
                }
                // Before the work is dropped, so what it owns can tell.
                self.client_end.end();
                self.out.clear();
                self.disarm_all(env);
                self.responding = None;
                self.work = None;
                self.work_owner.cancel();
                self.generation += 1;
                self.next = None;
                self.phase = Phase::Closed;
                Ok(Admit::Taken)
            }
        }
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Report, Timer>,
        command: CommandOf<Top>,
    ) -> Result<Admit<CommandOf<Top>>, Self::Error> {
        match command {}
    }

    /// A request's head or body took longer than its deadline, if it is
    /// still waited for and its deadline has come; a timer armed for a
    /// deadline that has since moved later arms the later one.
    fn on_timer(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        timer: Timer,
    ) -> Result<(), Self::Error> {
        // The driver took the timer out to fire it.
        self.timer(timer).fired();
        match *self.due.get(timer) {
            Some(at) if at <= env.now() => self.close(env, Closing::Timeout(timer)),
            Some(at) => self.set(env, timer, at),
            None => {}
        }
        Ok(())
    }

    fn on_done(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        done: Done<A::Upgrade>,
    ) -> Result<(), Self::Error> {
        if done.generation != self.generation {
            return Ok(());
        }
        let Some(r) = &mut self.responding else {
            return Ok(());
        };
        let failed = match done.answer {
            Answer::Made(Ok(response)) => {
                r.stage = Stage::Made(response);
                None
            }
            // An error that asks for no answer closes the connection
            // unanswered.
            Answer::Made(Err(e)) if e.is::<Reset>() => Some(e),
            Answer::Made(Err(e)) => {
                let Some(response) = error_output(&e, env.budget()) else {
                    self.over_budget(env);
                    return Ok(());
                };
                r.stage = Stage::Made(response);
                None
            }
            Answer::Frame(body, Some(Ok(frame))) => {
                if !frame.is_empty() {
                    r.rest = frame;
                }
                r.stage = Stage::Body(Some(body));
                None
            }
            Answer::Frame(_, None) => {
                r.stage = Stage::Body(None);
                None
            }
            // The bytes so far may have broken the framing: close.
            Answer::Frame(_, Some(Err(e))) => Some(e),
        };
        if let Some(e) = failed {
            env.report(Report::Work(e));
            self.close(env, Closing::Work);
        }
        Ok(())
    }

    fn advance(&mut self, env: &mut Env<'_, Report, Timer>) -> Result<bool, Self::Error> {
        let mut moved = false;
        if self.phase == Phase::Opening {
            self.open(env);
            // Opening pays for the connection and arms the head's
            // deadline, which is no change. One that found no room closed,
            // which is, and one that opened reads at once.
            moved = self.phase == Phase::Closing;
        }
        moved |= match self.phase {
            Phase::Reading => {
                // An item of the request read, or the end of the input.
                let read = self.read(env);
                if read {
                    env.took_input();
                }
                read
            }
            Phase::Answering => {
                // A piece of the response, or work to make the next one.
                let responded = self.respond(env);
                if responded {
                    env.made_output();
                }
                responded
            }
            Phase::Opening | Phase::Switching | Phase::Closing | Phase::Closed => false,
        };
        Ok(moved)
    }

    fn take_command(
        &mut self,
        _: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Option<StreamCommand> {
        let command = self.out.pop_front()?;
        match &command {
            StreamCommand::ResetSend(error) | StreamCommand::StopReceive(error) => match *error {},
            StreamCommand::Write(chunk) => self.handed += chunk.len() as u64,
            StreamCommand::End | StreamCommand::Reset => self.phase = Phase::Closed,
        }
        Some(command)
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<std::convert::Infallible> {
        None
    }

    fn is_terminal(&self) -> bool {
        self.phase == Phase::Closed
    }

    fn take_work(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Work<A>> {
        self.work.take()
    }
}

impl<A: Answers> Handoff for Http1<A> {
    type Next = Next<A>;

    fn handover(&mut self) -> Option<Handover<Next<A>, ByteStream, Top>> {
        if self.phase != Phase::Switching {
            return None;
        }
        let next = self.next.take()?;
        self.phase = Phase::Closed;
        Some(Handover {
            next,
            below: std::mem::take(&mut self.leftover),
            above: Vec::new(),
        })
    }
}

/// Work [`Http1`] asks the world to do for a response: make a handler's
/// async answer, or take a streamed body's next frame.
#[derive(Audit)]
pub struct Work<A: Answers = AsyncAnswers> {
    generation: u64,
    lease: OwnedWork<()>,
    op: Answering<A>,
}

/// The result of [`Work`].
#[derive(Audit)]
pub struct Done<U = UpgradeHandler> {
    generation: u64,
    answer: Answer<U>,
}

impl<S, P, A: Answers> Step<S, P> for Work<A>
where
    A::Making: Step<S, P, Output = Result<Response<A::Upgrade>, Error>>,
    A::Frame: Step<S, P, Output = Option<Result<Chunk, Error>>>,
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

/// Work for a response that is gone is cancelled.
impl<S, P, A: Answers> LayerWork<S, P> for Work<A>
where
    A::Making: Step<S, P, Output = Result<Response<A::Upgrade>, Error>>,
    A::Frame: Step<S, P, Output = Option<Result<Chunk, Error>>>,
{
    fn ended(&self) -> bool {
        self.lease.cancelled()
    }
}

/// The client's settings, if `request` asks to upgrade to HTTP/2 the way
/// RFC 7540 section 3.2 says: HTTP/1.1, `Upgrade` naming `h2c`, a
/// `Connection` naming `Upgrade` and `HTTP2-Settings`, and one
/// `HTTP2-Settings` whose base64url holds valid SETTINGS. `None` keeps the
/// request on HTTP/1.
fn h2c_settings(request: &Request) -> Option<Vec<Setting>> {
    fn tokens<'a>(request: &'a Request, name: &'a str) -> impl Iterator<Item = &'a [u8]> {
        request
            .head
            .fields()
            .filter(move |(key, _)| key.eq_ignore_ascii_case(name.as_bytes()))
            .flat_map(|(_, value)| value.split(|b| *b == b','))
            .map(<[u8]>::trim_ascii)
    }
    if request.head.version() != http1::Version::Http11
        || !matches!(&request.body, Body::Full(_))
        || !tokens(request, "upgrade").any(|t| t.eq_ignore_ascii_case(b"h2c"))
        || !tokens(request, "connection").any(|t| t.eq_ignore_ascii_case(b"upgrade"))
        || !tokens(request, "connection").any(|t| t.eq_ignore_ascii_case(b"http2-settings"))
    {
        return None;
    }
    let mut values = request
        .head
        .fields()
        .filter(|(name, _)| name.eq_ignore_ascii_case(b"http2-settings"))
        .map(|(_, value)| value);
    let (Some(value), None) = (values.next(), values.next()) else {
        return None;
    };
    // base64url (RFC 4648 section 5), its padding left off.
    let standard: Vec<u8> = value
        .iter()
        .map(|b| match b {
            b'-' => b'+',
            b'_' => b'/',
            b => *b,
        })
        .collect();
    let payload = base64::decode(&standard, base64::Padding::Optional)?;
    if !payload.len().is_multiple_of(6) {
        return None;
    }
    let settings: Vec<Setting> = payload
        .chunks(6)
        .map(|s| Setting {
            id: u16::from_be_bytes([s[0], s[1]]),
            value: u32::from_be_bytes([s[2], s[3], s[4], s[5]]),
        })
        .collect();
    let valid = settings.iter().all(|s| match s.id {
        2 => s.value <= 1,
        4 => s.value <= MAX_WINDOW,
        5 => (DEFAULT_FRAME_SIZE as u32..=0xff_ffff).contains(&s.value),
        _ => true,
    });
    valid.then_some(settings)
}

fn version_of(head: &Head) -> Version {
    match head.version() {
        http1::Version::Http10 => Version::HTTP_10,
        http1::Version::Http11 => Version::HTTP_11,
        http1::Version::Http2 => Version::HTTP_2,
        http1::Version::Http3 => Version::HTTP_3,
    }
}

/// Error bodies are constructed under the same reservation as normal output.
fn error_output<U>(error: &Error, budget: &Budget) -> Option<Response<U>> {
    let (status, prefix, message, suffix) = match error.downcast_ref::<super::BadGateway>() {
        Some(error) => (
            StatusCode::BAD_GATEWAY,
            "bad gateway: ",
            error.0.as_str(),
            "\n",
        ),
        None => (
            StatusCode::INTERNAL_SERVER_ERROR,
            "",
            "The site failed to answer.\n",
            "",
        ),
    };
    let len = prefix
        .len()
        .checked_add(message.len())?
        .checked_add(suffix.len())?;
    let mut bytes = ChargedBytes::with_capacity(budget, len)?;
    bytes.extend_within(prefix.as_bytes()).ok()?;
    bytes.extend_within(message.as_bytes()).ok()?;
    bytes.extend_within(suffix.as_bytes()).ok()?;
    let name = b"content-type";
    let value = b"text/plain; charset=utf-8";
    let size = crate::stdlib::protocols::fields::record_size(name.len(), value.len())?;
    let mut fields = crate::stdlib::web::Fields::in_block(Chunk::block(budget, 0, size)?);
    if !fields.push_in_place(name, value) {
        return None;
    }
    let mut response = Response::new(Body::from(Chunk::from(bytes)));
    response.status = status;
    response.fields = fields;
    Some(response)
}

/// Bounds headers plus every generated field. Suppressed application fields
/// still count, so the reservation never depends on allocating an encoding.
fn head_bound<U>(parts: &Response<U>, policy: &ResponsePolicy) -> Option<usize> {
    let fixed = b"HTTP/1.1 ".len()
        + parts.status.as_str().len()
        + 1
        + parts.status.canonical_reason().unwrap_or("").len()
        + 2
        + b"Content-Length: ".len()
        + 20
        + 2
        + b"Transfer-Encoding: chunked\r\n".len()
        + b"Connection: keep-alive\r\n".len()
        + 2;
    let date = policy
        .date
        .as_ref()
        .map_or(0, |date| b"Date: ".len() + date.len() + 2);
    let alt_svc = policy
        .alt_svc
        .map_or(0, |alt_svc| b"Alt-Svc: ".len() + alt_svc.value().len() + 2);
    parts.fields.iter().try_fold(
        fixed.checked_add(date)?.checked_add(alt_svc)?,
        |n, (name, value)| {
            n.checked_add(name.len())?
                .checked_add(value.len())?
                .checked_add(4)
        },
    )
}

/// Writes a response head. Returns whether the connection must close
/// after the body. Closing follows the request's `close` flag, the
/// response's `Connection: close` token (except for 101), or an HTTP/1.0
/// body of unknown length.
fn encode<U>(
    out: &mut impl std::io::Write,
    version: Version,
    parts: &Response<U>,
    policy: &ResponsePolicy,
    close: bool,
    format: HeadFormat,
) -> std::io::Result<bool> {
    let status = parts.status;
    let v10 = version == Version::HTTP_10;
    let mut close = close
        || (status != StatusCode::SWITCHING_PROTOCOLS
            && parts
                .fields
                .iter()
                .filter(|(name, _)| name.eq_ignore_ascii_case(b"connection"))
                .any(|(_, value)| {
                    value
                        .split(|b| *b == b',')
                        .any(|token| token.trim_ascii().eq_ignore_ascii_case(b"close"))
                }));
    out.write_all(if v10 { b"HTTP/1.0 " } else { b"HTTP/1.1 " })?;
    out.write_all(status.as_str().as_bytes())?;
    out.write_all(b" ")?;
    out.write_all(status.canonical_reason().unwrap_or("").as_bytes())?;
    out.write_all(b"\r\n")?;
    if format.date == FieldPosition::First {
        if let Some(date) = parts.fields.get(b"date") {
            field(out, format.names, b"date", date)?;
        } else if let Some(date) = &policy.date {
            field(out, format.names, b"date", date.as_bytes())?;
        }
    }
    if format.length == FieldPosition::First
        && let Some(n) = policy.len
    {
        field_name(out, format.names, b"content-length")?;
        write!(out, ": {n}\r\n")?;
    }
    let mut length_written = format.length == FieldPosition::First;
    for (name, value) in parts.fields.iter() {
        if matches!(format.length, FieldPosition::Before(field) if name.eq_ignore_ascii_case(field.as_bytes()))
            && !length_written
            && let Some(n) = policy.len
        {
            field_name(out, format.names, b"content-length")?;
            write!(out, ": {n}\r\n")?;
            length_written = true;
        }
        if [
            b"content-length".as_slice(),
            b"transfer-encoding",
            b"connection",
            b"keep-alive",
        ]
        .iter()
        .any(|skip| name.eq_ignore_ascii_case(skip))
            || (format.date == FieldPosition::First && name.eq_ignore_ascii_case(b"date"))
        {
            continue;
        }
        field(out, format.names, name, value)?;
    }
    if format.date != FieldPosition::First
        && let Some(date) = &policy.date
    {
        field(out, format.names, b"date", date.as_bytes())?;
    }
    if let Some(alt_svc) = policy.alt_svc {
        field(out, format.names, b"alt-svc", alt_svc.value().as_bytes())?;
    }
    match policy.len {
        Some(n) if !length_written => {
            field_name(out, format.names, b"content-length")?;
            write!(out, ": {n}\r\n")?;
        }
        Some(_) => {}
        None if policy.bodiless => {}
        None if v10 => close = true,
        None => field(out, format.names, b"transfer-encoding", b"chunked")?,
    }
    if status == StatusCode::SWITCHING_PROTOCOLS {
        field(out, format.names, b"connection", b"upgrade")?;
    } else if close && !v10 {
        field(out, format.names, b"connection", b"close")?;
    } else if !close && v10 {
        field(out, format.names, b"connection", b"keep-alive")?;
    }
    out.write_all(b"\r\n")?;
    Ok(close)
}

fn field(
    out: &mut impl std::io::Write,
    case: FieldCase,
    name: &[u8],
    value: &[u8],
) -> std::io::Result<()> {
    field_name(out, case, name)?;
    out.write_all(b": ")?;
    out.write_all(value)?;
    out.write_all(b"\r\n")
}

fn field_name(out: &mut impl std::io::Write, case: FieldCase, name: &[u8]) -> std::io::Result<()> {
    let mut start = true;
    for &b in name {
        out.write_all(&[if case == FieldCase::Title && start {
            b.to_ascii_uppercase()
        } else {
            b.to_ascii_lowercase()
        }])?;
        start = b == b'-';
    }
    Ok(())
}

fn simple_output(
    env: &Env<'_, Report, Timer>,
    version: Version,
    status: StatusCode,
    date: Option<HeaderValue>,
    format: HeadFormat,
) -> Option<ChargedBytes> {
    let parts: Response = status_only(status);
    let policy = ResponsePolicy::new(&parts, Some(0), Asked::Body, || date, None);
    let mut out = ChargedBytes::with_capacity(env.budget(), head_bound(&parts, &policy)?)?;
    out.fill(|out| encode(out, version, &parts, &policy, true, format))
        .ok()?;
    Some(out)
}



