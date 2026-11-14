//! Telling HTTP/2 from HTTP/1 on a connection.

use std::convert::Infallible;
use std::time::Duration;

use fictionet::stdlib::layer::{
    Admit, ByteStream, ChargedBytes, Chunk, Env, Handoff, Handover, Layer, Side, StreamCommand,
    StreamEvent, Switch, Top,
};
use fictionet::stdlib::protocols::http2::PREFACE;

use super::Servers;
use super::http2::Http2Server;
use super::native::{Http1, Upgraded};
use fictionet_buf::Audit;

/// What serves a connection once its version is known: HTTP/1, which may
/// hand on to a tunnel or to HTTP/2, or HTTP/2 from the start.
pub type Versions<H1 = Switch<Http1, Upgraded>, H2 = Http2Server> = Side<H1, H2>;

/// HTTP for one connection, as [`http_for`](super::http_for) makes it: over
/// TLS, the version ALPN chose; without TLS, [`Detect`] until the version
/// is known, then that version's server.
/// [`serve_http`](crate::run::serve_http) runs it.
pub type Http = Side<Versions, Switch<Detect, Versions>>;

/// Makes the server for the version [`Detect`] chose, once the client's
/// first bytes chose it: a connection makes only the server it uses.
///
/// [`Detect::new`] takes one factory per version, any closures that make
/// them. [`Servers`] is the pair [`http_for`](super::http_for) uses, both
/// made from one handler and one set of options.
pub trait MakeVersion: Sized {
    /// The HTTP/1 stack, including any upgrade policy.
    type Http1: Layer<Lower = ByteStream, Upper = Top>;
    /// The HTTP/2 stack.
    type Http2: Layer<Lower = ByteStream, Upper = Top>;
    /// Makes the HTTP/1 stack.
    fn http1(self) -> Self::Http1;
    /// Makes the HTTP/2 stack.
    fn http2(self) -> Self::Http2;

    /// The server for one version: HTTP/2 with `h2`, else HTTP/1.
    fn version(self, h2: bool) -> Versions<Self::Http1, Self::Http2> {
        if h2 {
            Side::Upper(self.http2())
        } else {
            Side::Lower(self.http1())
        }
    }
}

/// One factory per version: only the chosen one runs.
impl<H1, H2, L1, L2> MakeVersion for (H1, H2)
where
    H1: FnOnce() -> L1,
    H2: FnOnce() -> L2,
    L1: Layer<Lower = ByteStream, Upper = Top>,
    L2: Layer<Lower = ByteStream, Upper = Top>,
{
    type Http1 = L1;
    type Http2 = L2;
    fn http1(self) -> L1 {
        (self.0)()
    }

    fn http2(self) -> L2 {
        (self.1)()
    }
}

/// Reads no more of a connection's first bytes than it takes to tell
/// HTTP/2's preface (HTTP/2 with prior knowledge) from HTTP/1, then makes
/// the server it chose and hands it those bytes, and everything after them.
///
/// It holds at most the 24 bytes of the preface. The first byte that
/// differs from it chooses HTTP/1, as does the client's end inside it; the
/// whole preface chooses HTTP/2. A client that has not chosen by the
/// first-bytes deadline is closed with nothing written.
///
/// A copy of [`http_for`](super::http_for) composes it with servers of its
/// own, each made only when the client chooses it:
///
/// ```
/// use std::time::Duration;
/// use fictionet::stdlib::layer::Switch;
/// use fictionet::stdlib::web::httpd::{
///     Body, Detect, Exchange, Handler, Http1, Reply, Responder, Versions,
/// };
///
/// struct Hello;
/// impl Handler for Hello {
///     fn call(&self, _: fictionet::stdlib::web::Request, _: &mut Exchange<'_>) -> Reply {
///         Reply::Now(fictionet::stdlib::web::Response::new(Body::from("hello\n")))
///     }
/// }
/// let scopes = fictionet::stdlib::layer::ScopeSource::default();
/// let h1_scopes = scopes.clone();
/// let detect = Detect::new(
///     Duration::from_secs(10),
///     move || Http1::new(Hello).h2c(&h1_scopes).upgradable(),
///     move || Responder::new(Hello).http2(&scopes),
/// );
/// let http: Switch<_, Versions> = Switch::new(detect);
/// # drop(http);
/// ```
#[derive(Audit)]
pub struct Detect<S = Servers> {
    /// The first bytes, in room for the preface paid for before it was
    /// allocated.
    first: Option<ChargedBytes>,
    /// How long the client has to choose, until the first call arms it.
    timeout: Option<Duration>,
    #[audit(skip)]
    servers: Option<S>,
    chosen: Option<bool>,
    peer_ended: bool,
    out: Option<StreamCommand>,
    closed: bool,
    /// The rule an exploration broke, if any.
    #[cfg(feature = "explore")]
    #[audit(skip)]
    control: DetectControl,
}

/// One rule of [`Detect`] broken, or none. Only builds with the `explore`
/// feature have it; every other build runs the rules as they are.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum DetectControl {
    /// Every rule as it is.
    #[default]
    Correct,
    /// The byte that decides is read into the first bytes but left in the
    /// rest of the delivery too, so it is read twice.
    LeaveDecidingByte,
    /// The handover drops the first bytes it read.
    DropFirstBytes,
}

/// The complete detector state for finite exploration. The factory is
/// included. The first-bytes deadline, once armed, is in the stack's
/// timers, which the explorer keys itself.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DetectKey<S> {
    first: Option<crate::stdlib::layer::ChargedBytesKey>,
    timeout: Option<Duration>,
    servers: Option<S>,
    chosen: Option<bool>,
    peer_ended: bool,
    end_pending: bool,
    closed: bool,
    control: DetectControl,
}

#[cfg(feature = "explore")]
impl<S: Clone> Detect<S> {
    /// Captures every field, including storage and its charge. Detect only
    /// queues an end; a new kind of output must extend this key first.
    pub fn exploration_key(&self, storage: &mut fictionet_buf::Exploration) -> DetectKey<S> {
        let end_pending = match &self.out {
            None => false,
            Some(StreamCommand::End) => true,
            Some(_) => unreachable!("detector output needs a complete exploration key"),
        };
        DetectKey {
            first: self
                .first
                .as_ref()
                .map(|first| first.exploration_key(storage)),
            timeout: self.timeout,
            servers: self.servers.clone(),
            chosen: self.chosen,
            peer_ended: self.peer_ended,
            end_pending,
            closed: self.closed,
            control: self.control,
        }
    }

    /// Breaks one rule of the detector, for an exploration that must then
    /// find the property it keeps broken.
    pub fn exploration_control(&mut self, control: DetectControl) {
        self.control = control;
    }
}

impl<H1, H2, L1, L2> Detect<(H1, H2)>
where
    H1: FnOnce() -> L1,
    H2: FnOnce() -> L2,
    L1: Layer<Lower = ByteStream, Upper = Top>,
    L2: Layer<Lower = ByteStream, Upper = Top>,
{
    /// Reads the first bytes, for at most `timeout` from the first call,
    /// then makes the version they chose: HTTP/1 with `http1`, HTTP/2 with
    /// `http2`. The other factory never runs.
    pub fn new(timeout: Duration, http1: H1, http2: H2) -> Self {
        Self::with(timeout, (http1, http2))
    }
}

impl<S: MakeVersion> Detect<S> {
    /// Reads the first bytes, for at most `timeout` from the first call,
    /// then makes the version they chose from `servers`.
    pub fn with(timeout: Duration, servers: S) -> Self {
        Self {
            first: None,
            timeout: Some(timeout),
            servers: Some(servers),
            chosen: None,
            peer_ended: false,
            out: None,
            closed: false,
            #[cfg(feature = "explore")]
            control: DetectControl::Correct,
        }
    }

    /// Arms the first-bytes deadline in the first call. A deadline that has
    /// come already, as with no time at all, closes at once: its end is
    /// output made. Returns whether it closed.
    fn start(&mut self, env: &mut Env<'_, Infallible>) -> bool {
        let Some(timeout) = self.timeout.take() else {
            return false;
        };
        let at = env.now() + timeout;
        if at > env.now() {
            let _ = env.arm((), at);
            return false;
        }
        self.expire();
        env.made_output();
        true
    }

    fn undecided(&self) -> bool {
        self.chosen.is_none() && !self.closed
    }

    /// The client did not choose by the first-bytes deadline: the
    /// connection closes with nothing written.
    fn expire(&mut self) {
        self.closed = true;
        self.out = Some(StreamCommand::End);
    }

    /// Reads `event` while the version is not yet known.
    fn read(&mut self, env: &mut Env<'_, Infallible>, event: StreamEvent) -> Admit<StreamEvent> {
        if self.closed {
            return Admit::Closed(event);
        }
        if self.chosen.is_some() {
            return Admit::Blocked(event);
        }
        match event {
            StreamEvent::Data(mut chunk) => {
                if self.first.is_none() {
                    self.first = ChargedBytes::with_capacity(env.budget(), PREFACE.len());
                }
                // Scanning stops at the preface's length, the room paid for.
                let scanned = self
                    .first
                    .as_mut()
                    .map(|first| first.fill(|first| Ok::<_, Infallible>(scan(first, &chunk))));
                let Some(Ok((taken, chosen))) = scanned else {
                    self.closed = true;
                    self.out = Some(StreamCommand::End);
                    return Admit::Closed(StreamEvent::Data(chunk));
                };
                self.chosen = chosen;
                #[cfg(feature = "explore")]
                let taken = if self.control == DetectControl::LeaveDecidingByte && chosen.is_some()
                {
                    taken - 1
                } else {
                    taken
                };
                chunk.advance(taken);
                if chunk.is_empty() {
                    Admit::Taken
                } else {
                    Admit::Partial(StreamEvent::Data(chunk))
                }
            }
            // An end inside the preface goes to HTTP/1, which answers a
            // cut-off head.
            StreamEvent::Ended => {
                self.peer_ended = true;
                self.chosen = Some(false);
                Admit::Taken
            }
            StreamEvent::Written(_) => Admit::Taken,
            StreamEvent::Reset => {
                self.closed = true;
                Admit::Taken
            }
        }
    }
}

impl<S: MakeVersion> Layer for Detect<S> {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        self.start(env);
        let admit = self.read(env, event);
        // Once the client chose, or the connection closed, the deadline
        // has nothing left to end.
        if !self.undecided() {
            env.disarm(&());
        }
        Ok(admit)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    /// The first-bytes deadline. It is disarmed once the client chose or
    /// the connection closed, so when it fires the client has not chosen.
    fn on_timer(&mut self, _: &mut Env<'_, Infallible>, _: ()) -> Result<(), Infallible> {
        self.expire();
        Ok(())
    }

    fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
        // Arming the deadline is no change: only closing at once is.
        Ok(self.start(env))
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        self.out.take()
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }

    fn is_terminal(&self) -> bool {
        self.closed && self.out.is_none()
    }
}

/// Reads `bytes` into `first`, the bytes read so far, until they tell the
/// versions apart: how many it took, and HTTP/2 (`true`) or HTTP/1 once
/// known. The byte that differs from the preface is taken, so HTTP/1 reads
/// it from `first`; what is not taken comes after.
fn scan(first: &mut Vec<u8>, bytes: &[u8]) -> (usize, Option<bool>) {
    for (taken, &byte) in bytes.iter().enumerate() {
        first.push(byte);
        if !PREFACE.starts_with(first) {
            return (taken + 1, Some(false));
        }
        if first.len() == PREFACE.len() {
            return (taken + 1, Some(true));
        }
    }
    (bytes.len(), None)
}

/// Bounded proofs over [`scan`], run with `cargo kani`.
#[cfg(kani)]
#[path = "../../../../verification/http2-layer/kani/detect.rs"]
mod proofs;

impl<S: MakeVersion> Handoff for Detect<S> {
    type Next = Versions<S::Http1, S::Http2>;

    fn handover(&mut self) -> Option<Handover<Self::Next, ByteStream, Top>> {
        let h2 = self.chosen?;
        if self.closed {
            return None;
        }
        let servers = self.servers.take()?;
        let mut below = Vec::new();
        let first = self.first.take_if(|first| !first.is_empty());
        #[cfg(feature = "explore")]
        let first = first.filter(|_| self.control != DetectControl::DropFirstBytes);
        if let Some(first) = first {
            below.push(StreamEvent::Data(Chunk::from(first)));
        }
        if self.peer_ended {
            below.push(StreamEvent::Ended);
        }
        self.closed = true;
        Some(Handover {
            next: servers.version(h2),
            below,
            above: Vec::new(),
        })
    }
}
