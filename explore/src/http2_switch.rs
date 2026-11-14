//! The bytes of a connection across the switch to HTTP/2, on the production
//! composition: `Switch<Detect, Versions>` reads the first bytes until they
//! tell the client's preface from HTTP/1, then hands them and everything
//! after to `Http2`, or to `Switch<Http1, Upgraded>`, which after its `101`
//! to `Upgrade: h2c` hands the bytes past the request, and then the client's
//! end, to the `Http2` the request became.
//!
//! The client's message is a few pieces of real bytes: the request with
//! `Upgrade: h2c`, the preface in two pieces, a SETTINGS frame and a second
//! frame. It sends one or two pieces at a time, then its end. The transport
//! offers each delivery again until the server takes it, takes what the
//! server writes and completes it. HTTP/1's decoder holds `room` bytes
//! (its head limit), so the client may send more after the request than
//! HTTP/1 holds before its `101` is written, or less.
//!
//! What HTTP/1 and HTTP/2 took from below is read from the production
//! layers (`Http1::exploration_received`, `Http2::exploration_received`),
//! which keep it once the exploration asks (`exploration_record`).
//! The properties: HTTP/2 takes the bytes it should (all of them with prior
//! knowledge, those after the request after `h2c`), each once, in order,
//! from the first; the client's end reaches HTTP/2 only after every byte
//! did; with HTTP/1 chosen, HTTP/1 takes the input from its first byte, each
//! once, in order. And as liveness: every byte, and the end, reach the
//! version chosen. A state is settled only once they have, so a run that
//! stops short, or goes round, is a deadlock or a livelock.

use std::convert::Infallible;
use std::sync::Arc;
use std::time::Duration;

use fictionet::Seed;
use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::layer::{
    Admit, Budget, Chunk, Discard, Env, Layer, ScopeSource, Side, StreamCommand, StreamEvent,
    Switch, SwitchControl, SwitchKey, Timetable,
};
use fictionet::stdlib::protocols::http1;
use fictionet::stdlib::protocols::http2::{self as wire, Frame, PREFACE};
use fictionet::stdlib::web::httpd::{
    Body, Detect, DetectControl, DetectKey, Exchange, Handler, Http1, Http1Control, Http1EventKey,
    Http1Key, Http2Server, Http2ServerKey, Limits, MakeVersion, Next, Reply, Responder, Upgraded,
    Versions, http2_server_key,
};
use fictionet::stdlib::web::{Request, Response};
use fictionet::time::Instant;
use fictionet_buf::{BudgetKey, Exploration, StorageKey};

use crate::{Model, StateKey};

/// How the connection starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    /// The client's preface first: HTTP/2 with prior knowledge.
    PriorKnowledge,
    /// An HTTP/1 request with `Upgrade: h2c`, then the preface and frames.
    H2c,
    /// HTTP/1 whose first bytes leave the preface at its fifth byte.
    Http1,
}

/// The rule of the production code an exploration breaks, if any.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Control {
    /// Every rule as it is.
    Correct,
    /// `Detect` leaves the deciding byte in the rest too.
    Detect(DetectControl),
    /// A switch lets newer input pass its leftovers.
    Switch(SwitchControl),
    /// `Http1`'s handoff to its successor broken.
    Http1(Http1Control),
}

/// A property of the bytes across the switch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Property {
    /// HTTP/2 takes the bytes it should, each once, in order, from the first.
    H2GetsTheRest,
    /// The client's end reaches HTTP/2 only after every byte did.
    H2EndLast,
    /// With HTTP/1 chosen, HTTP/1 takes the input from its first byte, each
    /// once, in order.
    H1GetsTheInput,
}

/// One exploration of the composition.
#[derive(Clone, Copy, Debug)]
pub struct Bytes {
    /// How the connection starts.
    pub mode: Mode,
    /// The bytes HTTP/1's decoder holds before its `101` is written.
    pub room: usize,
    /// The rule broken, if any.
    pub control: Control,
}

/// The upgrade request, with one SETTINGS entry in `HTTP2-Settings`
/// (SETTINGS_MAX_CONCURRENT_STREAMS 100).
const UPGRADE: &[u8] = b"GET / HTTP/1.1\r\nHost: x\r\nConnection: Upgrade, HTTP2-Settings\r\n\
Upgrade: h2c\r\nHTTP2-Settings: AAMAAABk\r\n\r\n";

/// Where the preface is cut in two: inside its request line, so the
/// HTTP/1 input can share the first piece.
const CUT: usize = 4;

/// The payload of the second frame.
const FILLER: usize = 160;

/// The least HTTP/1's decoder holds (its chunk line limit, 128, and its
/// end of line): the upgrade request and a few bytes after it, less than
/// all the client sends.
pub const SMALL: usize = 130;

/// Room for the request and everything the client sends after it.
pub const ROOMY: usize = 512;

impl Bytes {
    /// The pieces the client sends, in order.
    fn pieces(&self) -> Vec<Vec<u8>> {
        let settings = Frame::Settings(wire::Settings {
            flags: 0,
            entries: Vec::new(),
        })
        .to_bytes()
        .expect("an empty SETTINGS frame encodes");
        // A frame of a type RFC 9113 section 4.1 says to ignore: with the
        // rest, more than HTTP/1 holds past a request at [`SMALL`].
        let mut filler = vec![0, 0, FILLER as u8, 0xfa, 0, 0, 0, 0, 0];
        filler.extend(std::iter::repeat_n(0x5a, FILLER));
        // After `h2c`, a third frame: HTTP/1 stages four deliveries for its
        // successor, so a fifth piece after the request can find it full.
        let ping = Frame::Ping(wire::Ping {
            flags: 0,
            opaque: *b"switched",
        })
        .to_bytes()
        .expect("a PING frame encodes");
        let preface = [PREFACE[..CUT].to_vec(), PREFACE[CUT..].to_vec()];
        match self.mode {
            Mode::PriorKnowledge => [preface.to_vec(), vec![settings, filler]].concat(),
            Mode::H2c => [
                vec![UPGRADE.to_vec()],
                preface.to_vec(),
                vec![settings, filler, ping],
            ]
            .concat(),
            Mode::Http1 => vec![
                PREFACE[..CUT].to_vec(),
                b"/ HTTP/1.1\r\nHost: x\r\n".to_vec(),
                b"\r\n".to_vec(),
            ],
        }
    }

    /// What HTTP/2 must take: everything with prior knowledge, everything
    /// past the request after `h2c`, nothing with HTTP/1.
    fn expected_h2(&self) -> Vec<u8> {
        let pieces = self.pieces();
        match self.mode {
            Mode::PriorKnowledge => pieces.concat(),
            Mode::H2c => pieces[1..].concat(),
            Mode::Http1 => Vec::new(),
        }
    }

    fn limits(&self) -> Limits {
        let mut limits = Limits::default();
        limits.head = http1::Limits {
            head: self.room,
            body_chunk: 1,
            ..limits.head
        };
        limits
    }
}

/// Answers every request with an empty `200`.
struct Empty;

impl Handler for Empty {
    fn call(&self, _: Request, _: &mut Exchange<'_>) -> Reply {
        Reply::Now(Response::new(Body::empty()))
    }
}

/// Makes the versions, with the rule an exploration broke.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Servers {
    limits: Limits,
    control: Control,
}

impl MakeVersion for Servers {
    type Http1 = Switch<Http1, Upgraded>;
    type Http2 = Http2Server;
    fn http1(self) -> Switch<Http1, Upgraded> {
        let mut http1 = Http1::with(Arc::new(Empty), self.limits).h2c(&ScopeSource::default());
        http1.exploration_record();
        if let Control::Http1(control) = self.control {
            http1.exploration_control(control);
        }
        let mut switch = http1.upgradable();
        if let Control::Switch(control) = self.control {
            switch.exploration_control(control);
        }
        switch
    }

    fn http2(self) -> Http2Server {
        let mut server = Responder::new(Empty)
            .limits(self.limits)
            .http2(&ScopeSource::default());
        server.lower_mut().exploration_record();
        server
    }
}

type Server = Switch<Detect<Servers>, Versions>;

/// The armed timers, in firing order, relative to now, and a refusal.
type TimersKey = (
    Vec<(i128, <Server as Layer>::Timer)>,
    Option<(&'static str, i128, i128)>,
);

/// The client, the transport and the whole server.
pub struct State {
    server: Server,
    budget: Budget,
    /// The server's armed timers. Time never moves here: the model has
    /// no deadlines, and the key keeps what is armed.
    timers: Timetable<<Server as Layer>::Timer>,
    /// Pieces the client sent.
    sent: usize,
    ended: bool,
    /// The delivery the transport offers, until the server takes it.
    offered: Option<StreamEvent>,
    /// Input the server refused for good.
    refused: bool,
    /// Bytes the server wrote that the transport has not completed.
    unwritten: u64,
    server_ended: bool,
    /// Whether each of the transport's moves may change anything: each is
    /// cleared when it changed nothing and set again by any move that did.
    may_offer: bool,
    may_advance: bool,
    may_take: bool,
}

/// HTTP/1 under the switch to what it hands on to.
type Http1SwitchKey =
    SwitchKey<Http1Key<(), Http2ServerKey<()>>, Http2ServerKey<()>, Http1EventKey, Infallible>;

/// What a switch holds of a version.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum VersionsKey {
    /// HTTP/1, under the switch to what it hands on to.
    Http1(Box<Http1SwitchKey>),
    /// HTTP/2 with prior knowledge.
    Http2(Box<Http2ServerKey<()>>),
}

/// The whole state, and what HTTP/1 and HTTP/2 took so far.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    server: SwitchKey<DetectKey<Servers>, VersionsKey, Http1EventKey, Infallible>,
    timers: TimersKey,
    budget: BudgetKey,
    storage: StorageKey,
    sent: usize,
    ended: bool,
    offered: Option<Http1EventKey>,
    refused: bool,
    unwritten: u64,
    server_ended: bool,
    may_offer: bool,
    may_advance: bool,
    may_take: bool,
    h1: Vec<u8>,
    h2: Option<(Vec<u8>, bool)>,
}

fn http2_key(server: &Http2Server, storage: &mut Exploration) -> Http2ServerKey<()> {
    http2_server_key(server, storage, Instant::ZERO, |_| ())
}

fn upgraded_key(upgraded: &Upgraded, storage: &mut Exploration) -> Http2ServerKey<()> {
    match upgraded {
        Side::Upper(server) => http2_key(server, storage),
        Side::Lower(_) => unreachable!("the client asks for h2c, not a tunnel"),
    }
}

fn versions_key(versions: &Versions, storage: &mut Exploration) -> VersionsKey {
    match versions {
        Side::Upper(server) => VersionsKey::Http2(Box::new(http2_key(server, storage))),
        Side::Lower(http1) => VersionsKey::Http1(Box::new(http1.exploration_key(
            storage,
            |http1, storage| {
                http1.exploration_key(
                    Instant::ZERO,
                    storage,
                    |_| (),
                    |next, storage| match next {
                        Next::H2c(server) => http2_key(server, storage),
                        Next::Upgrade(_) | Next::Connect(_) => {
                            unreachable!("the client asks for h2c only")
                        }
                    },
                )
            },
            upgraded_key,
            Http1EventKey::capture,
            |never, _| match *never {},
        ))),
    }
}

impl State {
    /// HTTP/1, while it runs or once it handed on.
    fn http1(&self) -> Option<&Http1> {
        match self.server.then()? {
            Side::Lower(http1) => http1.first(),
            Side::Upper(_) => None,
        }
    }

    /// HTTP/2, once it runs.
    fn http2(&self) -> Option<&Http2Server> {
        match self.server.then()? {
            Side::Upper(server) => Some(server),
            Side::Lower(http1) => match http1.then()? {
                Side::Upper(server) => Some(server),
                Side::Lower(_) => None,
            },
        }
    }

    /// What HTTP/2 took, and whether the end came after it.
    fn h2(&self) -> Option<(&[u8], bool)> {
        self.http2()
            .map(|server| server.lower().exploration_received())
    }

    /// What HTTP/1 took. Once it handed on, its bytes went with it.
    fn h1(&self) -> &[u8] {
        self.http1().map_or(&[], Http1::exploration_received)
    }

    fn moved(&mut self) {
        self.may_offer = true;
        self.may_advance = true;
        self.may_take = true;
    }
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        let mut storage = Exploration::default();
        let budget = storage.budget(&self.budget);
        let server = self.server.exploration_key(
            &mut storage,
            |detect, storage| detect.exploration_key(storage),
            versions_key,
            Http1EventKey::capture,
            |never, _| match *never {},
        );
        let offered = self
            .offered
            .as_ref()
            .map(|event| Http1EventKey::capture(event, &mut storage));
        Key {
            server,
            budget,
            timers: self.timers.exploration_key(Instant::ZERO),
            storage: storage.finish(),
            sent: self.sent,
            ended: self.ended,
            offered,
            refused: self.refused,
            unwritten: self.unwritten,
            server_ended: self.server_ended,
            may_offer: self.may_offer,
            may_advance: self.may_advance,
            may_take: self.may_take,
            h1: self.h1().to_vec(),
            h2: self.h2().map(|(bytes, ended)| (bytes.to_vec(), ended)),
        }
    }

    fn clock(&self) -> u8 {
        0
    }
}

/// What the client or the transport does next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// The client sends this many more pieces as one delivery.
    Send(usize),
    /// The client ends its side.
    End,
    /// The transport offers its delivery to the server.
    Offer,
    /// The runner lets the server move what it holds.
    Advance,
    /// The transport takes what the server writes.
    Take,
    /// The transport completes every byte it took.
    Complete,
}

impl Model for Bytes {
    type State = State;
    type Choice = Choice;
    type Violation = Property;

    fn start(&self) -> State {
        let mut detect = Detect::with(
            Duration::from_secs(10),
            Servers {
                limits: self.limits(),
                control: self.control,
            },
        );
        if let Control::Detect(control) = self.control {
            detect.exploration_control(control);
        }
        let mut server = Switch::new(detect);
        if let Control::Switch(control) = self.control {
            server.exploration_control(control);
        }
        State {
            server,
            budget: Budget::unlimited(),
            timers: Timetable::new(),
            sent: 0,
            ended: false,
            offered: None,
            refused: false,
            unwritten: 0,
            server_ended: false,
            may_offer: true,
            may_advance: true,
            may_take: true,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        let pieces = self.pieces().len();
        if state.offered.is_none() {
            out.extend(
                (1..=2)
                    .filter(|n| state.sent + n <= pieces)
                    .map(Choice::Send),
            );
            if state.sent == pieces && !state.ended {
                out.push(Choice::End);
            }
        } else if state.may_offer {
            out.push(Choice::Offer);
        }
        if state.may_advance {
            out.push(Choice::Advance);
        }
        if state.may_take && !state.server_ended {
            out.push(Choice::Take);
        }
        if state.unwritten > 0 {
            out.push(Choice::Complete);
        }
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        let mut entropy = fictionet::Stream::new(Seed::from_u64(0));
        let mut discard = Discard;
        let budget = state.budget.clone();
        let mut timers = std::mem::take(&mut state.timers);
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut discard,
            &mut timers,
        );
        match choice {
            Choice::Send(n) => {
                let bytes = self.pieces()[state.sent..state.sent + n].concat();
                state.sent += n;
                state.offered = Some(StreamEvent::Data(Chunk::unpaid(bytes)));
                state.may_offer = true;
            }
            Choice::End => {
                state.ended = true;
                state.offered = Some(StreamEvent::Ended);
                state.may_offer = true;
            }
            Choice::Offer => {
                let event = state.offered.take().expect("an offer has a delivery");
                match state.server.on_event(&mut env, event) {
                    Ok(Admit::Taken) => state.moved(),
                    Ok(Admit::Partial(rest)) => {
                        state.offered = Some(rest);
                        state.moved();
                    }
                    Ok(Admit::Blocked(event)) => {
                        state.offered = Some(event);
                        state.may_offer = false;
                    }
                    Ok(Admit::Closed(_)) => {
                        state.refused = true;
                        state.moved();
                    }
                    Err(error) => panic!("the server failed: {error:?}"),
                }
            }
            Choice::Advance => {
                if state.server.advance(&mut env).expect("the server advances") {
                    state.moved();
                } else {
                    state.may_advance = false;
                }
            }
            Choice::Take => match state.server.take_command(&mut env) {
                Some(StreamCommand::Write(bytes)) => {
                    state.unwritten += bytes.len() as u64;
                    state.moved();
                }
                Some(StreamCommand::End | StreamCommand::Reset) => {
                    state.server_ended = true;
                    state.moved();
                }
                Some(StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never)) => {
                    match never {}
                }
                None => state.may_take = false,
            },
            Choice::Complete => {
                let written = std::mem::take(&mut state.unwritten);
                match state
                    .server
                    .on_event(&mut env, StreamEvent::Written(written))
                {
                    Ok(Admit::Taken | Admit::Closed(_)) => state.moved(),
                    other => panic!("a completion is always taken: {other:?}"),
                }
            }
        }
        state.timers = timers;
    }

    fn check(&self, state: &State) -> Result<(), Property> {
        if let Some((bytes, ended)) = state.h2() {
            let expected = self.expected_h2();
            if !expected.starts_with(bytes) {
                return Err(Property::H2GetsTheRest);
            }
            if ended && bytes != expected.as_slice() {
                return Err(Property::H2EndLast);
            }
        }
        if self.mode == Mode::Http1 && !self.pieces().concat().starts_with(state.h1()) {
            return Err(Property::H1GetsTheInput);
        }
        Ok(())
    }

    fn settled(&self, state: &State) -> bool {
        self.owed(state).is_none()
    }
}

/// What must reach the version chosen in the end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Liveness {
    /// Every byte HTTP/2 should take, and the end, reach it.
    H2GetsAll,
    /// With HTTP/1 chosen, every byte reaches HTTP/1.
    H1GetsAll,
}

impl Bytes {
    /// What is still owed in `state`, if anything.
    pub fn owed(&self, state: &State) -> Option<Liveness> {
        match self.mode {
            Mode::Http1 => {
                (state.h1() != self.pieces().concat().as_slice()).then_some(Liveness::H1GetsAll)
            }
            Mode::PriorKnowledge | Mode::H2c => (!state
                .h2()
                .is_some_and(|(bytes, ended)| ended && bytes == self.expected_h2().as_slice()))
            .then_some(Liveness::H2GetsAll),
        }
    }
}
