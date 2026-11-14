//! RFC 9113's flow control and SETTINGS ([`crate::http2_flow_rules`]) on
//! the production HTTP/2 server layer, `Http2`, in both directions, with
//! the SETTINGS acknowledgment and its deadline.
//!
//! The client is free to send any frame of an alphabet: each is encoded on
//! the wire and delivered through `Layer::on_event`. Above the connection,
//! one child per stream takes the events that come up, grants a whole
//! window of credit when it opens, as `Responder` composes it, returns
//! credit for what it read, and answers with a head, a body piece and its
//! end. Below it, a transport takes the frames queued and completes them.
//! Each of these may be a choice of the explorer, and time moves to the
//! connection's next deadline as one.
//!
//! After every choice the frames the connection read and wrote are judged
//! by the one statement of the rules, twice: client to server, where the
//! server receives DATA and grants credit, and server to client, where it
//! sends DATA and reads WINDOW_UPDATE and SETTINGS. The verdict of a client
//! frame is what the connection did about it, as the wire and its reports
//! show: a connection error it reports, RST_STREAM on the frame's stream,
//! or neither. Beside the rules, the SETTINGS acknowledgment properties of
//! the connection itself are checked, and a client that never acknowledges
//! must lose the connection: a state awaiting the ACK on an open
//! connection is not settled.

use std::fmt;
use std::sync::LazyLock;

use crate::http2_flow_rules::{
    Code, DEFAULT, FRAME_MIN, Flow, Frame, MAX, Malformed, Rule, Step, StreamView, Verdict, View,
};
use crate::{Model, StateKey};
use fictionet::stdlib::layer::{
    Admit, Budget, Child, ChildId, Chunk, Env, Layer, MuxEvent, ScopeSource, StreamCommand,
    StreamEvent, Timetable,
};
use fictionet::stdlib::protocols::http2::{self as wire, ErrorCode};
use fictionet::stdlib::web::httpd::{
    ExchangeCommand, ExchangeEvent, Http2, Http2Control, Http2Flow, Http2Key, Http2Report,
    Http2Timer, Limits, ResponseHead,
};
use fictionet::time::Instant;
use fictionet::{Seed, SeededEntropy};
use fictionet_buf::{BudgetKey, Exploration, StorageKey};

/// The most bytes a child's response body may be: one piece, as much as
/// the connection lets a child send before any of it is framed.
pub const RESPONSE: usize = 1 << 14;

/// Which stream a client frame names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum On {
    /// The connection, stream 0.
    Connection,
    /// This stream.
    Stream(u32),
    /// The stream above every one the client opened.
    Next,
    /// The stream the client opened last.
    Newest,
}

/// A frame the client may send.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Send {
    /// SETTINGS with these values, in order.
    Settings(&'static [(u16, u32)]),
    /// A malformed SETTINGS.
    Malformed(Malformed),
    /// A SETTINGS ACK.
    Ack,
    /// A PING.
    Ping,
    /// HEADERS of a GET opening a stream, which ends its request with `end`.
    /// Sent only where the stream is new: on `Stream(id)` above every
    /// stream opened, or on `Next` while no stream is open.
    Headers { on: On, end: bool },
    /// DATA of `payload` bytes, padded with `pad` bytes after a pad length
    /// byte, or not padded.
    Data {
        stream: u32,
        payload: u16,
        pad: Option<u8>,
        end: bool,
    },
    /// WINDOW_UPDATE. On `Newest`, sent only while that stream is open.
    Update { on: On, increment: u32 },
}

/// How the connection starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Start {
    /// The client's preface, HTTP/2 by prior knowledge.
    PriorKnowledge,
    /// After `Upgrade: h2c`, whose HTTP2-Settings carried this initial
    /// window: stream 1 is the request that upgraded, and the client's
    /// preface comes next.
    Upgraded { initial: u32 },
}

/// Who acts for the children and the transport.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Acting {
    /// Each of their moves is a choice of the explorer.
    Free,
    /// They act as soon as they can, within the choice that let them.
    Eager,
}

/// The SETTINGS properties of the connection itself, beside the rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SettingsRule {
    /// Every client SETTINGS taken on an open connection gets one ACK.
    AckEach,
    /// No ACK goes out for SETTINGS whose values were not all applied
    /// (RFC 9113 section 6.5.3).
    AckOnlyApplied,
    /// A SETTINGS ACK when none is awaited is a connection error.
    UnexpectedAckFails,
    /// SETTINGS_TIMEOUT only while the ACK is awaited.
    NoTimeoutAfterAck,
}

impl SettingsRule {
    /// Every one.
    pub const ALL: &[SettingsRule] = &[
        SettingsRule::AckEach,
        SettingsRule::AckOnlyApplied,
        SettingsRule::UnexpectedAckFails,
        SettingsRule::NoTimeoutAfterAck,
    ];
}

/// A direction of the connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Direction {
    /// The client sends DATA, the server grants credit.
    ClientToServer,
    /// The server sends DATA, the client grants credit.
    ServerToClient,
}

/// Why a state is wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// A rule of RFC 9113, in one direction.
    Rfc(Direction, Rule),
    /// A SETTINGS property of the connection.
    Settings(SettingsRule),
}

/// What a state still waits on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owed {
    /// The ACK of the server's SETTINGS, on an open connection.
    UnackedTimesOut,
}

/// The connection, what may happen to it, and what is checked.
pub struct Connection {
    pub start: Start,
    /// The frames the client may send.
    pub alphabet: &'static [Send],
    /// How many frames it sends at most.
    pub frames: u8,
    /// Every stream a frame may name.
    pub streams: &'static [u32],
    /// Who takes the events that come up: a driver hands them to the
    /// children in the same run (src/stdlib/layer/chain.rs, `advance`), so
    /// only an exploration that stands for something else leaves it free.
    pub up: Acting,
    /// Who reads for each child, returning its credit.
    pub children: Acting,
    pub transport: Acting,
    /// The children answer, each with a head, a body piece of these bytes
    /// (at most [`RESPONSE`]) and its end, as the explorer chooses; or not.
    pub answers: Option<usize>,
    /// Time may move to the connection's next deadline.
    pub time: bool,
    /// A client that never acknowledges must lose the connection.
    pub liveness: bool,
    /// The rule of the production code broken, if any.
    pub control: Http2Control,
    /// The rules checked.
    pub rules: &'static [Rule],
    /// The SETTINGS properties checked.
    pub settings: &'static [SettingsRule],
    /// The one direction the rules are checked in, or both.
    pub only: Option<Direction>,
}

/// What the explorer may choose.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Choice {
    /// The client sends a frame.
    Client(&'static Send),
    /// The children take the events waiting for them.
    Up,
    /// The child of this stream reads what it got and returns its credit.
    Read(u32),
    /// The child of this stream sends its body.
    Answer(u32),
    /// The child of this stream ends its response.
    End(u32),
    /// The transport takes every frame queued and completes them.
    Write,
    /// Time moves to the connection's next deadline.
    Tick,
}

impl fmt::Debug for Choice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Choice::Client(send) => write!(f, "client {send:?}"),
            Choice::Up => f.write_str("children take events"),
            Choice::Read(s) => write!(f, "child {s} reads"),
            Choice::Answer(s) => write!(f, "child {s} sends its body"),
            Choice::End(s) => write!(f, "child {s} ends"),
            Choice::Write => f.write_str("transport writes"),
            Choice::Tick => f.write_str("time moves to the deadline"),
        }
    }
}

/// One stream's child, as the harness keeps it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Kid {
    stream: u32,
    id: ChildId,
    /// Request bytes it got and has not returned credit for.
    unread: u64,
    /// Response credit the connection granted it, not used.
    credit: u64,
    made: bool,
    ended: bool,
}

/// The connection, the client's frames left, the children, the transport
/// and the rules' state in both directions.
pub struct State {
    connection: Http2,
    budget: Budget,
    now: Instant,
    frames: u8,
    kids: Vec<Kid>,
    handles: Vec<Child>,
    /// The transport got the end.
    ended: bool,
    /// The timers the connection armed, which the harness keeps as a
    /// driver does.
    timers: Timetable<Http2Timer>,
    /// The connection asked for a timer at a time already past, which ends
    /// its stack.
    stopped: bool,
    /// Bytes at the front of the frames queued, not yet taken, that were
    /// judged already.
    judged: usize,
    inbound: Flow,
    outbound: Flow,
    violation: Option<Violation>,
}

/// The armed timers in firing order with times relative to now, and a
/// refusal not yet taken: [`Timetable::exploration_key`].
type TimersKey = (Vec<(i128, Http2Timer)>, Option<(&'static str, i128, i128)>);

/// Every field of [`State`] that bears on what may happen next, with
/// times relative to now.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    connection: Http2Key,
    budget: BudgetKey,
    storage: StorageKey,
    frames: u8,
    kids: Vec<Kid>,
    ended: bool,
    timers: TimersKey,
    stopped: bool,
    inbound: Flow,
    outbound: Flow,
    violation: Option<Violation>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = Instant;
    fn key(&self) -> Key {
        let mut storage = Exploration::default();
        let connection = self.connection.exploration_key(&mut storage, self.now);
        let budget = storage.budget(&self.budget);
        Key {
            connection,
            budget,
            storage: storage.finish(),
            frames: self.frames,
            kids: self.kids.clone(),
            ended: self.ended,
            timers: self.timers.exploration_key(self.now),
            stopped: self.stopped,
            inbound: self.inbound.clone(),
            outbound: self.outbound.clone(),
            violation: self.violation,
        }
    }
    fn clock(&self) -> Instant {
        self.now
    }
}

/// What one run of the connection reported and wrote, as the harness saw it.
#[derive(Default)]
struct Seen {
    reports: Vec<Http2Report>,
    /// Bytes the connection queued in one run, whole frames.
    out: Vec<u8>,
}

/// A frame the connection wrote.
enum Wrote {
    Data { stream: u32, length: i64 },
    Update { stream: u32, increment: i64 },
    Ack,
    Reset { stream: u32, code: u32 },
    Goaway { code: u32 },
    Other,
}

fn wrote(mut bytes: &[u8]) -> Vec<Wrote> {
    let mut frames = Vec::new();
    while !bytes.is_empty() {
        assert!(bytes.len() >= 9, "the connection queues whole frames");
        let length =
            (usize::from(bytes[0]) << 16) | (usize::from(bytes[1]) << 8) | usize::from(bytes[2]);
        let (kind, flags) = (bytes[3], bytes[4]);
        let stream =
            u32::from_be_bytes([bytes[5], bytes[6], bytes[7], bytes[8]]) & wire::MAX_WINDOW;
        assert!(
            bytes.len() >= 9 + length,
            "the connection queues whole frames"
        );
        let payload = &bytes[9..9 + length];
        let word = |at: usize| {
            u32::from_be_bytes([
                payload[at],
                payload[at + 1],
                payload[at + 2],
                payload[at + 3],
            ])
        };
        frames.push(match kind {
            0 => Wrote::Data {
                stream,
                length: length as i64,
            },
            8 => Wrote::Update {
                stream,
                increment: i64::from(word(0) & wire::MAX_WINDOW),
            },
            4 if flags & 1 != 0 => Wrote::Ack,
            3 => Wrote::Reset {
                stream,
                code: word(0),
            },
            7 => Wrote::Goaway { code: word(4) },
            _ => Wrote::Other,
        });
        bytes = &bytes[9 + length..];
    }
    frames
}

/// A wire error code as these rules name it.
fn code(code: u32) -> Code {
    match code {
        c if c == ErrorCode::ProtocolError as u32 => Code::Protocol,
        c if c == ErrorCode::FlowControlError as u32 => Code::Flow,
        c if c == ErrorCode::FrameSizeError as u32 => Code::FrameSize,
        c if c == ErrorCode::StreamClosed as u32 => Code::Closed,
        _ => Code::Other,
    }
}

/// A frame: its header, then `payload`.
fn frame(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
    let n = payload.len();
    let mut bytes = vec![(n >> 16) as u8, (n >> 8) as u8, n as u8, kind, flags];
    bytes.extend_from_slice(&stream.to_be_bytes());
    bytes.extend_from_slice(payload);
    bytes
}

/// A GET for `/` over `http`, its fields from HPACK's static table.
const REQUEST: [u8; 3] = [0x82, 0x86, 0x84];

impl Connection {
    /// Calls `call` with the connection and the environment of one call:
    /// the state's time and budget, with the connection's reports going to
    /// `reports`.
    fn call<T>(
        state: &mut State,
        reports: &mut Vec<Http2Report>,
        call: impl FnOnce(&mut Http2, &mut Env<'_, Http2Report, Http2Timer>) -> T,
    ) -> T {
        let entropy = SeededEntropy::new(Seed::from_u64(0));
        let mut sink = |report: Http2Report| reports.push(report);
        let mut env = Env::new(
            state.now,
            &entropy,
            &state.budget,
            &mut sink,
            &mut state.timers,
        );
        call(&mut state.connection, &mut env)
    }

    /// The stream a frame on `on` names, now.
    fn stream(flow: &Http2Flow, on: On) -> u32 {
        match on {
            On::Connection => 0,
            On::Stream(id) => id,
            On::Next => flow.last_stream + if flow.last_stream == 0 { 1 } else { 2 },
            On::Newest => flow.last_stream,
        }
    }

    /// Whether the client may send `send` now.
    fn sendable(flow: &Http2Flow, send: &Send) -> bool {
        match *send {
            Send::Headers {
                on: On::Stream(id), ..
            } => id > flow.last_stream,
            Send::Headers { .. } => flow.streams.is_empty(),
            Send::Update { on: On::Newest, .. } => {
                flow.streams.iter().any(|s| s.id == flow.last_stream)
            }
            _ => true,
        }
    }

    /// The bytes of `send`, now.
    fn encode(flow: &Http2Flow, send: &Send) -> Vec<u8> {
        match *send {
            Send::Settings(values) => {
                let payload: Vec<u8> = values
                    .iter()
                    .flat_map(|&(id, value)| {
                        id.to_be_bytes().into_iter().chain(value.to_be_bytes())
                    })
                    .collect();
                frame(4, 0, 0, &payload)
            }
            Send::Malformed(Malformed::Stream) => frame(4, 0, 1, &[]),
            Send::Malformed(Malformed::Length) => frame(4, 0, 0, &[0; 5]),
            Send::Malformed(Malformed::AckPayload) => frame(4, 1, 0, &[0, 4, 0, 0, 0xff, 0xff]),
            Send::Ack => frame(4, 1, 0, &[]),
            Send::Ping => frame(6, 0, 0, &[0; 8]),
            Send::Headers { on, end } => {
                frame(1, 4 | u8::from(end), Self::stream(flow, on), &REQUEST)
            }
            Send::Data {
                stream,
                payload,
                pad,
                end,
            } => {
                let mut bytes = Vec::new();
                bytes.extend(pad);
                bytes.extend(std::iter::repeat_n(b'a', usize::from(payload)));
                bytes.extend(std::iter::repeat_n(0, usize::from(pad.unwrap_or(0))));
                let flags = u8::from(end) | if pad.is_some() { 8 } else { 0 };
                frame(0, flags, stream, &bytes)
            }
            Send::Update { on, increment } => {
                frame(8, 0, Self::stream(flow, on), &increment.to_be_bytes())
            }
        }
    }

    /// `send` as the rules see it, with the direction that reads it.
    fn judged(flow: &Http2Flow, send: &Send) -> (Direction, Frame) {
        use Direction::*;
        match *send {
            Send::Settings(values) => (ServerToClient, Frame::Settings(values.to_vec())),
            Send::Malformed(bad) => (ServerToClient, Frame::Malformed(bad)),
            Send::Ack => (ClientToServer, Frame::Ack),
            Send::Ping => (ClientToServer, Frame::Ping),
            Send::Headers { on, .. } => (
                ClientToServer,
                Frame::Headers {
                    stream: Self::stream(flow, on),
                },
            ),
            Send::Data {
                stream,
                payload,
                pad,
                ..
            } => (
                ClientToServer,
                Frame::Data {
                    stream,
                    length: i64::from(payload) + pad.map_or(0, |n| 1 + i64::from(n)),
                },
            ),
            Send::Update { on, increment } => (
                ServerToClient,
                Frame::WindowUpdate {
                    stream: Self::stream(flow, on),
                    increment: i64::from(increment),
                },
            ),
        }
    }

    /// Client to server: the server's receive windows. It announces no
    /// window settings, so a stream's bound is its window.
    fn inbound(&self, flow: &Http2Flow) -> View {
        View {
            conn: i64::from(flow.receive_window),
            streams: self
                .streams
                .iter()
                .map(|&id| {
                    let open = flow.streams.iter().find(|s| s.id == id);
                    let window = open.map(|s| i64::from(s.receive_window));
                    (
                        id,
                        StreamView {
                            win: window,
                            bound: window,
                            active: open.is_some_and(|s| !s.receive_closed),
                            known: open.is_some() || id <= flow.last_stream,
                        },
                    )
                })
                .collect(),
            init: DEFAULT,
            pending: if flow.awaiting_ack {
                vec![DEFAULT]
            } else {
                Vec::new()
            },
            acked: Some(DEFAULT),
            frame_max: FRAME_MIN,
            settled: flow.received_settings,
        }
    }

    /// Server to client: the client's windows, as the server applies the
    /// client's SETTINGS when it reads them.
    fn outbound(&self, flow: &Http2Flow) -> View {
        View {
            conn: i64::from(flow.send_window),
            streams: self
                .streams
                .iter()
                .map(|&id| {
                    let open = flow.streams.iter().find(|s| s.id == id);
                    let window = open.map(|s| i64::from(s.send_window));
                    (
                        id,
                        StreamView {
                            win: window,
                            bound: window,
                            active: open.is_some_and(|s| !s.ended),
                            known: open.is_some() || id <= flow.last_stream,
                        },
                    )
                })
                .collect(),
            init: i64::from(flow.initial),
            pending: Vec::new(),
            acked: Some(i64::from(flow.initial)),
            frame_max: flow.frame as i64,
            settled: flow.received_settings,
        }
    }

    /// Reads the frames queued since the last look into `seen`.
    fn look(state: &mut State, seen: &mut Seen) {
        let queued: Vec<u8> = state
            .connection
            .exploration_output()
            .flatten()
            .copied()
            .collect();
        seen.out.extend_from_slice(&queued[state.judged..]);
        state.judged = queued.len();
    }

    /// Whether the frame the transport would take next ends a stream: DATA
    /// with END_STREAM, whose completion ends the stream.
    fn ends_next(connection: &Http2) -> bool {
        connection
            .exploration_output()
            .next()
            .is_some_and(|piece| piece.len() >= 9 && piece[3] == 0 && piece[4] & 1 != 0)
    }

    /// The transport takes frames queued and completes them: all of them,
    /// or, with `hold`, those before the next that ends a stream, or, with
    /// `one`, just the next.
    fn write(state: &mut State, seen: &mut Seen, hold: bool, one: bool) -> bool {
        let (taken, ended, moved) = Self::call(state, &mut seen.reports, |connection, env| {
            let (mut taken, mut ended, mut moved) = (0, false, false);
            loop {
                if hold && Self::ends_next(connection) {
                    break;
                }
                let Some(command) = connection.take_command(env) else {
                    break;
                };
                moved = true;
                match command {
                    StreamCommand::Write(chunk) => taken += chunk.len(),
                    StreamCommand::End => ended = true,
                    _ => panic!("the connection asks its transport only to write and end"),
                }
                if one {
                    break;
                }
            }
            if taken > 0 {
                let _ = connection.on_event(env, StreamEvent::Written(taken as u64));
            }
            (taken, ended, moved)
        });
        state.ended |= ended;
        state.judged -= taken;
        moved
    }

    /// The children take every event waiting for them: a child that opens
    /// grants a whole window and, if they answer, sends its head.
    fn up(&self, state: &mut State, seen: &mut Seen) -> bool {
        let mut moved = false;
        while let Some(event) = state.connection.take_event() {
            moved = true;
            match event {
                MuxEvent::Opened(child, _, _) => {
                    // Its stream is known once the events are taken.
                    state.kids.push(Kid {
                        stream: 0,
                        id: child.id(),
                        unread: 0,
                        credit: 0,
                        made: false,
                        ended: false,
                    });
                    state.handles.push(child);
                }
                MuxEvent::Credit(id, units) => {
                    if let Some(kid) = state.kids.iter_mut().find(|kid| kid.id == id) {
                        kid.credit += units;
                    }
                }
                MuxEvent::Child(id, ExchangeEvent::Data(chunk)) => {
                    if let Some(kid) = state.kids.iter_mut().find(|kid| kid.id == id) {
                        kid.unread += chunk.len() as u64;
                    }
                }
                MuxEvent::Child(id, ExchangeEvent::Closed { .. }) | MuxEvent::Closed(id) => {
                    state.kids.retain(|kid| kid.id != id);
                    state.handles.retain(|child| child.id() != id);
                }
                MuxEvent::Child(..) => {}
                MuxEvent::Control(never) => match never {},
            }
        }
        // Each new child learns its stream, grants its window, and answers.
        let flow = state.connection.exploration_flow();
        let fresh: Vec<ChildId> = state
            .kids
            .iter()
            .filter(|kid| kid.stream == 0)
            .map(|kid| kid.id)
            .collect();
        for id in fresh {
            let Some(stream) = flow.streams.iter().find(|s| s.child == id).map(|s| s.id) else {
                state.kids.retain(|kid| kid.id != id);
                state.handles.retain(|child| child.id() != id);
                continue;
            };
            if let Some(kid) = state.kids.iter_mut().find(|kid| kid.id == id) {
                kid.stream = stream;
            }
            let handle = state
                .handles
                .iter()
                .find(|child| child.id() == id)
                .expect("each child has its handle");
            let mut commands = Vec::new();
            if self.answers.is_some() {
                commands.push(handle.send(ExchangeCommand::Head(Box::new(ResponseHead {
                    status: http::StatusCode::OK,
                    headers: http::HeaderMap::new(),
                    end: false,
                }))));
            }
            commands.push(handle.grant(Http2::WINDOW));
            for command in commands {
                Self::command(state, seen, command);
            }
        }
        state.kids.sort_unstable_by_key(|kid| kid.stream);
        moved
    }

    fn command(
        state: &mut State,
        seen: &mut Seen,
        command: fictionet::stdlib::layer::MuxCommand<
            fictionet::stdlib::web::httpd::HttpExchange,
            fictionet::stdlib::layer::Top,
        >,
    ) {
        let admit = Self::call(state, &mut seen.reports, |connection, env| {
            connection.on_command(env, command)
        });
        match admit {
            Ok(Admit::Taken | Admit::Closed(_)) => {}
            Ok(Admit::Blocked(_) | Admit::Partial(_)) => {
                panic!("a child's command waited for the transport")
            }
            Err(never) => match never {},
        }
    }

    /// Runs the connection until nothing moves, with the eager parts
    /// acting, and reads what it queued.
    /// Runs the connection until nothing moves, as a driver's `run` does
    /// (src/stdlib/layer/driver.rs, `run_in`), with the parts that act at
    /// once acting after it, again until nothing moves. With `judged`, the
    /// frames of each run are judged as soon as it ends, against the state
    /// it ended in: `client` and `tick` are what the first run answered.
    fn settle(
        &self,
        state: &mut State,
        seen: &mut Seen,
        judged: Option<(Http2Flow, Option<&Send>, bool)>,
    ) {
        let mut judged = judged;
        loop {
            Self::call(state, &mut seen.reports, |connection, env| {
                while matches!(connection.advance(env), Ok(true)) {}
            });
            Self::look(state, seen);
            if let Some((before, client, tick)) = judged.as_mut() {
                // A timer asked for at a time already past ends the stack,
                // as it ends a driver's.
                state.stopped |= state.timers.take_refused().is_some();
                let run = Seen {
                    reports: std::mem::take(&mut seen.reports),
                    out: std::mem::take(&mut seen.out),
                };
                self.judge(state, before, client.take(), run, std::mem::take(tick));
                *before = state.connection.exploration_flow();
            }
            let mut moved = false;
            if self.up == Acting::Eager {
                moved |= self.up(state, seen);
            }
            if self.children == Acting::Eager {
                let reads: Vec<u32> = state
                    .kids
                    .iter()
                    .filter(|kid| kid.unread > 0)
                    .map(|kid| kid.stream)
                    .collect();
                for stream in reads {
                    self.read(state, seen, stream);
                    moved = true;
                }
            }
            // A free transport still takes every frame at once but the
            // completion of one that ends a stream, which waits for the
            // explorer: nothing else a completion does bears on these rules.
            // What the children's commands queued is seen before the
            // transport takes it.
            Self::look(state, seen);
            // The transport completes every write at once but one that
            // ends a stream, whose completion is a choice. A completion
            // otherwise changes only what the connection keeps of its
            // output and the counts it tells the children, none of which
            // the connection reads again, unless the output not yet
            // written reaches the backlog at which it stops reading. That
            // is checked here, on every run: were it reached, completion
            // times would bear on what follows and would have to be
            // choices.
            assert!(
                !state.connection.exploration_flow().output_backlogged,
                "the output reached the connection's backlog: completion times matter"
            );
            moved |= Self::write(state, seen, self.transport == Acting::Free, false);
            if !moved {
                return;
            }
        }
    }

    fn read(&self, state: &mut State, seen: &mut Seen, stream: u32) {
        let Some(at) = state.kids.iter().position(|kid| kid.stream == stream) else {
            return;
        };
        let units = std::mem::take(&mut state.kids[at].unread);
        let id = state.kids[at].id;
        let handle = state
            .handles
            .iter()
            .find(|c| c.id() == id)
            .expect("a handle");
        let command = handle.grant(units);
        Self::command(state, seen, command);
    }

    /// The step's frames, judged.
    fn judge(
        &self,
        state: &mut State,
        before: &Http2Flow,
        client: Option<&Send>,
        seen: Seen,
        tick: bool,
    ) {
        let after = state.connection.exploration_flow();
        // A client frame is judged by the run that read it, before the
        // children or the transport acted on what it did.
        let frames = wrote(&seen.out);
        let reaction = &frames;
        let acks = reaction.iter().filter(|f| matches!(f, Wrote::Ack)).count();
        let goaway = reaction.iter().find_map(|f| match f {
            Wrote::Goaway { code: c } => Some(code(*c)),
            _ => None,
        });
        let failed = seen.reports.iter().find_map(|report| match report {
            Http2Report::Failed(error) => Some(error.code),
            _ => None,
        });
        let mut inbound = Vec::new();
        let mut outbound = Vec::new();
        if let Some(send) = client {
            let (direction, frame) = Self::judged(before, send);
            let stream = match frame {
                Frame::Data { stream, .. }
                | Frame::WindowUpdate { stream, .. }
                | Frame::Headers { stream } => Some(stream),
                _ => None,
            };
            let reset = reaction.iter().find_map(|f| match f {
                Wrote::Reset { stream: s, code: c } if Some(*s) == stream => Some(code(*c)),
                _ => None,
            });
            let verdict = match (failed, reset) {
                (Some(error), _) => Verdict::Connection(code(error as u32)),
                (None, Some(code)) => Verdict::Stream(code),
                (None, None) => Verdict::Taken,
            };
            let step = Step {
                frame: frame.clone(),
                verdict,
                ack: acks > 0,
                goaway,
            };
            match direction {
                Direction::ClientToServer => inbound.push(step),
                Direction::ServerToClient => outbound.push(step),
            }
            if let Some(violation) = self.settings_rules(before, &frame, verdict, acks) {
                state.violation.get_or_insert(violation);
            }
        }
        for f in &frames {
            match *f {
                Wrote::Data { stream, length } => outbound.push(Step {
                    frame: Frame::Sent { stream, length },
                    verdict: Verdict::Taken,
                    ack: false,
                    goaway: None,
                }),
                Wrote::Update { stream, increment } => inbound.push(Step {
                    frame: Frame::Grant { stream, increment },
                    verdict: Verdict::Taken,
                    ack: false,
                    goaway: None,
                }),
                _ => {}
            }
        }
        if tick
            && failed == Some(ErrorCode::SettingsTimeout)
            && !before.awaiting_ack
            && self.settings.contains(&SettingsRule::NoTimeoutAfterAck)
        {
            state
                .violation
                .get_or_insert(Violation::Settings(SettingsRule::NoTimeoutAfterAck));
        }
        let into = self.inbound(&after);
        if let Err(rule) =
            state
                .inbound
                .check(&inbound, &into, self.rules_for(Direction::ClientToServer))
        {
            state
                .violation
                .get_or_insert(Violation::Rfc(Direction::ClientToServer, rule));
        }
        let out = self.outbound(&after);
        if let Err(rule) =
            state
                .outbound
                .check(&outbound, &out, self.rules_for(Direction::ServerToClient))
        {
            state
                .violation
                .get_or_insert(Violation::Rfc(Direction::ServerToClient, rule));
        }
    }

    /// The SETTINGS properties of the connection, for one client frame.
    fn settings_rules(
        &self,
        before: &Http2Flow,
        frame: &Frame,
        verdict: Verdict,
        acks: usize,
    ) -> Option<Violation> {
        let broken = match frame {
            Frame::Settings(_) if verdict == Verdict::Taken && acks != 1 => {
                Some(SettingsRule::AckEach)
            }
            Frame::Settings(_) if matches!(verdict, Verdict::Connection(_)) && acks != 0 => {
                Some(SettingsRule::AckOnlyApplied)
            }
            Frame::Ack
                if before.received_settings
                    && !before.awaiting_ack
                    && verdict != Verdict::Connection(Code::Protocol) =>
            {
                Some(SettingsRule::UnexpectedAckFails)
            }
            _ => None,
        };
        broken
            .filter(|rule| self.settings.contains(rule))
            .map(Violation::Settings)
    }

    /// The rules checked in `direction`.
    fn rules_for(&self, direction: Direction) -> &'static [Rule] {
        match self.only {
            Some(only) if only != direction => &[],
            _ => self.rules,
        }
    }

    fn closing(state: &State) -> bool {
        state.ended || state.stopped || state.connection.exploration_closing()
    }
}

impl Model for Connection {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        let limits = Limits::default();
        let scopes = ScopeSource::default();
        let mut connection = match self.start {
            Start::PriorKnowledge => Http2::new(&scopes, limits),
            Start::Upgraded { initial } => Http2::upgraded(
                &scopes,
                limits,
                &[wire::Setting {
                    id: 4,
                    value: initial,
                }],
                http::Request::default(),
                None,
            )
            .expect("the upgrade's settings are valid"),
        };
        connection.exploration_control(self.control);
        let mut state = State {
            connection,
            budget: Budget::unlimited(),
            now: Instant::ZERO,
            frames: self.frames,
            kids: Vec::new(),
            handles: Vec::new(),
            ended: false,
            timers: Timetable::new(),
            stopped: false,
            judged: 0,
            inbound: Flow::new(&View {
                conn: 0,
                streams: Vec::new(),
                init: 0,
                pending: Vec::new(),
                acked: None,
                frame_max: 0,
                settled: false,
            }),
            outbound: Flow::new(&View {
                conn: 0,
                streams: Vec::new(),
                init: 0,
                pending: Vec::new(),
                acked: None,
                frame_max: 0,
                settled: false,
            }),
            violation: None,
        };
        let mut seen = Seen::default();
        let taken = Self::call(&mut state, &mut seen.reports, |connection, env| {
            connection.on_event(
                env,
                StreamEvent::Data(Chunk::unpaid(wire::PREFACE.to_vec())),
            )
        });
        assert!(matches!(taken, Ok(Admit::Taken)));
        self.settle(&mut state, &mut seen, None);
        let flow = state.connection.exploration_flow();
        state.inbound = Flow::new(&self.inbound(&flow));
        state.outbound = Flow::new(&self.outbound(&flow));
        state
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.violation.is_some() || state.ended || state.stopped {
            return;
        }
        let flow = state.connection.exploration_flow();
        let closing = Self::closing(state);
        if !closing && state.frames > 0 {
            out.extend(
                self.alphabet
                    .iter()
                    .filter(|send| Self::sendable(&flow, send))
                    .map(Choice::Client),
            );
        }
        if self.up == Acting::Free && flow.events > 0 {
            out.push(Choice::Up);
        }
        for kid in &state.kids {
            if kid.stream == 0 || closing {
                continue;
            }
            if self.children == Acting::Free && kid.unread > 0 {
                out.push(Choice::Read(kid.stream));
            }
            if let Some(body) = self.answers.filter(|_| !kid.ended) {
                if !kid.made && kid.credit >= body as u64 {
                    out.push(Choice::Answer(kid.stream));
                }
                out.push(Choice::End(kid.stream));
            }
        }
        if self.transport == Acting::Free && Self::ends_next(&state.connection) {
            out.push(Choice::Write);
        }
        if self.time && state.timers.next().is_some() {
            out.push(Choice::Tick);
        }
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        let before = state.connection.exploration_flow();
        let mut seen = Seen::default();
        let mut client = None;
        let mut tick = false;
        match choice {
            Choice::Client(send) => {
                state.frames -= 1;
                client = Some(send);
                let bytes = Self::encode(&before, send);
                let taken = Self::call(state, &mut seen.reports, |connection, env| {
                    connection.on_event(env, StreamEvent::Data(Chunk::unpaid(bytes)))
                });
                assert!(
                    matches!(taken, Ok(Admit::Taken)),
                    "the connection reads each frame before the next comes"
                );
            }
            Choice::Up => {
                self.up(state, &mut seen);
            }
            Choice::Read(stream) => self.read(state, &mut seen, stream),
            Choice::Answer(stream) => {
                let at = state
                    .kids
                    .iter()
                    .position(|k| k.stream == stream)
                    .expect("a child");
                let body = self.answers.expect("children answer");
                state.kids[at].made = true;
                state.kids[at].credit -= body as u64;
                let id = state.kids[at].id;
                let handle = state
                    .handles
                    .iter()
                    .find(|c| c.id() == id)
                    .expect("a handle");
                let command = handle.send(ExchangeCommand::Data(Chunk::unpaid(vec![b'r'; body])));
                Self::command(state, &mut seen, command);
            }
            Choice::End(stream) => {
                let at = state
                    .kids
                    .iter()
                    .position(|k| k.stream == stream)
                    .expect("a child");
                state.kids[at].ended = true;
                let id = state.kids[at].id;
                let handle = state
                    .handles
                    .iter()
                    .find(|c| c.id() == id)
                    .expect("a handle");
                let command = handle.send(ExchangeCommand::End);
                Self::command(state, &mut seen, command);
            }
            Choice::Write => {
                // What the transport takes was judged when it was queued.
                Self::write(state, &mut seen, false, true);
            }
            Choice::Tick => {
                tick = true;
                let at = state.timers.next().expect("time moves only to a timer");
                state.now = state.now.max(at);
                while let Some(timer) = state.timers.take_due(state.now) {
                    let _ = Self::call(state, &mut seen.reports, |connection, env| {
                        connection.on_timer(env, timer)
                    });
                }
            }
        }
        self.settle(state, &mut seen, Some((before, client, tick)));
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        state.violation.map_or(Ok(()), Err)
    }

    fn settled(&self, state: &State) -> bool {
        !self.liveness || Self::closing(state) || !state.connection.exploration_flow().awaiting_ack
    }
}

impl Connection {
    /// What a state still waits on, for a liveness failure's report.
    pub fn owed(&self, state: &State) -> Option<Owed> {
        (!self.settled(state)).then_some(Owed::UnackedTimesOut)
    }
}

/// The values of `Http2Rfc_base`, at full scale: `Max` is 2^31 - 1, a
/// window starts at 65,535, the largest frame the server reads is 16,384.
pub mod rfc {
    use super::*;

    /// 2^31 - 1, as a SETTINGS value or an increment.
    const TOP: u32 = MAX as u32;

    /// The SETTINGS frames: an initial window up to 2^31 - 2 (one below
    /// the most), down to 0, to 1 then 2^31 - 1 in one frame (past the
    /// most for a window that got credit), one past the most, a frame
    /// size at its largest with an unknown identifier, a frame size and
    /// an ENABLE_PUSH no endpoint may announce, and an empty frame.
    pub const SETTINGS: [&[(u16, u32)]; 8] = [
        &[(4, TOP - 1)],
        &[(4, 0)],
        &[(4, 1), (4, TOP)],
        &[(4, TOP + 1)],
        &[(5, (1 << 24) - 1), (9, 7)],
        &[(5, 0)],
        &[(2, 2)],
        &[],
    ];

    /// The SETTINGS frames that, sent first, open the connection: those
    /// whose values every endpoint may announce. Every other first frame
    /// ends it.
    pub const OPENING: [&[(u16, u32)]; 5] = [
        SETTINGS[0],
        SETTINGS[1],
        SETTINGS[2],
        SETTINGS[4],
        SETTINGS[7],
    ];

    /// The paths of the first two choices of `connection`, and the shorter
    /// ones that end, as [`crate::http2_session::prefixes`] gives them:
    /// with `first`, those that begin with SETTINGS of those values; with
    /// none, those that begin with any frame but one of [`OPENING`]. The
    /// explorations from all of them together explore the connection.
    pub fn prefixes(
        connection: &Connection,
        first: Option<&'static [(u16, u32)]>,
    ) -> Vec<Vec<Choice>> {
        let opens = |choice: &Choice| match *choice {
            Choice::Client(&Send::Settings(values)) => match first {
                Some(first) => values == first,
                None => OPENING.contains(&values),
            },
            _ => false,
        };
        crate::http2_session::prefixes(connection, 2)
            .into_iter()
            .filter(|prefix| prefix.first().is_some_and(opens) == first.is_some())
            .collect()
    }

    /// The increments: 0, 1, what takes a window of 65,535 to 2^31 - 1
    /// exactly, and 2^31 - 1, which takes any open window past it.
    pub const INCREMENTS: [u32; 4] = [0, 1, TOP - 65_535, TOP];

    /// DATA payloads: none, one byte, and one that with a pad length byte
    /// and one byte of padding is the largest frame the server reads.
    pub const PAYLOADS: [u16; 3] = [0, 1, 16_382];

    /// Unpadded, padded with the pad length byte alone, padded with one.
    pub const PADS: [Option<u8>; 3] = [None, Some(0), Some(1)];

    /// Streams 1 and 3.
    pub const STREAMS: [u32; 2] = [1, 3];

    /// Every frame of `Http2Rfc_base`'s client.
    pub static ALPHABET: LazyLock<Vec<Send>> =
        LazyLock::new(|| alphabet(&SETTINGS, &PAYLOADS, &INCREMENTS));

    /// `Http2Rfc_base`'s frames with these SETTINGS, DATA payloads and
    /// WINDOW_UPDATE increments: the SETTINGS, the three malformed ones, an
    /// ACK, HEADERS opening 1 or 3, DATA of each payload unpadded or padded
    /// with 0 or 1 byte on 1 or 3, and WINDOW_UPDATE of each increment on
    /// 0, 1 or 3; every frame that ends a stream with and without it.
    fn alphabet(
        settings: &[&'static [(u16, u32)]],
        payloads: &[u16],
        increments: &[u32],
    ) -> Vec<Send> {
        let mut sends: Vec<Send> = settings
            .iter()
            .map(|values| Send::Settings(values))
            .collect();
        sends.extend(
            [Malformed::Stream, Malformed::Length, Malformed::AckPayload].map(Send::Malformed),
        );
        sends.push(Send::Ack);
        for stream in STREAMS {
            for end in [false, true] {
                sends.push(Send::Headers {
                    on: On::Stream(stream),
                    end,
                });
            }
        }
        for stream in STREAMS {
            for &payload in payloads {
                for pad in PADS {
                    for end in [false, true] {
                        sends.push(Send::Data {
                            stream,
                            payload,
                            pad,
                            end,
                        });
                    }
                }
            }
        }
        for on in [On::Connection, On::Stream(1), On::Stream(3)] {
            for &increment in increments {
                sends.push(Send::Update { on, increment });
            }
        }
        sends
    }

    /// The frames that bring the server's receive windows to their edges:
    /// a window of 65,535 takes four DATA frames of the largest size to
    /// pass, and three of them and one of 16,383 to fill exactly, so the
    /// client sends SETTINGS, HEADERS and four DATA frames on stream 1.
    pub static WINDOWS: LazyLock<Vec<Send>> = LazyLock::new(|| {
        let data = |pad| Send::Data {
            stream: 1,
            payload: 16_382,
            pad: Some(pad),
            end: false,
        };
        vec![
            Send::Settings(&[]),
            Send::Headers {
                on: On::Stream(1),
                end: false,
            },
            data(0),
            data(1),
        ]
    });

    /// The receive windows at their edges: six client frames of
    /// [`WINDOWS`], the children free to take their events and read, or
    /// not, and the transport free.
    pub fn windows(control: Http2Control, rules: &'static [Rule]) -> Connection {
        Connection {
            alphabet: WINDOWS.as_slice(),
            frames: 6,
            answers: None,
            // The children may wait to take their events. A driver hands
            // them up in the run that made them, but the transport may
            // deliver several client frames in one piece, read in one run
            // with no release of credit between them: with children that
            // never answer, frames delivered apart while the events wait
            // reach the same states as frames delivered together.
            up: Acting::Free,
            ..base(6, control, rules)
        }
    }

    /// `Http2Rfc`'s client: both streams, the children and the transport
    /// free, with `frames` client frames.
    pub fn base(frames: u8, control: Http2Control, rules: &'static [Rule]) -> Connection {
        Connection {
            start: Start::PriorKnowledge,
            alphabet: ALPHABET.as_slice(),
            frames,
            streams: &STREAMS,
            up: Acting::Eager,
            children: Acting::Free,
            transport: Acting::Free,
            answers: Some(RESPONSE),
            time: false,
            liveness: false,
            control,
            rules,
            settings: &[],
            only: None,
        }
    }

    /// The SETTINGS frames of the small alphabet: `Http2Rfc_base`'s, with
    /// the initial windows the peer may as well choose small: 2 and 4
    /// (the model's `Default` and `Max` as values, not as limits), 0, 1
    /// then 2^31 - 1 (on a fresh stream exactly the most, on one that got
    /// credit one past it), one past the most, the largest frame size
    /// with an unknown identifier, a frame size and an ENABLE_PUSH no
    /// endpoint may announce, and an empty frame.
    pub const SMALL_SETTINGS: [&[(u16, u32)]; 9] = [
        &[(4, 2)],
        &[(4, 4)],
        &[(4, 0)],
        &[(4, 1), (4, TOP)],
        &[(4, TOP + 1)],
        &[(5, (1 << 24) - 1), (9, 7)],
        &[(5, 0)],
        &[(2, 2)],
        &[],
    ];

    /// The small alphabet's increments, as the model's 0, 1, 2 and 4: a
    /// window of 0 takes 2^31 - 1 to exactly the most, and any other one
    /// past it.
    pub const SMALL_INCREMENTS: [u32; 4] = [0, 1, 2, TOP];

    /// The small alphabet's DATA payloads, as the model's: 0, 1 and 2
    /// bytes.
    pub const SMALL_PAYLOADS: [u16; 3] = [0, 1, 2];

    /// The bytes of a child's response in the small alphabet, as the
    /// model's: 2.
    pub const SMALL_RESPONSE: usize = 2;

    /// `Http2Rfc_base`'s client with the values the peer chooses small,
    /// as TLC's run had them: the same frames and as many of each.
    pub static SMALL: LazyLock<Vec<Send>> =
        LazyLock::new(|| alphabet(&SMALL_SETTINGS, &SMALL_PAYLOADS, &SMALL_INCREMENTS));

    /// `Http2Rfc_base` on the small alphabet, with `frames` client frames
    /// and responses of [`SMALL_RESPONSE`] bytes.
    pub fn small(frames: u8, control: Http2Control, rules: &'static [Rule]) -> Connection {
        Connection {
            alphabet: SMALL.as_slice(),
            answers: Some(SMALL_RESPONSE),
            ..base(frames, control, rules)
        }
    }
}

/// The values of `Settings_base` and `Settings_h2c_base`, at full scale.
pub mod settings {
    use super::*;

    const TOP: u32 = MAX as u32;

    /// Initial windows of 0, 1 and 2^31 - 1.
    pub const VALUES: [&[(u16, u32)]; 3] = [&[(4, 0)], &[(4, 1)], &[(4, TOP)]];

    /// Every frame of the client: SETTINGS of each value, an ACK, a PING,
    /// HEADERS opening the next stream while none is open, and
    /// WINDOW_UPDATE of 1 on the stream opened last.
    pub static ALPHABET: LazyLock<Vec<Send>> = LazyLock::new(|| {
        let mut sends: Vec<Send> = VALUES.iter().map(|values| Send::Settings(values)).collect();
        sends.extend([
            Send::Ack,
            Send::Ping,
            Send::Headers {
                on: On::Next,
                end: false,
            },
            Send::Update {
                on: On::Newest,
                increment: 1,
            },
        ]);
        sends
    });

    /// Every stream seven frames may open.
    pub const STREAMS: [u32; 8] = [1, 3, 5, 7, 9, 11, 13, 15];

    /// `Settings_base` (prior knowledge) or `Settings_h2c_base` (after
    /// `Upgrade: h2c` with an initial window of 1): seven client frames.
    pub fn base(
        start: Start,
        control: Http2Control,
        rules: &'static [Rule],
        settings: &'static [SettingsRule],
    ) -> Connection {
        Connection {
            start,
            alphabet: ALPHABET.as_slice(),
            frames: 7,
            streams: &STREAMS,
            up: Acting::Eager,
            children: Acting::Eager,
            transport: Acting::Eager,
            answers: None,
            time: true,
            liveness: true,
            control,
            rules,
            settings,
            only: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::replay;

    fn base() -> Connection {
        rfc::base(5, Http2Control::Correct, Rule::ALL)
    }

    fn send(send: Send) -> Choice {
        let at = rfc::ALPHABET
            .iter()
            .position(|s| *s == send)
            .expect("in the alphabet");
        Choice::Client(&rfc::ALPHABET[at])
    }

    #[test]
    fn a_request_opens_a_stream_and_its_child_answers() {
        let model = base();
        let path = [
            send(Send::Settings(&[])),
            send(Send::Headers {
                on: On::Stream(1),
                end: true,
            }),
            Choice::Answer(1),
            Choice::End(1),
            Choice::Write,
        ];
        let state = replay(&model, &path);
        assert_eq!(model.check(&state), Ok(()));
        let flow = state.connection.exploration_flow();
        assert!(flow.received_settings);
        assert!(
            flow.streams.is_empty(),
            "the stream ends once its response is written"
        );
        assert_eq!(i64::from(flow.send_window), DEFAULT - RESPONSE as i64);
    }

    #[test]
    fn frames_past_the_connection_window_fail_it() {
        let model = base();
        let big = Send::Data {
            stream: 1,
            payload: 16_382,
            pad: Some(1),
            end: false,
        };
        let mut path = vec![
            send(Send::Settings(&[])),
            send(Send::Headers {
                on: On::Stream(1),
                end: false,
            }),
        ];
        path.extend([send(big); 4]);
        // The four frames come in one delivery: no credit returns between them.
        let model = Connection {
            frames: 6,
            up: Acting::Free,
            ..model
        };
        let state = replay(&model, &path);
        assert_eq!(model.check(&state), Ok(()));
        assert!(state.connection.exploration_closing());
    }
}
