//! How the production server connection `Http2` ends a connection it
//! refuses, judged by RFC 9113's rules for an endpoint that ends a
//! connection ([`http2_goaway_rules`](crate::http2_goaway_rules)).
//!
//! The connection runs on a budget of its own, which it fills as it opens.
//! What is left of it, `room`, is what the run may use; something else on
//! the same budget may take more of it, a squeeze at a time. The client
//! sends real frames, each a delivery through [`Layer::on_event`]: a
//! request's HEADERS, whole or begun (its CONTINUATION to come), that
//! CONTINUATION, a PING the server answers, GOAWAY, a frame that is a
//! protocol error (WINDOW_UPDATE of 0 on the connection), and a burst of
//! CONTINUATION frames past the connection's limit on them, in the middle
//! of the client's header block or of a new one. A client never sends a
//! frame inside its own header block (RFC 9113 section 6.10), so while one
//! is begun, its CONTINUATION and the burst are all it sends. The children
//! answer streams the connection opened: a response's head, then DATA of
//! the largest frame size (a header piece and a payload piece the child's
//! allocation holds), or the response's end, which once written ends a
//! stream whose request is still open with RST_STREAM. The server may begin
//! graceful shutdown. The transport takes what the connection writes and
//! completes it, in order, at any time.
//!
//! `steps` bounds the client's, the children's, the server's and the
//! squeezes' moves together; the transport's are not counted. After each
//! move the connection runs until it moves no more, and the step is judged:
//! everything it emitted (written, held by the transport and queued), why
//! it ends (its reports: past its budget, or an error), the streams it
//! opened, the stream of a header block it has not read whole, and the
//! streams still open in it. Beside the RFC's rules, the connection's own
//! promise is checked: while it is open, its queue has a place free for the
//! GOAWAY that ends it.
//!
//! The key is the connection's whole state, the budget with every charge
//! on it (the squeezes, the chunks the transport holds), the spec's record
//! of what was written, the children's handles and credit, the client's
//! block, the delivery waiting to be taken and the steps left.

use std::collections::{BTreeSet, VecDeque};

use crate::http2_goaway_rules::{Cause, Emitted, Ending, Rule};
use crate::{Model, StateKey};
use fictionet::stdlib::layer::{
    Admit, Budget, Charge, Child, ChildId, Chunk, Env, Layer, MuxEvent, ScopeSource, StreamCommand,
    StreamEvent,
};
use fictionet::stdlib::protocols::http2::{self as wire};
use fictionet::stdlib::web::httpd::{
    ExchangeCommand, ExchangeEvent, Http2, Http2Control, Http2Key, Http2Report, Limits,
    ResponseHead,
};
use fictionet::time::Instant;
use fictionet::{Seed, SeededEntropy};
use fictionet_buf::{BudgetKey, ChargeKey, ChunkKey, Exploration, StorageKey};

/// The client's streams.
pub const STREAMS: [u32; 2] = [1, 3];

/// The stream of a header block the client begins only to break the
/// connection's limit on CONTINUATION frames: above every other.
const LIMIT_STREAM: u32 = wire::MAX_WINDOW;

/// CONTINUATION frames in a row that break the connection's limit on them.
const BURST: usize = 6;

/// What a squeeze takes of the budget: one of the connection's small
/// blocks, the most any one frame it makes takes from it.
pub const SQUEEZE: usize = 32;

/// One exploration of the refusals.
#[derive(Clone, Debug)]
pub struct Refusal {
    /// The moves of the client, the children, the server and the squeezes.
    pub steps: u8,
    /// The budget left once the connection has opened.
    pub room: usize,
    /// What one squeeze takes of the budget, at most.
    pub squeeze: usize,
    /// The rule of the connection broken, if any.
    pub control: Http2Control,
    /// The first moves, when the exploration is split by them: each other
    /// exploration of the split starts with others. What a move breaks
    /// stays broken in the state, so the states the moves pass are judged
    /// too.
    pub prefix: Vec<Choice>,
    /// The property checked: every one, or a control's one, as each of
    /// the configurations it replaces checked.
    pub only: Option<Violation>,
}

impl Refusal {
    /// Whether this exploration checks `violation`.
    fn checks(&self, violation: Violation) -> bool {
        self.only.is_none_or(|only| only == violation)
    }

    /// Every sequence of `depth` first moves, or fewer where nothing can
    /// move: explorations from each together cover this one.
    pub fn splits(&self, depth: usize) -> Vec<Vec<Choice>> {
        let mut splits = vec![self.prefix.clone()];
        for _ in 0..depth {
            let mut longer = Vec::new();
            for prefix in splits {
                let model = Refusal {
                    prefix: prefix.clone(),
                    ..self.clone()
                };
                let mut out = Vec::new();
                model.choices(&model.start(), &mut out);
                if out.is_empty() {
                    longer.push(prefix.clone());
                }
                for choice in out {
                    let mut next = prefix.clone();
                    next.push(choice);
                    longer.push(next);
                }
            }
            splits = longer;
        }
        splits
    }
}

/// What the client, the children, the server or the transport does next.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    /// HEADERS on a new stream; with `begun`, its CONTINUATION comes later.
    Headers {
        /// The stream.
        stream: u32,
        /// The block goes on in a CONTINUATION.
        begun: bool,
    },
    /// The CONTINUATION that ends the client's header block.
    Continuation,
    /// A PING, which the server answers.
    Ping,
    /// The client's GOAWAY.
    Goaway,
    /// WINDOW_UPDATE of 0 on the connection: a protocol error.
    ProtocolError,
    /// CONTINUATION frames past the connection's limit.
    Burst,
    /// The server begins graceful shutdown.
    Shutdown,
    /// Something else takes more of the budget.
    Squeeze,
    /// A stream's child sends DATA of the largest frame size, after its
    /// head if it sent none.
    Data(u32),
    /// A stream's child ends its response, after its head if it sent none.
    Finish(u32),
    /// The transport offers the delivery waiting for the connection again.
    Offer,
    /// The transport takes what the connection writes.
    Take,
    /// The transport completes the first write it took.
    Written,
}

/// What an exploration of the refusals finds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// A rule of RFC 9113 broken.
    Rfc(Rule),
    /// The connection's own promise broken: while it is open, its queue
    /// has no place free for the GOAWAY that ends it.
    GoawayFits,
}

/// A stream the connection opened, as its child sees it.
struct Kid {
    stream: u32,
    child: Child,
    head: bool,
    ended: bool,
    credit: u64,
}

/// The connection, the children, the client and the transport.
pub struct State {
    connection: Http2,
    budget: Budget,
    squeezed: Vec<Charge>,
    /// Writes the transport took and has not completed, in order.
    transport: VecDeque<Chunk>,
    /// What was written, read as frames.
    written: Emitted,
    kids: Vec<Kid>,
    /// Streams the connection opened.
    acted: BTreeSet<u32>,
    /// The client's header block, begun: its stream, and whether its
    /// CONTINUATION was sent.
    block: Option<(u32, bool)>,
    /// The stream of the client's last header block sent whole: the one
    /// the connection opens next.
    requested: u32,
    /// A delivery the connection did not take yet, and whether offering
    /// it again may find it taken: cleared when the connection refused it
    /// for now, set again by any other move.
    offered: Option<Vec<u8>>,
    may_offer: bool,
    cause: Cause,
    shutdown: bool,
    ended: bool,
    steps: u8,
    broken: Option<Rule>,
    /// The connection's own promise broken: no place left for its GOAWAY.
    lost: bool,
}

/// The state's key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    connection: Http2Key,
    budget: BudgetKey,
    squeezed: Vec<ChargeKey>,
    transport: Vec<ChunkKey>,
    storage: StorageKey,
    written: Emitted,
    kids: Vec<(u32, ChildId, bool, bool, u64)>,
    acted: BTreeSet<u32>,
    block: Option<(u32, bool)>,
    requested: u32,
    offered: Option<Vec<u8>>,
    may_offer: bool,
    cause: Cause,
    shutdown: bool,
    ended: bool,
    steps: u8,
    broken: Option<Rule>,
    lost: bool,
}

impl StateKey for State {
    type Key = Key;
    type Clock = ();

    fn key(&self) -> Key {
        let mut storage = Exploration::default();
        Key {
            connection: self.connection.exploration_key(&mut storage, Instant::ZERO),
            budget: storage.budget(&self.budget),
            squeezed: self.squeezed.iter().map(|c| storage.charge(c)).collect(),
            transport: self.transport.iter().map(|c| storage.chunk(c)).collect(),
            storage: storage.finish(),
            written: self.written.clone(),
            kids: self
                .kids
                .iter()
                .map(|k| (k.stream, k.child.id(), k.head, k.ended, k.credit))
                .collect(),
            acted: self.acted.clone(),
            block: self.block,
            requested: self.requested,
            offered: self.offered.clone(),
            may_offer: self.may_offer,
            cause: self.cause,
            shutdown: self.shutdown,
            ended: self.ended,
            steps: self.steps,
            broken: self.broken,
            lost: self.lost,
        }
    }

    fn clock(&self) {}
}

/// A frame on the wire (RFC 9113 section 4.1).
pub fn frame(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
    let length = payload.len();
    let mut bytes = vec![
        (length >> 16) as u8,
        (length >> 8) as u8,
        length as u8,
        kind,
        flags,
    ];
    bytes.extend(stream.to_be_bytes());
    bytes.extend(payload);
    bytes
}

/// A request's header block: GET, http, `/` and authority `x`, from HPACK's
/// static table and a literal without indexing.
const REQUEST: [u8; 6] = [0x82, 0x86, 0x84, 0x01, 0x01, b'x'];

/// END_HEADERS.
const END_HEADERS: u8 = 4;

impl State {
    /// The view the rules judge.
    fn ending(&self) -> Ending {
        let mut out = self.written.clone();
        for chunk in &self.transport {
            out.push(chunk);
        }
        for chunk in self.connection.exploration_output() {
            out.push(chunk);
        }
        // The stream of the client's block, while the connection has not
        // read it whole: the client has not sent its end, or the
        // connection has not read it.
        let unread = self
            .block
            .filter(|&(_, sent)| !sent || self.connection.exploration_block_pending())
            .map(|(stream, _)| stream);
        Ending {
            out,
            cause: self.cause,
            acted: self.acted.clone(),
            unread,
            live: self.connection.exploration_streams().collect(),
        }
    }

    /// Runs the connection until it moves no more, playing the children:
    /// they take every event and keep their handles and credit.
    fn run(&mut self, env: &mut Env<'_, Http2Report>) {
        loop {
            let mut moved = self.connection.advance(env).expect("infallible");
            while let Some(event) = self.connection.take_event() {
                moved = true;
                match event {
                    MuxEvent::Opened(child, opening, _) => {
                        // The request is the child's: it drops it here.
                        let stream = self.requested;
                        drop(opening);
                        self.acted.insert(stream);
                        self.kids.push(Kid {
                            stream,
                            child,
                            head: false,
                            ended: false,
                            credit: 0,
                        });
                    }
                    MuxEvent::Credit(id, units) => {
                        if let Some(kid) = self.kids.iter_mut().find(|k| k.child.id() == id) {
                            kid.credit += units;
                        }
                    }
                    MuxEvent::Child(id, ExchangeEvent::Closed { .. }) => {
                        self.kids.retain(|k| k.child.id() != id);
                    }
                    MuxEvent::Child(..) | MuxEvent::Closed(_) => {}
                    MuxEvent::Control(never) => match never {},
                }
            }
            if !moved {
                return;
            }
        }
    }

    /// Completes `len` bytes the transport took: a completion is always
    /// taken.
    fn complete(&mut self, env: &mut Env<'_, Http2Report>, len: u64) {
        let admit = self
            .connection
            .on_event(env, StreamEvent::Written(len))
            .expect("infallible");
        assert!(matches!(admit, Admit::Taken | Admit::Closed(_)));
    }

    /// Offers the waiting delivery to the connection.
    fn offer(&mut self, env: &mut Env<'_, Http2Report>) {
        let Some(bytes) = self.offered.take() else {
            return;
        };
        match self
            .connection
            .on_event(env, StreamEvent::Data(Chunk::unpaid(bytes)))
            .expect("infallible")
        {
            Admit::Taken | Admit::Closed(_) => {}
            Admit::Blocked(StreamEvent::Data(chunk)) | Admit::Partial(StreamEvent::Data(chunk)) => {
                self.offered = Some(chunk.to_vec());
                self.may_offer = false;
            }
            other => panic!("a delivery comes back as itself: {other:?}"),
        }
    }

    /// A command of stream `stream`'s child.
    fn command(&mut self, env: &mut Env<'_, Http2Report>, stream: u32, command: ExchangeCommand) {
        let kid = self
            .kids
            .iter()
            .find(|k| k.stream == stream)
            .expect("a child answers its own stream");
        let command = kid.child.send(command);
        match self
            .connection
            .on_command(env, command)
            .expect("infallible")
        {
            Admit::Taken | Admit::Closed(_) => {}
            other => panic!("a command is taken while the transport keeps up: {other:?}"),
        }
    }

    fn head(&mut self, env: &mut Env<'_, Http2Report>, stream: u32) {
        let kid = self
            .kids
            .iter_mut()
            .find(|k| k.stream == stream)
            .expect("a child");
        if kid.head {
            return;
        }
        kid.head = true;
        let head = ResponseHead {
            status: http::StatusCode::OK,
            headers: http::HeaderMap::new(),
            end: false,
        };
        self.command(env, stream, ExchangeCommand::Head(Box::new(head)));
    }
}

impl Refusal {
    fn client(&self, state: &mut State, bytes: Vec<u8>) {
        debug_assert!(state.offered.is_none());
        state.offered = Some(bytes);
    }
}

impl Model for Refusal {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        let budget = Budget::new(1 << 20);
        let mut connection = Http2::new(&ScopeSource::default(), Limits::default());
        connection.exploration_control(self.control);
        let mut state = State {
            connection,
            budget,
            squeezed: Vec::new(),
            transport: VecDeque::new(),
            written: Emitted::default(),
            kids: Vec::new(),
            acted: BTreeSet::new(),
            block: None,
            requested: 0,
            offered: None,
            may_offer: true,
            cause: Cause::None,
            shutdown: false,
            ended: false,
            steps: 0,
            broken: None,
            lost: false,
        };
        // The client's preface, its SETTINGS and the acknowledgment of
        // the server's; the server's SETTINGS and acknowledgment written.
        let entropy = SeededEntropy::new(Seed::from_u64(0));
        let budget = state.budget.clone();
        let mut reports = Vec::new();
        let mut observe = |report| reports.push(report);
        let mut env = Env::new(Instant::ZERO, &entropy, &budget, &mut observe);
        let mut input = wire::PREFACE.to_vec();
        input.extend(frame(4, 0, 0, &[]));
        input.extend(frame(4, 1, 0, &[]));
        state.offered = Some(input);
        state.offer(&mut env);
        state.run(&mut env);
        while let Some(StreamCommand::Write(chunk)) = state.connection.take_command(&mut env) {
            state.written.push(&chunk);
            let len = chunk.len() as u64;
            drop(chunk);
            state.complete(&mut env, len);
        }
        state.run(&mut env);
        drop(env);
        assert!(reports.is_empty(), "the connection opens on its budget");
        let left = budget.limit() - budget.used();
        assert!(left >= self.room, "the budget holds the room");
        state
            .squeezed
            .push(budget.charge(left - self.room).expect("within the budget"));
        for &choice in &self.prefix {
            self.apply(&mut state, choice);
        }
        state
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.offered.is_some() && state.may_offer {
            out.push(Choice::Offer);
        }
        let closing = state.connection.exploration_closing();
        if !state.ended && (state.connection.exploration_output().next().is_some() || closing) {
            out.push(Choice::Take);
        }
        if !state.transport.is_empty() {
            out.push(Choice::Written);
        }
        if state.steps >= self.steps || state.ended || state.broken.is_some() {
            return;
        }
        if state.offered.is_none() {
            match state.block {
                Some((_, false)) => out.extend([Choice::Continuation, Choice::Burst]),
                Some((_, true)) | None => {
                    let last = state
                        .block
                        .map_or(0, |(stream, _)| stream)
                        .max(state.requested);
                    for stream in STREAMS.into_iter().filter(|&s| s > last) {
                        out.push(Choice::Headers {
                            stream,
                            begun: false,
                        });
                        out.push(Choice::Headers {
                            stream,
                            begun: true,
                        });
                    }
                    out.extend([
                        Choice::Ping,
                        Choice::Goaway,
                        Choice::ProtocolError,
                        Choice::Burst,
                    ]);
                }
            }
        }
        if !state.shutdown {
            out.push(Choice::Shutdown);
        }
        if state.budget.used() < state.budget.limit() {
            out.push(Choice::Squeeze);
        }
        for kid in state.kids.iter().filter(|k| !k.ended) {
            if kid.credit >= wire::DEFAULT_FRAME_SIZE as u64 {
                out.push(Choice::Data(kid.stream));
            }
            out.push(Choice::Finish(kid.stream));
        }
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        let before = state.ending();
        if !matches!(choice, Choice::Offer | Choice::Take | Choice::Written) {
            state.steps += 1;
        }
        let entropy = SeededEntropy::new(Seed::from_u64(0));
        let budget = state.budget.clone();
        let mut reports = Vec::new();
        let mut observe = |report| reports.push(report);
        let mut env = Env::new(Instant::ZERO, &entropy, &budget, &mut observe);
        match choice {
            Choice::Headers { stream, begun } => {
                let flags = if begun { 0 } else { END_HEADERS };
                self.client(state, frame(1, flags, stream, &REQUEST));
                if begun {
                    state.block = Some((stream, false));
                } else {
                    state.block = None;
                    state.requested = stream;
                }
                state.offer(&mut env);
            }
            Choice::Continuation => {
                let (stream, _) = state.block.expect("a block begun");
                state.block = Some((stream, true));
                state.requested = stream;
                self.client(state, frame(9, END_HEADERS, stream, &[]));
                state.offer(&mut env);
            }
            Choice::Ping => {
                self.client(state, frame(6, 0, 0, &[7; 8]));
                state.offer(&mut env);
            }
            Choice::Goaway => {
                self.client(state, frame(7, 0, 0, &[0; 8]));
                state.offer(&mut env);
            }
            Choice::ProtocolError => {
                self.client(state, frame(8, 0, 0, &[0; 4]));
                state.offer(&mut env);
            }
            Choice::Burst => {
                let mut bytes = Vec::new();
                let stream = match state.block {
                    Some((stream, false)) => stream,
                    _ => {
                        bytes.extend(frame(1, 0, LIMIT_STREAM, &REQUEST));
                        state.block = Some((LIMIT_STREAM, false));
                        LIMIT_STREAM
                    }
                };
                for _ in 0..BURST {
                    bytes.extend(frame(9, 0, stream, &[]));
                }
                self.client(state, bytes);
                state.offer(&mut env);
            }
            Choice::Shutdown => {
                state.shutdown = true;
                state.connection.graceful_shutdown();
            }
            Choice::Squeeze => {
                let left = state.budget.limit() - state.budget.used();
                let charge = state
                    .budget
                    .charge(left.min(self.squeeze))
                    .expect("within the budget");
                state.squeezed.push(charge);
            }
            Choice::Data(stream) => {
                state.head(&mut env, stream);
                let kid = state.kids.iter_mut().find(|k| k.stream == stream);
                if let Some(kid) = kid {
                    let n = wire::DEFAULT_FRAME_SIZE;
                    kid.credit -= n as u64;
                    let data = ExchangeCommand::Data(Chunk::unpaid(vec![0x61; n]));
                    state.command(&mut env, stream, data);
                }
            }
            Choice::Finish(stream) => {
                state.head(&mut env, stream);
                if let Some(kid) = state.kids.iter_mut().find(|k| k.stream == stream) {
                    kid.ended = true;
                    state.command(&mut env, stream, ExchangeCommand::End);
                }
            }
            Choice::Offer => state.offer(&mut env),
            Choice::Take => match state.connection.take_command(&mut env) {
                Some(StreamCommand::Write(chunk)) => state.transport.push_back(chunk),
                Some(StreamCommand::End | StreamCommand::Reset) => state.ended = true,
                Some(StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never)) => {
                    match never {}
                }
                None => {}
            },
            Choice::Written => {
                let chunk = state.transport.pop_front().expect("a write taken");
                state.written.push(&chunk);
                let len = chunk.len() as u64;
                drop(chunk);
                state.complete(&mut env, len);
            }
        }
        state.run(&mut env);
        drop(env);
        if choice != Choice::Offer || state.may_offer {
            state.may_offer = true;
        }
        for report in reports {
            if state.cause == Cause::None {
                state.cause = match report {
                    Http2Report::Budget => Cause::Budget,
                    Http2Report::Failed(_) => Cause::Error,
                };
            }
        }
        if state.broken.is_none() {
            let after = state.ending();
            state.broken = Rule::ALL
                .into_iter()
                .filter(|&rule| self.checks(Violation::Rfc(rule)))
                .find(|rule| !rule.holds(Some(&before), &after));
        }
        state.lost |= self.checks(Violation::GoawayFits)
            && !state.connection.exploration_closing()
            && !state.connection.exploration_goaway_place();
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        match state.broken {
            Some(rule) => Err(Violation::Rfc(rule)),
            None if state.lost => Err(Violation::GoawayFits),
            None => Ok(()),
        }
    }

    fn settled(&self, _: &State) -> bool {
        true
    }
}
